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
  peanis_table% "v n4
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
s 10
+ 11 1
v n1
* 10 13
s 14
= 12 15
imp 16 5
all 17
imp 18 5
v n2
* 1 15
+ 21 10
= 20 22
imp 23 5
all 24
imp 25 5
imp 26 5
imp 19 27
imp 28 5
s 20
+ 30 1
v n9
= 31 32
imp 33 5
all 34
imp 35 5
s 13
+ 37 1
* 30 3
s 39
= 38 40
imp 41 5
all 42
imp 43 5
* 1 40
+ 45 13
= 0 46
imp 47 5
all 48
imp 49 5
imp 50 5
imp 44 51
imp 52 5
s 11
* 13 54
s 55
+ 56 1
s 30
* 58 3
s 59
= 57 60
imp 61 5
all 62
imp 63 5
* 1 60
+ 65 55
= 0 66
imp 67 5
all 68
imp 69 5
imp 70 5
imp 64 71
imp 72 5
imp 53 73
imp 36 74
all 75
all 76
s 3
+ 78 1
v n7
s 80
* 81 13
s 82
= 79 83
imp 84 5
all 85
imp 86 5
* 1 83
+ 88 3
= 20 89
imp 90 5
all 91
imp 92 5
imp 93 5
imp 87 94
imp 95 5
imp 96 5
imp 77 97
imp 98 5
imp 99 5
imp 29 100
imp 101 5
imp 102 5
all 103
imp 104 5
imp 105 5
all 106
imp 107 5
v n5
= 31 109
imp 110 5
all 111
imp 112 5
s 54
v n10
* 114 115
s 114
+ 116 117
* 13 118
s 119
+ 120 1
= 121 60
imp 122 5
all 123
imp 124 5
+ 65 119
= 0 126
imp 127 5
all 128
imp 129 5
imp 130 5
imp 125 131
imp 132 5
imp 53 133
imp 113 134
all 135
all 136
s 109
+ 138 1
* 78 13
s 140
= 139 141
imp 142 5
all 143
imp 144 5
* 1 141
+ 146 109
= 20 147
imp 148 5
all 149
imp 150 5
imp 151 5
imp 145 152
imp 153 5
imp 154 5
imp 137 155
imp 156 5
imp 157 5
imp 29 158
imp 159 5
imp 160 5
all 161
imp 162 5
imp 163 5
all 164
imp 165 5
imp 166 5
imp 108 167
imp 168 5
imp 169 5
all 170
imp 171 5
v n8
= 31 173
imp 174 5
all 175
imp 176 5
imp 177 74
all 178
all 179
v n6
s 181
* 182 13
s 183
= 79 184
imp 185 5
all 186
imp 187 5
* 1 184
+ 189 3
= 20 190
imp 191 5
all 192
imp 193 5
imp 194 5
imp 188 195
imp 196 5
imp 197 5
imp 180 198
imp 199 5
imp 200 5
imp 29 201
imp 202 5
imp 203 5
all 204
imp 205 5
imp 206 5
all 207
imp 208 5
s 0
+ 210 1
= 211 141
imp 212 5
all 213
imp 214 5
+ 146 0
= 20 216
imp 217 5
all 218
imp 219 5
imp 220 5
imp 215 221
imp 222 5
imp 223 5
imp 137 224
imp 225 5
imp 226 5
imp 29 227
imp 228 5
imp 229 5
all 230
imp 231 5
imp 232 5
all 233
imp 234 5
imp 235 5
imp 209 236
imp 237 5
imp 238 5
all 239
imp 240 5
+ 20 1
= 242 13
imp 243 5
all 244
imp 245 5
imp 241 246
imp 172 247
imp 8 248
all 249
all 250
all 251
all 252
all 253
+ 10 1
= 255 13
imp 256 5
all 257
imp 258 5
* 1 1
= 13 260
imp 261 5
all 262
= 79 20
imp 264 5
all 265
imp 266 5
* 114 0
+ 268 11
* 269 269
* 269 270
* 269 271
s 272
= 31 273
imp 274 5
all 275
imp 276 5
v n18
= 31 278
imp 279 5
all 280
imp 281 5
imp 282 74
all 283
all 284
v n16
s 286
* 287 13
s 288
= 79 289
imp 290 5
all 291
imp 292 5
* 1 289
+ 294 3
= 20 295
imp 296 5
all 297
imp 298 5
imp 299 5
imp 293 300
imp 301 5
imp 302 5
imp 285 303
imp 304 5
imp 305 5
imp 29 306
imp 307 5
imp 308 5
all 309
imp 310 5
imp 311 5
all 312
imp 313 5
v n19
* 114 315
+ 316 117
* 13 317
s 318
+ 319 1
= 320 60
imp 321 5
all 322
imp 323 5
+ 65 318
= 0 325
imp 326 5
all 327
imp 328 5
imp 329 5
imp 324 330
imp 331 5
imp 53 332
imp 113 333
all 334
all 335
v n13
s 337
+ 338 1
= 339 141
imp 340 5
all 341
imp 342 5
+ 146 337
= 20 344
imp 345 5
all 346
imp 347 5
imp 348 5
imp 343 349
imp 350 5
imp 351 5
imp 336 352
imp 353 5
imp 354 5
imp 29 355
imp 356 5
imp 357 5
all 358
imp 359 5
imp 360 5
all 361
imp 362 5
imp 363 5
imp 314 364
imp 365 5
imp 366 5
all 367
imp 368 5
s 278
= 31 370
imp 371 5
all 372
imp 373 5
imp 374 74
all 375
all 376
s 287
* 378 13
s 379
= 79 380
imp 381 5
all 382
imp 383 5
* 1 380
+ 385 3
= 20 386
imp 387 5
all 388
imp 389 5
imp 390 5
imp 384 391
imp 392 5
imp 393 5
imp 377 394
imp 395 5
imp 396 5
imp 29 397
imp 398 5
imp 399 5
all 400
imp 401 5
imp 402 5
all 403
imp 404 5
v n12
s 406
+ 407 1
= 408 141
imp 409 5
all 410
imp 411 5
+ 146 406
= 20 413
imp 414 5
all 415
imp 416 5
imp 417 5
imp 412 418
imp 419 5
imp 420 5
imp 336 421
imp 422 5
imp 423 5
imp 29 424
imp 425 5
imp 426 5
all 427
imp 428 5
imp 429 5
all 430
imp 431 5
imp 432 5
imp 405 433
imp 434 5
imp 435 5
all 436
imp 437 5
s 115
+ 439 1
= 440 80
imp 441 5
all 442
imp 443 5
+ 80 1
= 445 32
imp 446 5
all 447
imp 448 5
+ 173 1
v n14
* 451 80
= 450 452
imp 453 5
all 454
imp 455 5
* 109 0
= 457 9
* 80 80
+ 459 0
* 181 181
* 337 461
+ 462 109
= 460 463
+ 181 109
= 255 465
imp 466 5
all 467
imp 468 5
s 465
+ 470 1
* 114 451
+ 472 11
= 471 473
imp 474 5
all 475
imp 476 5
imp 477 5
imp 469 478
imp 479 5
imp 480 5
imp 464 481
imp 482 5
imp 483 5
imp 458 484
imp 485 5
= 211 465
imp 487 5
all 488
imp 489 5
+ 109 0
* 491 13
+ 492 3
= 493 80
imp 494 5
imp 490 495
imp 496 5
= 79 465
imp 498 5
all 499
imp 500 5
* 491 1
+ 502 20
= 503 181
imp 504 5
imp 501 505
imp 506 5
+ 182 1
= 508 473
imp 509 5
all 510
imp 511 5
= 139 473
imp 513 5
all 514
imp 515 5
= 211 473
imp 517 5
all 518
imp 519 5
= 79 473
imp 521 5
all 522
imp 523 5
* 114 337
+ 525 11
* 526 109
+ 527 0
* 526 528
+ 529 3
* 526 530
+ 531 20
= 115 532
imp 533 5
imp 524 534
imp 535 5
imp 536 5
imp 520 537
imp 538 5
imp 539 5
imp 516 540
imp 541 5
imp 542 5
imp 512 543
imp 544 5
imp 545 5
imp 507 546
imp 547 5
imp 548 5
imp 497 549
imp 550 5
imp 551 5
imp 486 552
imp 553 5
imp 554 5
imp 456 555
imp 556 5
imp 557 5
imp 449 558
imp 559 5
imp 560 5
imp 444 561
imp 562 5
imp 563 5
imp 438 564
imp 565 5
imp 566 5
imp 369 567
imp 568 5
imp 569 5
all 570
imp 571 5
imp 572 5
all 573
imp 574 5
imp 575 5
all 576
imp 577 5
imp 578 5
all 579
imp 580 5
imp 581 5
all 582
imp 583 5
imp 584 5
all 585
imp 586 5
imp 587 5
all 588
imp 589 5
imp 590 5
all 591
imp 592 5
imp 593 5
all 594
imp 595 5
imp 596 5
all 597
imp 598 5
v n17
= 31 600
imp 601 5
all 602
imp 603 5
imp 604 74
all 605
all 606
v n15
s 608
* 609 13
s 610
= 79 611
imp 612 5
all 613
imp 614 5
* 1 611
+ 616 3
= 20 617
imp 618 5
all 619
imp 620 5
imp 621 5
imp 615 622
imp 623 5
imp 624 5
imp 607 625
imp 626 5
imp 627 5
imp 29 628
imp 629 5
imp 630 5
all 631
imp 632 5
imp 633 5
all 634
imp 635 5
imp 636 364
imp 637 5
imp 638 5
all 639
imp 640 5
s 600
= 31 642
imp 643 5
all 644
imp 645 5
imp 646 74
all 647
all 648
s 609
* 650 13
s 651
= 79 652
imp 653 5
all 654
imp 655 5
* 1 652
+ 657 3
= 20 658
imp 659 5
all 660
imp 661 5
imp 662 5
imp 656 663
imp 664 5
imp 665 5
imp 649 666
imp 667 5
imp 668 5
imp 29 669
imp 670 5
imp 671 5
all 672
imp 673 5
imp 674 5
all 675
imp 676 5
imp 677 433
imp 678 5
imp 679 5
all 680
imp 681 5
imp 682 564
imp 683 5
imp 684 5
imp 641 685
imp 686 5
imp 687 5
all 688
imp 689 5
imp 690 5
all 691
imp 692 5
imp 693 5
all 694
imp 695 5
imp 696 5
all 697
imp 698 5
imp 699 5
all 700
imp 701 5
imp 702 5
all 703
imp 704 5
imp 705 5
all 706
imp 707 5
imp 708 5
all 709
imp 710 5
imp 711 5
all 712
imp 713 5
imp 714 5
all 715
imp 716 5
imp 717 5
imp 599 718
imp 719 5
imp 720 5
imp 277 721
imp 722 5
imp 723 5
imp 267 724
imp 725 5
imp 726 5
all 727
imp 728 5
imp 729 5
all 730
imp 731 5
imp 732 5
all 733
imp 734 5
imp 263 735
imp 259 736
all 737
s 173
+ 739 1
* 114 32
+ 741 11
= 740 742
imp 743 5
all 744
imp 745 5
+ 81 1
= 747 742
imp 748 5
all 749
imp 750 5
= 508 742
imp 752 5
all 753
imp 754 5
= 139 742
imp 756 5
all 757
imp 758 5
= 211 742
imp 760 5
all 761
imp 762 5
= 79 742
imp 764 5
all 765
imp 766 5
= 31 742
imp 768 5
all 769
imp 770 5
= 38 742
imp 772 5
all 773
imp 774 5
* 114 173
+ 776 11
* 777 80
+ 778 181
* 777 779
+ 780 109
* 777 781
+ 782 0
* 777 3
+ 784 20
* 777 785
+ 786 13
* 777 787
+ 788 1
= 783 789
= 80 3
= 181 20
= 109 13
= 0 1
imp 794 5
imp 793 795
imp 796 5
imp 797 5
imp 792 798
imp 799 5
imp 800 5
imp 791 801
imp 802 5
imp 790 803
imp 775 804
imp 771 805
imp 767 806
imp 763 807
imp 759 808
imp 755 809
imp 751 810
imp 746 811
all 812
all 813
all 814
all 815
all 816
all 817
all 818
all 819
all 820
= 255 20
imp 822 5
all 823
imp 824 5
= 20 260
imp 826 5
all 827
* 114 80
+ 829 11
* 830 830
* 830 831
* 830 832
s 833
= 31 834
imp 835 5
all 836
imp 837 5
imp 838 74
all 839
all 840
* 114 109
+ 842 11
* 843 843
* 843 844
* 843 845
s 846
s 847
* 848 13
s 849
= 79 850
imp 851 5
all 852
imp 853 5
* 1 850
+ 855 3
= 20 856
imp 857 5
all 858
imp 859 5
imp 860 5
imp 854 861
imp 862 5
imp 863 5
imp 841 864
imp 865 5
imp 866 5
imp 29 867
imp 868 5
imp 869 5
all 870
imp 871 5
imp 872 5
all 873
imp 874 5
+ 829 117
* 13 876
s 877
+ 878 1
= 879 60
imp 880 5
all 881
imp 882 5
+ 65 877
= 0 884
imp 885 5
all 886
imp 887 5
imp 888 5
imp 883 889
imp 890 5
imp 53 891
imp 113 892
all 893
all 894
imp 895 224
imp 896 5
imp 897 5
imp 29 898
imp 899 5
imp 900 5
all 901
imp 902 5
imp 903 5
all 904
imp 905 5
imp 906 5
imp 875 907
imp 908 5
imp 909 5
all 910
imp 911 5
v n11
s 913
+ 914 1
= 915 32
imp 916 5
all 917
imp 918 5
+ 913 1
= 920 337
imp 921 5
all 922
imp 923 5
+ 32 1
= 925 337
imp 926 5
all 927
imp 928 5
+ 406 1
* 451 913
= 930 931
imp 932 5
all 933
imp 934 5
+ 115 1
* 451 32
= 936 937
imp 938 5
all 939
imp 940 5
* 80 181
= 942 9
* 913 913
+ 944 181
* 115 115
* 337 946
+ 947 80
= 945 948
+ 173 80
= 255 950
imp 951 5
all 952
imp 953 5
s 950
+ 955 1
= 956 473
imp 957 5
all 958
imp 959 5
imp 960 5
imp 954 961
imp 962 5
imp 963 5
imp 949 964
imp 965 5
imp 966 5
imp 943 967
imp 968 5
* 32 32
+ 970 181
* 173 173
* 337 972
+ 973 80
= 971 974
imp 975 964
imp 976 5
imp 977 5
imp 943 978
imp 979 5
= 508 950
imp 981 5
all 982
imp 983 5
+ 80 181
* 985 3
+ 986 109
= 987 913
imp 988 5
imp 984 989
imp 990 5
= 139 950
imp 992 5
all 993
imp 994 5
* 985 20
+ 996 0
= 997 115
imp 998 5
imp 995 999
imp 1000 5
* 985 13
+ 1002 109
= 1003 32
imp 1004 5
imp 984 1005
imp 1006 5
* 985 1
+ 1008 0
= 1009 173
imp 1010 5
imp 995 1011
imp 1012 5
imp 1013 5
imp 1007 1014
imp 1015 5
imp 1016 5
imp 1001 1017
imp 1018 5
imp 1019 5
imp 991 1020
imp 1021 5
imp 1022 5
imp 980 1023
imp 1024 5
imp 1025 5
imp 969 1026
imp 1027 5
imp 1028 5
imp 941 1029
imp 1030 5
imp 1031 5
imp 935 1032
imp 1033 5
imp 1034 5
imp 929 1035
imp 1036 5
imp 1037 5
imp 924 1038
imp 1039 5
imp 1040 5
imp 919 1041
imp 1042 5
imp 1043 5
all 1044
imp 1045 5
imp 1046 5
all 1047
imp 1048 5
imp 1049 5
all 1050
imp 1051 5
imp 1052 5
all 1053
imp 1054 5
imp 1055 5
all 1056
imp 1057 5
imp 1058 5
all 1059
imp 1060 5
imp 1061 5
all 1062
imp 1063 5
imp 1064 5
all 1065
imp 1066 5
imp 1067 5
all 1068
imp 1069 5
imp 1070 5
all 1071
imp 1072 5
imp 1073 5
all 1074
imp 1075 5
imp 1076 5
all 1077
imp 1078 5
imp 912 1079
imp 828 1080
imp 825 1081
all 1082
all 1083
imp 821 1084
imp 738 1085
imp 254 1086"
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
= 8 6
bot
imp 76 77
all 78
imp 79 77
all 80
v n3
+ 82 1
= 83 17
imp 84 77
all 85
imp 86 77
= 25 5
imp 88 77
all 89
imp 90 77
= 83 5
imp 92 77
all 93
imp 94 77
imp 91 95
imp 87 96
all 97
all 98
all 99
s 17
+ 101 1
= 102 6
imp 103 77
all 104
imp 105 77
imp 91 106
all 107
all 108
+ 39 1
= 110 5
imp 111 77
all 112
imp 113 77
* 1 1
= 5 115
imp 116 77
all 117
s 82
+ 119 1
= 120 17
imp 121 77
all 122
imp 123 77
s 39
s 125
s 126
v n4
* 127 128
+ 129 125
* 130 130
* 130 131
* 130 132
s 133
= 102 134
imp 135 77
all 136
imp 137 77
+ 125 1
* 39 5
s 140
= 139 141
imp 142 77
all 143
imp 144 77
* 1 141
+ 146 39
= 17 147
imp 148 77
all 149
imp 150 77
imp 151 77
imp 145 152
imp 153 77
v n18
= 102 155
imp 156 77
all 157
imp 158 77
* 101 82
s 160
= 7 161
imp 162 77
all 163
imp 164 77
* 1 161
+ 166 5
= 128 167
imp 168 77
all 169
imp 170 77
imp 171 77
imp 165 172
imp 173 77
* 5 126
s 175
+ 176 1
s 101
* 178 82
s 179
= 177 180
imp 181 77
all 182
imp 183 77
* 1 180
+ 185 175
= 128 186
imp 187 77
all 188
imp 189 77
imp 190 77
imp 184 191
imp 192 77
imp 174 193
imp 159 194
all 195
all 196
v n16
s 198
* 199 5
s 200
= 120 201
imp 202 77
all 203
imp 204 77
* 1 201
+ 206 82
= 17 207
imp 208 77
all 209
imp 210 77
imp 211 77
imp 205 212
imp 213 77
imp 214 77
imp 197 215
imp 216 77
imp 217 77
imp 154 218
imp 219 77
imp 220 77
all 221
imp 222 77
imp 223 77
all 224
imp 225 77
v n5
= 102 227
imp 228 77
all 229
imp 230 77
v n19
* 127 232
s 127
+ 233 234
* 5 235
s 236
+ 237 1
= 238 180
imp 239 77
all 240
imp 241 77
+ 185 236
= 128 243
imp 244 77
all 245
imp 246 77
imp 247 77
imp 242 248
imp 249 77
imp 174 250
imp 231 251
all 252
all 253
v n13
s 255
+ 256 1
* 119 5
s 258
= 257 259
imp 260 77
all 261
imp 262 77
* 1 259
+ 264 255
= 17 265
imp 266 77
all 267
imp 268 77
imp 269 77
imp 263 270
imp 271 77
imp 272 77
imp 254 273
imp 274 77
imp 275 77
imp 154 276
imp 277 77
imp 278 77
all 279
imp 280 77
imp 281 77
all 282
imp 283 77
imp 284 77
imp 226 285
imp 286 77
imp 287 77
all 288
imp 289 77
s 155
= 102 291
imp 292 77
all 293
imp 294 77
imp 295 194
all 296
all 297
s 199
* 299 5
s 300
= 120 301
imp 302 77
all 303
imp 304 77
* 1 301
+ 306 82
= 17 307
imp 308 77
all 309
imp 310 77
imp 311 77
imp 305 312
imp 313 77
imp 314 77
imp 298 315
imp 316 77
imp 317 77
imp 154 318
imp 319 77
imp 320 77
all 321
imp 322 77
imp 323 77
all 324
imp 325 77
v n12
s 327
+ 328 1
= 329 259
imp 330 77
all 331
imp 332 77
+ 264 327
= 17 334
imp 335 77
all 336
imp 337 77
imp 338 77
imp 333 339
imp 340 77
imp 341 77
imp 254 342
imp 343 77
imp 344 77
imp 154 345
imp 346 77
imp 347 77
all 348
imp 349 77
imp 350 77
all 351
imp 352 77
imp 353 77
imp 326 354
imp 355 77
imp 356 77
all 357
imp 358 77
v n10
s 360
+ 361 1
v n7
= 362 363
imp 364 77
all 365
imp 366 77
+ 363 1
v n9
= 368 369
imp 370 77
all 371
imp 372 77
v n8
+ 374 1
v n14
* 376 363
= 375 377
imp 378 77
all 379
imp 380 77
* 227 128
= 382 0
* 363 363
+ 384 128
v n6
* 386 386
* 255 387
+ 388 227
= 385 389
+ 386 227
= 110 391
imp 392 77
all 393
imp 394 77
s 391
+ 396 1
* 127 376
+ 398 125
= 397 399
imp 400 77
all 401
imp 402 77
imp 403 77
imp 395 404
imp 405 77
imp 406 77
imp 390 407
imp 408 77
imp 409 77
imp 383 410
imp 411 77
s 128
+ 413 1
= 414 391
imp 415 77
all 416
imp 417 77
+ 227 128
* 419 5
+ 420 82
= 421 363
imp 422 77
imp 418 423
imp 424 77
= 120 391
imp 426 77
all 427
imp 428 77
* 419 1
+ 430 17
= 431 386
imp 432 77
imp 429 433
imp 434 77
s 386
+ 436 1
= 437 399
imp 438 77
all 439
imp 440 77
s 227
+ 442 1
= 443 399
imp 444 77
all 445
imp 446 77
= 414 399
imp 448 77
all 449
imp 450 77
= 120 399
imp 452 77
all 453
imp 454 77
* 127 255
+ 456 125
* 457 227
+ 458 128
* 457 459
+ 460 82
* 457 461
+ 462 17
= 360 463
imp 464 77
imp 455 465
imp 466 77
imp 467 77
imp 451 468
imp 469 77
imp 470 77
imp 447 471
imp 472 77
imp 473 77
imp 441 474
imp 475 77
imp 476 77
imp 435 477
imp 478 77
imp 479 77
imp 425 480
imp 481 77
imp 482 77
imp 412 483
imp 484 77
imp 485 77
imp 381 486
imp 487 77
imp 488 77
imp 373 489
imp 490 77
imp 491 77
imp 367 492
imp 493 77
imp 494 77
imp 359 495
imp 496 77
imp 497 77
imp 290 498
imp 499 77
imp 500 77
all 501
imp 502 77
imp 503 77
all 504
imp 505 77
imp 506 77
all 507
imp 508 77
imp 509 77
all 510
imp 511 77
imp 512 77
all 513
imp 514 77
imp 515 77
all 516
imp 517 77
imp 518 77
all 519
imp 520 77
imp 521 77
all 522
imp 523 77
imp 524 77
all 525
imp 526 77
imp 527 77
all 528
imp 529 77
v n17
= 102 531
imp 532 77
all 533
imp 534 77
imp 535 194
all 536
all 537
v n15
s 539
* 540 5
s 541
= 120 542
imp 543 77
all 544
imp 545 77
* 1 542
+ 547 82
= 17 548
imp 549 77
all 550
imp 551 77
imp 552 77
imp 546 553
imp 554 77
imp 555 77
imp 538 556
imp 557 77
imp 558 77
imp 154 559
imp 560 77
imp 561 77
all 562
imp 563 77
imp 564 77
all 565
imp 566 77
imp 567 285
imp 568 77
imp 569 77
all 570
imp 571 77
s 531
= 102 573
imp 574 77
all 575
imp 576 77
imp 577 194
all 578
all 579
s 540
* 581 5
s 582
= 120 583
imp 584 77
all 585
imp 586 77
* 1 583
+ 588 82
= 17 589
imp 590 77
all 591
imp 592 77
imp 593 77
imp 587 594
imp 595 77
imp 596 77
imp 580 597
imp 598 77
imp 599 77
imp 154 600
imp 601 77
imp 602 77
all 603
imp 604 77
imp 605 77
all 606
imp 607 77
imp 608 354
imp 609 77
imp 610 77
all 611
imp 612 77
imp 613 495
imp 614 77
imp 615 77
imp 572 616
imp 617 77
imp 618 77
all 619
imp 620 77
imp 621 77
all 622
imp 623 77
imp 624 77
all 625
imp 626 77
imp 627 77
all 628
imp 629 77
imp 630 77
all 631
imp 632 77
imp 633 77
all 634
imp 635 77
imp 636 77
all 637
imp 638 77
imp 639 77
all 640
imp 641 77
imp 642 77
all 643
imp 644 77
imp 645 77
all 646
imp 647 77
imp 648 77
imp 530 649
imp 650 77
imp 651 77
imp 138 652
imp 653 77
imp 654 77
imp 124 655
imp 656 77
imp 657 77
all 658
imp 659 77
imp 660 77
all 661
imp 662 77
imp 663 77
all 664
imp 665 77
imp 118 666
imp 114 667
all 668
imp 669 669
s 374
+ 671 1
* 127 369
+ 673 125
= 672 674
imp 675 77
all 676
imp 677 77
s 363
+ 679 1
= 680 674
imp 681 77
all 682
imp 683 77
= 437 674
imp 685 77
all 686
imp 687 77
= 443 674
imp 689 77
all 690
imp 691 77
= 414 674
imp 693 77
all 694
imp 695 77
= 120 674
imp 697 77
all 698
imp 699 77
= 102 674
imp 701 77
all 702
imp 703 77
= 7 674
imp 705 77
all 706
imp 707 77
* 127 374
+ 709 125
* 710 363
+ 711 386
* 710 712
+ 713 227
* 710 714
+ 715 128
* 710 82
+ 717 17
* 710 718
+ 719 5
* 710 720
+ 721 1
= 716 722
= 363 82
= 386 17
= 227 5
= 128 1
imp 727 77
imp 726 728
imp 729 77
imp 730 77
imp 725 731
imp 732 77
imp 733 77
imp 724 734
imp 735 77
imp 723 736
imp 708 737
imp 704 738
imp 700 739
imp 696 740
imp 692 741
imp 688 742
imp 684 743
imp 678 744
all 745
all 746
all 747
all 748
all 749
all 750
all 751
all 752
all 753
imp 754 754
+ 128 1
= 756 82
imp 757 77
all 758
imp 759 77
= 102 369
imp 761 77
all 762
imp 763 77
imp 764 194
all 765
all 766
* 679 5
s 768
= 120 769
imp 770 77
all 771
imp 772 77
* 1 769
+ 774 82
= 17 775
imp 776 77
all 777
imp 778 77
imp 779 77
imp 773 780
imp 781 77
imp 782 77
imp 767 783
imp 784 77
imp 785 77
imp 154 786
imp 787 77
imp 788 77
all 789
imp 790 77
imp 791 77
all 792
imp 793 77
* 127 360
+ 795 234
* 5 796
s 797
+ 798 1
= 799 180
imp 800 77
all 801
imp 802 77
+ 185 797
= 128 804
imp 805 77
all 806
imp 807 77
imp 808 77
imp 803 809
imp 810 77
imp 174 811
imp 231 812
all 813
all 814
= 443 259
imp 816 77
all 817
imp 818 77
+ 264 227
= 17 820
imp 821 77
all 822
imp 823 77
imp 824 77
imp 819 825
imp 826 77
imp 827 77
imp 815 828
imp 829 77
imp 830 77
imp 154 831
imp 832 77
imp 833 77
all 834
imp 835 77
imp 836 77
all 837
imp 838 77
imp 839 77
imp 794 840
imp 841 77
imp 842 77
all 843
imp 844 77
= 102 374
imp 846 77
all 847
imp 848 77
imp 849 194
all 850
all 851
* 436 5
s 853
= 120 854
imp 855 77
all 856
imp 857 77
* 1 854
+ 859 82
= 17 860
imp 861 77
all 862
imp 863 77
imp 864 77
imp 858 865
imp 866 77
imp 867 77
imp 852 868
imp 869 77
imp 870 77
imp 154 871
imp 872 77
imp 873 77
all 874
imp 875 77
imp 876 77
all 877
imp 878 77
= 414 259
imp 880 77
all 881
imp 882 77
+ 264 128
= 17 884
imp 885 77
all 886
imp 887 77
imp 888 77
imp 883 889
imp 890 77
imp 891 77
imp 815 892
imp 893 77
imp 894 77
imp 154 895
imp 896 77
imp 897 77
all 898
imp 899 77
imp 900 77
all 901
imp 902 77
imp 903 77
imp 879 904
imp 905 77
imp 906 77
all 907
imp 908 77
imp 909 91
imp 845 910
imp 760 911
all 912
all 913
all 914
all 915
all 916
imp 917 917
* 127 227
+ 919 125
* 920 920
* 920 921
* 920 922
s 923
= 102 924
imp 925 77
all 926
imp 927 77
v n20
* 127 929
+ 930 234
* 5 931
s 932
+ 933 1
= 934 180
imp 935 77
all 936
imp 937 77
+ 185 932
= 128 939
imp 940 77
all 941
imp 942 77
imp 943 77
imp 938 944
imp 945 77
imp 174 946
imp 231 947
all 948
all 949
imp 950 273
imp 951 77
imp 952 77
imp 154 953
imp 954 77
imp 955 77
all 956
imp 957 77
imp 958 77
all 959
imp 960 77
imp 961 77
imp 226 962
imp 963 77
imp 964 77
all 965
imp 966 77
imp 950 342
imp 968 77
imp 969 77
imp 154 970
imp 971 77
imp 972 77
all 973
imp 974 77
imp 975 77
all 976
imp 977 77
imp 978 77
imp 326 979
imp 980 77
imp 981 77
all 982
imp 983 77
* 539 363
= 375 985
imp 986 77
all 987
imp 988 77
* 376 387
+ 990 227
= 385 991
* 127 539
+ 993 125
= 397 994
imp 995 77
all 996
imp 997 77
imp 998 77
imp 395 999
imp 1000 77
imp 1001 77
imp 992 1002
imp 1003 77
imp 1004 77
imp 383 1005
imp 1006 77
= 437 994
imp 1008 77
all 1009
imp 1010 77
= 443 994
imp 1012 77
all 1013
imp 1014 77
= 414 994
imp 1016 77
all 1017
imp 1018 77
= 120 994
imp 1020 77
all 1021
imp 1022 77
* 399 227
+ 1024 128
* 399 1025
+ 1026 82
* 399 1027
+ 1028 17
= 360 1029
imp 1030 77
imp 1023 1031
imp 1032 77
imp 1033 77
imp 1019 1034
imp 1035 77
imp 1036 77
imp 1015 1037
imp 1038 77
imp 1039 77
imp 1011 1040
imp 1041 77
imp 1042 77
imp 435 1043
imp 1044 77
imp 1045 77
imp 425 1046
imp 1047 77
imp 1048 77
imp 1007 1049
imp 1050 77
imp 1051 77
imp 989 1052
imp 1053 77
imp 1054 77
imp 373 1055
imp 1056 77
imp 1057 77
imp 367 1058
imp 1059 77
imp 1060 77
imp 984 1061
imp 1062 77
imp 1063 77
imp 967 1064
imp 1065 77
imp 1066 77
all 1067
imp 1068 77
imp 1069 77
all 1070
imp 1071 77
imp 1072 77
all 1073
imp 1074 77
imp 1075 77
all 1076
imp 1077 77
imp 1078 77
all 1079
imp 1080 77
imp 1081 77
all 1082
imp 1083 77
imp 1084 77
all 1085
imp 1086 77
imp 1087 77
all 1088
imp 1089 77
imp 1090 77
all 1091
imp 1092 77
imp 1093 77
all 1094
imp 1095 77
imp 567 962
imp 1097 77
imp 1098 77
all 1099
imp 1100 77
imp 608 979
imp 1102 77
imp 1103 77
all 1104
imp 1105 77
imp 1106 1061
imp 1107 77
imp 1108 77
imp 1101 1109
imp 1110 77
imp 1111 77
all 1112
imp 1113 77
imp 1114 77
all 1115
imp 1116 77
imp 1117 77
all 1118
imp 1119 77
imp 1120 77
all 1121
imp 1122 77
imp 1123 77
all 1124
imp 1125 77
imp 1126 77
all 1127
imp 1128 77
imp 1129 77
all 1130
imp 1131 77
imp 1132 77
all 1133
imp 1134 77
imp 1135 77
all 1136
imp 1137 77
imp 1138 77
all 1139
imp 1140 77
imp 1141 77
imp 1096 1142
imp 1143 77
imp 1144 77
imp 928 1145
imp 1146 77
imp 1147 77
imp 124 1148
imp 1149 77
imp 1150 77
all 1151
imp 1152 77
imp 1153 77
all 1154
imp 1155 77
imp 1156 77
all 1157
= 17 115
imp 1159 77
all 1160
= 110 17
imp 1162 77
all 1163
imp 1164 77
hyp
mp 669 1166 1166
spec 668 5 1167
mp 1165 1168 1166
mp 1161 1169 1166
v n11
s 1171
+ 1172 1
= 1173 369
imp 1174 77
all 1175
imp 1176 77
+ 1171 1
= 1178 376
imp 1179 77
all 1180
imp 1181 77
+ 369 1
= 1183 376
imp 1184 77
all 1185
imp 1186 77
+ 327 1
* 539 1171
= 1188 1189
imp 1190 77
all 1191
imp 1192 77
+ 360 1
* 539 369
= 1194 1195
imp 1196 77
all 1197
imp 1198 77
* 363 386
= 1200 0
* 1171 1171
+ 1202 386
* 360 360
* 376 1204
+ 1205 363
= 1203 1206
+ 374 363
= 110 1208
imp 1209 77
all 1210
imp 1211 77
s 1208
+ 1213 1
= 1214 994
imp 1215 77
all 1216
imp 1217 77
imp 1218 77
imp 1212 1219
imp 1220 77
imp 1221 77
imp 1207 1222
imp 1223 77
imp 1224 77
imp 1201 1225
imp 1226 77
* 369 369
+ 1228 386
* 374 374
* 376 1230
+ 1231 363
= 1229 1232
imp 1233 1222
imp 1234 77
imp 1235 77
imp 1201 1236
imp 1237 77
= 437 1208
imp 1239 77
all 1240
imp 1241 77
+ 363 386
* 1243 82
+ 1244 227
= 1245 1171
imp 1246 77
imp 1242 1247
imp 1248 77
= 443 1208
imp 1250 77
all 1251
imp 1252 77
* 1243 17
+ 1254 128
= 1255 360
imp 1256 77
imp 1253 1257
imp 1258 77
* 1243 5
+ 1260 227
= 1261 369
imp 1262 77
imp 1242 1263
imp 1264 77
* 1243 1
+ 1266 128
= 1267 374
imp 1268 77
imp 1253 1269
imp 1270 77
imp 1271 77
imp 1265 1272
imp 1273 77
imp 1274 77
imp 1259 1275
imp 1276 77
imp 1277 77
imp 1249 1278
imp 1279 77
imp 1280 77
imp 1238 1281
imp 1282 77
imp 1283 77
imp 1227 1284
imp 1285 77
imp 1286 77
imp 1199 1287
imp 1288 77
imp 1289 77
imp 1193 1290
imp 1291 77
imp 1292 77
imp 1187 1293
imp 1294 77
imp 1295 77
imp 1182 1296
imp 1297 77
imp 1298 77
imp 1177 1299
imp 1300 77
imp 1301 77
all 1302
imp 1303 77
imp 1304 77
all 1305
imp 1306 77
imp 1307 77
all 1308
imp 1309 77
imp 1310 77
all 1311
imp 1312 77
imp 1313 77
all 1314
imp 1315 77
imp 1316 77
all 1317
imp 1318 77
imp 1319 77
all 1320
imp 1321 77
imp 1322 77
all 1323
imp 1324 77
imp 1325 77
all 1326
imp 1327 77
imp 1328 77
all 1329
imp 1330 77
imp 1331 77
all 1332
imp 1333 77
imp 1334 77
all 1335
imp 1336 77
= 1178 539
imp 1338 77
all 1339
imp 1340 77
= 1183 539
imp 1342 77
all 1343
imp 1344 77
* 198 1171
= 1188 1346
imp 1347 77
all 1348
imp 1349 77
* 198 369
= 1194 1351
imp 1352 77
all 1353
imp 1354 77
* 539 1204
+ 1356 363
= 1203 1357
* 127 198
+ 1359 125
= 1214 1360
imp 1361 77
all 1362
imp 1363 77
imp 1364 77
imp 1212 1365
imp 1366 77
imp 1367 77
imp 1358 1368
imp 1369 77
imp 1370 77
imp 1201 1371
imp 1372 77
* 539 1230
+ 1374 363
= 1229 1375
imp 1376 1368
imp 1377 77
imp 1378 77
imp 1201 1379
imp 1380 77
imp 1381 1281
imp 1382 77
imp 1383 77
imp 1373 1384
imp 1385 77
imp 1386 77
imp 1355 1387
imp 1388 77
imp 1389 77
imp 1350 1390
imp 1391 77
imp 1392 77
imp 1345 1393
imp 1394 77
imp 1395 77
imp 1341 1396
imp 1397 77
imp 1398 77
imp 1177 1399
imp 1400 77
imp 1401 77
all 1402
imp 1403 77
imp 1404 77
all 1405
imp 1406 77
imp 1407 77
all 1408
imp 1409 77
imp 1410 77
all 1411
imp 1412 77
imp 1413 77
all 1414
imp 1415 77
imp 1416 77
all 1417
imp 1418 77
imp 1419 77
all 1420
imp 1421 77
imp 1422 77
all 1423
imp 1424 77
imp 1425 77
all 1426
imp 1427 77
imp 1428 77
all 1429
imp 1430 77
imp 1431 77
all 1432
imp 1433 77
imp 1434 77
all 1435
imp 1436 77
= 1178 198
imp 1438 77
all 1439
imp 1440 77
= 1183 198
imp 1442 77
all 1443
imp 1444 77
* 531 1171
= 1188 1446
imp 1447 77
all 1448
imp 1449 77
* 531 369
= 1194 1451
imp 1452 77
all 1453
imp 1454 77
* 198 1204
+ 1456 363
= 1203 1457
* 127 531
+ 1459 125
= 1214 1460
imp 1461 77
all 1462
imp 1463 77
imp 1464 77
imp 1212 1465
imp 1466 77
imp 1467 77
imp 1458 1468
imp 1469 77
imp 1470 77
imp 1201 1471
imp 1472 77
* 198 1230
+ 1474 363
= 1229 1475
imp 1476 1468
imp 1477 77
imp 1478 77
imp 1201 1479
imp 1480 77
imp 1481 1281
imp 1482 77
imp 1483 77
imp 1473 1484
imp 1485 77
imp 1486 77
imp 1455 1487
imp 1488 77
imp 1489 77
imp 1450 1490
imp 1491 77
imp 1492 77
imp 1445 1493
imp 1494 77
imp 1495 77
imp 1441 1496
imp 1497 77
imp 1498 77
imp 1177 1499
imp 1500 77
imp 1501 77
all 1502
imp 1503 77
imp 1504 77
all 1505
imp 1506 77
imp 1507 77
all 1508
imp 1509 77
imp 1510 77
all 1511
imp 1512 77
imp 1513 77
all 1514
imp 1515 77
imp 1516 77
all 1517
imp 1518 77
imp 1519 77
all 1520
imp 1521 77
imp 1522 77
all 1523
imp 1524 77
imp 1525 77
all 1526
imp 1527 77
imp 1528 77
all 1529
imp 1530 77
imp 1531 77
all 1532
imp 1533 77
imp 1534 77
all 1535
imp 1536 77
= 1178 531
imp 1538 77
all 1539
imp 1540 77
= 1183 531
imp 1542 77
all 1543
imp 1544 77
* 155 1171
= 1188 1546
imp 1547 77
all 1548
imp 1549 77
* 155 369
= 1194 1551
imp 1552 77
all 1553
imp 1554 77
* 531 1204
+ 1556 363
= 1203 1557
* 127 155
+ 1559 125
= 1214 1560
imp 1561 77
all 1562
imp 1563 77
imp 1564 77
imp 1212 1565
imp 1566 77
imp 1567 77
imp 1558 1568
imp 1569 77
imp 1570 77
imp 1201 1571
imp 1572 77
* 531 1230
+ 1574 363
= 1229 1575
imp 1576 1568
imp 1577 77
imp 1578 77
imp 1201 1579
imp 1580 77
imp 1581 1281
imp 1582 77
imp 1583 77
imp 1573 1584
imp 1585 77
imp 1586 77
imp 1555 1587
imp 1588 77
imp 1589 77
imp 1550 1590
imp 1591 77
imp 1592 77
imp 1545 1593
imp 1594 77
imp 1595 77
imp 1541 1596
imp 1597 77
imp 1598 77
imp 1177 1599
imp 1600 77
imp 1601 77
all 1602
imp 1603 77
imp 1604 77
all 1605
imp 1606 77
imp 1607 77
all 1608
imp 1609 77
imp 1610 77
all 1611
imp 1612 77
imp 1613 77
all 1614
imp 1615 77
imp 1616 77
all 1617
imp 1618 77
imp 1619 77
all 1620
imp 1621 77
imp 1622 77
all 1623
imp 1624 77
imp 1625 77
all 1626
imp 1627 77
imp 1628 77
all 1629
imp 1630 77
imp 1631 77
all 1632
imp 1633 77
imp 1634 77
all 1635
imp 1636 77
= 1178 155
imp 1638 77
all 1639
imp 1640 77
= 1183 155
imp 1642 77
all 1643
imp 1644 77
* 232 1171
= 1188 1646
imp 1647 77
all 1648
imp 1649 77
* 232 369
= 1194 1651
imp 1652 77
all 1653
imp 1654 77
* 155 1204
+ 1656 363
= 1203 1657
+ 233 125
= 1214 1659
imp 1660 77
all 1661
imp 1662 77
imp 1663 77
imp 1212 1664
imp 1665 77
imp 1666 77
imp 1658 1667
imp 1668 77
imp 1669 77
imp 1201 1670
imp 1671 77
* 155 1230
+ 1673 363
= 1229 1674
imp 1675 1667
imp 1676 77
imp 1677 77
imp 1201 1678
imp 1679 77
imp 1680 1281
imp 1681 77
imp 1682 77
imp 1672 1683
imp 1684 77
imp 1685 77
imp 1655 1686
imp 1687 77
imp 1688 77
imp 1650 1689
imp 1690 77
imp 1691 77
imp 1645 1692
imp 1693 77
imp 1694 77
imp 1641 1695
imp 1696 77
imp 1697 77
imp 1177 1698
imp 1699 77
imp 1700 77
all 1701
imp 1702 77
imp 1703 77
all 1704
imp 1705 77
imp 1706 77
all 1707
imp 1708 77
imp 1709 77
all 1710
imp 1711 77
imp 1712 77
all 1713
imp 1714 77
imp 1715 77
all 1716
imp 1717 77
imp 1718 77
all 1719
imp 1720 77
imp 1721 77
all 1722
imp 1723 77
imp 1724 77
all 1725
imp 1726 77
imp 1727 77
all 1728
imp 1729 77
imp 1730 77
all 1731
imp 1732 77
imp 1733 77
all 1734
imp 1735 77
= 1178 232
imp 1737 77
all 1738
imp 1739 77
= 1183 232
imp 1741 77
all 1742
imp 1743 77
* 929 1171
= 1188 1745
imp 1746 77
all 1747
imp 1748 77
* 929 369
= 1194 1750
imp 1751 77
all 1752
imp 1753 77
* 232 1204
+ 1755 363
= 1203 1756
+ 930 125
= 1214 1758
imp 1759 77
all 1760
imp 1761 77
imp 1762 77
imp 1212 1763
imp 1764 77
imp 1765 77
imp 1757 1766
imp 1767 77
imp 1768 77
imp 1201 1769
imp 1770 77
* 232 1230
+ 1772 363
= 1229 1773
imp 1774 1766
imp 1775 77
imp 1776 77
imp 1201 1777
imp 1778 77
imp 1779 1281
imp 1780 77
imp 1781 77
imp 1771 1782
imp 1783 77
imp 1784 77
imp 1754 1785
imp 1786 77
imp 1787 77
imp 1749 1788
imp 1789 77
imp 1790 77
imp 1744 1791
imp 1792 77
imp 1793 77
imp 1740 1794
imp 1795 77
imp 1796 77
imp 1177 1797
imp 1798 77
imp 1799 77
all 1800
imp 1801 77
imp 1802 77
all 1803
imp 1804 77
imp 1805 77
all 1806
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
= 1178 929
imp 1836 77
all 1837
imp 1838 77
= 1183 929
imp 1840 77
all 1841
imp 1842 77
v n21
* 1844 1171
= 1188 1845
imp 1846 77
all 1847
imp 1848 77
* 1844 369
= 1194 1850
imp 1851 77
all 1852
imp 1853 77
* 929 1204
+ 1855 363
= 1203 1856
* 127 1844
+ 1858 125
= 1214 1859
imp 1860 77
all 1861
imp 1862 77
imp 1863 77
imp 1212 1864
imp 1865 77
imp 1866 77
imp 1857 1867
imp 1868 77
imp 1869 77
imp 1201 1870
imp 1871 77
* 929 1230
+ 1873 363
= 1229 1874
imp 1875 1867
imp 1876 77
imp 1877 77
imp 1201 1878
imp 1879 77
imp 1880 1281
imp 1881 77
imp 1882 77
imp 1872 1883
imp 1884 77
imp 1885 77
imp 1854 1886
imp 1887 77
imp 1888 77
imp 1849 1889
imp 1890 77
imp 1891 77
imp 1843 1892
imp 1893 77
imp 1894 77
imp 1839 1895
imp 1896 77
imp 1897 77
imp 1177 1898
imp 1899 77
imp 1900 77
all 1901
imp 1902 77
imp 1903 77
all 1904
imp 1905 77
imp 1906 77
all 1907
imp 1908 77
imp 1909 77
all 1910
imp 1911 77
imp 1912 77
all 1913
imp 1914 77
imp 1915 77
all 1916
imp 1917 77
imp 1918 77
all 1919
imp 1920 77
imp 1921 77
all 1922
imp 1923 77
imp 1924 77
all 1925
imp 1926 77
imp 1927 77
all 1928
imp 1929 77
imp 1930 77
all 1931
imp 1932 77
imp 1933 77
all 1934
imp 1935 77
= 1178 1844
imp 1937 77
all 1938
imp 1939 77
= 1183 1844
imp 1941 77
all 1942
imp 1943 77
v n22
* 1945 1171
= 1188 1946
imp 1947 77
all 1948
imp 1949 77
* 1945 369
= 1194 1951
imp 1952 77
all 1953
imp 1954 77
* 1844 1204
+ 1956 363
= 1203 1957
* 127 1945
+ 1959 125
= 1214 1960
imp 1961 77
all 1962
imp 1963 77
imp 1964 77
imp 1212 1965
imp 1966 77
imp 1967 77
imp 1958 1968
imp 1969 77
imp 1970 77
imp 1201 1971
imp 1972 77
* 1844 1230
+ 1974 363
= 1229 1975
imp 1976 1968
imp 1977 77
imp 1978 77
imp 1201 1979
imp 1980 77
imp 1981 1281
imp 1982 77
imp 1983 77
imp 1973 1984
imp 1985 77
imp 1986 77
imp 1955 1987
imp 1988 77
imp 1989 77
imp 1950 1990
imp 1991 77
imp 1992 77
imp 1944 1993
imp 1994 77
imp 1995 77
imp 1940 1996
imp 1997 77
imp 1998 77
imp 1177 1999
imp 2000 77
imp 2001 77
all 2002
imp 2003 77
imp 2004 77
all 2005
imp 2006 77
imp 2007 77
all 2008
imp 2009 77
imp 2010 77
all 2011
imp 2012 77
imp 2013 77
all 2014
imp 2015 77
imp 2016 77
all 2017
imp 2018 77
imp 2019 77
all 2020
imp 2021 77
imp 2022 77
all 2023
imp 2024 77
imp 2025 77
all 2026
imp 2027 77
imp 2028 77
all 2029
imp 2030 77
imp 2031 77
all 2032
imp 2033 77
imp 2034 77
all 2035
imp 2036 77
= 1178 1945
imp 2038 77
all 2039
imp 2040 77
= 1183 1945
imp 2042 77
all 2043
imp 2044 77
v n23
* 2046 1171
= 1188 2047
imp 2048 77
all 2049
imp 2050 77
* 2046 369
= 1194 2052
imp 2053 77
all 2054
imp 2055 77
* 1945 1204
+ 2057 363
= 1203 2058
* 127 2046
+ 2060 125
= 1214 2061
imp 2062 77
all 2063
imp 2064 77
imp 2065 77
imp 1212 2066
imp 2067 77
imp 2068 77
imp 2059 2069
imp 2070 77
imp 2071 77
imp 1201 2072
imp 2073 77
* 1945 1230
+ 2075 363
= 1229 2076
imp 2077 2069
imp 2078 77
imp 2079 77
imp 1201 2080
imp 2081 77
imp 2082 1281
imp 2083 77
imp 2084 77
imp 2074 2085
imp 2086 77
imp 2087 77
imp 2056 2088
imp 2089 77
imp 2090 77
imp 2051 2091
imp 2092 77
imp 2093 77
imp 2045 2094
imp 2095 77
imp 2096 77
imp 2041 2097
imp 2098 77
imp 2099 77
imp 1177 2100
imp 2101 77
imp 2102 77
all 2103
imp 2104 77
imp 2105 77
all 2106
imp 2107 77
imp 2108 77
all 2109
imp 2110 77
imp 2111 77
all 2112
imp 2113 77
imp 2114 77
all 2115
imp 2116 77
imp 2117 77
all 2118
imp 2119 77
imp 2120 77
all 2121
imp 2122 77
imp 2123 77
all 2124
imp 2125 77
imp 2126 77
all 2127
imp 2128 77
imp 2129 77
all 2130
imp 2131 77
imp 2132 77
all 2133
imp 2134 77
imp 2135 77
all 2136
imp 2137 77
= 1178 2046
imp 2139 77
all 2140
imp 2141 77
= 1183 2046
imp 2143 77
all 2144
imp 2145 77
v n24
* 2147 1171
= 1188 2148
imp 2149 77
all 2150
imp 2151 77
* 2147 369
= 1194 2153
imp 2154 77
all 2155
imp 2156 77
* 2046 1204
+ 2158 363
= 1203 2159
* 127 2147
+ 2161 125
= 1214 2162
imp 2163 77
all 2164
imp 2165 77
imp 2166 77
imp 1212 2167
imp 2168 77
imp 2169 77
imp 2160 2170
imp 2171 77
imp 2172 77
imp 1201 2173
imp 2174 77
* 2046 1230
+ 2176 363
= 1229 2177
imp 2178 2170
imp 2179 77
imp 2180 77
imp 1201 2181
imp 2182 77
imp 2183 1281
imp 2184 77
imp 2185 77
imp 2175 2186
imp 2187 77
imp 2188 77
imp 2157 2189
imp 2190 77
imp 2191 77
imp 2152 2192
imp 2193 77
imp 2194 77
imp 2146 2195
imp 2196 77
imp 2197 77
imp 2142 2198
imp 2199 77
imp 2200 77
imp 1177 2201
imp 2202 77
imp 2203 77
all 2204
imp 2205 77
imp 2206 77
all 2207
imp 2208 77
imp 2209 77
all 2210
imp 2211 77
imp 2212 77
all 2213
imp 2214 77
imp 2215 77
all 2216
imp 2217 77
imp 2218 77
all 2219
imp 2220 77
imp 2221 77
all 2222
imp 2223 77
imp 2224 77
all 2225
imp 2226 77
imp 2227 77
all 2228
imp 2229 77
imp 2230 77
all 2231
imp 2232 77
imp 2233 77
all 2234
imp 2235 77
imp 2236 77
all 2237
imp 2238 77
= 1178 2147
imp 2240 77
all 2241
imp 2242 77
= 1183 2147
imp 2244 77
all 2245
imp 2246 77
v n25
* 2248 1171
= 1188 2249
imp 2250 77
all 2251
imp 2252 77
* 2248 369
= 1194 2254
imp 2255 77
all 2256
imp 2257 77
* 2147 1204
+ 2259 363
= 1203 2260
* 127 2248
+ 2262 125
= 1214 2263
imp 2264 77
all 2265
imp 2266 77
imp 2267 77
imp 1212 2268
imp 2269 77
imp 2270 77
imp 2261 2271
imp 2272 77
imp 2273 77
imp 1201 2274
imp 2275 77
* 2147 1230
+ 2277 363
= 1229 2278
imp 2279 2271
imp 2280 77
imp 2281 77
imp 1201 2282
imp 2283 77
imp 2284 1281
imp 2285 77
imp 2286 77
imp 2276 2287
imp 2288 77
imp 2289 77
imp 2258 2290
imp 2291 77
imp 2292 77
imp 2253 2293
imp 2294 77
imp 2295 77
imp 2247 2296
imp 2297 77
imp 2298 77
imp 2243 2299
imp 2300 77
imp 2301 77
imp 1177 2302
imp 2303 77
imp 2304 77
all 2305
imp 2306 77
imp 2307 77
all 2308
imp 2309 77
imp 2310 77
all 2311
imp 2312 77
imp 2313 77
all 2314
imp 2315 77
imp 2316 77
all 2317
imp 2318 77
imp 2319 77
all 2320
imp 2321 77
imp 2322 77
all 2323
imp 2324 77
imp 2325 77
all 2326
imp 2327 77
imp 2328 77
all 2329
imp 2330 77
imp 2331 77
all 2332
imp 2333 77
imp 2334 77
all 2335
imp 2336 77
imp 2337 77
all 2338
imp 2339 77
= 1178 2248
imp 2341 77
all 2342
imp 2343 77
= 1183 2248
imp 2345 77
all 2346
imp 2347 77
v n26
* 2349 1171
= 1188 2350
imp 2351 77
all 2352
imp 2353 77
* 2349 369
= 1194 2355
imp 2356 77
all 2357
imp 2358 77
* 2248 1204
+ 2360 363
= 1203 2361
* 127 2349
+ 2363 125
= 1214 2364
imp 2365 77
all 2366
imp 2367 77
imp 2368 77
imp 1212 2369
imp 2370 77
imp 2371 77
imp 2362 2372
imp 2373 77
imp 2374 77
imp 1201 2375
imp 2376 77
* 2248 1230
+ 2378 363
= 1229 2379
imp 2380 2372
imp 2381 77
imp 2382 77
imp 1201 2383
imp 2384 77
imp 2385 1281
imp 2386 77
imp 2387 77
imp 2377 2388
imp 2389 77
imp 2390 77
imp 2359 2391
imp 2392 77
imp 2393 77
imp 2354 2394
imp 2395 77
imp 2396 77
imp 2348 2397
imp 2398 77
imp 2399 77
imp 2344 2400
imp 2401 77
imp 2402 77
imp 1177 2403
imp 2404 77
imp 2405 77
all 2406
imp 2407 77
imp 2408 77
all 2409
imp 2410 77
imp 2411 77
all 2412
imp 2413 77
imp 2414 77
all 2415
imp 2416 77
imp 2417 77
all 2418
imp 2419 77
imp 2420 77
all 2421
imp 2422 77
imp 2423 77
all 2424
imp 2425 77
imp 2426 77
all 2427
imp 2428 77
imp 2429 77
all 2430
imp 2431 77
imp 2432 77
all 2433
imp 2434 77
imp 2435 77
all 2436
imp 2437 77
imp 2438 77
all 2439
imp 2440 77
= 1178 2349
imp 2442 77
all 2443
imp 2444 77
= 1183 2349
imp 2446 77
all 2447
imp 2448 77
v n27
* 2450 1171
= 1188 2451
imp 2452 77
all 2453
imp 2454 77
* 2450 369
= 1194 2456
imp 2457 77
all 2458
imp 2459 77
* 2349 1204
+ 2461 363
= 1203 2462
* 127 2450
+ 2464 125
= 1214 2465
imp 2466 77
all 2467
imp 2468 77
imp 2469 77
imp 1212 2470
imp 2471 77
imp 2472 77
imp 2463 2473
imp 2474 77
imp 2475 77
imp 1201 2476
imp 2477 77
* 2349 1230
+ 2479 363
= 1229 2480
imp 2481 2473
imp 2482 77
imp 2483 77
imp 1201 2484
imp 2485 77
imp 2486 1281
imp 2487 77
imp 2488 77
imp 2478 2489
imp 2490 77
imp 2491 77
imp 2460 2492
imp 2493 77
imp 2494 77
imp 2455 2495
imp 2496 77
imp 2497 77
imp 2449 2498
imp 2499 77
imp 2500 77
imp 2445 2501
imp 2502 77
imp 2503 77
imp 1177 2504
imp 2505 77
imp 2506 77
all 2507
imp 2508 77
imp 2509 77
all 2510
imp 2511 77
imp 2512 77
all 2513
imp 2514 77
imp 2515 77
all 2516
imp 2517 77
imp 2518 77
all 2519
imp 2520 77
imp 2521 77
all 2522
imp 2523 77
imp 2524 77
all 2525
imp 2526 77
imp 2527 77
all 2528
imp 2529 77
imp 2530 77
all 2531
imp 2532 77
imp 2533 77
all 2534
imp 2535 77
imp 2536 77
all 2537
imp 2538 77
imp 2539 77
all 2540
imp 2541 77
= 102 2450
imp 2543 77
all 2544
imp 2545 77
imp 2546 194
all 2547
all 2548
s 2248
* 2550 5
s 2551
= 120 2552
imp 2553 77
all 2554
imp 2555 77
* 1 2552
+ 2557 82
= 17 2558
imp 2559 77
all 2560
imp 2561 77
imp 2562 77
imp 2556 2563
imp 2564 77
imp 2565 77
imp 2549 2566
imp 2567 77
imp 2568 77
imp 154 2569
imp 2570 77
imp 2571 77
all 2572
imp 2573 77
imp 2574 77
all 2575
imp 2576 77
v n30
* 127 2578
+ 2579 234
* 5 2580
s 2581
+ 2582 1
= 2583 180
imp 2584 77
all 2585
imp 2586 77
+ 185 2581
= 128 2588
imp 2589 77
all 2590
imp 2591 77
imp 2592 77
imp 2587 2593
imp 2594 77
imp 174 2595
imp 231 2596
all 2597
all 2598
imp 2599 273
imp 2600 77
imp 2601 77
imp 154 2602
imp 2603 77
imp 2604 77
all 2605
imp 2606 77
imp 2607 77
all 2608
imp 2609 77
imp 2610 77
imp 2577 2611
imp 2612 77
imp 2613 77
all 2614
imp 2615 77
s 2450
= 102 2617
imp 2618 77
all 2619
imp 2620 77
imp 2621 194
all 2622
all 2623
s 2550
* 2625 5
s 2626
= 120 2627
imp 2628 77
all 2629
imp 2630 77
* 1 2627
+ 2632 82
= 17 2633
imp 2634 77
all 2635
imp 2636 77
imp 2637 77
imp 2631 2638
imp 2639 77
imp 2640 77
imp 2624 2641
imp 2642 77
imp 2643 77
imp 154 2644
imp 2645 77
imp 2646 77
all 2647
imp 2648 77
imp 2649 77
all 2650
imp 2651 77
imp 2599 342
imp 2653 77
imp 2654 77
imp 154 2655
imp 2656 77
imp 2657 77
all 2658
imp 2659 77
imp 2660 77
all 2661
imp 2662 77
imp 2663 77
imp 2652 2664
imp 2665 77
imp 2666 77
all 2667
imp 2668 77
* 2248 363
= 375 2670
imp 2671 77
all 2672
imp 2673 77
* 2147 387
+ 2675 227
= 385 2676
= 397 2263
imp 2678 77
all 2679
imp 2680 77
imp 2681 77
imp 395 2682
imp 2683 77
imp 2684 77
imp 2677 2685
imp 2686 77
imp 2687 77
imp 383 2688
imp 2689 77
= 437 2263
imp 2691 77
all 2692
imp 2693 77
= 443 2263
imp 2695 77
all 2696
imp 2697 77
= 414 2263
imp 2699 77
all 2700
imp 2701 77
= 120 2263
imp 2703 77
all 2704
imp 2705 77
* 2162 227
+ 2707 128
* 2162 2708
+ 2709 82
* 2162 2710
+ 2711 17
= 929 2712
imp 2713 77
imp 2706 2714
imp 2715 77
imp 2716 77
imp 2702 2717
imp 2718 77
imp 2719 77
imp 2698 2720
imp 2721 77
imp 2722 77
imp 2694 2723
imp 2724 77
imp 2725 77
imp 435 2726
imp 2727 77
imp 2728 77
imp 425 2729
imp 2730 77
imp 2731 77
imp 2690 2732
imp 2733 77
imp 2734 77
imp 2674 2735
imp 2736 77
imp 2737 77
imp 373 2738
imp 2739 77
imp 2740 77
imp 367 2741
imp 2742 77
imp 2743 77
imp 2669 2744
imp 2745 77
imp 2746 77
imp 2616 2747
imp 2748 77
imp 2749 77
all 2750
imp 2751 77
imp 2752 77
all 2753
imp 2754 77
imp 2755 77
all 2756
imp 2757 77
imp 2758 77
all 2759
imp 2760 77
imp 2761 77
all 2762
imp 2763 77
imp 2764 77
all 2765
imp 2766 77
imp 2767 77
all 2768
imp 2769 77
imp 2770 77
all 2771
imp 2772 77
imp 2773 77
all 2774
imp 2775 77
imp 2776 77
all 2777
= 1178 2450
imp 2779 77
all 2780
imp 2781 77
= 1183 2450
imp 2783 77
all 2784
imp 2785 77
v n28
* 2787 1171
= 1188 2788
imp 2789 77
all 2790
imp 2791 77
* 2787 369
= 1194 2793
imp 2794 77
all 2795
imp 2796 77
* 2450 1204
+ 2798 363
= 1203 2799
* 127 2787
+ 2801 125
= 1214 2802
imp 2803 77
all 2804
imp 2805 77
imp 2806 77
imp 1212 2807
imp 2808 77
imp 2809 77
imp 2800 2810
imp 2811 77
imp 2812 77
imp 1201 2813
imp 2814 77
* 2450 1230
+ 2816 363
= 1229 2817
imp 2818 2810
imp 2819 77
imp 2820 77
imp 1201 2821
imp 2822 77
imp 2823 1281
imp 2824 77
imp 2825 77
imp 2815 2826
imp 2827 77
imp 2828 77
imp 2797 2829
imp 2830 77
imp 2831 77
imp 2792 2832
imp 2833 77
imp 2834 77
imp 2786 2835
imp 2836 77
imp 2837 77
imp 2782 2838
imp 2839 77
imp 2840 77
imp 1177 2841
imp 2842 77
imp 2843 77
all 2844
imp 2845 77
imp 2846 77
all 2847
imp 2848 77
imp 2849 77
all 2850
imp 2851 77
imp 2852 77
all 2853
imp 2854 77
imp 2855 77
all 2856
imp 2857 77
imp 2858 77
all 2859
imp 2860 77
imp 2861 77
all 2862
imp 2863 77
imp 2864 77
all 2865
imp 2866 77
imp 2867 77
all 2868
imp 2869 77
imp 2870 77
all 2871
imp 2872 77
imp 2873 77
all 2874
imp 2875 77
imp 2876 77
all 2877
imp 2878 77
= 1178 2787
imp 2880 77
all 2881
imp 2882 77
= 1183 2787
imp 2884 77
all 2885
imp 2886 77
v n29
* 2888 1171
= 1188 2889
imp 2890 77
all 2891
imp 2892 77
* 2888 369
= 1194 2894
imp 2895 77
all 2896
imp 2897 77
* 2787 1204
+ 2899 363
= 1203 2900
* 127 2888
+ 2902 125
= 1214 2903
imp 2904 77
all 2905
imp 2906 77
imp 2907 77
imp 1212 2908
imp 2909 77
imp 2910 77
imp 2901 2911
imp 2912 77
imp 2913 77
imp 1201 2914
imp 2915 77
* 2787 1230
+ 2917 363
= 1229 2918
imp 2919 2911
imp 2920 77
imp 2921 77
imp 1201 2922
imp 2923 77
imp 2924 1281
imp 2925 77
imp 2926 77
imp 2916 2927
imp 2928 77
imp 2929 77
imp 2898 2930
imp 2931 77
imp 2932 77
imp 2893 2933
imp 2934 77
imp 2935 77
imp 2887 2936
imp 2937 77
imp 2938 77
imp 2883 2939
imp 2940 77
imp 2941 77
imp 1177 2942
imp 2943 77
imp 2944 77
all 2945
imp 2946 77
imp 2947 77
all 2948
imp 2949 77
imp 2950 77
all 2951
imp 2952 77
imp 2953 77
all 2954
imp 2955 77
imp 2956 77
all 2957
imp 2958 77
imp 2959 77
all 2960
imp 2961 77
imp 2962 77
all 2963
imp 2964 77
imp 2965 77
all 2966
imp 2967 77
imp 2968 77
all 2969
imp 2970 77
imp 2971 77
all 2972
imp 2973 77
imp 2974 77
all 2975
imp 2976 77
imp 2977 77
all 2978
imp 2979 77
= 1178 2888
imp 2981 77
all 2982
imp 2983 77
= 1183 2888
imp 2985 77
all 2986
imp 2987 77
* 2578 1171
= 1188 2989
imp 2990 77
all 2991
imp 2992 77
* 2578 369
= 1194 2994
imp 2995 77
all 2996
imp 2997 77
* 2888 1204
+ 2999 363
= 1203 3000
+ 2579 125
= 1214 3002
imp 3003 77
all 3004
imp 3005 77
imp 3006 77
imp 1212 3007
imp 3008 77
imp 3009 77
imp 3001 3010
imp 3011 77
imp 3012 77
imp 1201 3013
imp 3014 77
* 2888 1230
+ 3016 363
= 1229 3017
imp 3018 3010
imp 3019 77
imp 3020 77
imp 1201 3021
imp 3022 77
imp 3023 1281
imp 3024 77
imp 3025 77
imp 3015 3026
imp 3027 77
imp 3028 77
imp 2998 3029
imp 3030 77
imp 3031 77
imp 2993 3032
imp 3033 77
imp 3034 77
imp 2988 3035
imp 3036 77
imp 3037 77
imp 2984 3038
imp 3039 77
imp 3040 77
imp 1177 3041
imp 3042 77
imp 3043 77
all 3044
imp 3045 77
imp 3046 77
all 3047
imp 3048 77
imp 3049 77
all 3050
imp 3051 77
imp 3052 77
all 3053
imp 3054 77
imp 3055 77
all 3056
imp 3057 77
imp 3058 77
all 3059
imp 3060 77
imp 3061 77
all 3062
imp 3063 77
imp 3064 77
all 3065
imp 3066 77
imp 3067 77
all 3068
imp 3069 77
imp 3070 77
all 3071
imp 3072 77
imp 3073 77
all 3074
imp 3075 77
imp 3076 77
all 3077
imp 3078 77
= 1178 2578
imp 3080 77
all 3081
imp 3082 77
= 1183 2578
imp 3084 77
all 3085
imp 3086 77
v n31
* 3088 1171
= 1188 3089
imp 3090 77
all 3091
imp 3092 77
* 3088 369
= 1194 3094
imp 3095 77
all 3096
imp 3097 77
* 2578 1204
+ 3099 363
= 1203 3100
* 127 3088
+ 3102 125
= 1214 3103
imp 3104 77
all 3105
imp 3106 77
imp 3107 77
imp 1212 3108
imp 3109 77
imp 3110 77
imp 3101 3111
imp 3112 77
imp 3113 77
imp 1201 3114
imp 3115 77
* 2578 1230
+ 3117 363
= 1229 3118
imp 3119 3111
imp 3120 77
imp 3121 77
imp 1201 3122
imp 3123 77
imp 3124 1281
imp 3125 77
imp 3126 77
imp 3116 3127
imp 3128 77
imp 3129 77
imp 3098 3130
imp 3131 77
imp 3132 77
imp 3093 3133
imp 3134 77
imp 3135 77
imp 3087 3136
imp 3137 77
imp 3138 77
imp 3083 3139
imp 3140 77
imp 3141 77
imp 1177 3142
imp 3143 77
imp 3144 77
all 3145
imp 3146 77
imp 3147 77
all 3148
imp 3149 77
imp 3150 77
all 3151
imp 3152 77
imp 3153 77
all 3154
imp 3155 77
imp 3156 77
all 3157
imp 3158 77
imp 3159 77
all 3160
imp 3161 77
imp 3162 77
all 3163
imp 3164 77
imp 3165 77
all 3166
imp 3167 77
imp 3168 77
all 3169
imp 3170 77
imp 3171 77
all 3172
imp 3173 77
imp 3174 77
all 3175
imp 3176 77
imp 3177 77
all 3178
imp 3179 77
= 1178 3088
imp 3181 77
all 3182
imp 3183 77
= 1183 3088
imp 3185 77
all 3186
imp 3187 77
v n32
* 3189 1171
= 1188 3190
imp 3191 77
all 3192
imp 3193 77
* 3189 369
= 1194 3195
imp 3196 77
all 3197
imp 3198 77
* 3088 1204
+ 3200 363
= 1203 3201
* 127 3189
+ 3203 125
= 1214 3204
imp 3205 77
all 3206
imp 3207 77
imp 3208 77
imp 1212 3209
imp 3210 77
imp 3211 77
imp 3202 3212
imp 3213 77
imp 3214 77
imp 1201 3215
imp 3216 77
* 3088 1230
+ 3218 363
= 1229 3219
imp 3220 3212
imp 3221 77
imp 3222 77
imp 1201 3223
imp 3224 77
imp 3225 1281
imp 3226 77
imp 3227 77
imp 3217 3228
imp 3229 77
imp 3230 77
imp 3199 3231
imp 3232 77
imp 3233 77
imp 3194 3234
imp 3235 77
imp 3236 77
imp 3188 3237
imp 3238 77
imp 3239 77
imp 3184 3240
imp 3241 77
imp 3242 77
imp 1177 3243
imp 3244 77
imp 3245 77
all 3246
imp 3247 77
imp 3248 77
all 3249
imp 3250 77
imp 3251 77
all 3252
imp 3253 77
imp 3254 77
all 3255
imp 3256 77
imp 3257 77
all 3258
imp 3259 77
imp 3260 77
all 3261
imp 3262 77
imp 3263 77
all 3264
imp 3265 77
imp 3266 77
all 3267
imp 3268 77
imp 3269 77
all 3270
imp 3271 77
imp 3272 77
all 3273
imp 3274 77
imp 3275 77
all 3276
imp 3277 77
imp 3278 77
all 3279
imp 3280 77
= 1178 3189
imp 3282 77
all 3283
imp 3284 77
= 1183 3189
imp 3286 77
all 3287
imp 3288 77
v n33
* 3290 1171
= 1188 3291
imp 3292 77
all 3293
imp 3294 77
* 3290 369
= 1194 3296
imp 3297 77
all 3298
imp 3299 77
* 3189 1204
+ 3301 363
= 1203 3302
* 127 3290
+ 3304 125
= 1214 3305
imp 3306 77
all 3307
imp 3308 77
imp 3309 77
imp 1212 3310
imp 3311 77
imp 3312 77
imp 3303 3313
imp 3314 77
imp 3315 77
imp 1201 3316
imp 3317 77
* 3189 1230
+ 3319 363
= 1229 3320
imp 3321 3313
imp 3322 77
imp 3323 77
imp 1201 3324
imp 3325 77
imp 3326 1281
imp 3327 77
imp 3328 77
imp 3318 3329
imp 3330 77
imp 3331 77
imp 3300 3332
imp 3333 77
imp 3334 77
imp 3295 3335
imp 3336 77
imp 3337 77
imp 3289 3338
imp 3339 77
imp 3340 77
imp 3285 3341
imp 3342 77
imp 3343 77
imp 1177 3344
imp 3345 77
imp 3346 77
all 3347
imp 3348 77
imp 3349 77
all 3350
imp 3351 77
imp 3352 77
all 3353
imp 3354 77
imp 3355 77
all 3356
imp 3357 77
imp 3358 77
all 3359
imp 3360 77
imp 3361 77
all 3362
imp 3363 77
imp 3364 77
all 3365
imp 3366 77
imp 3367 77
all 3368
imp 3369 77
imp 3370 77
all 3371
imp 3372 77
imp 3373 77
all 3374
imp 3375 77
imp 3376 77
all 3377
imp 3378 77
imp 3379 77
all 3380
imp 3381 77
= 1178 3290
imp 3383 77
all 3384
imp 3385 77
= 1183 3290
imp 3387 77
all 3388
imp 3389 77
v n34
* 3391 1171
= 1188 3392
imp 3393 77
all 3394
imp 3395 77
* 3391 369
= 1194 3397
imp 3398 77
all 3399
imp 3400 77
* 3290 1204
+ 3402 363
= 1203 3403
* 127 3391
+ 3405 125
= 1214 3406
imp 3407 77
all 3408
imp 3409 77
imp 3410 77
imp 1212 3411
imp 3412 77
imp 3413 77
imp 3404 3414
imp 3415 77
imp 3416 77
imp 1201 3417
imp 3418 77
* 3290 1230
+ 3420 363
= 1229 3421
imp 3422 3414
imp 3423 77
imp 3424 77
imp 1201 3425
imp 3426 77
imp 3427 1281
imp 3428 77
imp 3429 77
imp 3419 3430
imp 3431 77
imp 3432 77
imp 3401 3433
imp 3434 77
imp 3435 77
imp 3396 3436
imp 3437 77
imp 3438 77
imp 3390 3439
imp 3440 77
imp 3441 77
imp 3386 3442
imp 3443 77
imp 3444 77
imp 1177 3445
imp 3446 77
imp 3447 77
all 3448
imp 3449 77
imp 3450 77
all 3451
imp 3452 77
imp 3453 77
all 3454
imp 3455 77
imp 3456 77
all 3457
imp 3458 77
imp 3459 77
all 3460
imp 3461 77
imp 3462 77
all 3463
imp 3464 77
imp 3465 77
all 3466
imp 3467 77
imp 3468 77
all 3469
imp 3470 77
imp 3471 77
all 3472
imp 3473 77
imp 3474 77
all 3475
imp 3476 77
imp 3477 77
all 3478
imp 3479 77
imp 3480 77
all 3481
imp 3482 77
= 1178 3391
imp 3484 77
all 3485
imp 3486 77
= 1183 3391
imp 3488 77
all 3489
imp 3490 77
v n35
* 3492 1171
= 1188 3493
imp 3494 77
all 3495
imp 3496 77
* 3492 369
= 1194 3498
imp 3499 77
all 3500
imp 3501 77
* 3391 1204
+ 3503 363
= 1203 3504
* 127 3492
+ 3506 125
= 1214 3507
imp 3508 77
all 3509
imp 3510 77
imp 3511 77
imp 1212 3512
imp 3513 77
imp 3514 77
imp 3505 3515
imp 3516 77
imp 3517 77
imp 1201 3518
imp 3519 77
* 3391 1230
+ 3521 363
= 1229 3522
imp 3523 3515
imp 3524 77
imp 3525 77
imp 1201 3526
imp 3527 77
imp 3528 1281
imp 3529 77
imp 3530 77
imp 3520 3531
imp 3532 77
imp 3533 77
imp 3502 3534
imp 3535 77
imp 3536 77
imp 3497 3537
imp 3538 77
imp 3539 77
imp 3491 3540
imp 3541 77
imp 3542 77
imp 3487 3543
imp 3544 77
imp 3545 77
imp 1177 3546
imp 3547 77
imp 3548 77
all 3549
imp 3550 77
imp 3551 77
all 3552
imp 3553 77
imp 3554 77
all 3555
imp 3556 77
imp 3557 77
all 3558
imp 3559 77
imp 3560 77
all 3561
imp 3562 77
imp 3563 77
all 3564
imp 3565 77
imp 3566 77
all 3567
imp 3568 77
imp 3569 77
all 3570
imp 3571 77
imp 3572 77
all 3573
imp 3574 77
imp 3575 77
all 3576
imp 3577 77
imp 3578 77
all 3579
imp 3580 77
imp 3581 77
all 3582
imp 3583 77
= 1178 3492
imp 3585 77
all 3586
imp 3587 77
= 1183 3492
imp 3589 77
all 3590
imp 3591 77
v n36
* 3593 1171
= 1188 3594
imp 3595 77
all 3596
imp 3597 77
* 3593 369
= 1194 3599
imp 3600 77
all 3601
imp 3602 77
* 3492 1204
+ 3604 363
= 1203 3605
* 127 3593
+ 3607 125
= 1214 3608
imp 3609 77
all 3610
imp 3611 77
imp 3612 77
imp 1212 3613
imp 3614 77
imp 3615 77
imp 3606 3616
imp 3617 77
imp 3618 77
imp 1201 3619
imp 3620 77
* 3492 1230
+ 3622 363
= 1229 3623
imp 3624 3616
imp 3625 77
imp 3626 77
imp 1201 3627
imp 3628 77
imp 3629 1281
imp 3630 77
imp 3631 77
imp 3621 3632
imp 3633 77
imp 3634 77
imp 3603 3635
imp 3636 77
imp 3637 77
imp 3598 3638
imp 3639 77
imp 3640 77
imp 3592 3641
imp 3642 77
imp 3643 77
imp 3588 3644
imp 3645 77
imp 3646 77
imp 1177 3647
imp 3648 77
imp 3649 77
all 3650
imp 3651 77
imp 3652 77
all 3653
imp 3654 77
imp 3655 77
all 3656
imp 3657 77
imp 3658 77
all 3659
imp 3660 77
imp 3661 77
all 3662
imp 3663 77
imp 3664 77
all 3665
imp 3666 77
imp 3667 77
all 3668
imp 3669 77
imp 3670 77
all 3671
imp 3672 77
imp 3673 77
all 3674
imp 3675 77
imp 3676 77
all 3677
imp 3678 77
imp 3679 77
all 3680
imp 3681 77
imp 3682 77
all 3683
imp 3684 77
= 1178 3593
imp 3686 77
all 3687
imp 3688 77
= 1183 3593
imp 3690 77
all 3691
imp 3692 77
v n37
* 3694 1171
= 1188 3695
imp 3696 77
all 3697
imp 3698 77
* 3694 369
= 1194 3700
imp 3701 77
all 3702
imp 3703 77
* 3593 1204
+ 3705 363
= 1203 3706
* 127 3694
+ 3708 125
= 1214 3709
imp 3710 77
all 3711
imp 3712 77
imp 3713 77
imp 1212 3714
imp 3715 77
imp 3716 77
imp 3707 3717
imp 3718 77
imp 3719 77
imp 1201 3720
imp 3721 77
* 3593 1230
+ 3723 363
= 1229 3724
imp 3725 3717
imp 3726 77
imp 3727 77
imp 1201 3728
imp 3729 77
imp 3730 1281
imp 3731 77
imp 3732 77
imp 3722 3733
imp 3734 77
imp 3735 77
imp 3704 3736
imp 3737 77
imp 3738 77
imp 3699 3739
imp 3740 77
imp 3741 77
imp 3693 3742
imp 3743 77
imp 3744 77
imp 3689 3745
imp 3746 77
imp 3747 77
imp 1177 3748
imp 3749 77
imp 3750 77
all 3751
imp 3752 77
imp 3753 77
all 3754
imp 3755 77
imp 3756 77
all 3757
imp 3758 77
imp 3759 77
all 3760
imp 3761 77
imp 3762 77
all 3763
imp 3764 77
imp 3765 77
all 3766
imp 3767 77
imp 3768 77
all 3769
imp 3770 77
imp 3771 77
all 3772
imp 3773 77
imp 3774 77
all 3775
imp 3776 77
imp 3777 77
all 3778
imp 3779 77
imp 3780 77
all 3781
imp 3782 77
imp 3783 77
all 3784
imp 3785 77
* 2162 539
+ 3787 376
* 2162 3788
+ 3789 255
* 2162 3790
+ 3791 327
= 3792 2712
= 539 227
= 376 128
= 255 82
= 327 17
imp 3797 77
imp 3796 3798
imp 3799 77
imp 3800 77
imp 3795 3801
imp 3802 77
imp 3803 77
imp 3794 3804
imp 3805 77
+ 2888 1
= 3807 3594
imp 3808 77
all 3809
imp 3810 77
* 2787 2787
+ 3812 386
= 3813 3605
imp 3814 3616
imp 3815 77
imp 3816 77
imp 1201 3817
imp 3818 77
= 1245 2787
imp 3820 77
imp 1242 3821
imp 3822 77
imp 3823 1278
imp 3824 77
imp 3825 77
imp 3629 3826
imp 3827 77
imp 3828 77
imp 3819 3829
imp 3830 77
imp 3831 77
imp 3603 3832
imp 3833 77
imp 3834 77
imp 3811 3835
imp 3836 77
imp 3837 77
imp 3592 3838
imp 3839 77
imp 3840 77
imp 3588 3841
imp 3842 77
imp 3843 77
imp 1177 3844
imp 3845 77
imp 3846 77
all 3847
imp 3848 77
imp 3849 77
all 3850
imp 3851 77
imp 3852 77
all 3853
imp 3854 77
imp 3855 77
all 3856
imp 3857 77
imp 3858 77
all 3859
imp 3860 77
imp 3861 77
all 3862
imp 3863 77
imp 3864 77
all 3865
imp 3866 77
imp 3867 77
all 3868
imp 3869 77
imp 3870 77
all 3871
imp 3872 77
imp 3873 77
all 3874
imp 3875 77
imp 3876 77
all 3877
imp 3878 77
spec 3784 531 1166
+ 2617 1
= 3881 369
imp 3882 77
all 3883
imp 3884 77
+ 2450 1
= 3886 3391
imp 3887 77
all 3888
imp 3889 77
+ 2787 1
* 3492 2450
= 3891 3892
imp 3893 77
all 3894
imp 3895 77
* 2450 2450
+ 3897 386
* 2349 2349
* 3391 3899
+ 3900 363
= 3898 3901
imp 3902 3515
imp 3903 77
imp 3904 77
imp 1201 3905
imp 3906 77
= 1245 2450
imp 3908 77
imp 1242 3909
imp 3910 77
= 1255 2349
imp 3912 77
imp 1253 3913
imp 3914 77
imp 3915 1275
imp 3916 77
imp 3917 77
imp 3911 3918
imp 3919 77
imp 3920 77
imp 3528 3921
imp 3922 77
imp 3923 77
imp 3907 3924
imp 3925 77
imp 3926 77
imp 3502 3927
imp 3928 77
imp 3929 77
imp 3896 3930
imp 3931 77
imp 3932 77
imp 3491 3933
imp 3934 77
imp 3935 77
imp 3890 3936
imp 3937 77
imp 3938 77
imp 3885 3939
imp 3940 77
imp 3941 77
all 3942
imp 3943 77
imp 3944 77
all 3945
imp 3946 77
imp 3947 77
all 3948
imp 3949 77
imp 3950 77
all 3951
imp 3952 77
imp 3953 77
all 3954
imp 3955 77
imp 3956 77
all 3957
imp 3958 77
imp 3959 77
all 3960
imp 3961 77
imp 3962 77
all 3963
imp 3964 77
imp 3965 77
all 3966
imp 3967 77
imp 3968 77
all 3969
imp 3970 77
spec 3877 198 1166
s 2349
+ 3973 1
= 3974 369
imp 3975 77
all 3976
imp 3977 77
+ 2349 1
= 3979 3290
imp 3980 77
all 3981
imp 3982 77
* 3391 2349
= 3886 3984
imp 3985 77
all 3986
imp 3987 77
+ 531 1
= 3989 3397
imp 3990 77
all 3991
imp 3992 77
+ 3899 386
* 2248 2248
* 3290 3995
+ 3996 363
= 3994 3997
imp 3998 3414
imp 3999 77
imp 4000 77
imp 1201 4001
imp 4002 77
* 198 198
+ 4004 386
= 4005 3421
imp 4006 3414
imp 4007 77
imp 4008 77
imp 1201 4009
imp 4010 77
= 1245 2349
imp 4012 77
imp 1242 4013
imp 4014 77
= 1255 2248
imp 4016 77
imp 1253 4017
imp 4018 77
= 1261 198
imp 4020 77
imp 1242 4021
imp 4022 77
imp 4023 1272
imp 4024 77
imp 4025 77
imp 4019 4026
imp 4027 77
imp 4028 77
imp 4015 4029
imp 4030 77
imp 4031 77
imp 4011 4032
imp 4033 77
imp 4034 77
imp 4003 4035
imp 4036 77
imp 4037 77
imp 3993 4038
imp 4039 77
imp 4040 77
imp 3988 4041
imp 4042 77
imp 4043 77
imp 3390 4044
imp 4045 77
imp 4046 77
imp 3983 4047
imp 4048 77
imp 4049 77
imp 3978 4050
imp 4051 77
imp 4052 77
all 4053
imp 4054 77
imp 4055 77
all 4056
imp 4057 77
imp 4058 77
all 4059
imp 4060 77
imp 4061 77
all 4062
imp 4063 77
imp 4064 77
all 4065
imp 4066 77
imp 4067 77
all 4068
imp 4069 77
imp 4070 77
all 4071
imp 4072 77
imp 4073 77
all 4074
imp 4075 77
imp 4076 77
all 4077
imp 4078 77
spec 3969 363 1166
+ 2550 1
= 4081 539
imp 4082 77
all 4083
imp 4084 77
+ 2248 1
= 4086 3189
imp 4087 77
all 4088
imp 4089 77
+ 539 1
= 4091 3189
imp 4092 77
all 4093
imp 4094 77
* 3290 2248
= 3979 4096
imp 4097 77
all 4098
imp 4099 77
+ 198 1
* 3290 539
= 4101 4102
imp 4103 77
all 4104
imp 4105 77
+ 3995 386
* 2147 2147
* 3189 4108
+ 4109 363
= 4107 4110
imp 4111 3313
imp 4112 77
imp 4113 77
imp 1201 4114
imp 4115 77
* 539 539
+ 4117 386
* 376 376
* 3189 4119
+ 4120 363
= 4118 4121
imp 4122 3313
imp 4123 77
imp 4124 77
imp 1201 4125
imp 4126 77
= 1245 2248
imp 4128 77
imp 1242 4129
imp 4130 77
= 1255 2147
imp 4132 77
imp 1253 4133
imp 4134 77
= 1261 539
imp 4136 77
imp 1242 4137
imp 4138 77
= 1267 376
imp 4140 77
imp 1253 4141
imp 4142 77
imp 4143 77
imp 4139 4144
imp 4145 77
imp 4146 77
imp 4135 4147
imp 4148 77
imp 4149 77
imp 4131 4150
imp 4151 77
imp 4152 77
imp 4127 4153
imp 4154 77
imp 4155 77
imp 4116 4156
imp 4157 77
imp 4158 77
imp 4106 4159
imp 4160 77
imp 4161 77
imp 4100 4162
imp 4163 77
imp 4164 77
imp 4095 4165
imp 4166 77
imp 4167 77
imp 4090 4168
imp 4169 77
imp 4170 77
imp 4085 4171
imp 4172 77
imp 4173 77
all 4174
imp 4175 77
imp 4176 77
all 4177
imp 4178 77
imp 4179 77
all 4180
imp 4181 77
imp 4182 77
all 4183
imp 4184 77
imp 4185 77
all 4186
imp 4187 77
imp 4188 77
all 4189
imp 4190 77
imp 4191 77
all 4192
imp 4193 77
imp 4194 77
all 4195
imp 4196 77
spec 4077 386 1166
s 2147
+ 4199 1
= 4200 376
imp 4201 77
all 4202
imp 4203 77
+ 2147 1
= 4205 3088
imp 4206 77
all 4207
imp 4208 77
+ 376 1
= 4210 3088
imp 4211 77
all 4212
imp 4213 77
* 3189 2147
= 4086 4215
imp 4216 77
all 4217
imp 4218 77
* 3189 376
= 4091 4220
imp 4221 77
all 4222
imp 4223 77
* 1945 386
= 4225 0
+ 4108 386
* 2046 2046
* 3088 4228
+ 4229 1945
= 4227 4230
+ 2046 363
= 110 4232
imp 4233 77
all 4234
imp 4235 77
s 4232
+ 4237 1
= 4238 3204
imp 4239 77
all 4240
imp 4241 77
imp 4242 77
imp 4236 4243
imp 4244 77
imp 4245 77
imp 4231 4246
imp 4247 77
imp 4248 77
imp 4226 4249
imp 4250 77
+ 4119 386
* 255 255
* 3088 4253
+ 4254 1945
= 4252 4255
imp 4256 4246
imp 4257 77
imp 4258 77
imp 4226 4259
imp 4260 77
= 437 4232
imp 4262 77
all 4263
imp 4264 77
+ 1945 386
* 4266 82
+ 4267 227
= 4268 2147
imp 4269 77
imp 4265 4270
imp 4271 77
= 443 4232
imp 4273 77
all 4274
imp 4275 77
* 4266 17
+ 4277 128
= 4278 2046
imp 4279 77
imp 4276 4280
imp 4281 77
* 4266 5
+ 4283 227
= 4284 376
imp 4285 77
imp 4265 4286
imp 4287 77
* 4266 1
+ 4289 128
= 4290 255
imp 4291 77
imp 4276 4292
imp 4293 77
imp 4294 77
imp 4288 4295
imp 4296 77
imp 4297 77
imp 4282 4298
imp 4299 77
imp 4300 77
imp 4272 4301
imp 4302 77
imp 4303 77
imp 4261 4304
imp 4305 77
imp 4306 77
imp 4251 4307
imp 4308 77
imp 4309 77
imp 4224 4310
imp 4311 77
imp 4312 77
imp 4219 4313
imp 4314 77
imp 4315 77
imp 4214 4316
imp 4317 77
imp 4318 77
imp 4209 4319
imp 4320 77
imp 4321 77
imp 4204 4322
imp 4323 77
imp 4324 77
all 4325
imp 4326 77
imp 4327 77
all 4328
imp 4329 77
imp 4330 77
all 4331
imp 4332 77
imp 4333 77
all 4334
imp 4335 77
imp 4336 77
all 4337
imp 4338 77
imp 4339 77
all 4340
imp 4341 77
imp 4342 77
all 4343
imp 4344 77
spec 4195 539 1166
s 2046
+ 4347 1
= 4348 255
imp 4349 77
all 4350
imp 4351 77
+ 2046 1
= 4353 2578
imp 4354 77
all 4355
imp 4356 77
+ 255 1
= 4358 2578
imp 4359 77
all 4360
imp 4361 77
* 3088 2046
= 4205 4363
imp 4364 77
all 4365
imp 4366 77
* 3088 255
= 4210 4368
imp 4369 77
all 4370
imp 4371 77
* 1844 929
= 4373 0
+ 4228 929
* 1945 1945
* 2578 4376
+ 4377 1844
= 4375 4378
+ 1945 1844
= 110 4380
imp 4381 77
all 4382
imp 4383 77
s 4380
+ 4385 1
= 4386 3103
imp 4387 77
all 4388
imp 4389 77
imp 4390 77
imp 4384 4391
imp 4392 77
imp 4393 77
imp 4379 4394
imp 4395 77
imp 4396 77
imp 4374 4397
imp 4398 77
+ 4253 929
* 327 327
* 2578 4401
+ 4402 1844
= 4400 4403
imp 4404 4394
imp 4405 77
imp 4406 77
imp 4374 4407
imp 4408 77
= 437 4380
imp 4410 77
all 4411
imp 4412 77
+ 1844 929
* 4414 82
+ 4415 227
= 4416 2046
imp 4417 77
imp 4413 4418
imp 4419 77
= 443 4380
imp 4421 77
all 4422
imp 4423 77
* 4414 17
+ 4425 128
= 4426 1945
imp 4427 77
imp 4424 4428
imp 4429 77
* 4414 5
+ 4431 227
= 4432 255
imp 4433 77
imp 4413 4434
imp 4435 77
* 4414 1
+ 4437 128
= 4438 327
imp 4439 77
imp 4424 4440
imp 4441 77
imp 4442 77
imp 4436 4443
imp 4444 77
imp 4445 77
imp 4430 4446
imp 4447 77
imp 4448 77
imp 4420 4449
imp 4450 77
imp 4451 77
imp 4409 4452
imp 4453 77
imp 4454 77
imp 4399 4455
imp 4456 77
imp 4457 77
imp 4372 4458
imp 4459 77
imp 4460 77
imp 4367 4461
imp 4462 77
imp 4463 77
imp 4362 4464
imp 4465 77
imp 4466 77
imp 4357 4467
imp 4468 77
imp 4469 77
imp 4352 4470
imp 4471 77
imp 4472 77
all 4473
imp 4474 77
imp 4475 77
all 4476
imp 4477 77
imp 4478 77
all 4479
imp 4480 77
imp 4481 77
all 4482
imp 4483 77
imp 4484 77
all 4485
imp 4486 77
imp 4487 77
all 4488
imp 4489 77
spec 4343 376 1166
s 1945
+ 4492 1
= 4493 327
imp 4494 77
all 4495
imp 4496 77
+ 1945 1
= 4498 2888
imp 4499 77
all 4500
imp 4501 77
= 1188 2888
imp 4503 77
all 4504
imp 4505 77
* 2578 1945
= 4353 4507
imp 4508 77
all 4509
imp 4510 77
* 2578 327
= 4358 4512
imp 4513 77
all 4514
imp 4515 77
* 929 232
= 4517 0
+ 4376 232
* 1844 1844
* 2888 4520
+ 4521 929
= 4519 4522
= 110 4414
imp 4524 77
all 4525
imp 4526 77
s 4414
+ 4528 1
= 4529 3002
imp 4530 77
all 4531
imp 4532 77
imp 4533 77
imp 4527 4534
imp 4535 77
imp 4536 77
imp 4523 4537
imp 4538 77
imp 4539 77
imp 4518 4540
imp 4541 77
+ 4401 232
* 2888 1202
+ 4544 929
= 4543 4545
imp 4546 4537
imp 4547 77
imp 4548 77
imp 4518 4549
imp 4550 77
s 232
+ 4552 1
= 4553 4414
imp 4554 77
all 4555
imp 4556 77
+ 929 232
* 4558 82
+ 4559 155
= 4560 1945
imp 4561 77
imp 4557 4562
imp 4563 77
= 443 4414
imp 4565 77
all 4566
imp 4567 77
* 4558 17
+ 4569 128
= 4570 1844
imp 4571 77
imp 4568 4572
imp 4573 77
* 4558 5
+ 4575 155
= 4576 327
imp 4577 77
imp 4557 4578
imp 4579 77
* 4558 1
+ 4581 128
= 4582 1171
imp 4583 77
imp 4568 4584
imp 4585 77
imp 4586 77
imp 4580 4587
imp 4588 77
imp 4589 77
imp 4574 4590
imp 4591 77
imp 4592 77
imp 4564 4593
imp 4594 77
imp 4595 77
imp 4551 4596
imp 4597 77
imp 4598 77
imp 4542 4599
imp 4600 77
imp 4601 77
imp 4516 4602
imp 4603 77
imp 4604 77
imp 4511 4605
imp 4606 77
imp 4607 77
imp 4506 4608
imp 4609 77
imp 4610 77
imp 4502 4611
imp 4612 77
imp 4613 77
imp 4497 4614
imp 4615 77
imp 4616 77
all 4617
imp 4618 77
imp 4619 77
all 4620
imp 4621 77
imp 4622 77
all 4623
imp 4624 77
imp 4625 77
all 4626
imp 4627 77
imp 4628 77
all 4629
imp 4630 77
spec 4488 255 1166
s 1844
+ 4633 1
= 4634 1171
imp 4635 77
all 4636
imp 4637 77
+ 1844 1
= 4639 2787
imp 4640 77
all 4641
imp 4642 77
* 2888 1844
= 4498 4644
imp 4645 77
all 4646
imp 4647 77
* 232 155
= 4649 0
+ 4520 155
* 929 929
* 2787 4652
+ 4653 232
= 4651 4654
= 110 4558
imp 4656 77
all 4657
imp 4658 77
s 4558
+ 4660 1
= 4661 2903
imp 4662 77
all 4663
imp 4664 77
imp 4665 77
imp 4659 4666
imp 4667 77
imp 4668 77
imp 4655 4669
imp 4670 77
imp 4671 77
imp 4650 4672
imp 4673 77
+ 1202 155
+ 2899 232
= 4675 4676
imp 4677 4669
imp 4678 77
imp 4679 77
imp 4650 4680
imp 4681 77
+ 291 1
= 4683 4558
imp 4684 77
all 4685
imp 4686 77
+ 232 155
* 4688 82
+ 4689 531
= 4690 1844
imp 4691 77
imp 4687 4692
imp 4693 77
+ 573 1
= 4695 4558
imp 4696 77
all 4697
imp 4698 77
* 4688 17
+ 4700 198
= 4701 929
imp 4702 77
imp 4699 4703
imp 4704 77
* 4688 5
+ 4706 531
= 4707 1171
imp 4708 77
imp 4687 4709
imp 4710 77
* 4688 1
+ 4712 198
= 4713 360
imp 4714 77
imp 4699 4715
imp 4716 77
imp 4717 77
imp 4711 4718
imp 4719 77
imp 4720 77
imp 4705 4721
imp 4722 77
imp 4723 77
imp 4694 4724
imp 4725 77
imp 4726 77
imp 4682 4727
imp 4728 77
imp 4729 77
imp 4674 4730
imp 4731 77
imp 4732 77
imp 2893 4733
imp 4734 77
imp 4735 77
imp 4648 4736
imp 4737 77
imp 4738 77
imp 2883 4739
imp 4740 77
imp 4741 77
imp 4643 4742
imp 4743 77
imp 4744 77
imp 4638 4745
imp 4746 77
imp 4747 77
all 4748
imp 4749 77
imp 4750 77
all 4751
imp 4752 77
imp 4753 77
all 4754
imp 4755 77
imp 4756 77
all 4757
imp 4758 77
spec 4629 327 1166
s 929
+ 4761 1
= 4762 360
imp 4763 77
all 4764
imp 4765 77
+ 929 1
= 4767 2450
imp 4768 77
all 4769
imp 4770 77
= 1194 2450
imp 4772 77
all 4773
imp 4774 77
* 2787 929
= 4639 4776
imp 4777 77
all 4778
imp 4779 77
* 2787 360
= 1178 4781
imp 4782 77
all 4783
imp 4784 77
* 155 531
= 4786 0
+ 4652 531
* 232 232
* 2450 4789
+ 4790 155
= 4788 4791
= 110 4688
imp 4793 77
all 4794
imp 4795 77
s 4688
+ 4797 1
= 4798 2802
imp 4799 77
all 4800
imp 4801 77
imp 4802 77
imp 4796 4803
imp 4804 77
imp 4805 77
imp 4792 4806
imp 4807 77
imp 4808 77
imp 4787 4809
imp 4810 77
+ 1204 531
* 2450 1228
+ 4813 155
= 4812 4814
imp 4815 4806
imp 4816 77
imp 4817 77
imp 4787 4818
imp 4819 77
= 4695 4688
imp 4821 77
all 4822
imp 4823 77
+ 155 531
* 4825 376
+ 4826 198
= 4827 929
imp 4828 77
imp 4824 4829
imp 4830 77
+ 199 1
= 4832 4688
imp 4833 77
all 4834
imp 4835 77
* 4825 17
+ 4837 539
= 4838 232
imp 4839 77
imp 4836 4840
imp 4841 77
* 4825 5
+ 4843 198
= 4844 360
imp 4845 77
imp 4824 4846
imp 4847 77
* 4825 1
+ 4849 539
= 4850 369
imp 4851 77
imp 4836 4852
imp 4853 77
imp 4854 77
imp 4848 4855
imp 4856 77
imp 4857 77
imp 4842 4858
imp 4859 77
imp 4860 77
imp 4831 4861
imp 4862 77
imp 4863 77
imp 4820 4864
imp 4865 77
imp 4866 77
imp 4811 4867
imp 4868 77
imp 4869 77
imp 4785 4870
imp 4871 77
imp 4872 77
imp 4780 4873
imp 4874 77
imp 4875 77
imp 4775 4876
imp 4877 77
imp 4878 77
imp 4771 4879
imp 4880 77
imp 4881 77
imp 4766 4882
imp 4883 77
imp 4884 77
all 4885
imp 4886 77
imp 4887 77
all 4888
imp 4889 77
imp 4890 77
all 4891
imp 4892 77
spec 4757 1171 1166
= 4553 369
imp 4895 77
all 4896
imp 4897 77
+ 232 1
= 4899 2349
imp 4900 77
all 4901
imp 4902 77
* 2450 232
= 4767 4904
imp 4905 77
all 4906
imp 4907 77
* 531 198
= 4909 0
+ 4789 198
* 155 155
* 2349 4912
+ 4913 531
= 4911 4914
= 110 4825
imp 4916 77
all 4917
imp 4918 77
s 4825
+ 4920 1
= 4921 2465
imp 4922 77
all 4923
imp 4924 77
imp 4925 77
imp 4919 4926
imp 4927 77
imp 4928 77
imp 4915 4929
imp 4930 77
imp 4931 77
imp 4910 4932
imp 4933 77
+ 1228 198
+ 2479 531
= 4935 4936
imp 4937 4929
imp 4938 77
imp 4939 77
imp 4910 4940
imp 4941 77
= 4832 4825
imp 4943 77
all 4944
imp 4945 77
+ 531 198
* 4947 255
+ 4948 539
= 4949 232
imp 4950 77
imp 4946 4951
imp 4952 77
+ 540 1
= 4954 4825
imp 4955 77
all 4956
imp 4957 77
* 4947 327
+ 4959 376
= 4960 155
imp 4961 77
imp 4958 4962
imp 4963 77
* 4947 5
+ 4965 539
= 4966 369
imp 4967 77
imp 4946 4968
imp 4969 77
* 4947 1
+ 4971 376
= 4972 374
imp 4973 77
imp 4958 4974
imp 4975 77
imp 4976 77
imp 4970 4977
imp 4978 77
imp 4979 77
imp 4964 4980
imp 4981 77
imp 4982 77
imp 4953 4983
imp 4984 77
imp 4985 77
imp 4942 4986
imp 4987 77
imp 4988 77
imp 4934 4989
imp 4990 77
imp 4991 77
imp 2460 4992
imp 4993 77
imp 4994 77
imp 4908 4995
imp 4996 77
imp 4997 77
imp 2449 4998
imp 4999 77
imp 5000 77
imp 4903 5001
imp 5002 77
imp 5003 77
imp 4898 5004
imp 5005 77
imp 5006 77
all 5007
imp 5008 77
imp 5009 77
all 5010
imp 5011 77
spec 4891 360 1166
= 4683 374
imp 5014 77
all 5015
imp 5016 77
+ 155 1
= 5018 2248
imp 5019 77
all 5020
imp 5021 77
= 375 2248
imp 5023 77
all 5024
imp 5025 77
* 2349 155
= 4899 5027
imp 5028 77
all 5029
imp 5030 77
* 2349 374
= 1183 5032
imp 5033 77
all 5034
imp 5035 77
* 198 539
= 5037 0
+ 4912 539
* 531 531
* 2248 5040
+ 5041 198
= 5039 5042
= 110 4947
imp 5044 77
all 5045
imp 5046 77
s 4947
+ 5048 1
= 5049 2364
imp 5050 77
all 5051
imp 5052 77
imp 5053 77
imp 5047 5054
imp 5055 77
imp 5056 77
imp 5043 5057
imp 5058 77
imp 5059 77
imp 5038 5060
imp 5061 77
+ 1230 539
* 2248 384
+ 5064 198
= 5063 5065
imp 5066 5057
imp 5067 77
imp 5068 77
imp 5038 5069
imp 5070 77
= 4954 4947
imp 5072 77
all 5073
imp 5074 77
+ 198 539
* 5076 327
+ 5077 376
= 5078 155
imp 5079 77
imp 5075 5080
imp 5081 77
s 376
+ 5083 1
= 5084 4947
imp 5085 77
all 5086
imp 5087 77
* 5076 1171
+ 5089 255
= 5090 531
imp 5091 77
imp 5088 5092
imp 5093 77
* 5076 17
+ 5095 376
= 5096 374
imp 5097 77
imp 5075 5098
imp 5099 77
* 5076 1
+ 5101 255
= 5102 363
imp 5103 77
imp 5088 5104
imp 5105 77
imp 5106 77
imp 5100 5107
imp 5108 77
imp 5109 77
imp 5094 5110
imp 5111 77
imp 5112 77
imp 5082 5113
imp 5114 77
imp 5115 77
imp 5071 5116
imp 5117 77
imp 5118 77
imp 5062 5119
imp 5120 77
imp 5121 77
imp 5036 5122
imp 5123 77
imp 5124 77
imp 5031 5125
imp 5126 77
imp 5127 77
imp 5026 5128
imp 5129 77
imp 5130 77
imp 5022 5131
imp 5132 77
imp 5133 77
imp 5017 5134
imp 5135 77
imp 5136 77
all 5137
imp 5138 77
spec 5010 5 1166
= 4695 363
imp 5141 77
all 5142
imp 5143 77
= 3989 2147
imp 5145 77
all 5146
imp 5147 77
= 368 2147
imp 5149 77
all 5150
imp 5151 77
* 2248 531
= 5018 5153
imp 5154 77
all 5155
imp 5156 77
* 539 376
= 5158 0
+ 5040 376
* 2147 4004
+ 5161 539
= 5160 5162
= 110 5076
imp 5164 77
all 5165
imp 5166 77
s 5076
+ 5168 1
= 5169 2263
imp 5170 77
all 5171
imp 5172 77
imp 5173 77
imp 5167 5174
imp 5175 77
imp 5176 77
imp 5163 5177
imp 5178 77
imp 5179 77
imp 5159 5180
imp 5181 77
+ 384 376
+ 2675 539
= 5183 5184
imp 5185 5177
imp 5186 77
imp 5187 77
imp 5159 5188
imp 5189 77
= 5084 5076
imp 5191 77
all 5192
imp 5193 77
+ 539 376
* 5195 1171
+ 5196 255
= 5197 531
imp 5198 77
imp 5194 5199
imp 5200 77
= 257 5076
imp 5202 77
all 5203
imp 5204 77
* 5195 360
+ 5206 327
= 5207 198
imp 5208 77
imp 5205 5209
imp 5210 77
* 5195 5
+ 5212 255
= 5213 363
imp 5214 77
imp 5194 5215
imp 5216 77
* 5195 1
+ 5218 327
= 5219 386
imp 5220 77
imp 5205 5221
imp 5222 77
imp 5223 77
imp 5217 5224
imp 5225 77
imp 5226 77
imp 5211 5227
imp 5228 77
imp 5229 77
imp 5201 5230
imp 5231 77
imp 5232 77
imp 5190 5233
imp 5234 77
imp 5235 77
imp 5182 5236
imp 5237 77
imp 5238 77
imp 2674 5239
imp 5240 77
imp 5241 77
imp 5157 5242
imp 5243 77
imp 5244 77
imp 5152 5245
imp 5246 77
imp 5247 77
imp 5148 5248
imp 5249 77
imp 5250 77
imp 5144 5251
imp 5252 77
spec 5137 1 1166
= 4695 361
imp 5255 77
all 5256
imp 5257 77
= 4683 1172
imp 5259 77
all 5260
imp 5261 77
= 1173 5
imp 5263 77
all 5264
imp 5265 77
= 4683 5
imp 5267 77
all 5268
imp 5269 77
imp 5266 5270
imp 5262 5271
= 4553 17
imp 5273 77
all 5274
imp 5275 77
= 4553 5
imp 5277 77
all 5278
imp 5279 77
imp 91 5280
imp 5276 5281
all 5282
s 369
spec 99 199 1166
spec 5283 5284 5285
spec 5272 386 5286
= 3989 360
imp 5288 77
all 5289
imp 5290 77
= 5018 5
imp 5292 77
all 5293
imp 5294 77
= 4683 6
imp 5296 77
all 5297
imp 5298 77
imp 5295 5299
spec 108 198 1166
spec 5300 369 5301
= 4899 360
imp 5303 77
all 5304
imp 5305 77
= 3989 232
imp 5307 77
all 5308
imp 5309 77
= 5018 929
imp 5311 77
all 5312
imp 5313 77
= 4767 5
imp 5315 77
all 5316
imp 5317 77
imp 5318 5295
imp 5314 5319
= 4899 17
imp 5321 77
all 5322
imp 5323 77
= 4899 5
imp 5325 77
all 5326
imp 5327 77
imp 91 5328
imp 5324 5329
all 5330
spec 99 198 1166
spec 5331 155 5332
spec 5320 369 5333
mp 5310 5334 1166
s 2787
= 102 5336
imp 5337 77
all 5338
imp 5339 77
imp 5340 194
all 5341
all 5342
s 3973
* 5344 5
s 5345
= 120 5346
imp 5347 77
all 5348
imp 5349 77
* 1 5346
+ 5351 82
= 17 5352
imp 5353 77
all 5354
imp 5355 77
imp 5356 77
imp 5350 5357
imp 5358 77
imp 5359 77
imp 5343 5360
imp 5361 77
imp 5362 77
imp 154 5363
imp 5364 77
imp 5365 77
all 5366
imp 5367 77
imp 5368 77
all 5369
imp 5370 77
= 4493 259
imp 5372 77
all 5373
imp 5374 77
+ 264 1945
= 17 5376
imp 5377 77
all 5378
imp 5379 77
imp 5380 77
imp 5375 5381
imp 5382 77
imp 5383 77
imp 2599 5384
imp 5385 77
imp 5386 77
imp 154 5387
imp 5388 77
imp 5389 77
all 5390
imp 5391 77
imp 5392 77
all 5393
imp 5394 77
imp 5395 77
imp 5371 5396
imp 5397 77
imp 5398 77
all 5399
imp 5400 77
= 4348 1945
imp 5402 77
all 5403
imp 5404 77
= 4200 2046
imp 5406 77
all 5407
imp 5408 77
s 2888
= 102 5410
imp 5411 77
all 5412
imp 5413 77
imp 5414 194
all 5415
all 5416
s 2617
* 5418 5
s 5419
= 120 5420
imp 5421 77
all 5422
imp 5423 77
* 1 5420
+ 5425 82
= 17 5426
imp 5427 77
all 5428
imp 5429 77
imp 5430 77
imp 5424 5431
imp 5432 77
imp 5433 77
imp 5417 5434
imp 5435 77
imp 5436 77
imp 154 5437
imp 5438 77
imp 5439 77
all 5440
imp 5441 77
imp 5442 77
all 5443
imp 5444 77
+ 3102 234
* 5 5446
s 5447
+ 5448 1
= 5449 180
imp 5450 77
all 5451
imp 5452 77
+ 185 5447
= 128 5454
imp 5455 77
all 5456
imp 5457 77
imp 5458 77
imp 5453 5459
imp 5460 77
imp 174 5461
imp 231 5462
all 5463
all 5464
= 4348 259
imp 5466 77
all 5467
imp 5468 77
+ 264 2046
= 17 5470
imp 5471 77
all 5472
imp 5473 77
imp 5474 77
imp 5469 5475
imp 5476 77
imp 5477 77
imp 5465 5478
imp 5479 77
imp 5480 77
imp 154 5481
imp 5482 77
imp 5483 77
all 5484
imp 5485 77
imp 5486 77
all 5487
imp 5488 77
imp 5489 77
imp 5445 5490
imp 5491 77
imp 5492 77
all 5493
imp 5494 77
= 102 2787
imp 5496 77
all 5497
imp 5498 77
imp 5499 194
all 5500
all 5501
* 3973 5
s 5503
= 120 5504
imp 5505 77
all 5506
imp 5507 77
* 1 5504
+ 5509 82
= 17 5510
imp 5511 77
all 5512
imp 5513 77
imp 5514 77
imp 5508 5515
imp 5516 77
imp 5517 77
imp 5502 5518
imp 5519 77
imp 5520 77
imp 154 5521
imp 5522 77
imp 5523 77
all 5524
imp 5525 77
imp 5526 77
all 5527
imp 5528 77
imp 5465 892
imp 5530 77
imp 5531 77
imp 154 5532
imp 5533 77
imp 5534 77
all 5535
imp 5536 77
imp 5537 77
all 5538
imp 5539 77
imp 5540 77
imp 5529 5541
imp 5542 77
imp 5543 77
all 5544
imp 5545 77
imp 5546 5318
imp 5495 5547
imp 5409 5548
= 4081 2147
imp 5550 77
all 5551
imp 5552 77
s 2578
= 102 5554
imp 5555 77
all 5556
imp 5557 77
imp 5558 194
all 5559
all 5560
s 5336
* 5562 5
s 5563
= 120 5564
imp 5565 77
all 5566
imp 5567 77
* 1 5564
+ 5569 82
= 17 5570
imp 5571 77
all 5572
imp 5573 77
imp 5574 77
imp 5568 5575
imp 5576 77
imp 5577 77
imp 5561 5578
imp 5579 77
imp 5580 77
imp 154 5581
imp 5582 77
imp 5583 77
all 5584
imp 5585 77
imp 5586 77
all 5587
imp 5588 77
+ 3203 234
* 5 5590
s 5591
+ 5592 1
= 5593 180
imp 5594 77
all 5595
imp 5596 77
+ 185 5591
= 128 5598
imp 5599 77
all 5600
imp 5601 77
imp 5602 77
imp 5597 5603
imp 5604 77
imp 174 5605
imp 231 5606
all 5607
all 5608
imp 5609 828
imp 5610 77
imp 5611 77
imp 154 5612
imp 5613 77
imp 5614 77
all 5615
imp 5616 77
imp 5617 77
all 5618
imp 5619 77
imp 5620 77
imp 5589 5621
imp 5622 77
imp 5623 77
all 5624
imp 5625 77
= 102 2888
imp 5627 77
all 5628
imp 5629 77
imp 5630 194
all 5631
all 5632
* 2617 5
s 5634
= 120 5635
imp 5636 77
all 5637
imp 5638 77
* 1 5635
+ 5640 82
= 17 5641
imp 5642 77
all 5643
imp 5644 77
imp 5645 77
imp 5639 5646
imp 5647 77
imp 5648 77
imp 5633 5649
imp 5650 77
imp 5651 77
imp 154 5652
imp 5653 77
imp 5654 77
all 5655
imp 5656 77
imp 5657 77
all 5658
imp 5659 77
imp 5609 892
imp 5661 77
imp 5662 77
imp 154 5663
imp 5664 77
imp 5665 77
all 5666
imp 5667 77
imp 5668 77
all 5669
imp 5670 77
imp 5671 77
imp 5660 5672
imp 5673 77
imp 5674 77
all 5675
imp 5676 77
imp 5677 91
imp 5626 5678
imp 5553 5679
all 5680
= 3974 82
imp 5682 77
all 5683
imp 5684 77
s 3088
= 102 5686
imp 5687 77
all 5688
imp 5689 77
imp 5690 194
all 5691
all 5692
s 5410
* 5694 5
s 5695
= 120 5696
imp 5697 77
all 5698
imp 5699 77
* 1 5696
+ 5701 82
= 17 5702
imp 5703 77
all 5704
imp 5705 77
imp 5706 77
imp 5700 5707
imp 5708 77
imp 5709 77
imp 5693 5710
imp 5711 77
imp 5712 77
imp 154 5713
imp 5714 77
imp 5715 77
all 5716
imp 5717 77
imp 5718 77
all 5719
imp 5720 77
+ 3304 234
* 5 5722
s 5723
+ 5724 1
= 5725 180
imp 5726 77
all 5727
imp 5728 77
+ 185 5723
= 128 5730
imp 5731 77
all 5732
imp 5733 77
imp 5734 77
imp 5729 5735
imp 5736 77
imp 174 5737
imp 231 5738
all 5739
all 5740
imp 5741 828
imp 5742 77
imp 5743 77
imp 154 5744
imp 5745 77
imp 5746 77
all 5747
imp 5748 77
imp 5749 77
all 5750
imp 5751 77
imp 5752 77
imp 5721 5753
imp 5754 77
imp 5755 77
all 5756
imp 5757 77
imp 5741 892
imp 5759 77
imp 5760 77
imp 154 5761
imp 5762 77
imp 5763 77
all 5764
imp 5765 77
imp 5766 77
all 5767
imp 5768 77
imp 5769 77
imp 879 5770
imp 5771 77
imp 5772 77
all 5773
imp 5774 77
imp 5775 91
imp 5758 5776
imp 5685 5777
all 5778
all 5779
+ 3405 234
* 5 5781
s 5782
+ 5783 1
= 5784 180
imp 5785 77
all 5786
imp 5787 77
+ 185 5782
= 128 5789
imp 5790 77
all 5791
imp 5792 77
imp 5793 77
imp 5788 5794
imp 5795 77
imp 174 5796
imp 231 5797
all 5798
all 5799
imp 5800 828
imp 5801 77
imp 5802 77
imp 154 5803
imp 5804 77
imp 5805 77
all 5806
imp 5807 77
imp 5808 77
all 5809
imp 5810 77
imp 5811 77
imp 794 5812
imp 5813 77
imp 5814 77
all 5815
imp 5816 77
imp 5800 892
imp 5818 77
imp 5819 77
imp 154 5820
imp 5821 77
imp 5822 77
all 5823
imp 5824 77
imp 5825 77
all 5826
imp 5827 77
imp 5828 77
imp 879 5829
imp 5830 77
imp 5831 77
all 5832
imp 5833 77
imp 5834 91
imp 5817 5835
imp 760 5836
all 5837
all 5838
all 5839
mp 917 1166 1166
spec 916 2147 5841
spec 5840 4492 5842
spec 5780 1844 5843
spec 5681 155 5844
spec 5549 369 5845
mp 5405 5846 1166
mp 5401 5847 1166
mp 2616 5848 1166
mp 5306 5335 5849
mp 5291 5302 5850
mp 5258 5287 5851
mp 367 5852 1166
mp 5144 1166 5853
= 4899 2147
imp 5855 77
all 5856
imp 5857 77
spec 5320 2046 5333
mp 5310 5859 1166
* 3002 3002
* 3002 5861
* 3002 5862
s 5863
= 102 5864
imp 5865 77
all 5866
imp 5867 77
imp 5868 194
all 5869
all 5870
* 2802 2802
* 2802 5872
* 2802 5873
s 5874
s 5875
* 5876 5
s 5877
= 120 5878
imp 5879 77
all 5880
imp 5881 77
* 1 5878
+ 5883 82
= 17 5884
imp 5885 77
all 5886
imp 5887 77
imp 5888 77
imp 5882 5889
imp 5890 77
imp 5891 77
imp 5871 5892
imp 5893 77
imp 5894 77
imp 154 5895
imp 5896 77
imp 5897 77
all 5898
imp 5899 77
imp 5900 77
all 5901
imp 5902 77
= 3881 259
imp 5904 77
all 5905
imp 5906 77
+ 264 2450
= 17 5908
imp 5909 77
all 5910
imp 5911 77
imp 5912 77
imp 5907 5913
imp 5914 77
imp 5915 77
imp 2599 5916
imp 5917 77
imp 5918 77
imp 154 5919
imp 5920 77
imp 5921 77
all 5922
imp 5923 77
imp 5924 77
all 5925
imp 5926 77
imp 5927 77
imp 5903 5928
imp 5929 77
imp 5930 77
all 5931
imp 5932 77
* 2263 2263
* 2263 5934
* 2263 5935
s 5936
= 4348 5937
imp 5938 77
all 5939
imp 5940 77
* 2364 2364
* 2364 5942
* 2364 5943
s 5944
= 4200 5945
imp 5946 77
all 5947
imp 5948 77
* 3103 3103
* 3103 5950
* 3103 5951
s 5952
= 102 5953
imp 5954 77
all 5955
imp 5956 77
imp 5957 194
all 5958
all 5959
* 2903 2903
* 2903 5961
* 2903 5962
s 5963
s 5964
* 5965 5
s 5966
= 120 5967
imp 5968 77
all 5969
imp 5970 77
* 1 5967
+ 5972 82
= 17 5973
imp 5974 77
all 5975
imp 5976 77
imp 5977 77
imp 5971 5978
imp 5979 77
imp 5980 77
imp 5960 5981
imp 5982 77
imp 5983 77
imp 154 5984
imp 5985 77
imp 5986 77
all 5987
imp 5988 77
imp 5989 77
all 5990
imp 5991 77
imp 5992 5541
imp 5993 77
imp 5994 77
all 5995
imp 5996 77
imp 5997 5318
imp 5495 5998
imp 5949 5999
* 2465 2465
* 2465 6001
* 2465 6002
s 6003
= 4081 6004
imp 6005 77
all 6006
imp 6007 77
* 3204 3204
* 3204 6009
* 3204 6010
s 6011
= 102 6012
imp 6013 77
all 6014
imp 6015 77
imp 6016 194
all 6017
all 6018
s 5864
* 6020 5
s 6021
= 120 6022
imp 6023 77
all 6024
imp 6025 77
* 1 6022
+ 6027 82
= 17 6028
imp 6029 77
all 6030
imp 6031 77
imp 6032 77
imp 6026 6033
imp 6034 77
imp 6035 77
imp 6019 6036
imp 6037 77
imp 6038 77
imp 154 6039
imp 6040 77
imp 6041 77
all 6042
imp 6043 77
imp 6044 77
all 6045
imp 6046 77
imp 6047 5672
imp 6048 77
imp 6049 77
all 6050
imp 6051 77
imp 6052 91
imp 5626 6053
imp 6008 6054
all 6055
* 2162 2162
* 2162 6057
* 2162 6058
s 6059
spec 5780 6060 5843
spec 6056 155 6061
spec 6000 2046 6062
= 4498 5937
imp 6064 77
all 6065
imp 6066 77
= 4353 5
imp 6068 77
all 6069
imp 6070 77
= 4200 5
imp 6072 77
all 6073
imp 6074 77
imp 6071 6075
imp 5409 6076
= 4081 17
imp 6078 77
all 6079
imp 6080 77
= 4081 5
imp 6082 77
all 6083
imp 6084 77
imp 91 6085
imp 6081 6086
all 6087
spec 99 4492 1166
spec 6088 1844 6089
spec 6077 6060 6090
mp 5405 6091 1166
= 4493 5937
imp 6093 77
all 6094
imp 6095 77
= 4498 4492
imp 6097 77
all 6098
imp 6099 77
= 4353 4347
imp 6101 77
all 6102
imp 6103 77
= 4348 5
imp 6105 77
all 6106
imp 6107 77
imp 6108 6071
imp 6104 6109
= 4205 17
imp 6111 77
all 6112
imp 6113 77
= 4205 5
imp 6115 77
all 6116
imp 6117 77
imp 91 6118
imp 6114 6119
all 6120
spec 99 1844 1166
spec 6121 4633 6122
spec 6110 6060 6123
spec 80 1844 1166
mp 6100 6124 6125
mp 6096 6126 1166
mp 6067 6092 6127
mp 5941 6063 6128
mp 5401 6129 1166
mp 5933 6130 1166
mp 5858 5860 6131
mp 5148 1166 6132
= 375 360
imp 6134 77
all 6135
imp 6136 77
= 1194 5
imp 6138 77
all 6139
imp 6140 77
= 375 5
imp 6142 77
all 6143
imp 6144 77
imp 6141 6145
imp 6137 6146
= 1183 17
imp 6148 77
all 6149
imp 6150 77
= 1183 5
imp 6152 77
all 6153
imp 6154 77
imp 91 6155
imp 6151 6156
all 6157
spec 99 386 1166
spec 6158 374 6159
spec 6147 2046 6160
mp 373 6161 1166
= 4348 5945
imp 6163 77
all 6164
imp 6165 77
imp 5465 273
imp 6167 77
imp 6168 77
imp 154 6169
imp 6170 77
imp 6171 77
all 6172
imp 6173 77
imp 6174 77
all 6175
imp 6176 77
imp 6177 77
imp 5371 6178
imp 6179 77
imp 6180 77
all 6181
imp 6182 77
imp 5997 6141
imp 6183 6184
imp 6166 6185
= 4200 6004
imp 6187 77
all 6188
imp 6189 77
imp 5445 5621
imp 6191 77
imp 6192 77
all 6193
imp 6194 77
imp 6195 6053
imp 6190 6196
all 6197
= 4081 82
imp 6199 77
all 6200
imp 6201 77
imp 5589 5753
imp 6203 77
imp 6204 77
all 6205
imp 6206 77
imp 6207 5776
imp 6202 6208
all 6209
all 6210
spec 5840 4633 5842
spec 6211 6060 6212
spec 6198 374 6213
spec 6186 2046 6214
mp 6096 6215 1166
mp 2669 6216 1166
mp 5933 6217 1166
mp 2247 6162 6218
mp 5152 1166 6219
mp 5157 1166 1166
mp 2674 1166 1166
mp 5182 1166 1166
* 198 1
= 6224 0
+ 1230 1
= 6226 5065
+ 531 5
= 110 6228
imp 6229 77
all 6230
imp 6231 77
s 6228
+ 6233 1
= 6234 2364
imp 6235 77
all 6236
imp 6237 77
imp 6238 77
imp 6232 6239
imp 6240 77
imp 6241 77
imp 6227 6242
imp 6243 77
imp 6244 77
imp 6225 6245
imp 6246 77
= 1 539
refl 376
law 6249
subst 6248 376 128 1166 6250
* 1 227
= 6252 0
+ 1230 227
+ 5064 1
= 6254 6255
+ 5 386
= 110 6257
imp 6258 77
all 6259
imp 6260 77
s 6257
+ 6262 1
= 6263 2364
imp 6264 77
all 6265
imp 6266 77
imp 6267 77
imp 6261 6268
imp 6269 77
imp 6270 77
imp 6256 6271
imp 6272 77
imp 6273 77
imp 6253 6274
imp 6275 77
= 1 198
refl 539
law 6278
subst 6277 539 227 1166 6279
subst 6276 227 539 6280 1166
subst 6247 128 376 6251 6281
mp 5190 1166 6282
mp 5201 1166 1166
mp 5211 1166 1166
= 7 4947
imp 6286 77
all 6287
imp 6288 77
+ 5095 1
= 6290 374
imp 6291 77
imp 6289 6292
imp 6293 77
= 1 376
refl 255
law 6296
subst 6295 255 82 1166 6297
= 443 6228
imp 6299 77
all 6300
imp 6301 77
* 4101 17
+ 6303 128
= 6304 374
imp 6305 77
imp 6302 6306
imp 6307 77
= 443 6257
imp 6309 77
all 6310
imp 6311 77
+ 1 227
* 6313 17
+ 6314 128
= 6315 374
imp 6316 77
imp 6312 6317
imp 6318 77
subst 6319 227 539 6280 1166
subst 6308 128 376 6251 6320
subst 6294 82 255 6298 6321
mp 5217 1166 6322
* 5076 5
+ 6324 1
= 6325 363
imp 6326 77
imp 6289 6327
imp 6328 77
= 1 255
refl 327
law 6331
subst 6330 327 17 1166 6332
= 414 6228
imp 6334 77
all 6335
imp 6336 77
* 4101 5
+ 6338 82
= 6339 363
imp 6340 77
imp 6337 6341
imp 6342 77
= 414 6257
imp 6344 77
all 6345
imp 6346 77
* 6313 5
+ 6348 82
= 6349 363
imp 6350 77
imp 6347 6351
imp 6352 77
subst 6353 227 539 6280 1166
subst 6343 128 376 6251 6354
subst 6329 17 327 6333 6355
mp 5223 6323 6356
intro 6357
mp 5226 6285 6358
intro 6359
mp 5229 6284 6360
intro 6361
mp 5232 6283 6362
intro 6363
mp 5235 6223 6364
intro 6365
mp 5238 6222 6366
intro 6367
mp 5241 6221 6368
intro 6369
mp 5244 6220 6370
intro 6371
mp 5247 6133 6372
intro 6373
mp 5250 5854 6374
intro 6375
mp 5253 5254 6376
intro 6377
mp 5139 5140 6378
intro 6379
mp 5012 5013 6380
intro 6381
mp 4893 4894 6382
intro 6383
mp 4759 4760 6384
intro 6385
mp 4631 4632 6386
intro 6387
mp 4490 4491 6388
intro 6389
mp 4345 4346 6390
intro 6391
mp 4197 4198 6392
intro 6393
mp 4079 4080 6394
intro 6395
mp 3971 3972 6396
intro 6397
mp 3879 3880 6398
intro 6399
intro 6400
mp 3797 1166 1166
intro 6402
intro 6403
mp 3799 1166 6404
intro 6405
dne 6406
mp 3797 6401 6407
intro 6408
mp 3796 1166 1166
intro 6410
intro 6411
mp 3799 1166 6412
intro 6413
dne 6414
mp 3796 6409 6415
intro 6416
mp 3800 1166 1166
intro 6418
intro 6419
mp 3802 1166 6420
intro 6421
dne 6422
mp 3800 6417 6423
intro 6424
mp 3795 1166 1166
intro 6426
intro 6427
mp 3802 1166 6428
intro 6429
dne 6430
mp 3795 6425 6431
intro 6432
mp 3803 1166 1166
intro 6434
intro 6435
mp 3805 1166 6436
intro 6437
dne 6438
mp 3803 6433 6439
intro 6440
mp 3794 1166 1166
intro 6442
intro 6443
mp 3805 1166 6444
intro 6445
dne 6446
mp 3794 6441 6447
intro 6448
= 257 2263
imp 6450 77
all 6451
imp 6452 77
= 5084 2263
imp 6454 77
all 6455
imp 6456 77
= 4954 2263
imp 6458 77
all 6459
imp 6460 77
= 4832 2263
imp 6462 77
all 6463
imp 6464 77
= 4695 2364
imp 6466 77
all 6467
imp 6468 77
= 4832 2364
imp 6470 77
all 6471
imp 6472 77
= 4954 2364
imp 6474 77
all 6475
imp 6476 77
= 5084 2364
imp 6478 77
all 6479
imp 6480 77
= 680 2364
imp 6482 77
all 6483
imp 6484 77
= 437 2364
imp 6486 77
all 6487
imp 6488 77
= 443 2364
imp 6490 77
all 6491
imp 6492 77
= 7 2364
imp 6494 77
all 6495
imp 6496 77
* 2263 198
+ 6498 539
* 2263 6499
+ 6500 376
* 2263 6501
+ 6502 255
* 2263 386
+ 6504 227
* 2263 6505
+ 6506 128
* 2263 6507
+ 6508 1
= 6503 6509
= 198 386
= 255 1
imp 6512 77
imp 3795 6513
imp 6514 77
imp 6515 77
imp 3794 6516
imp 6517 77
imp 6518 77
imp 6511 6519
imp 6520 77
imp 6510 6521
imp 6497 6522
imp 6493 6523
imp 6489 6524
imp 6485 6525
imp 6481 6526
imp 6477 6527
imp 6473 6528
imp 6469 6529
= 4683 2465
imp 6531 77
all 6532
imp 6533 77
= 4695 2465
imp 6535 77
all 6536
imp 6537 77
= 4832 2465
imp 6539 77
all 6540
imp 6541 77
= 4954 2465
imp 6543 77
all 6544
imp 6545 77
= 672 2465
imp 6547 77
all 6548
imp 6549 77
= 680 2465
imp 6551 77
all 6552
imp 6553 77
= 102 2465
imp 6555 77
all 6556
imp 6557 77
= 7 2465
imp 6559 77
all 6560
imp 6561 77
* 2364 531
+ 6563 198
* 2364 6564
+ 6565 539
* 2364 6566
+ 6567 376
* 2364 363
+ 6569 386
* 2364 6570
+ 6571 5
* 2364 6572
+ 6573 1
= 6568 6574
= 531 363
= 539 5
= 376 1
imp 6578 77
imp 6577 6579
imp 6580 77
imp 6581 77
imp 6511 6582
imp 6583 77
imp 6584 77
imp 6576 6585
imp 6586 77
imp 6575 6587
imp 6562 6588
imp 6558 6589
imp 6554 6590
imp 6550 6591
imp 6546 6592
imp 6542 6593
imp 6538 6594
imp 6534 6595
all 6596
= 4553 2802
imp 6598 77
all 6599
imp 6600 77
= 4683 2802
imp 6602 77
all 6603
imp 6604 77
= 4695 2802
imp 6606 77
all 6607
imp 6608 77
= 4832 2802
imp 6610 77
all 6611
imp 6612 77
+ 5284 1
= 6614 2802
imp 6615 77
all 6616
imp 6617 77
= 120 2802
imp 6619 77
all 6620
imp 6621 77
= 102 2802
imp 6623 77
all 6624
imp 6625 77
= 7 2802
imp 6627 77
all 6628
imp 6629 77
* 2465 155
+ 6631 531
* 2465 6632
+ 6633 198
* 2465 6634
+ 6635 539
* 2465 374
+ 6637 17
* 2465 6638
+ 6639 5
* 2465 6640
+ 6641 1
= 6636 6642
= 155 374
= 531 17
= 198 5
= 539 1
imp 6647 77
imp 6646 6648
imp 6649 77
imp 6650 77
imp 6645 6651
imp 6652 77
imp 6653 77
imp 6644 6654
imp 6655 77
imp 6643 6656
imp 6630 6657
imp 6626 6658
imp 6622 6659
imp 6618 6660
imp 6613 6661
imp 6609 6662
imp 6605 6663
imp 6601 6664
all 6665
all 6666
= 4762 2903
imp 6668 77
all 6669
imp 6670 77
= 4553 2903
imp 6672 77
all 6673
imp 6674 77
= 4683 2903
imp 6676 77
all 6677
imp 6678 77
= 4695 2903
imp 6680 77
all 6681
imp 6682 77
= 414 2903
imp 6684 77
all 6685
imp 6686 77
= 120 2903
imp 6688 77
all 6689
imp 6690 77
= 102 2903
imp 6692 77
all 6693
imp 6694 77
= 7 2903
imp 6696 77
all 6697
imp 6698 77
* 2802 232
+ 6700 155
* 2802 6701
+ 6702 531
* 2802 6703
+ 6704 198
* 2802 82
+ 6706 17
* 2802 6707
+ 6708 5
* 2802 6709
+ 6710 1
= 6705 6711
= 232 82
= 155 17
= 531 5
= 198 1
imp 6716 77
imp 6715 6717
imp 6718 77
imp 6719 77
imp 6714 6720
imp 6721 77
imp 6722 77
imp 6713 6723
imp 6724 77
imp 6712 6725
imp 6699 6726
imp 6695 6727
imp 6691 6728
imp 6687 6729
imp 6683 6730
imp 6679 6731
imp 6675 6732
imp 6671 6733
all 6734
all 6735
all 6736
= 4634 3002
imp 6738 77
all 6739
imp 6740 77
= 4762 3002
imp 6742 77
all 6743
imp 6744 77
= 4553 3002
imp 6746 77
all 6747
imp 6748 77
= 443 3002
imp 6750 77
all 6751
imp 6752 77
= 414 3002
imp 6754 77
all 6755
imp 6756 77
= 120 3002
imp 6758 77
all 6759
imp 6760 77
= 102 3002
imp 6762 77
all 6763
imp 6764 77
= 7 3002
imp 6766 77
all 6767
imp 6768 77
* 2903 929
+ 6770 232
* 2903 6771
+ 6772 155
* 2903 6773
+ 6774 128
* 2903 82
+ 6776 17
* 2903 6777
+ 6778 5
* 2903 6779
+ 6780 1
= 6775 6781
= 929 82
= 232 17
= 155 5
imp 6785 728
imp 6786 77
imp 6787 77
imp 6784 6788
imp 6789 77
imp 6790 77
imp 6783 6791
imp 6792 77
imp 6782 6793
imp 6769 6794
imp 6765 6795
imp 6761 6796
imp 6757 6797
imp 6753 6798
imp 6749 6799
imp 6745 6800
imp 6741 6801
all 6802
all 6803
all 6804
all 6805
= 4493 3103
imp 6807 77
all 6808
imp 6809 77
= 4634 3103
imp 6811 77
all 6812
imp 6813 77
= 437 3103
imp 6815 77
all 6816
imp 6817 77
= 443 3103
imp 6819 77
all 6820
imp 6821 77
= 414 3103
imp 6823 77
all 6824
imp 6825 77
= 120 3103
imp 6827 77
all 6828
imp 6829 77
= 102 3103
imp 6831 77
all 6832
imp 6833 77
= 7 3103
imp 6835 77
all 6836
imp 6837 77
* 3002 1844
+ 6839 929
* 3002 6840
+ 6841 227
* 3002 6842
+ 6843 128
* 3002 82
+ 6845 17
* 3002 6846
+ 6847 5
* 3002 6848
+ 6849 1
= 6844 6850
= 1844 82
= 929 17
imp 6853 731
imp 6854 77
imp 6855 77
imp 6852 6856
imp 6857 77
imp 6851 6858
imp 6838 6859
imp 6834 6860
imp 6830 6861
imp 6826 6862
imp 6822 6863
imp 6818 6864
imp 6814 6865
imp 6810 6866
all 6867
all 6868
all 6869
all 6870
all 6871
= 4348 3204
imp 6873 77
all 6874
imp 6875 77
= 680 3204
imp 6877 77
all 6878
imp 6879 77
= 437 3204
imp 6881 77
all 6882
imp 6883 77
= 443 3204
imp 6885 77
all 6886
imp 6887 77
= 414 3204
imp 6889 77
all 6890
imp 6891 77
= 120 3204
imp 6893 77
all 6894
imp 6895 77
= 102 3204
imp 6897 77
all 6898
imp 6899 77
= 7 3204
imp 6901 77
all 6902
imp 6903 77
* 3103 1945
+ 6905 386
* 3103 6906
+ 6907 227
* 3103 6908
+ 6909 128
* 3103 82
+ 6911 17
* 3103 6912
+ 6913 5
* 3103 6914
+ 6915 1
= 6910 6916
= 1945 82
imp 6918 734
imp 6919 77
imp 6917 6920
imp 6904 6921
imp 6900 6922
imp 6896 6923
imp 6892 6924
imp 6888 6925
imp 6884 6926
imp 6880 6927
imp 6876 6928
all 6929
all 6930
all 6931
all 6932
all 6933
all 6934
= 672 3305
imp 6936 77
all 6937
imp 6938 77
= 680 3305
imp 6940 77
all 6941
imp 6942 77
= 437 3305
imp 6944 77
all 6945
imp 6946 77
= 443 3305
imp 6948 77
all 6949
imp 6950 77
= 414 3305
imp 6952 77
all 6953
imp 6954 77
= 120 3305
imp 6956 77
all 6957
imp 6958 77
= 102 3305
imp 6960 77
all 6961
imp 6962 77
= 7 3305
imp 6964 77
all 6965
imp 6966 77
* 3204 363
+ 6968 386
* 3204 6969
+ 6970 227
* 3204 6971
+ 6972 128
* 3204 82
+ 6974 17
* 3204 6975
+ 6976 5
* 3204 6977
+ 6978 1
= 6973 6979
imp 6980 736
imp 6967 6981
imp 6963 6982
imp 6959 6983
imp 6955 6984
imp 6951 6985
imp 6947 6986
imp 6943 6987
imp 6939 6988
all 6989
all 6990
all 6991
all 6992
all 6993
all 6994
all 6995
mp 754 1166 1166
spec 753 2147 6997
spec 6996 539 6998
spec 6935 376 6999
spec 6872 255 7000
spec 6806 327 7001
spec 6737 227 7002
spec 6667 128 7003
spec 6597 82 7004
spec 6530 17 7005
mp 6465 7006 1166
mp 6461 7007 1166
mp 6457 7008 1166
mp 6453 7009 1166
mp 2694 7010 1166
mp 2698 7011 1166
mp 2702 7012 1166
mp 2706 7013 1166
mp 3793 7014 1166
mp 3806 6449 7015
intro 7016
= 6503 1
= 1 1844
refl 929
law 7020
subst 7019 929 3792 1166 7021
subst 7018 929 2712 1166 7022
mp 3793 7017 7023
intro 7024
mp 2713 1166 1166
intro 7026
intro 7027
mp 2715 1166 7028
intro 7029
dne 7030
mp 2713 7025 7031
intro 7032
mp 2706 1166 1166
intro 7034
intro 7035
mp 2715 1166 7036
intro 7037
dne 7038
mp 2706 7033 7039
intro 7040
mp 2716 1166 1166
intro 7042
intro 7043
mp 2718 1166 7044
intro 7045
dne 7046
mp 2716 7041 7047
intro 7048
mp 2702 1166 1166
intro 7050
intro 7051
mp 2718 1166 7052
intro 7053
dne 7054
mp 2702 7049 7055
intro 7056
mp 2719 1166 1166
intro 7058
intro 7059
mp 2721 1166 7060
intro 7061
dne 7062
mp 2719 7057 7063
intro 7064
mp 2698 1166 1166
intro 7066
intro 7067
mp 2721 1166 7068
intro 7069
dne 7070
mp 2698 7065 7071
intro 7072
mp 2722 1166 1166
intro 7074
intro 7075
mp 2724 1166 7076
intro 7077
dne 7078
mp 2722 7073 7079
intro 7080
mp 2694 1166 1166
intro 7082
intro 7083
mp 2724 1166 7084
intro 7085
dne 7086
mp 2694 7081 7087
intro 7088
mp 2725 1166 1166
intro 7090
intro 7091
mp 2727 1166 7092
intro 7093
dne 7094
mp 2725 7089 7095
intro 7096
mp 435 1166 1166
intro 7098
intro 7099
mp 2727 1166 7100
intro 7101
dne 7102
mp 435 7097 7103
intro 7104
mp 2728 1166 1166
intro 7106
intro 7107
mp 2730 1166 7108
intro 7109
dne 7110
mp 2728 7105 7111
intro 7112
mp 425 1166 1166
intro 7114
intro 7115
mp 2730 1166 7116
intro 7117
dne 7118
mp 425 7113 7119
intro 7120
mp 2731 1166 1166
intro 7122
intro 7123
mp 2733 1166 7124
intro 7125
dne 7126
mp 2731 7121 7127
intro 7128
mp 2690 1166 1166
intro 7130
intro 7131
mp 2733 1166 7132
intro 7133
dne 7134
mp 2690 7129 7135
intro 7136
mp 2734 1166 1166
intro 7138
intro 7139
mp 2736 1166 7140
intro 7141
dne 7142
mp 2734 7137 7143
intro 7144
intro 6222
intro 7146
mp 2736 1166 7147
intro 7148
dne 7149
mp 2674 7145 7150
intro 7151
mp 2737 1166 1166
intro 7153
intro 7154
mp 2739 1166 7155
intro 7156
dne 7157
mp 2737 7152 7158
intro 7159
mp 373 1166 1166
intro 7161
intro 7162
mp 2739 1166 7163
intro 7164
dne 7165
mp 373 7160 7166
intro 7167
mp 2740 1166 1166
intro 7169
intro 7170
mp 2742 1166 7171
intro 7172
dne 7173
mp 2740 7168 7174
intro 7175
mp 367 1166 1166
intro 7177
intro 7178
mp 2742 1166 7179
intro 7180
dne 7181
mp 367 7176 7182
intro 7183
mp 2743 1166 1166
intro 7185
intro 7186
mp 2745 1166 7187
intro 7188
dne 7189
mp 2743 7184 7190
intro 7191
mp 2669 1166 1166
intro 7193
intro 7194
mp 2745 1166 7195
intro 7196
dne 7197
mp 2669 7192 7198
intro 7199
mp 2746 1166 1166
intro 7201
intro 7202
mp 2748 1166 7203
intro 7204
dne 7205
mp 2746 7200 7206
intro 7207
mp 2616 1166 1166
intro 7209
intro 7210
mp 2748 1166 7211
intro 7212
dne 7213
mp 2616 7208 7214
intro 7215
mp 2749 7216 1166
mp 3786 1166 7217
intro 7218
gen 7219
mp 2751 1166 7220
intro 7221
dne 7222
mp 3685 1166 7223
intro 7224
gen 7225
mp 2754 1166 7226
intro 7227
dne 7228
mp 3584 1166 7229
intro 7230
gen 7231
mp 2757 1166 7232
intro 7233
dne 7234
mp 3483 1166 7235
intro 7236
gen 7237
mp 2760 1166 7238
intro 7239
dne 7240
mp 3382 1166 7241
intro 7242
gen 7243
mp 2763 1166 7244
intro 7245
dne 7246
mp 3281 1166 7247
intro 7248
gen 7249
mp 2766 1166 7250
intro 7251
dne 7252
mp 3180 1166 7253
intro 7254
gen 7255
mp 2769 1166 7256
intro 7257
dne 7258
mp 3079 1166 7259
intro 7260
gen 7261
mp 2772 1166 7262
intro 7263
dne 7264
mp 2980 1166 7265
intro 7266
gen 7267
mp 2775 1166 7268
intro 7269
dne 7270
mp 2879 1166 7271
intro 7272
gen 7273
mp 2778 1166 7274
intro 7275
dne 7276
intro 7277
mp 1030 1166 1166
intro 7279
intro 7280
mp 1032 1166 7281
intro 7282
dne 7283
mp 1030 7278 7284
intro 7285
mp 1023 1166 1166
intro 7287
intro 7288
mp 1032 1166 7289
intro 7290
dne 7291
mp 1023 7286 7292
intro 7293
mp 1033 1166 1166
intro 7295
intro 7296
mp 1035 1166 7297
intro 7298
dne 7299
mp 1033 7294 7300
intro 7301
mp 1019 1166 1166
intro 7303
intro 7304
mp 1035 1166 7305
intro 7306
dne 7307
mp 1019 7302 7308
intro 7309
mp 1036 1166 1166
intro 7311
intro 7312
mp 1038 1166 7313
intro 7314
dne 7315
mp 1036 7310 7316
intro 7317
mp 1015 1166 1166
intro 7319
intro 7320
mp 1038 1166 7321
intro 7322
dne 7323
mp 1015 7318 7324
intro 7325
mp 1039 1166 1166
intro 7327
intro 7328
mp 1041 1166 7329
intro 7330
dne 7331
mp 1039 7326 7332
intro 7333
mp 1011 1166 1166
intro 7335
intro 7336
mp 1041 1166 7337
intro 7338
dne 7339
mp 1011 7334 7340
intro 7341
mp 1042 1166 1166
intro 7343
intro 7344
mp 1044 1166 7345
intro 7346
dne 7347
mp 1042 7342 7348
intro 7349
mp 1044 1166 7100
intro 7351
dne 7352
mp 435 7350 7353
intro 7354
mp 1045 1166 1166
intro 7356
intro 7357
mp 1047 1166 7358
intro 7359
dne 7360
mp 1045 7355 7361
intro 7362
mp 1047 1166 7116
intro 7364
dne 7365
mp 425 7363 7366
intro 7367
mp 1048 1166 1166
intro 7369
intro 7370
mp 1050 1166 7371
intro 7372
dne 7373
mp 1048 7368 7374
intro 7375
mp 1007 1166 1166
intro 7377
intro 7378
mp 1050 1166 7379
intro 7380
dne 7381
mp 1007 7376 7382
intro 7383
mp 1051 1166 1166
intro 7385
intro 7386
mp 1053 1166 7387
intro 7388
dne 7389
mp 1051 7384 7390
intro 7391
mp 989 1166 1166
intro 7393
intro 7394
mp 1053 1166 7395
intro 7396
dne 7397
mp 989 7392 7398
intro 7399
mp 1054 1166 1166
intro 7401
intro 7402
mp 1056 1166 7403
intro 7404
dne 7405
mp 1054 7400 7406
intro 7407
mp 1056 1166 7163
intro 7409
dne 7410
mp 373 7408 7411
intro 7412
mp 1057 1166 1166
intro 7414
intro 7415
mp 1059 1166 7416
intro 7417
dne 7418
mp 1057 7413 7419
intro 7420
mp 1059 1166 7179
intro 7422
dne 7423
mp 367 7421 7424
intro 7425
mp 1060 1166 1166
intro 7427
intro 7428
mp 1062 1166 7429
intro 7430
dne 7431
mp 1060 7426 7432
intro 7433
mp 984 1166 1166
intro 7435
intro 7436
mp 1062 1166 7437
intro 7438
dne 7439
mp 984 7434 7440
intro 7441
mp 1063 1166 1166
intro 7443
intro 7444
mp 1065 1166 7445
intro 7446
dne 7447
mp 1063 7442 7448
intro 7449
mp 967 1166 1166
intro 7451
intro 7452
mp 1065 1166 7453
intro 7454
dne 7455
mp 967 7450 7456
intro 7457
mp 1066 7458 1166
mp 2542 1166 7459
intro 7460
gen 7461
mp 1068 1166 7462
intro 7463
dne 7464
mp 2441 1166 7465
intro 7466
gen 7467
mp 1071 1166 7468
intro 7469
dne 7470
mp 2340 1166 7471
intro 7472
gen 7473
mp 1074 1166 7474
intro 7475
dne 7476
mp 2239 1166 7477
intro 7478
gen 7479
mp 1077 1166 7480
intro 7481
dne 7482
mp 2138 1166 7483
intro 7484
gen 7485
mp 1080 1166 7486
intro 7487
dne 7488
mp 2037 1166 7489
intro 7490
gen 7491
mp 1083 1166 7492
intro 7493
dne 7494
mp 1936 1166 7495
intro 7496
gen 7497
mp 1086 1166 7498
intro 7499
dne 7500
mp 1835 1166 7501
intro 7502
gen 7503
mp 1089 1166 7504
intro 7505
dne 7506
mp 1736 1166 7507
intro 7508
gen 7509
mp 1092 1166 7510
intro 7511
dne 7512
mp 1637 1166 7513
intro 7514
gen 7515
mp 1095 1166 7516
intro 7517
dne 7518
intro 7519
mp 1141 1166 1166
intro 7521
intro 7522
mp 1143 1166 7523
intro 7524
dne 7525
mp 1141 7520 7526
intro 7527
mp 1096 1166 1166
intro 7529
intro 7530
mp 1143 1166 7531
intro 7532
dne 7533
mp 1096 7528 7534
intro 7535
mp 1144 1166 1166
intro 7537
intro 7538
mp 1146 1166 7539
intro 7540
dne 7541
mp 1144 7536 7542
intro 7543
mp 928 1166 1166
intro 7545
intro 7546
mp 1146 1166 7547
intro 7548
dne 7549
mp 928 7544 7550
intro 7551
mp 1147 1166 1166
intro 7553
intro 7554
mp 1149 1166 7555
intro 7556
dne 7557
mp 1147 7552 7558
intro 7559
mp 124 1166 1166
intro 7561
intro 7562
mp 1149 1166 7563
intro 7564
dne 7565
mp 124 7560 7566
intro 7567
mp 1150 7568 1166
mp 1537 1166 7569
intro 7570
gen 7571
mp 1152 1166 7572
intro 7573
dne 7574
mp 1437 1166 7575
intro 7576
gen 7577
mp 1155 1166 7578
intro 7579
dne 7580
mp 1337 1166 7581
intro 7582
gen 7583
mp 1158 1170 7584
intro 7585
dne 7586
intro 7587
intro 7588
intro 7589
gen 7590
gen 7591
intro 7592
intro 7593
intro 7594
intro 7595
intro 1166
mp 918 7596 7597
intro 7598
mp 755 7599 7597
intro 7600
mp 670 7601 7597
intro 7602
= 120 101
imp 7604 77
all 7605
imp 7606 77
spec 7605 1 1166
+ 119 5
s 1
= 7609 7610
= 1 17
+ 82 5
= 1 7613
refl 25
law 7615
subst 7614 25 5 1166 7616
refl 5
law 7618
subst 7612 5 25 7617 7619
= 7609 1
+ 1 17
+ 39 7622
s 25
s 7613
= 1 7625
= 7625 1
+ 7622 39
+ 5 82
+ 7629 39
= 7630 1
+ 39 17
+ 1 7632
+ 5 110
+ 39 8
= 7634 7635
spec 34 1 1166
spec 33 39 7637
spec 7636 17 7638
+ 17 39
+ 1 7640
+ 82 39
+ 5 7642
= 7643 8
+ 1 82
= 83 7645
spec 15 17 1166
spec 7646 39 7647
refl 7641
law 7649
subst 7644 7640 7632 7648 7650
+ 7629 1
+ 5 83
= 7652 7653
spec 23 1 1166
spec 22 17 7655
spec 7654 39 7656
subst 7631 7641 7633 7651 7657
subst 7631 7633 7623 7639 7658
s 7622
= 1 7630
+ 7622 0
s 7662
+ 7629 0
s 7664
= 7665 7610
add0 7622
law 7667
refl 7663
law 7669
subst 7666 7662 7622 7668 7670
addS 7622 0
law 7672
subst 7631 7663 7660 7671 7673
refl 7628
law 7675
subst 7661 7628 7660 7674 7676
= 7625 7610
spec 7646 1 7647
refl 7624
law 7680
subst 7678 25 7622 7679 7681
subst 7627 7660 7628 7677 7682
subst 7627 7628 7623 7659 7683
subst 7626 7624 7623 7684 7681
+ 7632 1
+ 39 82
+ 7687 5
= 7688 1
+ 39 25
+ 39 7613
= 7691 110
refl 7690
law 7693
subst 7692 25 7622 7679 7694
+ 7687 1
+ 39 83
= 7696 7697
+ 39 5
+ 7699 1
= 7700 7635
all 7701
spec 23 39 1166
spec 7702 17 7703
spec 7698 1 7704
subst 7689 7690 7623 7695 7705
= 7609 13
= 119 1
= 1 7642
= 7642 1
+ 17 0
s 7711
+ 82 0
s 7713
= 7714 7610
add0 17
law 7716
refl 7712
law 7718
subst 7715 7711 17 7717 7719
addS 17 0
law 7721
subst 7710 7712 101 7720 7722
refl 7640
law 7724
subst 7709 7640 101 7723 7725
subst 7708 7640 7632 7648 7726
refl 102
law 7728
subst 7707 101 7632 7727 7729
subst 7621 7686 7623 7706 7730
subst 7621 7623 7624 7685 7731
subst 7611 25 5 7620 7732
mp 103 7608 7733
intro 7734
mp 7607 1166 7735
intro 7736
gen 7737
mp 90 1166 7738
intro 7739
dne 7740
intro 7741
gen 7742
gen 7743
mp 109 7603 7744
intro 7745
= 756 17
imp 7747 77
all 7748
imp 7749 77
+ 227 1
= 7751 82
imp 7752 77
all 7753
imp 7754 77
+ 128 8
= 7756 17
spec 7753 8 1166
+ 227 18
= 7759 1
= 1 82
+ 128 5
= 1 7762
refl 83
law 7764
subst 7763 83 17 1166 7765
refl 17
law 7767
subst 7761 17 83 7766 7768
= 7759 13
= 1 128
+ 227 17
= 1 7772
refl 7762
law 7774
subst 7773 7762 82 1166 7775
refl 82
law 7777
subst 7771 82 7762 7776 7778
+ 5 128
+ 1 7780
+ 7762 1
+ 7772 5
= 1 7783
= 7783 1
+ 7780 1
+ 17 227
+ 7787 5
= 7788 1
+ 1 128
+ 5 7790
+ 82 8
= 7792 7653
all 7793
spec 34 5 1166
spec 7794 1 7795
spec 32 128 7796
+ 5 756
+ 227 5
+ 17 7799
= 7800 25
= 7751 6313
spec 15 128 1166
spec 7802 1 7803
refl 7798
law 7805
subst 7801 756 7790 7804 7806
+ 7787 1
+ 17 7751
= 7808 7809
+ 7613 1
= 7811 7792
all 7812
spec 23 5 1166
spec 7813 128 7814
spec 7810 1 7815
subst 7789 7798 7791 7807 7816
subst 7789 7791 7781 7797 7817
= 7783 13
spec 7802 5 7803
refl 7782
law 7821
subst 7819 7762 7780 7820 7822
subst 7785 7786 7781 7818 7823
subst 7784 7782 7781 7824 7822
+ 128 13
+ 5 17
+ 227 7827
= 7828 1
+ 1 7762
+ 5 7772
= 7831 8
refl 7830
law 7833
subst 7832 7762 7780 7820 7834
+ 227 8
+ 5 7751
= 7836 7837
+ 386 8
+ 386 1
+ 5 7840
= 7839 7841
all 7842
spec 34 128 1166
spec 7843 1 7844
spec 7838 5 7845
subst 7829 7830 7781 7835 7846
= 7759 7751
= 25 7622
spec 15 5 1166
spec 7849 1 7850
refl 7756
law 7852
subst 7848 8 13 7851 7853
subst 7760 7826 7781 7847 7854
subst 7760 7781 7782 7825 7855
subst 7770 7762 82 7779 7856
subst 7760 83 17 7769 7857
mp 7757 7758 7858
intro 7859
mp 7755 1166 7860
intro 7861
gen 7862
mp 86 1166 7863
intro 7864
dne 7865
mp 7750 1166 7866
intro 7867
gen 7868
mp 86 1166 7869
intro 7870
dne 7871
intro 7872
intro 7873
gen 7874
gen 7875
gen 7876
mp 100 7746 7877
intro 7878
+ 1 39
= 7880 7610
spec 78 39 1166
+ 5 39
= 7883 1
= 1 6
= 6 1
spec 15 1 1166
spec 14 39 7887
= 1 7883
+ 1 0
s 7890
+ 5 0
s 7892
= 7893 7610
add0 1
law 7895
refl 7891
law 7897
subst 7894 7890 1 7896 7898
addS 1 0
law 7900
subst 7884 7891 7610 7899 7901
refl 7880
law 7903
subst 7889 7880 7610 7902 7904
subst 7886 7880 110 7888 7905
refl 7610
law 7907
subst 7885 7610 110 7906 7908
subst 7884 110 7610 7909 7888
mp 7881 7882 7910
intro 7911
gen 7912
mp 81 7879 7913
intro 7914
* 57 7610
* 5 7610
* 17 7917
= 7916 7918
imp 72 7919
all 7920
* 47 0
* 1 0
* 5 7923
= 7922 7924
ind 72
* 57 0
= 7927 1
= 0 1
* 5 0
* 17 0
= 7931 58
= 1 7930
mul0 1
law 7934
refl 7923
law 7936
subst 7933 7923 0 7935 7937
refl 7930
law 7939
subst 7932 0 7923 7938 7940
= 1 7931
mul0 5
law 7943
subst 7942 7930 0 7944 7940
subst 7929 7930 7924 7941 7945
mul0 47
law 7947
subst 7928 0 7924 7946 7948
mp 7925 7926 7949
* 82 17
* 7951 6
= 7952 1
+ 70 57
* 7951 5
+ 7955 7951
= 7956 1
+ 71 57
* 82 57
+ 7959 7951
= 7960 1
+ 47 5
* 17 7962
+ 57 17
* 82 7964
* 82 1
= 7965 7966
* 17 6
= 1 7968
mulS 5 1
law 7970
refl 7917
law 7972
subst 7969 7917 7962 7971 7973
refl 7963
law 7975
subst 7967 7962 7917 7974 7976
= 1 7965
+ 57 1
* 82 7979
+ 7959 7966
= 7980 7981
* 128 8
* 128 5
* 128 1
+ 7984 7985
= 7983 7986
all 7987
spec 62 17 1166
spec 7988 47 7989
spec 7982 5 7990
subst 7978 7963 7958 7991 7976
subst 7961 7963 7918 7977 7992
+ 1 7951
= 7956 7994
refl 7954
law 7996
subst 7995 70 71 1166 7997
subst 7957 7958 7918 7993 7998
mulS 57 1
law 8000
subst 7953 7954 7918 7999 8001
intro 8002
gen 8003
mp 7921 7950 8004
gen 8005
gen 8006
mp 75 7915 8007
intro 8008
+ 82 17
* 8010 5
= 8011 1
* 1 18
* 5 8010
= 8014 1
* 1 17
+ 8016 52
* 5 82
* 5 17
+ 8018 8019
= 8020 1
+ 58 52
* 82 5
+ 8023 8019
+ 8023 1
= 8024 8025
spec 54 1 1166
spec 53 5 8027
refl 8022
law 8029
subst 8026 52 47 8028 8030
+ 1 8019
= 8020 8032
spec 53 17 8027
refl 8017
law 8035
subst 8033 8016 58 8034 8036
subst 8021 8022 65 8031 8037
* 5 83
+ 8018 47
= 8039 8040
spec 62 1 1166
spec 61 17 8042
spec 8041 5 8043
subst 8015 8017 65 8038 8044
* 8010 1
* 1 8010
= 8046 8047
spec 54 18 1166
spec 8048 1 8049
subst 8012 8013 65 8045 8050
gen 8051
gen 8052
gen 8053
mp 69 8009 8054
intro 8055
+ 5 7610
* 17 8057
* 17 7610
+ 57 8059
= 8058 8060
imp 60 8061
all 8062
* 5 7890
+ 47 7930
= 8064 8065
ind 60
* 17 7892
= 8068 1
= 57 1
+ 47 0
+ 57 0
= 8072 7979
refl 8071
law 8074
subst 8073 0 7930 7945 8075
= 1 8072
add0 47
law 8078
subst 8077 8071 47 8079 8075
subst 8070 8071 8065 8076 8080
= 8068 58
refl 8064
law 8083
subst 8082 7890 1 7896 8084
subst 8069 47 8065 8081 8085
mp 8066 8067 8086
+ 17 6
* 82 8088
= 8089 1
* 17 9
s 18
* 82 8092
= 8093 1
+ 56 17
* 82 18
+ 8096 82
= 8097 1
+ 59 17
+ 7951 8023
+ 8100 82
= 8101 1
+ 58 17
+ 57 8103
+ 8023 82
+ 7951 8105
+ 7951 1
= 8106 8107
* 82 6
= 1 8109
mulS 17 1
law 8111
refl 8059
law 8113
subst 8110 8059 8103 8112 8114
refl 8104
law 8116
subst 8108 8103 8059 8115 8117
+ 8100 1
+ 7951 8025
= 8119 8120
* 128 82
+ 8122 5
+ 8123 1
+ 8122 8
= 8124 8125
all 8126
spec 23 57 1166
spec 8127 58 8128
spec 8121 17 8129
subst 8102 8104 8060 8118 8130
= 8097 7645
refl 8095
law 8133
subst 8132 56 59 1166 8134
subst 8098 8099 8060 8131 8135
mulS 17 8
law 8137
subst 8094 8095 8060 8136 8138
= 8089 7966
addS 5 1
law 8141
refl 8058
law 8143
subst 8140 8057 9 8142 8144
subst 8090 8091 8060 8139 8145
intro 8146
gen 8147
mp 8063 8087 8148
gen 8149
gen 8150
mp 63 8056 8151
intro 8152
* 7610 5
= 7917 8154
imp 53 8155
all 8156
= 7923 36
ind 53
= 7930 1
* 0 5
= 1 8161
spec 37 1 1166
refl 36
law 8164
subst 8162 36 0 8163 8165
subst 8160 0 36 8166 7935
mp 8158 8159 8167
= 7968 1
= 7964 1
+ 52 5
* 6 17
= 1 8172
spec 50 1 1166
spec 49 5 8174
refl 8154
law 8176
subst 8173 8154 8171 8175 8177
= 7964 7622
refl 7962
law 8180
subst 8179 47 52 1166 8181
subst 8170 8171 8154 8178 8182
subst 8169 7962 8154 8183 7971
intro 8184
gen 8185
mp 8157 8168 8186
gen 8187
mp 55 8153 8188
intro 8189
* 6 7610
+ 7917 7610
= 8191 8192
imp 49 8193
all 8194
* 7610 0
+ 7923 0
= 8196 8197
ind 49
* 6 0
= 8200 1
+ 7930 0
= 1 8202
add0 7923
law 8204
refl 8197
law 8206
subst 8203 8197 7923 8205 8207
subst 7929 7923 8197 8208 7938
mul0 7610
law 8210
subst 8201 0 8197 8209 8211
mp 8198 8199 8212
* 101 6
= 8214 1
+ 46 6
* 101 5
+ 8217 101
= 8218 1
+ 48 6
+ 57 5
+ 8221 101
= 8222 1
+ 48 5
s 8224
+ 8221 17
s 8226
= 8227 1
+ 7962 1
s 8229
+ 7964 5
s 8231
= 8232 1
+ 7962 7610
+ 7964 6
+ 1 6
= 8235 8236
refl 8234
law 8238
subst 8237 7962 7917 7974 8239
= 1 8235
addS 7962 1
law 8242
subst 8241 8234 8230 8243 8239
subst 8233 8234 8192 8240 8244
= 8227 7610
+ 8221 1
+ 7979 5
= 8247 8248
+ 7951 5
+ 8250 1
+ 8107 5
= 8251 8252
all 8253
spec 29 47 1166
spec 8254 1 8255
spec 8249 5 8256
refl 8225
law 8258
subst 8246 8224 8229 8257 8259
subst 8228 8230 8192 8245 8260
addS 48 5
law 8262
subst 8223 8225 8192 8261 8263
+ 1 101
= 8218 8265
refl 8216
law 8267
subst 8266 46 48 1166 8268
subst 8219 8220 8192 8264 8269
mulS 6 1
law 8271
subst 8215 8216 8192 8270 8272
intro 8273
gen 8274
mp 8195 8213 8275
gen 8276
mp 51 8190 8277
intro 8278
* 39 7610
= 8280 7610
imp 44 8281
all 8282
* 39 0
= 8284 0
ind 44
mul0 39
law 8287
mp 8285 8286 8288
* 39 6
= 8290 1
+ 43 39
+ 140 39
= 8293 1
+ 43 0
s 8295
+ 140 0
s 8297
= 8298 1
s 43
= 141 7610
refl 8300
law 8302
subst 8301 43 1 1166 8303
= 8298 7610
add0 43
law 8306
refl 8296
law 8308
subst 8305 8295 43 8307 8309
subst 8299 8300 7610 8304 8310
addS 43 0
law 8312
subst 8294 8296 7610 8311 8313
mulS 39 1
law 8315
subst 8291 8292 7610 8314 8316
intro 8317
gen 8318
mp 8283 8289 8319
mp 45 8279 8320
intro 8321
* 5 39
= 8323 1
+ 7923 1
+ 7930 5
= 8326 1
spec 3 1 1166
= 8326 13
refl 8325
law 8330
subst 8329 7923 0 7935 8331
subst 8327 2 1 8328 8332
mulS 1 0
law 8334
subst 8324 8325 1 8333 8335
gen 8336
mp 42 8322 8337
intro 8338
* 0 7610
= 8340 0
imp 37 8341
all 8342
* 0 0
= 8344 0
ind 37
mul0 0
law 8347
mp 8345 8346 8348
* 0 6
= 8350 1
+ 36 0
+ 8161 0
= 8353 1
add0 36
law 8355
subst 8354 36 0 1166 8356
mulS 0 1
law 8358
subst 8351 8352 0 8357 8359
intro 8360
gen 8361
mp 8343 8349 8362
mp 38 8339 8363
intro 8364
+ 82 18
= 8366 1
+ 8010 5
= 8368 1
+ 7827 1
+ 17 82
+ 8371 1
+ 17 83
= 8372 8373
spec 7813 17 7814
spec 8374 1 8375
= 8368 13
spec 7646 5 7647
refl 19
law 8379
subst 8377 18 7827 8378 8380
subst 8369 8370 31 8376 8381
= 1 8368
+ 8010 1
+ 82 25
= 8384 8385
= 7782 7756
all 8387
spec 23 17 1166
spec 8388 5 8389
spec 8386 1 8390
subst 8383 19 20 8391 8380
subst 8367 19 31 8382 8392
gen 8393
gen 8394
gen 8395
mp 35 8365 8396
intro 8397
+ 17 13
+ 7613 17
= 1 8400
spec 8388 1 8389
spec 7812 5 8402
refl 26
law 8404
subst 8401 26 8399 8403 8405
= 8366 83
refl 20
law 8408
subst 8407 8 13 7851 8409
subst 8367 8399 26 8406 8410
subst 8369 20 26 8411 8391
gen 8412
gen 8413
gen 8414
mp 30 8398 8415
intro 8416
+ 18 7610
+ 17 8057
= 8418 8419
imp 21 8420
all 8421
+ 8 0
+ 5 7890
= 8423 8424
ind 21
+ 18 0
= 8427 1
= 18 25
= 1 7892
refl 7890
law 8431
subst 8430 7890 1 7896 8432
refl 8
law 8434
subst 8429 1 7890 8433 8435
add0 8
law 8437
subst 8428 8 8424 8436 8438
mp 8425 8426 8439
+ 8010 6
= 8441 1
s 19
s 8368
= 8444 1
s 20
s 8366
= 8447 1
+ 17 9
+ 82 8092
= 8450 83
= 1 8088
refl 8057
law 8453
subst 8452 8057 9 8142 8454
refl 8449
law 8456
subst 8451 9 8057 8455 8457
= 1 8450
addS 17 8
law 8460
subst 8459 8449 8446 8461 8457
subst 8448 8449 8419 8458 8462
= 8444 7610
refl 8443
law 8465
subst 8464 19 20 1166 8466
subst 8445 8446 8419 8463 8467
addS 18 1
law 8469
subst 8442 8443 8419 8468 8470
intro 8471
gen 8472
mp 8422 8440 8473
gen 8474
gen 8475
mp 24 8417 8476
intro 8477
+ 7610 5
= 8057 8479
imp 14 8480
all 8481
= 7890 2
ind 14
= 7892 1
+ 0 5
= 1 8486
refl 2
law 8488
subst 8487 2 1 8328 8489
subst 8485 1 2 8490 7896
mp 8483 8484 8491
= 8088 1
= 8092 1
s 13
+ 6 17
= 1 8496
spec 11 1 1166
spec 10 5 8498
refl 8479
law 8500
subst 8497 8479 8495 8499 8501
= 8092 7610
refl 9
law 8504
subst 8503 8 13 1166 8505
subst 8494 8495 8479 8502 8506
subst 8493 9 8479 8507 8142
intro 8508
gen 8509
mp 8482 8492 8510
gen 8511
mp 16 8478 8512
intro 8513
+ 6 7610
s 8057
= 8515 8516
imp 10 8517
all 8518
+ 7610 0
= 8520 7891
ind 10
+ 6 0
= 8523 1
= 6 7610
subst 8525 1 7890 8433 7908
add0 7610
law 8527
subst 8524 7610 7891 8526 8528
mp 8521 8522 8529
+ 101 6
= 8531 1
s 7
+ 101 5
s 8534
= 8535 1
s 9
s 8092
= 8538 7610
refl 8537
law 8540
subst 8539 9 8057 8455 8541
= 8535 7610
refl 8533
law 8544
subst 8543 7 9 1166 8545
subst 8536 8537 8516 8542 8546
addS 6 1
law 8548
subst 8532 8533 8516 8547 8549
intro 8550
gen 8551
mp 8519 8530 8552
gen 8553
mp 12 8514 8554
intro 8555
+ 0 7610
= 8557 7610
imp 3 8558
all 8559
+ 0 0
= 8561 0
ind 3
add0 0
law 8564
mp 8562 8563 8565
+ 0 6
= 8567 1
s 2
s 8486
= 8570 7610
refl 8569
law 8572
subst 8571 2 1 1166 8573
addS 0 1
law 8575
subst 8568 8569 7610 8574 8576
intro 8577
gen 8578
mp 8560 8566 8579
mp 4 8556 8580"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n5) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n5) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n5) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n5) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n5) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n5) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))) → ((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, ((n0 = (n1 * n1)) → False)) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n1) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n1) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n1) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n14) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n4) + n17) = (Nat.succ ((Nat.succ n14) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n14) * n16))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n1)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n14) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n5) + n17) = (Nat.succ ((Nat.succ n14) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n14) * n16))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n4) + n14) = n7) → False)) → False) → (((((∀ n14 : Nat, (((n7 + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, (((n6 + n14) = (n0 * n7)) → False)) → False) → (((((((n8 * n9) = 0) → ((((((n6 * n6) + n9) = ((n0 * (n7 * n7)) + n8)) → (((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (n8 + n9)) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ (n8 + n9)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (n8 + n9)) → False)) → False) → (((((n8 + n9) * n12) + n10) = n6) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (n8 + n9)) → False)) → False) → (((((n8 + n9) * n13) + n11) = n7) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((n3 = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n8) + n9)) + n10)) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n2) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n2) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n14) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n4) + n17) = (Nat.succ ((Nat.succ n14) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n14) * n16))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n2)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n14) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n5) + n17) = (Nat.succ ((Nat.succ n14) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n14) * n16))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n4) + n14) = n7) → False)) → False) → (((((∀ n14 : Nat, (((n7 + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, (((n6 + n14) = (n0 * n7)) → False)) → False) → (((((((n8 * n9) = 0) → ((((((n6 * n6) + n9) = ((n0 * (n7 * n7)) + n8)) → (((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (n8 + n9)) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ (n8 + n9)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (n8 + n9)) → False)) → False) → (((((n8 + n9) * n12) + n10) = n6) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (n8 + n9)) → False)) → False) → (((((n8 + n9) * n13) + n11) = n7) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((n3 = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n8) + n9)) + n10)) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n1) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n2) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n1) + n2)) + n3)) + n4) = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n5) + n6)) + n7)) + n8)) → (((n1 = n5) → ((((n2 = n6) → ((((n3 = n7) → ((n4 = n8) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n3) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, (((n3 + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, (((n5 + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, (((n2 + n14) = (n0 * n3)) → False)) → False) → (((((∀ n14 : Nat, (((n4 + n14) = (n0 * n5)) → False)) → False) → (((((((n6 * n7) = 0) → ((((((n2 * n2) + n7) = ((n0 * (n3 * n3)) + n6)) → (((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (n6 + n7)) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ (n6 + n7)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n6 * n7) = 0) → ((((((n4 * n4) + n7) = ((n0 * (n5 * n5)) + n6)) → (((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (n6 + n7)) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ (n6 + n7)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (n6 + n7)) → False)) → False) → (((((n6 + n7) * n10) + n8) = n2) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (n6 + n7)) → False)) → False) → (((((n6 + n7) * n11) + n9) = n3) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (n6 + n7)) → False)) → False) → (((((n6 + n7) * n12) + n8) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (n6 + n7)) → False)) → False) → (((((n6 + n7) * n13) + n9) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((n1 + n5) = n2)) → ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n5)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n5) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n5) * n7))) + n3)))))))))) → ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n5)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n5) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n5) * n7))) + n4)))))))))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))) → ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → ((∀ n1 : Nat, ((n0 = (n1 * n1)) → False)) → (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n1)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n1) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n1) * n16))) + n14)))))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n14)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n4) + n17) = (Nat.succ ((Nat.succ n14) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n14) * n16))) + n4)))))))))) ∧ ((∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n1))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n16))) + n14)))))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n14)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n5) + n17) = (Nat.succ ((Nat.succ n14) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n14) * n16))) + n5)))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n4) + n14) = n7)) ∧ ((∃ n14 : Nat, ((n7 + n14) = n5)) ∧ ((∃ n14 : Nat, ((n6 + n14) = (n0 * n7))) ∧ ((((n8 * n9) = 0) ∧ ((((n6 * n6) + n9) = ((n0 * (n7 * n7)) + n8)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (n8 + n9))) ∧ (∃ n14 : Nat, (((Nat.succ (n8 + n9)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) ∧ (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (n8 + n9))) ∧ ((((n8 + n9) * n12) + n10) = n6)) ∧ (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (n8 + n9))) ∧ ((((n8 + n9) * n13) + n11) = n7)) ∧ ((∃ n14 : Nat, (((Nat.succ n8) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ (n3 = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n8) + n9)) + n10)) + n11)))))))))))))))))))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n2)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n2) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n14)))))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n14)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n4) + n17) = (Nat.succ ((Nat.succ n14) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n14) * n16))) + n4)))))))))) ∧ ((∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n2))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n16))) + n14)))))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n14)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n5) + n17) = (Nat.succ ((Nat.succ n14) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n14) * n16))) + n5)))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n4) + n14) = n7)) ∧ ((∃ n14 : Nat, ((n7 + n14) = n5)) ∧ ((∃ n14 : Nat, ((n6 + n14) = (n0 * n7))) ∧ ((((n8 * n9) = 0) ∧ ((((n6 * n6) + n9) = ((n0 * (n7 * n7)) + n8)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (n8 + n9))) ∧ (∃ n14 : Nat, (((Nat.succ (n8 + n9)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) ∧ (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (n8 + n9))) ∧ ((((n8 + n9) * n12) + n10) = n6)) ∧ (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (n8 + n9))) ∧ ((((n8 + n9) * n13) + n11) = n7)) ∧ ((∃ n14 : Nat, (((Nat.succ n8) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ (n3 = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n8) + n9)) + n10)) + n11))))))))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n1) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ n2) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → (((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n1) + n2)) + n3)) + n4) = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n5) + n6)) + n7)) + n8)) → ((n1 = n5) ∧ ((n2 = n6) ∧ ((n3 = n7) ∧ (n4 = n8)))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → ((∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) + n2)))))))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n1)))))))))) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n3) + n14) = n5)) ∧ ((∃ n14 : Nat, ((n3 + n14) = n1)) ∧ ((∃ n14 : Nat, ((n5 + n14) = n1)) ∧ ((∃ n14 : Nat, ((n2 + n14) = (n0 * n3))) ∧ ((∃ n14 : Nat, ((n4 + n14) = (n0 * n5))) ∧ ((((n6 * n7) = 0) ∧ ((((n2 * n2) + n7) = ((n0 * (n3 * n3)) + n6)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (n6 + n7))) ∧ (∃ n14 : Nat, (((Nat.succ (n6 + n7)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) ∧ ((((n6 * n7) = 0) ∧ ((((n4 * n4) + n7) = ((n0 * (n5 * n5)) + n6)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (n6 + n7))) ∧ (∃ n14 : Nat, (((Nat.succ (n6 + n7)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) ∧ (((∃ n14 : Nat, (((Nat.succ n8) + n14) = (n6 + n7))) ∧ ((((n6 + n7) * n10) + n8) = n2)) ∧ (((∃ n14 : Nat, (((Nat.succ n9) + n14) = (n6 + n7))) ∧ ((((n6 + n7) * n11) + n9) = n3)) ∧ (((∃ n14 : Nat, (((Nat.succ n8) + n14) = (n6 + n7))) ∧ ((((n6 + n7) * n12) + n8) = n4)) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (n6 + n7))) ∧ ((((n6 + n7) * n13) + n9) = n5)))))))))))))))))))))))))))))))) :=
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
