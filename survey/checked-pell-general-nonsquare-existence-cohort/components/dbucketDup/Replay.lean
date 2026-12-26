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
all 106
z
s 108
+ 109 2
= 110 30
imp 111 6
all 112
imp 113 6
= 12 4
imp 115 6
all 116
imp 117 6
= 12 20
imp 119 6
all 120
imp 121 6
* 13 13
* 123 10
* 13 0
+ 124 125
+ 126 2
* 4 30
= 127 128
imp 129 6
imp 122 130
imp 131 6
imp 132 6
all 133
imp 134 6
imp 135 6
all 136
imp 137 6
imp 138 6
imp 118 139
imp 140 6
imp 141 6
all 142
imp 143 6
imp 114 144
all 145
all 146
all 147
= 12 13
imp 149 6
all 150
imp 151 6
= 12 59
imp 153 6
all 154
imp 155 6
* 20 20
* 157 10
* 20 0
+ 158 159
+ 160 2
* 13 30
= 161 162
imp 163 6
imp 156 164
imp 165 6
imp 166 6
all 167
imp 168 6
imp 169 6
all 170
imp 171 6
imp 172 6
imp 152 173
imp 174 6
imp 175 6
all 176
imp 177 6
imp 42 178
all 179
* 1 30
s 181
= 12 182
imp 183 6
all 184
imp 185 6
* 2 182
+ 187 10
= 4 188
imp 189 6
all 190
imp 191 6
imp 192 6
imp 186 193
imp 194 6
v n9
= 12 196
imp 197 6
all 198
imp 199 6
v n8
* 201 201
* 202 10
* 201 0
+ 203 204
+ 205 2
* 59 30
= 206 207
imp 208 6
imp 200 209
imp 210 6
imp 211 6
all 212
imp 213 6
imp 214 6
all 215
imp 216 6
imp 217 6
imp 156 218
imp 219 6
imp 195 220
imp 52 221
all 222
all 223
imp 224 6
all 225
imp 226 6
imp 227 6
all 228
imp 229 6
imp 180 230
all 231
all 232
all 233
= 110 0
imp 235 6
all 236
imp 237 6
s 59
+ 239 2
= 240 20
imp 241 6
all 242
imp 243 6
s 20
+ 245 2
s 196
= 246 247
imp 248 6
all 249
imp 250 6
= 3 196
imp 252 6
all 253
imp 254 6
* 202 30
* 201 4
+ 256 257
+ 258 10
* 59 20
= 259 260
* 202 0
+ 262 257
+ 263 2
* 59 13
= 264 265
imp 266 6
imp 261 267
imp 268 6
imp 269 6
imp 200 270
imp 271 6
imp 272 6
imp 255 273
imp 274 6
imp 275 6
imp 251 276
imp 277 6
imp 278 6
imp 244 279
imp 280 6
imp 281 6
all 282
imp 283 6
imp 284 6
all 285
imp 286 6
imp 287 6
all 288
imp 289 6
imp 290 6
all 291
imp 292 6
imp 293 6
all 294
imp 295 6
imp 296 6
all 297
imp 298 6
imp 299 6
all 300
imp 301 6
imp 238 302
all 303
all 304
imp 234 305
imp 148 306
imp 107 307"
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
v n5
= 7 110
imp 111 77
all 112
imp 113 77
v n7
= 7 115
imp 116 77
all 117
imp 118 77
v n6
* 120 120
* 121 5
* 120 17
+ 122 123
+ 124 1
* 110 87
= 125 126
imp 127 77
imp 119 128
imp 129 77
imp 130 77
all 131
imp 132 77
imp 133 77
all 134
imp 135 77
imp 136 77
imp 114 137
imp 138 77
imp 139 77
all 140
imp 141 77
imp 109 142
all 143
s 17
+ 145 1
= 146 110
imp 147 77
all 148
imp 149 77
* 145 87
s 151
= 7 152
imp 153 77
all 154
imp 155 77
v n4
* 1 152
+ 158 5
= 157 159
imp 160 77
all 161
imp 162 77
imp 163 77
imp 156 164
imp 165 77
v n9
= 7 167
imp 168 77
all 169
imp 170 77
v n8
* 172 172
* 173 5
* 172 17
+ 174 175
+ 176 1
* 115 87
= 177 178
imp 179 77
imp 171 180
imp 181 77
imp 182 77
all 183
imp 184 77
imp 185 77
all 186
imp 187 77
imp 188 77
imp 119 189
imp 190 77
imp 166 191
imp 150 192
all 193
all 194
imp 195 77
all 196
imp 197 77
imp 198 77
all 199
imp 200 77
imp 144 201
all 202
all 203
all 204
imp 205 205
+ 39 1
= 207 87
imp 208 77
all 209
imp 210 77
= 7 157
imp 212 77
all 213
imp 214 77
= 7 120
imp 216 77
all 217
imp 218 77
* 110 110
* 220 5
* 110 17
+ 221 222
+ 223 1
* 157 87
= 224 225
imp 226 77
imp 219 227
imp 228 77
imp 229 77
all 230
imp 231 77
imp 232 77
all 233
imp 234 77
imp 235 77
imp 215 236
imp 237 77
imp 238 77
all 239
imp 240 77
imp 211 241
all 242
all 243
all 244
imp 245 245
= 146 157
imp 247 77
all 248
imp 249 77
* 145 110
s 251
= 7 252
imp 253 77
all 254
imp 255 77
* 1 252
+ 257 5
= 120 258
imp 259 77
all 260
imp 261 77
imp 262 77
imp 256 263
imp 264 77
= 7 87
imp 266 77
all 267
imp 268 77
imp 265 269
imp 250 270
all 271
all 272
s 87
+ 274 1
= 275 17
imp 276 77
all 277
imp 278 77
* 274 120
s 280
= 7 281
imp 282 77
all 283
imp 284 77
* 1 281
+ 286 5
= 115 287
imp 288 77
all 289
imp 290 77
imp 291 77
imp 285 292
imp 293 77
* 145 120
s 295
= 7 296
imp 297 77
all 298
imp 299 77
* 1 296
+ 301 5
= 115 302
imp 303 77
all 304
imp 305 77
imp 306 77
imp 300 307
imp 308 77
imp 309 77
imp 294 310
imp 311 77
imp 312 77
imp 150 313
imp 314 77
imp 315 77
imp 279 316
imp 317 77
imp 318 77
all 319
imp 320 77
imp 321 77
all 322
imp 323 77
imp 324 77
all 325
imp 326 77
imp 109 327
imp 273 328
all 329
all 330
all 331
all 332
imp 333 333
s 120
= 146 335
imp 336 77
all 337
imp 338 77
= 7 172
imp 340 77
all 341
imp 342 77
* 115 115
* 344 5
* 115 17
+ 345 346
+ 347 1
* 120 87
= 348 349
imp 350 77
imp 343 351
imp 352 77
imp 353 77
all 354
imp 355 77
imp 356 77
all 357
imp 358 77
imp 359 77
imp 219 360
imp 361 77
imp 166 362
imp 339 363
all 364
all 365
imp 366 77
all 367
imp 368 77
imp 369 77
all 370
= 7 274
imp 372 77
all 373
imp 374 77
imp 375 241
all 376
= 348 126
imp 378 77
imp 343 379
imp 380 77
imp 381 77
all 382
imp 383 77
imp 384 77
all 385
imp 386 77
imp 387 77
imp 219 388
imp 389 77
imp 390 77
all 391
imp 392 77
imp 109 393
all 394
v n10
= 7 396
imp 397 77
all 398
imp 399 77
* 167 167
* 401 5
* 167 17
+ 402 403
+ 404 1
= 405 178
imp 406 77
imp 400 407
imp 408 77
imp 409 77
all 410
imp 411 77
imp 412 77
all 413
imp 414 77
imp 415 77
imp 343 416
imp 417 77
imp 166 418
imp 150 419
all 420
all 421
imp 422 77
all 423
imp 424 77
imp 425 77
all 426
imp 427 77
imp 395 428
all 429
hyp
mp 205 431 431
spec 204 5 432
spec 430 1 433
spec 202 6 434
= 207 157
imp 436 77
all 437
imp 438 77
imp 439 142
= 207 110
imp 441 77
all 442
imp 443 77
= 348 225
imp 445 77
imp 343 446
imp 447 77
imp 448 77
all 449
imp 450 77
imp 451 77
all 452
imp 453 77
imp 454 77
imp 219 455
imp 456 77
imp 457 77
all 458
imp 459 77
imp 444 460
all 461
mp 245 431 431
spec 244 17 463
spec 462 5 464
spec 440 1 465
mp 211 466 431
intro 467
gen 468
mp 377 435 469
s 115
+ 471 1
= 472 120
imp 473 77
all 474
imp 475 77
+ 335 1
s 396
= 477 478
imp 479 77
all 480
imp 481 77
= 146 396
imp 483 77
all 484
imp 485 77
* 401 87
* 167 157
+ 487 488
+ 489 5
* 172 120
= 490 491
* 401 17
+ 493 488
+ 494 1
* 172 110
= 495 496
imp 497 77
imp 492 498
imp 499 77
imp 500 77
imp 400 501
imp 502 77
imp 503 77
imp 486 504
imp 505 77
imp 506 77
imp 482 507
imp 508 77
imp 509 77
imp 476 510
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
imp 530 77
all 531
imp 532 77
v n11
s 534
= 477 535
imp 536 77
all 537
imp 538 77
= 146 534
imp 540 77
all 541
imp 542 77
= 7 534
imp 544 77
all 545
imp 546 77
* 396 396
* 548 87
* 396 157
+ 549 550
+ 551 5
* 167 120
= 552 553
* 548 17
+ 555 550
+ 556 1
* 167 110
= 557 558
imp 559 77
imp 554 560
imp 561 77
imp 562 77
imp 547 563
imp 564 77
imp 565 77
imp 543 566
imp 567 77
imp 568 77
imp 539 569
imp 570 77
imp 571 77
imp 476 572
imp 573 77
imp 574 77
all 575
imp 576 77
imp 577 77
all 578
imp 579 77
imp 580 77
all 581
imp 582 77
imp 583 77
all 584
imp 585 77
imp 586 77
all 587
imp 588 77
imp 589 77
all 590
imp 591 77
imp 592 77
all 593
imp 594 77
= 146 471
imp 596 77
all 597
imp 598 77
* 274 157
s 600
= 7 601
imp 602 77
all 603
imp 604 77
* 1 601
+ 606 5
= 110 607
imp 608 77
all 609
imp 610 77
imp 611 77
imp 605 612
imp 613 77
* 145 157
s 615
= 7 616
imp 617 77
all 618
imp 619 77
* 1 616
+ 621 5
= 110 622
imp 623 77
all 624
imp 625 77
imp 626 77
imp 620 627
imp 628 77
imp 629 77
imp 614 630
imp 631 77
imp 632 77
imp 599 633
imp 634 77
imp 635 77
imp 279 636
imp 637 77
imp 638 77
all 639
imp 640 77
imp 641 77
all 642
imp 643 77
imp 644 77
all 645
s 157
+ 647 1
= 648 647
imp 649 77
all 650
imp 651 77
imp 166 219
imp 339 653
all 654
all 655
imp 629 269
imp 599 657
all 658
all 659
s 110
= 7 661
imp 662 77
all 663
imp 664 77
s 172
= 146 666
imp 667 77
all 668
imp 669 77
* 274 110
s 671
= 7 672
imp 673 77
all 674
imp 675 77
* 1 672
+ 677 5
= 120 678
imp 679 77
all 680
imp 681 77
imp 682 77
imp 676 683
imp 684 77
imp 265 77
imp 685 686
imp 687 77
imp 688 77
imp 670 689
imp 690 77
imp 691 77
imp 279 692
imp 693 77
imp 694 77
all 695
imp 696 77
imp 697 77
all 698
imp 699 77
imp 700 77
all 701
imp 702 77
imp 665 703
imp 660 704
= 115 258
imp 706 77
all 707
imp 708 77
imp 709 77
imp 256 710
imp 711 77
imp 712 269
imp 250 713
all 714
all 715
= 172 287
imp 717 77
all 718
imp 719 77
imp 720 77
imp 285 721
imp 722 77
= 172 302
imp 724 77
all 725
imp 726 77
imp 727 77
imp 300 728
imp 729 77
imp 730 77
imp 723 731
imp 732 77
imp 733 77
imp 150 734
imp 735 77
imp 736 77
imp 279 737
imp 738 77
imp 739 77
all 740
imp 741 77
imp 742 77
all 743
imp 744 77
imp 745 77
all 746
imp 747 77
imp 109 748
imp 716 749
all 750
all 751
mp 333 431 431
spec 332 5 753
spec 752 1 754
spec 330 274 755
spec 705 87 756
= 275 471
imp 758 77
all 759
imp 760 77
* 115 157
= 177 762
imp 763 77
imp 171 764
imp 765 77
imp 766 77
all 767
imp 768 77
imp 769 77
all 770
imp 771 77
imp 772 77
imp 119 773
imp 774 77
imp 614 775
imp 761 776
* 172 87
= 405 778
imp 779 77
imp 400 780
imp 781 77
imp 782 77
all 783
imp 784 77
imp 785 77
all 786
imp 787 77
imp 788 77
imp 343 789
imp 790 77
imp 265 791
imp 670 792
all 793
spec 794 5 431
spec 777 1 795
mp 339 796 431
mp 166 797 431
mp 219 431 431
intro 799
intro 800
mp 361 798 801
intro 802
dne 803
intro 804
intro 805
gen 806
gen 807
mp 656 757 808
spec 80 274 431
mp 652 809 810
v n12
s 812
= 477 813
imp 814 77
all 815
imp 816 77
= 146 812
imp 818 77
all 819
imp 820 77
= 7 812
imp 822 77
all 823
imp 824 77
* 534 534
* 826 87
* 534 157
+ 827 828
+ 829 5
* 396 120
= 830 831
* 826 17
+ 833 828
+ 834 1
* 396 110
= 835 836
imp 837 77
imp 832 838
imp 839 77
imp 840 77
imp 825 841
imp 842 77
imp 843 77
imp 821 844
imp 845 77
imp 846 77
imp 817 847
imp 848 77
imp 849 77
imp 476 850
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
v n13
s 874
= 477 875
imp 876 77
all 877
imp 878 77
= 146 874
imp 880 77
all 881
imp 882 77
= 7 874
imp 884 77
all 885
imp 886 77
* 812 812
* 888 87
* 812 157
+ 889 890
+ 891 5
* 534 120
= 892 893
* 888 17
+ 895 890
+ 896 1
* 534 110
= 897 898
imp 899 77
imp 894 900
imp 901 77
imp 902 77
imp 887 903
imp 904 77
imp 905 77
imp 883 906
imp 907 77
imp 908 77
imp 879 909
imp 910 77
imp 911 77
imp 476 912
imp 913 77
imp 914 77
all 915
imp 916 77
imp 917 77
all 918
imp 919 77
imp 920 77
all 921
imp 922 77
imp 923 77
all 924
imp 925 77
imp 926 77
all 927
imp 928 77
imp 929 77
all 930
imp 931 77
imp 932 77
all 933
imp 934 77
v n14
s 936
= 477 937
imp 938 77
all 939
imp 940 77
= 146 936
imp 942 77
all 943
imp 944 77
= 7 936
imp 946 77
all 947
imp 948 77
* 874 874
* 950 87
* 874 157
+ 951 952
+ 953 5
* 812 120
= 954 955
* 950 17
+ 957 952
+ 958 1
* 812 110
= 959 960
imp 961 77
imp 956 962
imp 963 77
imp 964 77
imp 949 965
imp 966 77
imp 967 77
imp 945 968
imp 969 77
imp 970 77
imp 941 971
imp 972 77
imp 973 77
imp 476 974
imp 975 77
imp 976 77
all 977
imp 978 77
imp 979 77
all 980
imp 981 77
imp 982 77
all 983
imp 984 77
imp 985 77
all 986
imp 987 77
imp 988 77
all 989
imp 990 77
imp 991 77
all 992
imp 993 77
imp 994 77
all 995
imp 996 77
= 648 666
imp 998 77
all 999
imp 1000 77
* 647 110
s 1002
= 7 1003
imp 1004 77
all 1005
imp 1006 77
* 1 1003
+ 1008 5
= 120 1009
imp 1010 77
all 1011
imp 1012 77
imp 1013 77
imp 1007 1014
imp 1015 77
= 405 496
imp 1017 77
imp 400 1018
imp 1019 77
imp 1020 77
all 1021
imp 1022 77
imp 1023 77
all 1024
imp 1025 77
imp 1026 77
imp 343 1027
imp 1028 77
imp 1016 1029
imp 1001 1030
s 167
= 146 1032
imp 1033 77
all 1034
imp 1035 77
* 548 5
* 396 17
+ 1037 1038
+ 1039 1
* 167 87
= 1040 1041
imp 1042 77
imp 547 1043
imp 1044 77
imp 1045 77
all 1046
imp 1047 77
imp 1048 77
all 1049
imp 1050 77
imp 1051 77
imp 171 1052
imp 1053 77
imp 309 1054
imp 1036 1055
all 1056
spec 1057 17 431
spec 1031 1 1058
= 25 471
imp 1060 77
all 1061
imp 1062 77
= 648 87
imp 1064 77
all 1065
imp 1066 77
= 648 5
imp 1068 77
all 1069
imp 1070 77
imp 100 1071
imp 1067 1072
+ 661 1
= 1074 17
imp 1075 77
all 1076
imp 1077 77
= 1074 5
imp 1079 77
all 1080
imp 1081 77
imp 96 1082
imp 1078 1083
all 1084
spec 104 145 431
spec 1085 5 1086
spec 1073 335 1087
mp 279 1088 431
= 25 145
imp 1090 77
all 1091
imp 1092 77
= 88 274
imp 1094 77
all 1095
imp 1096 77
= 275 5
imp 1098 77
all 1099
imp 1100 77
imp 1101 100
imp 1097 1102
+ 157 1
= 1104 17
imp 1105 77
all 1106
imp 1107 77
= 1104 5
imp 1109 77
all 1110
imp 1111 77
imp 96 1112
imp 1108 1113
all 1114
spec 104 5 431
spec 1115 6 1116
spec 1103 335 1117
spec 85 5 431
mp 1093 1118 1119
mp 599 1120 431
mp 1063 1089 1121
mp 761 1059 1122
mp 614 1123 431
mp 772 431 431
intro 1125
intro 1126
mp 774 1124 1127
intro 1128
dne 1129
v n15
s 1131
= 477 1132
imp 1133 77
all 1134
imp 1135 77
= 146 1131
imp 1137 77
all 1138
imp 1139 77
= 7 1131
imp 1141 77
all 1142
imp 1143 77
* 936 936
* 1145 87
* 936 157
+ 1146 1147
+ 1148 5
* 874 120
= 1149 1150
* 1145 17
+ 1152 1147
+ 1153 1
* 874 110
= 1154 1155
imp 1156 77
imp 1151 1157
imp 1158 77
imp 1159 77
imp 1144 1160
imp 1161 77
imp 1162 77
imp 1140 1163
imp 1164 77
imp 1165 77
imp 1136 1166
imp 1167 77
imp 1168 77
imp 476 1169
imp 1170 77
imp 1171 77
all 1172
imp 1173 77
imp 1174 77
all 1175
imp 1176 77
imp 1177 77
all 1178
imp 1179 77
imp 1180 77
all 1181
imp 1182 77
imp 1183 77
all 1184
imp 1185 77
imp 1186 77
all 1187
imp 1188 77
imp 1189 77
all 1190
imp 1191 77
v n16
s 1193
= 477 1194
imp 1195 77
all 1196
imp 1197 77
= 146 1193
imp 1199 77
all 1200
imp 1201 77
= 7 1193
imp 1203 77
all 1204
imp 1205 77
* 1131 1131
* 1207 87
* 1131 157
+ 1208 1209
+ 1210 5
* 936 120
= 1211 1212
* 1207 17
+ 1214 1209
+ 1215 1
* 936 110
= 1216 1217
imp 1218 77
imp 1213 1219
imp 1220 77
imp 1221 77
imp 1206 1222
imp 1223 77
imp 1224 77
imp 1202 1225
imp 1226 77
imp 1227 77
imp 1198 1228
imp 1229 77
imp 1230 77
imp 476 1231
imp 1232 77
imp 1233 77
all 1234
imp 1235 77
imp 1236 77
all 1237
imp 1238 77
imp 1239 77
all 1240
imp 1241 77
imp 1242 77
all 1243
imp 1244 77
imp 1245 77
all 1246
imp 1247 77
imp 1248 77
all 1249
imp 1250 77
imp 1251 77
all 1252
imp 1253 77
+ 1037 550
+ 1255 1
= 1256 558
imp 1257 77
imp 547 1258
imp 1259 77
imp 1260 77
all 1261
imp 1262 77
imp 1263 77
all 1264
= 275 167
imp 1266 77
all 1267
imp 1268 77
imp 1265 77
imp 1270 77
imp 1269 1271
* 647 120
s 1273
= 275 1274
imp 1275 77
all 1276
imp 1277 77
* 1 1274
+ 1279 87
= 115 1280
imp 1281 77
all 1282
imp 1283 77
imp 1284 77
imp 1278 1285
imp 1286 77
= 648 1032
imp 1288 77
all 1289
imp 1290 77
= 1074 478
imp 1292 77
all 1293
imp 1294 77
* 661 115
s 1296
= 7 1297
imp 1298 77
all 1299
imp 1300 77
* 1 1297
+ 1302 5
= 172 1303
imp 1304 77
all 1305
imp 1306 77
imp 1307 77
imp 1301 1308
imp 1309 77
* 826 5
* 534 17
+ 1311 1312
+ 1313 1
= 1314 831
imp 1315 77
imp 825 1316
imp 1317 77
imp 1318 77
all 1319
imp 1320 77
imp 1321 77
all 1322
imp 1323 77
imp 1324 77
imp 400 1325
imp 1326 77
imp 1310 1327
imp 1295 1328
= 146 535
imp 1330 77
all 1331
imp 1332 77
* 145 172
s 1334
= 7 1335
imp 1336 77
all 1337
imp 1338 77
* 1 1335
+ 1340 5
= 167 1341
imp 1342 77
all 1343
imp 1344 77
imp 1345 77
imp 1339 1346
imp 1347 77
* 888 5
* 812 17
+ 1349 1350
+ 1351 1
* 534 87
= 1352 1353
imp 1354 77
imp 887 1355
imp 1356 77
imp 1357 77
all 1358
imp 1359 77
imp 1360 77
all 1361
imp 1362 77
imp 1363 77
imp 547 1364
imp 1365 77
imp 1348 1366
imp 1333 1367
all 1368
spec 1369 87 431
spec 1329 17 1370
mp 1291 1371 431
mp 1287 1372 431
mp 1270 431 431
intro 1374
intro 1375
mp 1272 1373 1376
intro 1377
dne 1378
v n17
s 1380
= 477 1381
imp 1382 77
all 1383
imp 1384 77
= 146 1380
imp 1386 77
all 1387
imp 1388 77
= 7 1380
imp 1390 77
all 1391
imp 1392 77
* 1193 1193
* 1394 87
* 1193 157
+ 1395 1396
+ 1397 5
* 1131 120
= 1398 1399
* 1394 17
+ 1401 1396
+ 1402 1
* 1131 110
= 1403 1404
imp 1405 77
imp 1400 1406
imp 1407 77
imp 1408 77
imp 1393 1409
imp 1410 77
imp 1411 77
imp 1389 1412
imp 1413 77
imp 1414 77
imp 1385 1415
imp 1416 77
imp 1417 77
imp 476 1418
imp 1419 77
imp 1420 77
all 1421
imp 1422 77
imp 1423 77
all 1424
imp 1425 77
imp 1426 77
all 1427
imp 1428 77
imp 1429 77
all 1430
imp 1431 77
imp 1432 77
all 1433
imp 1434 77
imp 1435 77
all 1436
imp 1437 77
imp 1438 77
all 1439
imp 1440 77
v n18
s 1442
= 477 1443
imp 1444 77
all 1445
imp 1446 77
= 146 1442
imp 1448 77
all 1449
imp 1450 77
= 7 1442
imp 1452 77
all 1453
imp 1454 77
* 1380 1380
* 1456 87
* 1380 157
+ 1457 1458
+ 1459 5
* 1193 120
= 1460 1461
* 1456 17
+ 1463 1458
+ 1464 1
* 1193 110
= 1465 1466
imp 1467 77
imp 1462 1468
imp 1469 77
imp 1470 77
imp 1455 1471
imp 1472 77
imp 1473 77
imp 1451 1474
imp 1475 77
imp 1476 77
imp 1447 1477
imp 1478 77
imp 1479 77
imp 476 1480
imp 1481 77
imp 1482 77
all 1483
imp 1484 77
imp 1485 77
all 1486
imp 1487 77
imp 1488 77
all 1489
imp 1490 77
imp 1491 77
all 1492
imp 1493 77
imp 1494 77
all 1495
imp 1496 77
imp 1497 77
all 1498
imp 1499 77
imp 1500 77
all 1501
imp 1502 77
+ 875 1
= 1504 120
imp 1505 77
all 1506
imp 1507 77
* 1131 812
= 1398 1509
imp 1510 1406
imp 1511 77
imp 1512 77
imp 1393 1513
imp 1514 77
imp 1515 77
imp 1389 1516
imp 1517 77
imp 1518 77
imp 1385 1519
imp 1520 77
imp 1521 77
imp 1508 1522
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
imp 1533 77
all 1534
imp 1535 77
imp 1536 77
all 1537
imp 1538 77
imp 1539 77
all 1540
imp 1541 77
spec 1501 120 431
+ 813 1
= 1544 534
imp 1545 77
all 1546
imp 1547 77
+ 535 1
= 1549 1194
imp 1550 77
all 1551
imp 1552 77
* 936 534
= 1211 1554
* 936 396
= 1216 1556
imp 1557 77
imp 1555 1558
imp 1559 77
imp 1560 77
imp 1206 1561
imp 1562 77
imp 1563 77
imp 1202 1564
imp 1565 77
imp 1566 77
imp 1553 1567
imp 1568 77
imp 1569 77
imp 1548 1570
imp 1571 77
imp 1572 77
all 1573
imp 1574 77
imp 1575 77
all 1576
imp 1577 77
imp 1578 77
all 1579
imp 1580 77
imp 1581 77
all 1582
imp 1583 77
imp 1584 77
all 1585
imp 1586 77
spec 1540 110 431
= 1549 396
imp 1589 77
all 1590
imp 1591 77
+ 478 1
= 1593 1132
imp 1594 77
all 1595
imp 1596 77
* 936 172
+ 1146 1598
+ 1599 5
* 874 396
= 1600 1601
+ 1152 1598
+ 1603 1
* 874 167
= 1604 1605
imp 1606 77
imp 1602 1607
imp 1608 77
imp 1609 77
imp 1144 1610
imp 1611 77
imp 1612 77
imp 1140 1613
imp 1614 77
imp 1615 77
imp 1597 1616
imp 1617 77
imp 1618 77
imp 1592 1619
imp 1620 77
imp 1621 77
all 1622
imp 1623 77
imp 1624 77
all 1625
imp 1626 77
imp 1627 77
all 1628
imp 1629 77
imp 1630 77
all 1631
imp 1632 77
spec 1585 157 431
= 1593 167
imp 1635 77
all 1636
imp 1637 77
+ 1032 1
= 1639 937
imp 1640 77
all 1641
imp 1642 77
* 950 120
* 874 115
+ 1644 1645
+ 1646 5
* 812 167
= 1647 1648
+ 957 1645
+ 1650 1
* 812 172
= 1651 1652
imp 1653 77
imp 1649 1654
imp 1655 77
imp 1656 77
imp 949 1657
imp 1658 77
imp 1659 77
imp 945 1660
imp 1661 77
imp 1662 77
imp 1643 1663
imp 1664 77
imp 1665 77
imp 1638 1666
imp 1667 77
imp 1668 77
all 1669
imp 1670 77
imp 1671 77
all 1672
imp 1673 77
imp 1674 77
all 1675
imp 1676 77
spec 1631 87 431
= 1639 172
imp 1679 77
all 1680
imp 1681 77
+ 666 1
= 1683 875
imp 1684 77
all 1685
imp 1686 77
* 888 110
+ 1688 955
+ 1689 5
* 534 172
= 1690 1691
+ 889 955
+ 1693 1
* 534 115
= 1694 1695
imp 1696 77
imp 1692 1697
imp 1698 77
imp 1699 77
imp 887 1700
imp 1701 77
imp 1702 77
imp 883 1703
imp 1704 77
imp 1705 77
imp 1687 1706
imp 1707 77
imp 1708 77
imp 1682 1709
imp 1710 77
imp 1711 77
all 1712
imp 1713 77
imp 1714 77
all 1715
imp 1716 77
spec 1675 5 431
= 1683 115
imp 1719 77
all 1720
imp 1721 77
= 472 813
imp 1723 77
all 1724
imp 1725 77
= 648 812
imp 1727 77
all 1728
imp 1729 77
* 826 157
+ 1731 898
+ 1732 87
* 396 115
= 1733 1734
+ 833 898
+ 1736 1
= 1737 831
imp 1738 77
imp 1735 1739
imp 1740 77
imp 1741 77
imp 825 1742
imp 1743 77
imp 1744 77
imp 1730 1745
imp 1746 77
imp 1747 77
imp 1726 1748
imp 1749 77
imp 1750 77
imp 1722 1751
imp 1752 77
imp 1753 77
all 1754
imp 1755 77
spec 1715 17 431
= 275 534
imp 1758 77
all 1759
imp 1760 77
+ 551 17
= 1762 553
imp 1763 1258
imp 1764 77
imp 1765 77
imp 547 1766
imp 1767 77
imp 1768 77
imp 1761 1769
imp 1770 77
imp 1771 77
imp 539 1772
imp 1773 77
imp 1774 77
imp 476 1775
imp 1776 77
spec 1754 1 431
mp 476 431 431
mp 539 431 431
mp 1761 431 431
mp 547 431 431
mp 1763 431 431
mp 1257 1783 431
intro 1784
mp 1765 1782 1785
intro 1786
mp 1768 1781 1787
intro 1788
mp 1771 1780 1789
intro 1790
mp 1774 1779 1791
intro 1792
mp 1777 1778 1793
intro 1794
mp 1756 1757 1795
intro 1796
mp 1717 1718 1797
intro 1798
mp 1677 1678 1799
intro 1800
mp 1633 1634 1801
intro 1802
mp 1587 1588 1803
intro 1804
mp 1542 1543 1805
intro 1806
intro 1807
mp 1257 431 431
intro 1809
intro 1810
mp 1259 431 1811
intro 1812
dne 1813
mp 1257 1808 1814
intro 1815
intro 1782
intro 1817
mp 1259 431 1818
intro 1819
dne 1820
mp 547 1816 1821
intro 1822
mp 1260 1823 431
mp 1503 431 1824
intro 1825
gen 1826
mp 1262 431 1827
intro 1828
dne 1829
mp 1441 431 1830
intro 1831
gen 1832
mp 1265 1379 1833
intro 1834
dne 1835
intro 1836
mp 763 431 431
intro 1838
intro 1839
mp 765 431 1840
intro 1841
dne 1842
mp 763 1837 1843
intro 1844
mp 171 431 431
intro 1846
intro 1847
mp 765 431 1848
intro 1849
dne 1850
mp 171 1845 1851
intro 1852
mp 766 1853 431
mp 1254 431 1854
intro 1855
gen 1856
mp 768 431 1857
intro 1858
dne 1859
mp 1192 431 1860
intro 1861
gen 1862
mp 771 1130 1863
intro 1864
dne 1865
intro 1866
mp 629 431 431
intro 1868
intro 1869
mp 631 431 1870
intro 1871
dne 1872
mp 629 1867 1873
intro 1874
mp 614 431 431
intro 1876
intro 1877
mp 631 431 1878
intro 1879
dne 1880
mp 614 1875 1881
intro 1882
mp 632 431 431
intro 1884
intro 1885
mp 634 431 1886
intro 1887
dne 1888
mp 632 1883 1889
intro 1890
mp 599 431 431
intro 1892
intro 1893
mp 634 431 1894
intro 1895
dne 1896
mp 599 1891 1897
intro 1898
mp 635 431 431
intro 1900
intro 1901
mp 637 431 1902
intro 1903
dne 1904
mp 635 1899 1905
intro 1906
mp 279 431 431
intro 1908
intro 1909
mp 637 431 1910
intro 1911
dne 1912
mp 279 1907 1913
intro 1914
mp 638 1915 431
mp 997 431 1916
intro 1917
gen 1918
mp 640 431 1919
intro 1920
dne 1921
mp 935 431 1922
intro 1923
gen 1924
mp 643 431 1925
intro 1926
dne 1927
mp 873 431 1928
intro 1929
gen 1930
mp 646 811 1931
intro 1932
dne 1933
mp 595 431 1934
intro 1935
gen 1936
mp 368 431 1937
intro 1938
dne 1939
mp 533 431 1940
intro 1941
gen 1942
mp 371 470 1943
intro 1944
dne 1945
intro 1946
gen 1947
gen 1948
intro 1949
intro 1950
intro 1951
intro 1952
intro 431
mp 334 1953 1954
intro 1955
mp 246 1956 1954
intro 1957
mp 206 1958 1954
intro 1959
+ 110 1
= 1961 87
imp 1962 77
all 1963
imp 1964 77
+ 157 8
= 1966 17
spec 1963 8 431
+ 110 18
= 1969 1
= 1 87
+ 157 5
= 1 1972
refl 88
law 1974
subst 1973 88 17 431 1975
refl 17
law 1977
subst 1971 17 88 1976 1978
= 1969 13
= 1 157
+ 110 17
= 1 1982
refl 1972
law 1984
subst 1983 1972 87 431 1985
refl 87
law 1987
subst 1981 87 1972 1986 1988
+ 5 157
+ 1 1990
+ 1972 1
+ 1982 5
= 1 1993
= 1993 1
+ 1990 1
+ 17 110
+ 1997 5
= 1998 1
+ 1 157
+ 5 2000
+ 87 8
+ 5 88
= 2002 2003
all 2004
spec 34 5 431
spec 2005 1 2006
spec 32 157 2007
+ 5 1104
+ 110 5
+ 17 2010
= 2011 25
+ 1 110
= 1961 2013
spec 15 157 431
spec 2014 1 2015
refl 2009
law 2017
subst 2012 1104 2000 2016 2018
+ 1997 1
+ 17 1961
= 2020 2021
+ 87 5
+ 2023 1
= 2024 2002
all 2025
spec 23 5 431
spec 2026 157 2027
spec 2022 1 2028
subst 1999 2009 2001 2019 2029
subst 1999 2001 1991 2008 2030
= 1993 13
spec 2014 5 2015
refl 1992
law 2034
subst 2032 1972 1990 2033 2035
subst 1995 1996 1991 2031 2036
subst 1994 1992 1991 2037 2035
+ 157 13
+ 5 17
+ 110 2040
= 2041 1
+ 1 1972
+ 5 1982
= 2044 8
refl 2043
law 2046
subst 2045 1972 1990 2033 2047
+ 110 8
+ 5 1961
= 2049 2050
+ 120 8
+ 120 1
+ 5 2053
= 2052 2054
all 2055
spec 34 157 431
spec 2056 1 2057
spec 2051 5 2058
subst 2042 2043 1991 2048 2059
= 1969 1961
+ 1 17
= 25 2062
spec 15 5 431
spec 2063 1 2064
refl 1966
law 2066
subst 2061 8 13 2065 2067
subst 1970 2039 1991 2060 2068
subst 1970 1991 1992 2038 2069
subst 1980 1972 87 1989 2070
subst 1970 88 17 1979 2071
mp 1967 1968 2072
intro 2073
mp 1965 431 2074
intro 2075
gen 2076
mp 91 431 2077
intro 2078
dne 2079
mp 1108 431 2080
intro 2081
gen 2082
mp 91 431 2083
intro 2084
dne 2085
intro 2086
intro 2087
gen 2088
gen 2089
gen 2090
mp 105 1960 2091
intro 2092
+ 1 39
s 1
= 2094 2095
spec 83 39 431
+ 5 39
= 2098 1
= 1 6
= 6 1
spec 15 1 431
spec 14 39 2102
= 1 2098
+ 1 0
s 2105
+ 5 0
s 2107
= 2108 2095
add0 1
law 2110
refl 2106
law 2112
subst 2109 2105 1 2111 2113
addS 1 0
law 2115
subst 2099 2106 2095 2114 2116
refl 2094
law 2118
subst 2104 2094 2095 2117 2119
subst 2101 2094 207 2103 2120
refl 2095
law 2122
subst 2100 2095 207 2121 2123
subst 2099 207 2095 2124 2103
mp 2096 2097 2125
intro 2126
gen 2127
mp 86 2093 2128
intro 2129
= 2105 1
spec 78 0 431
mp 2131 2132 2111
intro 2133
gen 2134
mp 81 2130 2135
intro 2136
* 57 2095
* 5 2095
* 17 2139
= 2138 2140
imp 72 2141
all 2142
* 47 0
* 1 0
* 5 2145
= 2144 2146
ind 72
* 57 0
= 2149 1
= 0 1
* 5 0
* 17 0
= 2153 58
= 1 2152
mul0 1
law 2156
refl 2145
law 2158
subst 2155 2145 0 2157 2159
refl 2152
law 2161
subst 2154 0 2145 2160 2162
= 1 2153
mul0 5
law 2165
subst 2164 2152 0 2166 2162
subst 2151 2152 2146 2163 2167
mul0 47
law 2169
subst 2150 0 2146 2168 2170
mp 2147 2148 2171
* 87 17
* 2173 6
= 2174 1
+ 70 57
* 2173 5
+ 2177 2173
= 2178 1
+ 71 57
* 87 57
+ 2181 2173
= 2182 1
+ 47 5
* 17 2184
+ 57 17
* 87 2186
* 87 1
= 2187 2188
* 17 6
= 1 2190
mulS 5 1
law 2192
refl 2139
law 2194
subst 2191 2139 2184 2193 2195
refl 2185
law 2197
subst 2189 2184 2139 2196 2198
= 1 2187
+ 57 1
* 87 2201
+ 2181 2188
= 2202 2203
* 157 8
* 157 5
* 157 1
+ 2206 2207
= 2205 2208
all 2209
spec 62 17 431
spec 2210 47 2211
spec 2204 5 2212
subst 2200 2185 2180 2213 2198
subst 2183 2185 2140 2199 2214
+ 1 2173
= 2178 2216
refl 2176
law 2218
subst 2217 70 71 431 2219
subst 2179 2180 2140 2215 2220
mulS 57 1
law 2222
subst 2175 2176 2140 2221 2223
intro 2224
gen 2225
mp 2143 2172 2226
gen 2227
gen 2228
mp 75 2137 2229
intro 2230
+ 87 17
* 2232 5
= 2233 1
* 1 18
* 5 2232
= 2236 1
* 1 17
+ 2238 52
* 5 87
* 5 17
+ 2240 2241
= 2242 1
+ 58 52
* 87 5
+ 2245 2241
+ 2245 1
= 2246 2247
spec 54 1 431
spec 53 5 2249
refl 2244
law 2251
subst 2248 52 47 2250 2252
+ 1 2241
= 2242 2254
spec 53 17 2249
refl 2239
law 2257
subst 2255 2238 58 2256 2258
subst 2243 2244 65 2253 2259
* 5 88
+ 2240 47
= 2261 2262
spec 62 1 431
spec 61 17 2264
spec 2263 5 2265
subst 2237 2239 65 2260 2266
* 2232 1
* 1 2232
= 2268 2269
spec 54 18 431
spec 2270 1 2271
subst 2234 2235 65 2267 2272
gen 2273
gen 2274
gen 2275
mp 69 2231 2276
intro 2277
+ 5 2095
* 17 2279
* 17 2095
+ 57 2281
= 2280 2282
imp 60 2283
all 2284
* 5 2105
+ 47 2152
= 2286 2287
ind 60
* 17 2107
= 2290 1
= 57 1
+ 47 0
+ 57 0
= 2294 2201
refl 2293
law 2296
subst 2295 0 2152 2167 2297
= 1 2294
add0 47
law 2300
subst 2299 2293 47 2301 2297
subst 2292 2293 2287 2298 2302
= 2290 58
refl 2286
law 2305
subst 2304 2105 1 2111 2306
subst 2291 47 2287 2303 2307
mp 2288 2289 2308
+ 17 6
* 87 2310
= 2311 1
* 17 9
s 18
* 87 2314
= 2315 1
+ 56 17
* 87 18
+ 2318 87
= 2319 1
+ 59 17
+ 2173 2245
+ 2322 87
= 2323 1
+ 58 17
+ 57 2325
+ 2245 87
+ 2173 2327
+ 2173 1
= 2328 2329
* 87 6
= 1 2331
mulS 17 1
law 2333
refl 2281
law 2335
subst 2332 2281 2325 2334 2336
refl 2326
law 2338
subst 2330 2325 2281 2337 2339
+ 2322 1
+ 2173 2247
= 2341 2342
+ 225 5
+ 2344 1
+ 225 8
= 2345 2346
all 2347
spec 23 57 431
spec 2348 58 2349
spec 2343 17 2350
subst 2324 2326 2282 2340 2351
+ 1 87
= 2319 2353
refl 2317
law 2355
subst 2354 56 59 431 2356
subst 2320 2321 2282 2352 2357
mulS 17 8
law 2359
subst 2316 2317 2282 2358 2360
= 2311 2188
addS 5 1
law 2363
refl 2280
law 2365
subst 2362 2279 9 2364 2366
subst 2312 2313 2282 2361 2367
intro 2368
gen 2369
mp 2285 2309 2370
gen 2371
gen 2372
mp 63 2278 2373
intro 2374
* 2095 5
= 2139 2376
imp 53 2377
all 2378
= 2145 36
ind 53
= 2152 1
* 0 5
= 1 2383
spec 37 1 431
refl 36
law 2386
subst 2384 36 0 2385 2387
subst 2382 0 36 2388 2157
mp 2380 2381 2389
= 2190 1
= 2186 1
+ 52 5
* 6 17
= 1 2394
spec 50 1 431
spec 49 5 2396
refl 2376
law 2398
subst 2395 2376 2393 2397 2399
= 2186 2062
refl 2184
law 2402
subst 2401 47 52 431 2403
subst 2392 2393 2376 2400 2404
subst 2391 2184 2376 2405 2193
intro 2406
gen 2407
mp 2379 2390 2408
gen 2409
mp 55 2375 2410
intro 2411
* 6 2095
+ 2139 2095
= 2413 2414
imp 49 2415
all 2416
* 2095 0
+ 2145 0
= 2418 2419
ind 49
* 6 0
= 2422 1
+ 2152 0
= 1 2424
add0 2145
law 2426
refl 2419
law 2428
subst 2425 2419 2145 2427 2429
subst 2151 2145 2419 2430 2160
mul0 2095
law 2432
subst 2423 0 2419 2431 2433
mp 2420 2421 2434
* 145 6
= 2436 1
+ 46 6
* 145 5
+ 2439 145
= 2440 1
+ 48 6
+ 57 5
+ 2443 145
= 2444 1
+ 48 5
s 2446
+ 2443 17
s 2448
= 2449 1
+ 2184 1
s 2451
+ 2186 5
s 2453
= 2454 1
+ 2184 2095
+ 2186 6
+ 1 6
= 2457 2458
refl 2456
law 2460
subst 2459 2184 2139 2196 2461
= 1 2457
addS 2184 1
law 2464
subst 2463 2456 2452 2465 2461
subst 2455 2456 2414 2462 2466
= 2449 2095
+ 2443 1
+ 2201 5
= 2469 2470
+ 2173 5
+ 2472 1
+ 2329 5
= 2473 2474
all 2475
spec 29 47 431
spec 2476 1 2477
spec 2471 5 2478
refl 2447
law 2480
subst 2468 2446 2451 2479 2481
subst 2450 2452 2414 2467 2482
addS 48 5
law 2484
subst 2445 2447 2414 2483 2485
+ 1 145
= 2440 2487
refl 2438
law 2489
subst 2488 46 48 431 2490
subst 2441 2442 2414 2486 2491
mulS 6 1
law 2493
subst 2437 2438 2414 2492 2494
intro 2495
gen 2496
mp 2417 2435 2497
gen 2498
mp 51 2412 2499
intro 2500
* 39 2095
= 2502 2095
imp 44 2503
all 2504
* 39 0
= 2506 0
ind 44
mul0 39
law 2509
mp 2507 2508 2510
* 39 6
= 2512 1
+ 43 39
* 39 5
+ 2515 39
= 2516 1
+ 43 0
s 2518
+ 2515 0
s 2520
= 2521 1
s 43
s 2515
= 2524 2095
refl 2523
law 2526
subst 2525 43 1 431 2527
= 2521 2095
add0 43
law 2530
refl 2519
law 2532
subst 2529 2518 43 2531 2533
subst 2522 2523 2095 2528 2534
addS 43 0
law 2536
subst 2517 2519 2095 2535 2537
mulS 39 1
law 2539
subst 2513 2514 2095 2538 2540
intro 2541
gen 2542
mp 2505 2511 2543
mp 45 2501 2544
intro 2545
* 5 39
= 2547 1
+ 2145 1
+ 2152 5
= 2550 1
spec 3 1 431
= 2550 13
refl 2549
law 2554
subst 2553 2145 0 2157 2555
subst 2551 2 1 2552 2556
mulS 1 0
law 2558
subst 2548 2549 1 2557 2559
gen 2560
mp 42 2546 2561
intro 2562
* 0 2095
= 2564 0
imp 37 2565
all 2566
* 0 0
= 2568 0
ind 37
mul0 0
law 2571
mp 2569 2570 2572
* 0 6
= 2574 1
+ 36 0
+ 2383 0
= 2577 1
add0 36
law 2579
subst 2578 36 0 431 2580
mulS 0 1
law 2582
subst 2575 2576 0 2581 2583
intro 2584
gen 2585
mp 2567 2573 2586
mp 38 2563 2587
intro 2588
+ 87 18
= 2590 1
+ 2232 5
= 2592 1
+ 2040 1
+ 17 87
+ 2595 1
+ 17 88
= 2596 2597
spec 2026 17 2027
spec 2598 1 2599
= 2592 13
= 88 2353
spec 15 17 431
spec 2602 5 2603
refl 19
law 2605
subst 2601 18 2040 2604 2606
subst 2593 2594 31 2600 2607
= 1 2592
+ 2232 1
+ 87 25
= 2610 2611
= 1992 1966
all 2613
spec 23 17 431
spec 2614 5 2615
spec 2612 1 2616
subst 2609 19 20 2617 2606
subst 2591 19 31 2608 2618
gen 2619
gen 2620
gen 2621
mp 35 2589 2622
intro 2623
+ 17 13
+ 2023 17
= 1 2626
spec 2614 1 2615
spec 2025 5 2628
refl 26
law 2630
subst 2627 26 2625 2629 2631
= 2590 88
refl 20
law 2634
subst 2633 8 13 2065 2635
subst 2591 2625 26 2632 2636
subst 2593 20 26 2637 2617
gen 2638
gen 2639
gen 2640
mp 30 2624 2641
intro 2642
+ 18 2095
+ 17 2279
= 2644 2645
imp 21 2646
all 2647
+ 8 0
+ 5 2105
= 2649 2650
ind 21
+ 18 0
= 2653 1
= 18 25
= 1 2107
refl 2105
law 2657
subst 2656 2105 1 2111 2658
refl 8
law 2660
subst 2655 1 2105 2659 2661
add0 8
law 2663
subst 2654 8 2650 2662 2664
mp 2651 2652 2665
+ 2232 6
= 2667 1
s 19
s 2592
= 2670 1
s 20
s 2590
= 2673 1
+ 17 9
+ 87 2314
= 2676 88
= 1 2310
refl 2279
law 2679
subst 2678 2279 9 2364 2680
refl 2675
law 2682
subst 2677 9 2279 2681 2683
= 1 2676
addS 17 8
law 2686
subst 2685 2675 2672 2687 2683
subst 2674 2675 2645 2684 2688
= 2670 2095
refl 2669
law 2691
subst 2690 19 20 431 2692
subst 2671 2672 2645 2689 2693
addS 18 1
law 2695
subst 2668 2669 2645 2694 2696
intro 2697
gen 2698
mp 2648 2666 2699
gen 2700
gen 2701
mp 24 2643 2702
intro 2703
+ 2095 5
= 2279 2705
imp 14 2706
all 2707
= 2105 2
ind 14
= 2107 1
+ 0 5
= 1 2712
refl 2
law 2714
subst 2713 2 1 2552 2715
subst 2711 1 2 2716 2111
mp 2709 2710 2717
= 2310 1
= 2314 1
s 13
+ 6 17
= 1 2722
spec 11 1 431
spec 10 5 2724
refl 2705
law 2726
subst 2723 2705 2721 2725 2727
= 2314 2095
refl 9
law 2730
subst 2729 8 13 431 2731
subst 2720 2721 2705 2728 2732
subst 2719 9 2705 2733 2364
intro 2734
gen 2735
mp 2708 2718 2736
gen 2737
mp 16 2704 2738
intro 2739
+ 6 2095
s 2279
= 2741 2742
imp 10 2743
all 2744
+ 2095 0
= 2746 2106
ind 10
+ 6 0
= 2749 1
= 6 2095
subst 2751 1 2105 2659 2123
add0 2095
law 2753
subst 2750 2095 2106 2752 2754
mp 2747 2748 2755
+ 145 6
= 2757 1
s 7
+ 145 5
s 2760
= 2761 1
s 9
s 2314
= 2764 2095
refl 2763
law 2766
subst 2765 9 2279 2681 2767
= 2761 2095
refl 2759
law 2770
subst 2769 7 9 431 2771
subst 2762 2763 2742 2768 2772
addS 6 1
law 2774
subst 2758 2759 2742 2773 2775
intro 2776
gen 2777
mp 2745 2756 2778
gen 2779
mp 12 2740 2780
intro 2781
+ 0 2095
= 2783 2095
imp 3 2784
all 2785
+ 0 0
= 2787 0
ind 3
add0 0
law 2790
mp 2788 2789 2791
+ 0 6
= 2793 1
s 2
s 2712
= 2796 2095
refl 2795
law 2798
subst 2797 2 1 431 2799
addS 0 1
law 2801
subst 2794 2795 2095 2800 2802
intro 2803
gen 2804
mp 2786 2792 2805
mp 4 2782 2806"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False))))) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n5) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → ((((((n0 * n0) * n4) + (n0 * n3)) + n5) = (n1 * n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → ((((((n0 * n0) * n5) + (n0 * n4)) + n6) = (n1 * n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n0) → False)) → False) → ((((((n0 * n0) * n7) + (n0 * n6)) + n8) = (n1 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False))))) → (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ n0)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n0) → False)) → False) → ((((((((n0 * n0) * n5) + (n0 * n4)) + n7) = (n1 * n2)) → ((((((n0 * n0) * n6) + (n0 * n4)) + n8) = (n1 * n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)))))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n5)) ∧ ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (((((n0 * n0) * n4) + (n0 * n3)) + n5) = (n1 * n2))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) ∧ (((((n0 * n0) * n5) + (n0 * n4)) + n6) = (n1 * n3))))))))) → (∃ n3 : Nat, (∃ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n0)) ∧ (((((n0 * n0) * n7) + (n0 * n6)) + n8) = (n1 * n5)))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n2) + n9) = n3)) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ n0))) ∧ ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) ∧ ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n0)) ∧ ((((((n0 * n0) * n5) + (n0 * n4)) + n7) = (n1 * n2)) ∧ (((((n0 * n0) * n6) + (n0 * n4)) + n8) = (n1 * n3)))))))))))))))))))) :=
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
