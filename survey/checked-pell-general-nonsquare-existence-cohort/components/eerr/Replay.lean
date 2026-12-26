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
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
+ 10 2
v n1
= 11 12
imp 13 6
all 14
imp 15 6
s 1
v n4
* 4 4
* 18 19
* 20 10
* 21 4
* 17 22
+ 23 19
* 17 20
+ 25 1
* 10 10
* 26 27
+ 24 28
+ 29 2
* 17 18
* 31 12
* 32 4
+ 31 1
* 12 12
* 34 35
+ 1 36
+ 33 37
* 19 38
= 30 39
imp 40 6
all 41
imp 42 6
imp 16 43
imp 9 44
all 45
all 46
all 47
all 48"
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
= 5 1
= 25 5
imp 83 77
all 84
imp 85 77
imp 82 86
all 87
all 88
v n3
+ 90 1
= 91 17
imp 92 77
all 93
imp 94 77
= 91 5
imp 96 77
all 97
imp 98 77
imp 86 99
imp 95 100
all 101
all 102
all 103
v n4
+ 105 1
= 106 90
imp 107 77
all 108
imp 109 77
+ 105 17
+ 111 1
+ 90 5
= 112 113
imp 114 77
all 115
imp 116 77
imp 86 117
imp 110 118
all 119
all 120
all 121
all 122
* 105 17
+ 124 1
* 90 5
= 125 126
imp 127 77
all 128
imp 129 77
imp 86 130
imp 110 131
all 132
all 133
all 134
all 135
+ 39 1
= 137 17
imp 138 77
all 139
imp 140 77
= 137 5
imp 142 77
all 143
imp 144 77
= 137 57
imp 146 77
all 147
imp 148 77
imp 145 149
imp 141 150
all 151
all 152
s 39
* 90 90
* 105 155
* 156 17
* 157 90
* 154 158
+ 159 155
* 154 156
+ 161 39
* 17 17
* 162 163
+ 160 164
+ 165 1
* 154 105
* 167 5
* 168 90
+ 167 39
* 5 5
* 170 171
+ 39 172
+ 169 173
* 155 174
= 166 175
imp 176 77
all 177
imp 178 77
= 166 165
imp 180 77
all 181
imp 182 77
v n5
* 105 105
* 184 185
* 186 90
* 187 105
* 154 188
+ 189 185
* 154 186
+ 191 39
* 192 155
+ 190 193
+ 194 1
= 195 194
imp 196 77
all 197
imp 198 77
= 195 5
imp 200 77
all 201
imp 202 77
imp 203 203
imp 199 204
* 154 90
* 206 1
* 207 17
+ 206 39
* 1 1
* 209 210
+ 39 211
+ 208 212
* 163 213
v n6
* 184 184
* 215 216
* 217 105
* 218 184
* 154 219
+ 220 216
* 154 217
+ 222 39
* 223 185
+ 221 224
+ 225 1
= 226 17
imp 227 77
all 228
imp 229 77
= 226 5
imp 231 77
all 232
imp 233 77
imp 86 234
imp 230 235
all 236
* 90 163
* 238 5
* 239 17
* 154 240
+ 241 163
* 154 238
+ 243 39
* 244 171
+ 242 245
hyp
spec 103 246 247
spec 237 246 248
spec 205 214 249
= 246 246
= 165 1
imp 252 203
spec 88 246 247
spec 253 246 254
refl 246
law 256
mp 251 255 257
mp 183 250 258
* 155 169
+ 260 155
* 155 172
+ 261 262
+ 263 1
= 264 175
imp 265 77
all 266
imp 267 77
= 166 263
imp 269 77
all 270
imp 271 77
* 154 184
* 273 17
* 274 105
* 185 275
+ 276 185
+ 273 39
* 278 163
* 185 279
+ 277 280
= 195 281
imp 282 77
all 283
imp 284 77
+ 281 1
= 286 5
imp 287 77
all 288
imp 289 77
imp 290 203
imp 285 291
* 163 208
+ 293 163
* 163 211
+ 294 295
spec 237 296 248
spec 292 214 297
+ 164 1
= 299 262
imp 300 77
all 301
imp 302 77
+ 160 1
= 304 261
imp 305 77
all 306
imp 307 77
+ 190 1
= 309 277
imp 310 77
all 311
imp 312 77
+ 193 1
= 314 5
imp 315 77
all 316
imp 317 77
+ 277 5
= 195 319
imp 320 77
all 321
imp 322 77
imp 318 323
imp 313 324
+ 221 1
* 154 215
* 327 90
* 328 184
* 216 329
+ 330 216
= 326 331
imp 332 77
all 333
imp 334 77
+ 221 17
+ 336 1
+ 331 5
= 337 338
imp 339 77
all 340
imp 341 77
imp 86 342
imp 335 343
all 344
v n7
* 215 215
* 346 347
* 348 184
* 349 215
* 154 350
+ 351 347
+ 352 1
= 353 90
imp 354 77
all 355
imp 356 77
+ 352 17
+ 358 1
= 359 113
imp 360 77
all 361
imp 362 77
imp 86 363
imp 357 364
all 365
all 366
spec 122 242 247
spec 367 294 368
spec 345 245 369
spec 325 295 370
+ 155 1
= 372 155
imp 373 77
all 374
imp 375 77
+ 159 1
= 377 260
imp 378 77
all 379
imp 380 77
+ 189 1
= 382 276
imp 383 77
all 384
imp 385 77
+ 185 1
= 387 5
imp 388 77
all 389
imp 390 77
+ 276 5
= 309 392
imp 393 77
all 394
imp 395 77
imp 391 396
imp 386 397
+ 220 1
= 399 330
imp 400 77
all 401
imp 402 77
+ 220 17
+ 404 1
+ 330 5
= 405 406
imp 407 77
all 408
imp 409 77
imp 86 410
imp 403 411
all 412
+ 351 1
= 414 90
imp 415 77
all 416
imp 417 77
+ 351 17
+ 419 1
= 420 113
imp 421 77
all 422
imp 423 77
imp 86 424
imp 418 425
all 426
all 427
spec 122 241 247
spec 428 293 429
spec 413 163 430
spec 398 163 431
* 156 90
* 154 433
* 17 434
+ 435 1
= 436 260
imp 437 77
all 438
imp 439 77
= 377 435
imp 441 77
all 442
imp 443 77
* 186 105
* 154 445
* 90 446
= 382 447
imp 448 77
all 449
imp 450 77
+ 447 1
= 452 5
imp 453 77
all 454
imp 455 77
= 382 5
imp 457 77
all 458
imp 459 77
imp 456 460
imp 451 461
= 399 17
imp 463 77
all 464
imp 465 77
= 399 5
imp 467 77
all 468
imp 469 77
imp 86 470
imp 466 471
all 472
* 238 17
* 154 474
* 5 475
spec 103 241 247
spec 473 476 477
spec 462 293 478
= 241 476
= 159 1
imp 481 460
spec 88 241 247
spec 482 476 483
* 17 90
* 17 485
* 17 486
* 5 487
+ 488 488
= 1 435
= 435 1
+ 487 487
* 5 492
* 90 105
* 90 494
* 90 495
+ 496 1
* 17 497
* 17 496
+ 499 58
= 498 500
* 90 8
* 90 1
+ 126 503
= 502 504
all 505
spec 62 5 247
spec 506 487 507
spec 501 487 508
= 435 58
= 434 1
+ 39 39
* 512 487
* 512 496
= 514 1
* 39 487
+ 516 516
* 39 496
+ 518 518
= 519 1
+ 487 516
+ 496 518
= 522 497
spec 44 487 247
refl 521
law 525
subst 523 516 487 524 526
+ 1 518
= 519 528
refl 517
law 530
subst 529 516 487 524 531
subst 520 521 492 527 532
* 512 1
+ 43 43
= 534 535
+ 39 5
* 537 1
+ 43 47
= 538 539
all 540
spec 68 39 247
spec 541 39 542
spec 536 487 543
subst 515 517 492 533 544
* 512 474
* 512 433
= 547 534
= 433 1
* 486 17
* 495 90
= 551 1
* 485 17
* 17 553
* 494 90
* 90 555
= 556 503
= 555 1
* 90 17
* 17 559
* 105 90
* 90 561
= 562 503
* 105 1
* 1 105
= 564 565
spec 54 90 247
spec 566 17 567
refl 560
law 569
subst 563 559 485 568 570
* 494 1
* 90 564
= 572 573
* 105 5
* 575 1
* 105 47
= 576 577
all 578
spec 74 17 247
spec 579 90 580
spec 574 17 581
subst 558 560 486 571 582
refl 554
law 584
subst 557 553 486 583 585
* 495 1
* 90 572
= 587 588
spec 579 485 580
spec 589 17 590
subst 552 554 487 586 591
* 1 90
= 433 593
= 156 1
* 559 17
* 561 90
= 597 593
refl 596
law 599
subst 598 559 485 568 600
= 1 597
* 561 1
* 105 503
= 603 604
* 184 5
* 606 1
* 184 47
= 607 608
all 609
spec 74 90 247
spec 610 17 611
spec 605 17 612
subst 602 596 238 613 600
subst 595 596 553 601 614
subst 595 553 560 582 615
subst 595 560 486 571 616
refl 474
law 618
subst 594 238 486 617 619
subst 549 550 487 592 620
refl 546
law 622
subst 548 474 487 621 623
* 1 433
= 434 625
= 1 512
= 512 1
+ 39 0
s 629
s 1
= 630 631
add0 39
law 633
refl 630
law 635
subst 632 629 39 634 636
addS 39 0
law 638
subst 628 630 154 637 639
refl 512
law 641
subst 627 512 154 640 642
refl 475
law 644
subst 626 154 512 643 645
subst 511 546 513 624 646
subst 511 513 492 545 647
refl 476
law 649
subst 510 475 492 648 650
subst 491 493 489 509 651
subst 490 476 489 652 650
* 512 488
* 512 499
= 655 1
* 39 488
+ 657 657
* 39 499
+ 659 659
= 660 1
+ 488 657
+ 499 659
+ 499 1
= 663 664
spec 44 488 247
refl 662
law 667
subst 665 657 488 666 668
+ 1 659
= 660 670
refl 658
law 672
subst 671 657 488 666 673
subst 661 662 489 669 674
spec 536 488 543
subst 656 658 489 675 676
* 512 240
* 512 158
= 679 534
= 158 1
* 5 486
* 682 17
* 17 495
* 684 90
= 685 1
* 5 550
* 17 551
= 688 58
refl 687
law 690
subst 689 550 487 592 691
* 684 1
* 17 587
= 693 694
* 126 1
* 90 47
= 696 697
all 698
spec 74 5 247
spec 699 486 700
spec 695 17 701
subst 686 687 488 692 702
= 158 593
= 157 1
* 486 5
* 495 17
= 707 1
* 5 485
* 17 709
* 17 494
* 90 711
= 712 1
* 5 17
* 714 485
* 485 1
* 17 503
= 716 717
spec 699 17 700
spec 718 485 719
* 57 485
* 559 494
* 1 494
= 722 723
= 503 593
spec 54 17 247
spec 725 5 726
refl 721
law 728
subst 724 57 714 727 729
= 1 722
* 559 1
* 90 58
= 732 733
spec 579 5 580
spec 734 485 735
subst 731 721 710 736 729
subst 713 721 715 730 737
subst 713 715 682 720 738
* 485 5
* 17 740
* 494 17
* 90 742
= 743 503
= 742 1
* 5 90
* 17 746
* 17 105
* 90 748
= 749 1
* 714 90
spec 718 90 719
* 57 90
* 559 105
= 754 565
refl 753
law 756
subst 755 57 714 727 757
= 1 754
spec 734 90 735
subst 759 753 747 760 757
subst 750 753 751 758 761
subst 750 751 709 752 762
* 17 126
* 90 124
= 765 503
spec 566 5 567
refl 764
law 768
subst 766 126 746 767 769
spec 574 5 581
subst 745 764 747 770 771
subst 745 747 709 763 772
refl 741
law 774
subst 744 740 709 773 775
spec 589 5 590
subst 708 741 710 776 777
subst 708 710 682 739 778
* 1 17
= 157 780
refl 239
law 782
subst 781 238 486 617 783
subst 705 706 682 779 784
refl 240
law 786
subst 704 239 682 785 787
subst 681 683 488 703 788
refl 678
law 790
subst 680 240 488 789 791
* 1 158
= 159 793
refl 241
law 795
subst 794 154 512 643 796
subst 481 678 654 792 797
subst 481 654 489 677 798
subst 481 489 476 653 799
mp 480 484 800
mp 444 479 801
* 5 434
+ 803 1
= 804 260
imp 805 77
all 806
imp 807 77
= 436 803
imp 809 77
all 810
imp 811 77
* 17 446
= 452 813
imp 814 77
all 815
imp 816 77
+ 813 1
= 818 5
imp 819 77
all 820
imp 821 77
imp 822 456
imp 817 823
* 217 184
* 154 825
* 105 826
+ 827 1
= 828 17
imp 829 77
all 830
imp 831 77
= 828 5
imp 833 77
all 834
imp 835 77
imp 86 836
imp 832 837
all 838
* 1 475
spec 103 476 247
spec 839 840 841
spec 824 293 842
+ 434 1
= 844 434
imp 845 77
all 846
imp 847 77
+ 446 1
= 849 5
imp 850 77
all 851
imp 852 77
= 452 57
imp 854 77
all 855
imp 856 77
imp 853 857
imp 95 858
+ 184 1
= 860 90
imp 861 77
all 862
imp 863 77
* 184 17
+ 865 1
= 866 126
imp 867 77
all 868
imp 869 77
imp 86 870
imp 864 871
all 872
all 873
spec 135 5 247
spec 874 1 875
spec 133 475 876
spec 859 475 877
mp 86 878 247
spec 80 475 247
mp 848 879 880
mp 812 843 881
= 840 293
= 803 1
imp 884 822
spec 88 840 247
spec 885 293 886
* 1 487
+ 888 888
= 1 260
= 260 1
* 1 485
+ 892 892
* 163 893
* 5 494
+ 895 895
* 155 896
= 897 1
* 163 892
+ 899 899
* 155 895
+ 901 901
= 902 1
+ 888 899
* 5 496
+ 905 901
+ 905 1
= 906 907
= 901 1
* 1 486
* 17 910
* 5 495
* 90 912
= 913 1
* 780 486
* 746 1
* 5 503
= 916 917
spec 74 1 247
spec 73 17 919
spec 918 486 920
* 58 486
* 126 495
* 1 495
= 923 924
spec 725 1 726
refl 922
law 927
subst 925 58 780 926 928
= 1 923
spec 579 1 580
spec 698 486 931
subst 930 922 911 932 928
subst 914 922 915 929 933
subst 914 915 888 921 934
* 17 892
* 17 936
* 90 895
* 90 938
= 939 503
= 938 1
* 780 485
spec 918 485 920
* 58 485
* 126 494
= 945 723
refl 944
law 947
subst 946 58 780 926 948
= 1 945
spec 698 485 931
subst 950 944 936 951 948
subst 941 944 942 949 952
subst 941 942 910 943 953
refl 937
law 955
subst 940 936 910 954 956
* 155 1
* 90 503
= 958 959
spec 579 17 580
spec 960 892 961
subst 909 937 911 957 962
subst 909 911 888 935 963
refl 904
law 965
subst 908 899 888 964 966
+ 1 901
= 902 968
refl 900
law 970
subst 969 899 888 964 971
subst 903 904 889 967 972
+ 895 1
* 155 974
+ 901 958
= 975 976
* 185 8
* 185 5
* 185 1
+ 979 980
= 978 981
all 982
spec 62 163 247
spec 983 892 984
spec 977 892 985
subst 898 900 889 973 986
= 260 958
= 169 1
+ 593 593
* 990 17
* 5 105
+ 992 992
* 993 90
= 994 1
* 593 17
+ 996 996
* 992 90
+ 998 998
= 999 1
+ 892 996
+ 895 998
= 1002 974
= 998 1
* 1 559
* 5 561
= 1006 47
refl 1005
law 1008
subst 1007 559 485 568 1009
* 992 1
* 5 564
= 1011 1012
spec 73 90 919
spec 1013 17 1014
subst 1004 1005 892 1010 1015
refl 1001
law 1017
subst 1003 996 892 1016 1018
+ 1 998
= 999 1020
refl 997
law 1022
subst 1021 996 892 1016 1023
subst 1000 1001 893 1019 1024
* 993 1
+ 1011 1011
= 1026 1027
* 17 184
+ 1029 5
* 1030 1
* 1029 1
+ 1032 47
= 1031 1033
all 1034
spec 68 593 247
spec 1035 593 1036
spec 1028 17 1037
subst 995 997 893 1025 1038
= 169 593
= 168 1
+ 90 90
* 1042 1
+ 105 105
* 1044 5
= 1045 1
+ 503 503
+ 575 575
= 1048 1
+ 593 503
+ 992 575
+ 992 1
= 1051 1052
spec 566 1 567
refl 1050
law 1055
subst 1053 503 593 1054 1056
+ 1 575
= 1048 1058
refl 1047
law 1060
subst 1059 503 593 1054 1061
subst 1049 1050 990 1057 1062
* 1044 1
+ 564 564
= 1064 1065
+ 184 5
* 1067 1
* 184 1
+ 1069 47
= 1068 1070
all 1071
spec 68 90 247
spec 1072 90 1073
spec 1066 1 1074
subst 1046 1047 990 1063 1075
= 168 52
= 167 1
* 512 90
* 512 105
= 1080 1
* 39 90
+ 1082 1082
* 39 105
+ 1084 1084
= 1085 1
+ 90 1082
+ 105 1084
= 1088 106
spec 44 90 247
refl 1087
law 1091
subst 1089 1082 90 1090 1092
+ 1 1084
= 1085 1094
refl 1083
law 1096
subst 1095 1082 90 1090 1097
subst 1086 1087 1042 1093 1098
spec 536 90 543
subst 1081 1083 1042 1099 1100
= 167 565
refl 206
law 1103
subst 1102 154 512 643 1104
subst 1078 1079 1042 1101 1105
refl 207
law 1107
subst 1077 206 1042 1106 1108
subst 1041 1043 990 1076 1109
refl 208
law 1111
subst 1040 207 990 1110 1112
subst 989 991 893 1039 1113
refl 293
law 1115
subst 988 208 893 1114 1116
subst 891 894 889 987 1117
subst 890 293 889 1118 1116
* 1 492
* 5 497
+ 905 47
= 1121 1122
spec 62 1 247
spec 61 487 1124
spec 1123 487 1125
= 803 47
refl 840
law 1128
subst 1127 475 492 648 1129
subst 884 1120 889 1126 1130
subst 884 889 293 1119 1131
mp 883 887 1132
mp 808 882 1133
mp 440 802 1134
mp 381 432 1135
spec 80 163 247
mp 376 1136 1137
mp 308 371 1138
= 299 164
imp 1140 77
all 1141
imp 1142 77
= 314 193
imp 1144 77
all 1145
imp 1146 77
imp 318 318
imp 1147 1148
+ 224 1
= 1150 17
imp 1151 77
all 1152
imp 1153 77
= 1150 5
imp 1155 77
all 1156
imp 1157 77
imp 86 1158
imp 1154 1159
all 1160
spec 103 245 247
spec 1161 245 1162
spec 1149 295 1163
= 245 245
= 164 1
imp 1166 318
spec 88 245 247
spec 1167 245 1168
refl 245
law 1170
mp 1165 1169 1171
mp 1143 1164 1172
* 155 170
* 1174 171
+ 1175 1
= 1176 262
imp 1177 77
all 1178
imp 1179 77
= 299 1175
imp 1181 77
all 1182
imp 1183 77
* 185 278
* 1185 163
= 314 1186
imp 1187 77
all 1188
imp 1189 77
+ 1186 1
= 1191 5
imp 1192 77
all 1193
imp 1194 77
imp 1195 318
imp 1190 1196
* 163 209
* 1198 210
spec 1161 1199 1162
spec 1197 295 1200
+ 163 1
= 1202 171
imp 1203 77
all 1204
imp 1205 77
+ 162 1
= 1207 1174
imp 1208 77
all 1209
imp 1210 77
+ 192 1
= 1212 1185
imp 1213 77
all 1214
imp 1215 77
= 372 5
imp 1217 77
all 1218
imp 1219 77
* 1185 5
= 314 1221
imp 1222 77
all 1223
imp 1224 77
imp 1220 1225
imp 1216 1226
+ 223 1
+ 327 39
* 216 1229
= 1228 1230
imp 1231 77
all 1232
imp 1233 77
* 223 17
+ 1235 1
* 1230 5
= 1236 1237
imp 1238 77
all 1239
imp 1240 77
imp 86 1241
imp 1234 1242
all 1243
* 154 348
+ 1245 39
+ 1246 1
= 1247 90
imp 1248 77
all 1249
imp 1250 77
* 1246 17
+ 1252 1
= 1253 126
imp 1254 77
all 1255
imp 1256 77
imp 86 1257
imp 1251 1258
all 1259
all 1260
spec 135 244 247
spec 1261 1198 1262
spec 1244 171 1263
spec 1227 210 1264
= 1207 162
imp 1266 77
all 1267
imp 1268 77
= 1212 192
imp 1270 77
all 1271
imp 1272 77
= 1212 5
imp 1274 77
all 1275
imp 1276 77
imp 1277 1277
imp 1273 1278
= 1228 17
imp 1280 77
all 1281
imp 1282 77
= 1228 5
imp 1284 77
all 1285
imp 1286 77
imp 86 1287
imp 1283 1288
all 1289
spec 103 244 247
spec 1290 244 1291
spec 1279 1198 1292
= 244 244
= 162 1
imp 1295 1277
spec 88 244 247
spec 1296 244 1297
refl 244
law 1299
mp 1294 1298 1300
mp 1269 1293 1301
+ 161 155
+ 1303 1
= 1304 1174
imp 1305 77
all 1306
imp 1307 77
= 1207 1303
imp 1309 77
all 1310
imp 1311 77
+ 191 185
= 1212 1313
imp 1314 77
all 1315
imp 1316 77
+ 1313 1
= 1318 5
imp 1319 77
all 1320
imp 1321 77
imp 1322 1277
imp 1317 1323
+ 243 163
spec 1290 1325 1291
spec 1324 1198 1326
= 137 155
imp 1328 77
all 1329
imp 1330 77
+ 161 1
= 1332 161
imp 1333 77
all 1334
imp 1335 77
+ 191 1
= 1337 191
imp 1338 77
all 1339
imp 1340 77
+ 191 5
= 1212 1342
imp 1343 77
all 1344
imp 1345 77
imp 145 1346
imp 1341 1347
+ 222 1
= 1349 222
imp 1350 77
all 1351
imp 1352 77
+ 222 17
+ 1354 1
+ 222 5
= 1355 1356
imp 1357 77
all 1358
imp 1359 77
imp 86 1360
imp 1353 1361
all 1362
+ 1245 1
= 1364 90
imp 1365 77
all 1366
imp 1367 77
+ 1245 17
+ 1369 1
= 1370 113
imp 1371 77
all 1372
imp 1373 77
imp 86 1374
imp 1368 1375
all 1376
all 1377
spec 122 243 247
spec 1378 243 1379
spec 1363 39 1380
spec 1348 163 1381
spec 80 243 247
mp 1336 1382 1383
= 137 90
imp 1385 77
all 1386
imp 1387 77
= 137 105
imp 1389 77
all 1390
imp 1391 77
= 137 575
imp 1393 77
all 1394
imp 1395 77
imp 145 1396
imp 1392 1397
spec 152 17 247
spec 1398 17 1399
mp 1388 1400 247
mp 1388 1401 247
mp 1331 1384 1402
mp 1312 1327 1403
= 1325 1198
= 1303 1
imp 1406 1322
spec 88 1325 247
spec 1407 1198 1408
+ 486 486
+ 163 1410
= 1 1174
= 1174 1
+ 39 1042
* 163 1414
+ 39 1044
* 155 1416
= 1417 1
* 163 39
* 163 1042
+ 1419 1420
* 155 39
* 155 1044
+ 1422 1423
= 1424 1
+ 163 1420
+ 155 1423
= 1427 372
= 1423 1
* 163 90
+ 1430 1430
* 155 105
+ 1432 1432
= 1433 1
+ 486 1430
+ 495 1432
+ 495 1
= 1436 1437
spec 960 90 961
refl 1435
law 1440
subst 1438 1430 486 1439 1441
+ 1 1432
= 1433 1443
refl 1431
law 1445
subst 1444 1430 486 1439 1446
subst 1434 1435 1410 1442 1447
* 155 106
+ 1432 958
= 1449 1450
spec 983 90 984
spec 1451 90 1452
subst 1429 1431 1410 1448 1453
refl 1426
law 1455
subst 1428 1420 1410 1454 1456
+ 1 1423
= 1424 1458
spec 41 163 247
refl 1421
law 1461
subst 1459 1419 163 1460 1462
subst 1425 1426 1411 1457 1463
* 155 137
+ 1422 958
= 1465 1466
spec 983 39 984
spec 1467 1042 1468
subst 1418 1421 1411 1464 1469
= 1174 958
= 170 1
+ 1042 39
+ 1044 39
= 1474 1
+ 39 90
+ 90 1476
+ 105 137
+ 39 106
= 1478 1479
+ 184 8
+ 5 860
= 1481 1482
all 1483
spec 34 90 247
spec 1484 39 1485
spec 1480 90 1486
+ 90 39
+ 90 1488
+ 105 39
+ 105 1490
= 1491 106
+ 1 105
= 106 1493
spec 15 90 247
spec 1494 39 1495
refl 1489
law 1497
subst 1492 1488 1476 1496 1498
+ 1044 1
+ 105 106
= 1500 1501
+ 1067 1
= 1503 1481
all 1504
spec 23 90 247
spec 1505 90 1506
spec 1502 39 1507
subst 1475 1489 1477 1499 1508
subst 1475 1477 1414 1487 1509
+ 1 39
= 170 1511
refl 209
law 1513
subst 1512 206 1042 1106 1514
subst 1472 1473 1414 1510 1515
refl 1198
law 1517
subst 1471 209 1414 1516 1518
subst 1413 1415 1411 1470 1519
subst 1412 1198 1411 1520 1518
+ 1410 163
+ 495 495
+ 1523 155
= 1524 1
+ 163 486
+ 486 1526
+ 495 372
+ 155 1437
= 1528 1529
* 105 184
* 105 1531
+ 1532 8
+ 1532 1
+ 5 1534
= 1533 1535
all 1536
spec 34 486 247
spec 1537 163 1538
spec 1530 486 1539
+ 486 163
+ 486 1541
+ 495 155
+ 495 1543
= 1544 1437
+ 1 495
= 1437 1546
spec 15 486 247
spec 1547 163 1548
refl 1542
law 1550
subst 1545 1541 1526 1549 1551
+ 1523 1
+ 495 1437
= 1553 1554
+ 1532 5
+ 1556 1
= 1557 1533
all 1558
spec 23 486 247
spec 1559 486 1560
spec 1555 163 1561
subst 1525 1542 1527 1552 1562
subst 1525 1527 1411 1540 1563
+ 1 155
= 1303 1565
= 161 1
* 512 486
* 512 495
= 1569 1
* 39 486
+ 1571 1571
* 39 495
+ 1573 1573
= 1574 1
+ 486 1571
+ 495 1573
= 1577 1437
spec 44 486 247
refl 1576
law 1580
subst 1578 1571 486 1579 1581
+ 1 1573
= 1574 1583
refl 1572
law 1585
subst 1584 1571 486 1579 1586
subst 1575 1576 1410 1582 1587
spec 536 486 543
subst 1570 1572 1410 1588 1589
* 512 238
* 512 156
= 1592 534
refl 1591
law 1594
subst 1593 238 486 617 1595
* 1 156
= 161 1597
refl 243
law 1599
subst 1598 154 512 643 1600
subst 1567 1591 1568 1596 1601
subst 1567 1568 1410 1590 1602
refl 1325
law 1604
subst 1566 243 1410 1603 1605
subst 1406 1522 1411 1564 1606
subst 1406 1411 1198 1521 1607
mp 1405 1409 1608
mp 1308 1404 1609
mp 1211 1302 1610
mp 1211 1265 1611
= 372 57
imp 1613 77
all 1614
imp 1615 77
imp 99 1616
imp 95 1617
spec 133 5 876
spec 1618 1 1619
mp 86 1620 247
mp 86 1621 247
mp 1206 1612 1622
mp 1184 1201 1623
= 1199 295
= 1175 1
imp 1626 1195
spec 88 1199 247
spec 1627 295 1628
* 1 163
* 1 1630
* 1 910
+ 1632 1632
+ 1631 1633
= 1 262
= 262 1
* 1 593
+ 1637 1637
+ 210 1638
* 163 1639
* 5 992
+ 1641 1641
+ 171 1642
* 155 1643
= 1644 1
* 163 210
* 163 1638
+ 1646 1647
* 155 171
* 155 1642
+ 1649 1650
= 1651 1
+ 1631 1647
* 5 155
* 5 1654
+ 1655 1650
+ 1655 1
= 1656 1657
= 1650 1
* 163 1637
+ 1660 1660
* 155 1641
+ 1662 1662
= 1663 1
+ 1632 1660
* 5 912
+ 1666 1662
+ 1666 1
= 1667 1668
= 1662 1
* 1 892
* 17 1671
* 5 895
* 90 1673
= 1674 1
* 1 936
* 5 938
= 1677 47
refl 1676
law 1679
subst 1678 936 910 954 1680
* 780 892
spec 918 892 920
* 58 892
* 126 895
* 1 895
= 1685 1686
refl 1684
law 1688
subst 1687 58 780 926 1689
= 1 1685
spec 698 892 931
subst 1691 1684 1672 1692 1689
subst 1675 1684 1682 1690 1693
subst 1675 1682 1676 1683 1694
subst 1675 1676 1632 1681 1695
* 17 1637
* 17 1697
* 90 1641
* 90 1699
= 1700 503
= 1699 1
* 17 593
* 1 1703
* 90 992
* 5 1705
= 1706 47
= 1705 1
* 780 90
spec 918 90 920
* 58 90
* 126 105
= 1712 565
refl 1711
law 1714
subst 1713 58 780 926 1715
= 1 1712
spec 698 90 931
subst 1717 1711 1703 1718 1715
subst 1708 1711 1709 1716 1719
subst 1708 1709 892 1710 1720
refl 1704
law 1722
subst 1707 1703 892 1721 1723
* 780 593
spec 918 593 920
* 58 593
* 126 992
* 1 992
= 1728 1729
refl 1727
law 1731
subst 1730 58 780 926 1732
= 1 1728
spec 698 593 931
subst 1734 1727 1697 1735 1732
subst 1702 1727 1725 1733 1736
subst 1702 1725 1704 1726 1737
subst 1702 1704 1671 1724 1738
refl 1698
law 1740
subst 1701 1697 1671 1739 1741
spec 960 1637 961
subst 1670 1698 1672 1742 1743
subst 1670 1672 1632 1696 1744
refl 1665
law 1746
subst 1669 1660 1632 1745 1747
+ 1 1662
= 1663 1749
refl 1661
law 1751
subst 1750 1660 1632 1745 1752
subst 1664 1665 1633 1748 1753
+ 1641 1
* 155 1755
+ 1662 958
= 1756 1757
spec 983 1637 984
spec 1758 1637 1759
subst 1659 1661 1633 1754 1760
refl 1653
law 1762
subst 1658 1647 1633 1761 1763
+ 1 1650
= 1651 1765
= 1649 1
* 1 780
* 17 1768
* 5 746
* 90 1770
= 1771 1
* 17 780
* 1 1773
* 90 746
* 5 1775
= 1776 47
= 1775 1
* 780 17
spec 918 17 920
* 58 17
* 126 90
= 1782 593
refl 1781
law 1784
subst 1783 58 780 926 1785
= 1 1782
spec 698 17 931
subst 1787 1781 1773 1788 1785
subst 1778 1781 1779 1786 1789
subst 1778 1779 1630 1780 1790
refl 1774
law 1792
subst 1777 1773 1630 1791 1793
* 780 780
spec 918 780 920
* 58 780
* 126 746
* 1 746
= 1798 1799
refl 1797
law 1801
subst 1800 58 780 926 1802
= 1 1798
spec 698 780 931
subst 1804 1797 1769 1805 1802
subst 1772 1797 1795 1803 1806
subst 1772 1795 1774 1796 1807
subst 1772 1774 1631 1794 1808
* 17 210
* 17 1810
* 90 171
* 90 1812
= 1813 503
= 1812 1
* 1 58
* 5 126
= 1817 47
refl 1816
law 1819
subst 1818 58 780 926 1820
* 780 1
spec 918 1 920
* 58 1
* 126 5
= 1825 52
refl 1824
law 1827
subst 1826 58 780 926 1828
= 1 1825
spec 698 1 931
subst 1830 1824 1810 1831 1828
subst 1815 1824 1822 1829 1832
subst 1815 1822 1816 1823 1833
subst 1815 1816 1768 1821 1834
refl 1811
law 1836
subst 1814 1810 1768 1835 1837
spec 960 210 961
subst 1767 1811 1769 1838 1839
subst 1767 1769 1631 1809 1840
refl 1648
law 1842
subst 1766 1646 1631 1841 1843
subst 1652 1653 1634 1764 1844
+ 171 1
* 155 1846
+ 1649 958
= 1847 1848
spec 983 210 984
spec 1849 1638 1850
subst 1645 1648 1634 1845 1851
= 262 958
= 172 1
* 1414 210
* 1416 171
= 1856 1
* 39 210
* 1042 210
+ 1858 1859
* 39 171
* 1044 171
+ 1861 1862
= 1863 1
+ 210 1859
+ 171 1862
= 1866 1846
= 1862 1
* 90 210
+ 1869 1869
* 105 171
+ 1871 1871
= 1872 1
+ 1637 1869
+ 1641 1871
= 1875 1755
= 1871 1
* 1 503
* 5 575
= 1879 47
refl 1878
law 1881
subst 1880 503 593 1054 1882
* 593 1
spec 1013 1 1014
* 503 1
* 575 5
= 1887 52
refl 1886
law 1889
subst 1888 503 593 1054 1890
= 1 1887
spec 610 1 611
spec 578 1 1893
subst 1892 1886 1869 1894 1890
subst 1877 1886 1884 1891 1895
subst 1877 1884 1878 1885 1896
subst 1877 1878 1637 1883 1897
refl 1874
law 1899
subst 1876 1869 1637 1898 1900
+ 1 1871
= 1872 1902
refl 1870
law 1904
subst 1903 1869 1637 1898 1905
subst 1873 1874 1638 1901 1906
spec 1066 210 1074
subst 1868 1870 1638 1907 1908
refl 1865
law 1910
subst 1867 1859 1638 1909 1911
+ 1 1862
= 1863 1913
spec 44 210 247
refl 1860
law 1916
subst 1914 1858 210 1915 1917
subst 1864 1865 1639 1912 1918
* 1416 1
+ 43 1064
= 1920 1921
spec 541 1042 542
spec 1922 210 1923
subst 1857 1860 1639 1919 1924
* 1 171
= 172 1926
refl 211
law 1928
subst 1927 209 1414 1516 1929
subst 1854 1855 1639 1925 1930
refl 295
law 1932
subst 1853 211 1639 1931 1933
subst 1636 1640 1634 1852 1934
subst 1635 295 1634 1935 1933
* 1411 210
+ 155 1523
* 1938 171
= 1939 1
* 1410 210
+ 1646 1941
* 1523 171
+ 1649 1943
= 1944 1
+ 1631 1941
+ 1655 1943
= 1947 1657
= 1943 1
* 486 210
+ 1950 1950
* 495 171
+ 1952 1952
= 1953 1
+ 1632 1950
+ 1666 1952
= 1956 1668
= 1952 1
* 485 210
* 17 1959
* 494 171
* 90 1961
= 1962 503
= 1961 1
* 17 1869
* 90 1871
= 1966 503
refl 1965
law 1968
subst 1967 1869 1637 1898 1969
spec 574 210 581
subst 1964 1965 1697 1970 1971
subst 1964 1697 1671 1739 1972
refl 1960
law 1974
subst 1963 1959 1671 1973 1975
spec 589 210 590
subst 1958 1960 1672 1976 1977
subst 1958 1672 1632 1696 1978
refl 1955
law 1980
subst 1957 1950 1632 1979 1981
+ 1 1952
= 1953 1983
refl 1951
law 1985
subst 1984 1950 1632 1979 1986
subst 1954 1955 1633 1982 1987
* 1523 1
+ 587 587
= 1989 1990
* 1556 1
* 1532 1
+ 1993 47
= 1992 1994
all 1995
spec 68 486 247
spec 1996 486 1997
spec 1991 210 1998
subst 1949 1951 1633 1988 1999
refl 1946
law 2001
subst 1948 1941 1633 2000 2002
+ 1 1943
= 1944 2004
refl 1942
law 2006
subst 2005 1646 1631 1841 2007
subst 1945 1946 1634 2003 2008
* 1938 1
+ 958 1989
= 2010 2011
+ 185 5
* 2013 1
+ 980 47
= 2014 2015
all 2016
spec 68 163 247
spec 2017 1410 2018
spec 2012 210 2019
subst 1940 1942 1634 2009 2020
= 1175 1926
refl 1199
law 2023
subst 2022 1198 1411 1520 2024
subst 1626 1937 1634 2021 2025
subst 1626 1634 295 1936 2026
mp 1625 1629 2027
mp 1180 1624 2028
mp 303 1173 2029
mp 303 1139 2030
mp 272 298 2031
= 296 214
= 263 1
imp 2034 290
spec 88 296 247
spec 2035 214 2036
+ 888 163
+ 888 2038
+ 1632 2039
+ 1632 2040
+ 1631 2041
= 1 175
= 175 1
+ 1637 893
+ 1637 2045
+ 210 2046
+ 39 2047
* 163 2048
+ 1641 896
+ 1641 2050
+ 171 2051
+ 39 2052
* 155 2053
= 2054 1
+ 1632 889
+ 1632 2056
+ 1631 2057
+ 163 2058
+ 905 905
+ 1666 2060
+ 1666 2061
+ 1655 2062
+ 155 2063
= 2064 1
+ 163 2057
+ 1631 2066
+ 155 2062
+ 1655 2068
= 2069 1657
= 2068 1
+ 163 2056
+ 1632 2072
+ 155 2061
+ 1666 2074
= 2075 1668
= 2074 1
+ 163 889
+ 1632 2078
+ 155 2060
+ 1666 2080
= 2081 1668
= 2080 1
+ 163 888
+ 888 2084
+ 155 905
+ 905 2086
= 2087 907
= 372 1565
spec 15 163 247
spec 2089 888 2090
refl 2085
law 2092
subst 2088 2084 2038 2091 2093
+ 155 907
+ 905 372
= 2095 2096
+ 185 8
+ 5 387
= 2098 2099
all 2100
spec 34 163 247
spec 2101 888 2102
spec 2097 888 2103
subst 2083 2085 2039 2094 2104
refl 2079
law 2106
subst 2082 2078 2039 2105 2107
+ 155 1668
+ 1666 372
= 2109 2110
spec 2101 1632 2102
spec 2111 889 2112
subst 2077 2079 2040 2108 2113
refl 2073
law 2115
subst 2076 2072 2040 2114 2116
spec 2111 2056 2112
subst 2071 2073 2041 2117 2118
refl 2067
law 2120
subst 2070 2066 2041 2119 2121
+ 155 1657
+ 1655 372
= 2123 2124
spec 2101 1631 2102
spec 2125 2057 2126
subst 2065 2067 2042 2122 2127
* 163 2047
+ 1419 2129
* 155 2052
+ 1422 2131
= 2132 1
+ 163 2129
+ 155 2131
= 2135 372
= 2131 1
* 163 2046
+ 1646 2138
* 155 2051
+ 1649 2140
= 2141 1
+ 1631 2138
+ 1655 2140
= 2144 1657
= 2140 1
* 163 2045
+ 1660 2147
* 155 2050
+ 1662 2149
= 2150 1
+ 1632 2147
+ 1666 2149
= 2153 1668
= 2149 1
+ 1660 894
+ 1662 897
= 2157 1
+ 1632 894
+ 1666 897
= 2160 1668
refl 2159
law 2162
subst 2161 894 889 987 2163
+ 1 897
= 2157 2165
refl 2156
law 2167
subst 2166 1660 1632 1745 2168
subst 2158 2159 2056 2164 2169
spec 1758 893 1759
subst 2155 2156 2056 2170 2171
refl 2152
law 2173
subst 2154 2147 2056 2172 2174
+ 1 2149
= 2150 2176
refl 2148
law 2178
subst 2177 1660 1632 1745 2179
subst 2151 2152 2057 2175 2180
spec 1758 2045 1759
subst 2146 2148 2057 2181 2182
refl 2143
law 2184
subst 2145 2138 2057 2183 2185
+ 1 2140
= 2141 2187
refl 2139
law 2189
subst 2188 1646 1631 1841 2190
subst 2142 2143 2058 2186 2191
spec 1849 2046 1850
subst 2137 2139 2058 2192 2193
refl 2134
law 2195
subst 2136 2129 2058 2194 2196
+ 1 2131
= 2132 2198
refl 2130
law 2200
subst 2199 1419 163 1460 2201
subst 2133 2134 2059 2197 2202
spec 1467 2047 1468
subst 2055 2130 2059 2203 2204
subst 2055 2059 2042 2128 2205
= 175 958
= 174 1
+ 39 1639
+ 893 2209
+ 39 1643
+ 896 2211
= 2212 1
+ 1637 892
+ 1637 2214
+ 210 2215
+ 39 2216
+ 892 2217
+ 1641 895
+ 1641 2219
+ 171 2220
+ 39 2221
+ 895 2222
= 2223 1
+ 892 2216
+ 39 2225
+ 895 2221
+ 39 2227
= 2228 137
= 2227 1
+ 892 2215
+ 210 2231
+ 895 2220
+ 171 2233
= 2234 1846
= 2233 1
+ 892 2214
+ 1637 2237
+ 895 2219
+ 1641 2239
= 2240 1755
+ 895 1755
+ 1641 974
= 2242 2243
* 17 1531
+ 2245 8
+ 2245 1
+ 5 2247
= 2246 2248
all 2249
spec 34 892 247
spec 2250 1637 2251
spec 2244 892 2252
refl 2238
law 2254
subst 2241 2237 2045 2253 2255
spec 2244 2214 2252
subst 2236 2238 2046 2256 2257
refl 2232
law 2259
subst 2235 2231 2046 2258 2260
+ 895 1846
+ 171 974
= 2262 2263
spec 2250 210 2251
spec 2264 2215 2265
subst 2230 2232 2047 2261 2266
refl 2226
law 2268
subst 2229 2225 2047 2267 2269
+ 895 137
+ 39 974
= 2271 2272
spec 2250 39 2251
spec 2273 2216 2274
subst 2224 2226 2048 2270 2275
+ 892 2209
+ 892 2277
+ 895 2211
+ 895 2279
= 2280 974
= 2279 1
+ 892 1639
+ 39 2283
+ 895 1643
+ 39 2285
= 2286 137
= 2285 1
+ 892 1638
+ 210 2289
+ 895 1642
+ 171 2291
= 2292 1846
= 2291 1
+ 892 1637
+ 1637 2295
+ 895 1641
+ 1641 2297
= 2298 1755
+ 1 895
= 974 2300
spec 15 892 247
spec 2301 1637 2302
refl 2296
law 2304
subst 2299 2295 2214 2303 2305
spec 2244 1637 2252
subst 2294 2296 2215 2306 2307
refl 2290
law 2309
subst 2293 2289 2215 2308 2310
spec 2264 1638 2265
subst 2288 2290 2216 2311 2312
refl 2284
law 2314
subst 2287 2283 2216 2313 2315
spec 2273 1639 2274
subst 2282 2284 2217 2316 2317
refl 2278
law 2319
subst 2281 2277 2217 2318 2320
+ 896 1
+ 895 974
= 2322 2323
+ 2245 5
+ 2325 1
= 2326 2246
all 2327
spec 23 892 247
spec 2328 892 2329
spec 2324 2209 2330
subst 2213 2278 2218 2321 2331
subst 2213 2218 2048 2276 2332
+ 893 212
+ 896 173
= 2335 2322
= 173 137
refl 212
law 2338
subst 2337 211 1639 1931 2339
refl 2334
law 2341
subst 2336 212 2209 2340 2342
+ 1 173
= 174 2344
refl 213
law 2346
subst 2345 208 893 1114 2347
subst 2208 2334 2210 2343 2348
subst 2208 2210 2048 2333 2349
refl 214
law 2351
subst 2207 213 2048 2350 2352
subst 2044 2049 2042 2206 2353
subst 2043 214 2042 2354 2352
+ 2039 1634
+ 905 155
+ 905 2357
+ 1666 1666
+ 1655 2359
+ 2358 2360
= 2361 1
+ 1632 2038
+ 1632 2363
+ 1631 2364
+ 888 2365
+ 1666 2357
+ 1666 2367
+ 1655 2368
+ 905 2369
= 2370 1
+ 888 2364
+ 1631 2372
+ 905 2368
+ 1655 2374
= 2375 1657
= 2374 1
+ 888 2363
+ 1632 2378
+ 905 2367
+ 1666 2380
= 2381 1668
+ 905 1668
+ 1666 907
= 2383 2384
* 105 1532
* 17 2386
+ 2387 8
+ 2387 1
+ 5 2389
= 2388 2390
all 2391
spec 34 888 247
spec 2392 1632 2393
spec 2385 2038 2394
refl 2379
law 2396
subst 2382 2378 2040 2395 2397
spec 2385 2363 2394
subst 2377 2379 2041 2398 2399
refl 2373
law 2401
subst 2376 2372 2041 2400 2402
+ 905 1657
+ 1655 907
= 2404 2405
spec 2392 1631 2393
spec 2406 2364 2407
subst 2371 2373 2042 2403 2408
+ 2038 1634
+ 888 2410
+ 2357 2360
+ 905 2412
= 2413 907
= 2412 1
+ 1632 163
+ 1632 2416
+ 1631 2417
+ 888 2418
+ 1666 155
+ 1666 2420
+ 1655 2421
+ 905 2422
= 2423 1
+ 888 2417
+ 1631 2425
+ 905 2421
+ 1655 2427
= 2428 1657
= 2427 1
+ 888 2416
+ 1632 2431
+ 905 2420
+ 1666 2433
= 2434 1668
spec 2385 163 2394
refl 2432
law 2437
subst 2435 2431 2363 2436 2438
spec 2385 2416 2394
subst 2430 2432 2364 2439 2440
refl 2426
law 2442
subst 2429 2425 2364 2441 2443
spec 2406 2417 2407
subst 2424 2426 2365 2444 2445
+ 163 1634
+ 888 2447
+ 155 2360
+ 905 2449
= 2450 907
= 2449 1
+ 163 1633
+ 1631 2453
+ 155 2359
+ 1655 2455
= 2456 1657
= 2455 1
+ 163 1632
+ 1632 2459
+ 155 1666
+ 1666 2461
= 2462 1668
spec 2089 1632 2090
refl 2460
law 2465
subst 2463 2459 2416 2464 2466
spec 2111 1632 2112
subst 2458 2460 2417 2467 2468
refl 2454
law 2470
subst 2457 2453 2417 2469 2471
spec 2125 1633 2126
subst 2452 2454 2418 2472 2473
refl 2448
law 2475
subst 2451 2447 2418 2474 2476
+ 2357 1
= 2478 2096
+ 2387 5
+ 2480 1
= 2481 2388
all 2482
spec 23 888 247
spec 2483 163 2484
spec 2479 1634 2485
subst 2415 2448 2419 2477 2486
subst 2415 2419 2365 2446 2487
refl 2411
law 2489
subst 2414 2410 2365 2488 2490
+ 2358 1
+ 905 2478
= 2492 2493
spec 2483 2038 2484
spec 2494 1634 2495
subst 2362 2411 2366 2491 2496
subst 2362 2366 2042 2409 2497
+ 2039 295
+ 2358 262
= 2500 2492
refl 2499
law 2502
subst 2501 295 1634 1935 2503
+ 1 262
= 263 2505
= 261 1
+ 889 163
+ 2060 1
+ 905 907
= 2509 2510
spec 2483 888 2484
spec 2511 163 2512
= 261 1565
refl 294
law 2515
subst 2514 293 889 1118 2516
subst 2507 2508 2039 2513 2517
refl 296
law 2519
subst 2506 294 2039 2518 2520
subst 2034 2499 2356 2504 2521
subst 2034 2356 2042 2498 2522
subst 2034 2042 214 2355 2523
mp 2033 2037 2524
mp 268 2032 2525
mp 179 259 2526
intro 2527
intro 2528
gen 2529
gen 2530
gen 2531
gen 2532
intro 2533
* 39 39
+ 2535 1
= 2536 57
imp 2537 77
all 2538
imp 2539 77
= 137 2535
imp 2541 77
all 2542
imp 2543 77
= 2536 5
imp 2545 77
all 2546
imp 2547 77
imp 2548 145
imp 2544 2549
imp 86 145
imp 141 2551
all 2552
spec 103 39 247
spec 2553 2535 2554
spec 2550 47 2555
= 39 2535
= 39 1
imp 2558 145
spec 88 39 247
spec 2559 2535 2560
= 1 2535
spec 44 39 247
refl 2535
law 2564
subst 2562 2535 39 2563 2565
mp 2557 2561 2566
mp 2544 2556 2567
= 2536 126
imp 2569 77
all 2570
imp 2571 77
imp 145 2572
imp 1388 2573
* 39 17
+ 2575 1
= 2576 575
imp 2577 77
all 2578
imp 2579 77
imp 86 2580
imp 1392 2581
all 2582
= 2576 126
imp 2584 77
all 2585
imp 2586 77
imp 86 2587
imp 1388 2588
all 2589
all 2590
spec 135 39 247
spec 2591 5 2592
spec 2583 39 2593
spec 2574 1 2594
mp 141 2595 247
mp 145 2596 247
mp 2540 2568 2597
intro 2598
intro 2599
gen 2600
gen 2601
mp 153 2534 2602
intro 2603
* 184 90
+ 2605 1
= 2606 124
imp 2607 77
all 2608
imp 2609 77
* 215 105
+ 2611 1
= 2612 2605
imp 2613 77
all 2614
imp 2615 77
+ 746 564
+ 2605 2617
= 2618 124
spec 2614 2617 247
+ 748 52
+ 2611 2621
= 2622 593
= 1 184
+ 215 17
= 1 2625
refl 1067
law 2627
subst 2626 1067 105 247 2628
refl 105
law 2630
subst 2624 105 1067 2629 2631
* 2625 5
+ 748 2633
+ 2611 2634
* 2625 1
= 2635 2636
= 1 90
+ 105 5
= 1 2639
refl 91
law 2641
subst 2640 91 17 247 2642
refl 17
law 2644
subst 2638 17 91 2643 2645
= 2635 1
* 1 184
* 90 184
+ 746 2649
+ 2648 2650
+ 52 2651
* 1067 91
* 2625 2639
= 1 2654
= 2654 1
+ 5 184
+ 1 90
* 2657 2658
+ 17 215
+ 5 105
* 2660 2661
= 2662 1
+ 52 746
+ 2648 2649
+ 2664 2665
+ 714 748
* 5 215
* 105 215
+ 2668 2669
+ 2667 2670
= 2671 1
+ 746 2665
+ 52 2673
+ 748 2670
+ 714 2675
+ 714 1
= 2676 2677
+ 2668 1
+ 748 2679
+ 748 1
+ 2668 2681
= 2680 2682
+ 2649 8
+ 2649 1
+ 5 2685
= 2684 2686
all 2687
spec 34 746 247
spec 2688 2648 2689
spec 2683 2649 2690
refl 2674
law 2692
subst 2678 2673 2651 2691 2693
+ 2667 1
+ 714 2681
= 2695 2696
+ 485 5
+ 2698 1
+ 485 8
= 2699 2700
all 2701
spec 23 52 247
spec 2702 746 2703
spec 2697 2665 2704
subst 2672 2674 2652 2694 2705
* 5 2658
* 184 2658
+ 2707 2708
* 17 2661
* 215 2661
+ 2710 2711
= 2712 1
+ 2664 2708
+ 2667 2711
= 2715 2695
= 2711 1
+ 1069 2605
* 215 5
+ 2719 2611
= 2720 1
+ 2648 2605
+ 2668 2611
= 2723 2679
* 215 1
* 1 215
= 2725 2726
spec 54 184 247
spec 2727 90 2728
refl 2722
law 2730
subst 2724 2605 2649 2729 2731
+ 1 2611
= 2720 2733
spec 2727 1 2728
refl 2718
law 2736
subst 2734 1069 2648 2735 2737
subst 2721 2722 2665 2732 2738
* 215 8
+ 2719 2725
= 2740 2741
* 346 8
* 346 5
* 346 1
+ 2744 2745
= 2743 2746
all 2747
spec 62 184 247
spec 2748 1 2749
spec 2742 90 2750
subst 2717 2718 2665 2739 2751
refl 2714
law 2753
subst 2716 2708 2665 2752 2754
+ 1 2711
= 2712 2756
= 2710 1
+ 47 746
+ 57 748
+ 1 748
= 2760 2761
= 58 780
spec 54 5 247
spec 2763 1 2764
refl 2759
law 2766
subst 2762 47 52 2765 2767
spec 506 1 507
spec 60 90 2769
subst 2758 2759 2664 2768 2770
refl 2709
law 2772
subst 2757 2707 2664 2771 2773
subst 2713 2714 2666 2755 2774
* 2660 1
+ 58 2725
= 2776 2777
* 113 1
+ 503 47
= 2779 2780
all 2781
spec 68 5 247
spec 2782 184 2783
spec 2778 2658 2784
subst 2663 2709 2666 2775 2785
subst 2663 2666 2652 2706 2786
* 2657 91
* 2660 2639
= 2789 2776
spec 1494 1 1495
refl 2788
law 2792
subst 2790 91 2658 2791 2793
* 1 2639
= 2654 2795
+ 215 1
+ 1 215
= 2797 2798
spec 15 184 247
spec 2799 5 2800
refl 2653
law 2802
subst 2796 1067 2657 2801 2803
subst 2656 2788 2659 2794 2804
subst 2656 2659 2652 2787 2805
subst 2655 2653 2652 2806 2803
+ 2648 746
+ 52 2808
+ 2649 2809
+ 2668 748
+ 714 2811
+ 2669 2812
= 2813 1
+ 2649 2808
+ 52 2815
+ 2669 2811
+ 714 2817
= 2818 2677
= 2817 1
+ 2649 746
+ 2648 2821
+ 2669 748
+ 2668 2823
= 2824 2679
+ 2669 1
+ 1 2669
= 2826 2827
spec 15 2649 247
spec 2828 746 2829
refl 2822
law 2831
subst 2825 2821 2650 2830 2832
+ 2669 2679
+ 2668 2826
= 2834 2835
* 184 346
+ 2837 8
+ 2837 1
+ 5 2839
= 2838 2840
all 2841
spec 34 2649 247
spec 2842 2648 2843
spec 2836 746 2844
subst 2820 2822 2651 2833 2845
refl 2816
law 2847
subst 2819 2815 2651 2846 2848
+ 2669 2677
+ 714 2826
= 2850 2851
spec 2842 52 2843
spec 2852 2808 2853
subst 2814 2816 2652 2849 2854
+ 746 1068
+ 2649 2856
+ 2669 2634
= 2858 2826
= 2634 1
+ 52 2648
+ 746 2861
+ 714 2668
+ 748 2863
= 2864 1
+ 746 2648
+ 52 2866
+ 748 2668
+ 714 2868
= 2869 2677
= 2681 2761
spec 15 746 247
spec 2871 2648 2872
refl 2867
law 2874
subst 2870 2866 2808 2873 2875
+ 748 2677
= 2877 2696
spec 2688 52 2689
spec 2878 2648 2879
subst 2865 2867 2809 2876 2880
= 2634 2681
= 2633 1
* 2657 1
* 2660 5
= 2885 1
+ 47 1069
+ 57 2719
= 2888 1
+ 52 1069
+ 714 2719
= 2891 2677
refl 2890
law 2893
subst 2892 1069 2648 2735 2894
+ 1 2719
= 2888 2896
refl 2887
law 2898
subst 2897 47 52 2765 2899
subst 2889 2890 2861 2895 2900
spec 2778 1 2784
subst 2886 2887 2861 2901 2902
= 2633 52
refl 1068
law 2905
subst 2904 1067 2657 2801 2906
subst 2883 2884 2861 2903 2907
refl 2856
law 2909
subst 2882 1068 2861 2908 2910
subst 2860 2862 2809 2881 2911
refl 2857
law 2913
subst 2859 2856 2809 2912 2914
+ 1 2634
= 2635 2916
+ 2605 2856
refl 2918
law 2919
subst 2917 2605 2649 2729 2920
subst 2647 2857 2810 2915 2921
subst 2647 2810 2652 2855 2922
subst 2647 2652 2653 2807 2923
subst 2637 91 17 2646 2924
subst 2623 1067 105 2632 2925
mp 2619 2620 2926
intro 2927
mp 2616 247 2928
intro 2929
gen 2930
mp 94 247 2931
intro 2932
dne 2933
mp 2610 247 2934
intro 2935
gen 2936
mp 109 247 2937
intro 2938
dne 2939
intro 2940
intro 2941
gen 2942
gen 2943
gen 2944
gen 2945
mp 136 2604 2946
intro 2947
+ 184 90
+ 2949 1
= 2950 111
imp 2951 77
all 2952
imp 2953 77
+ 215 105
+ 2955 1
= 2956 2949
imp 2957 77
all 2958
imp 2959 77
+ 2949 8
= 2961 111
spec 2958 8 247
+ 2955 18
= 2964 2658
+ 2625 1
= 2964 2966
= 2964 1
+ 90 184
+ 5 2969
+ 1 2970
+ 1067 91
+ 2625 2639
= 1 2973
= 2973 1
+ 2657 2658
+ 2660 2661
= 2977 1
+ 1 2969
+ 5 2979
+ 90 8
+ 5 91
= 2981 2982
all 2983
spec 34 5 247
spec 2984 1 2985
spec 32 2969 2986
+ 184 2658
+ 5 2988
+ 215 2661
+ 17 2990
= 2991 25
= 2990 1
+ 1 2949
+ 5 2955
= 2995 8
spec 2799 90 2800
refl 2994
law 2998
subst 2996 2949 2969 2997 2999
+ 215 8
+ 5 2797
= 3001 3002
+ 346 8
+ 346 1
+ 5 3005
= 3004 3006
all 3007
spec 34 184 247
spec 3008 1 3009
spec 3003 90 3010
subst 2993 2994 2979 3000 3011
refl 2989
law 3013
subst 2992 2988 2979 3012 3014
+ 2660 1
+ 17 2797
= 3016 3017
+ 113 1
= 3019 2981
all 3020
spec 23 5 247
spec 3021 184 3022
spec 3018 2658 3023
subst 2978 2989 2980 3015 3024
subst 2978 2980 2971 2987 3025
+ 2657 91
+ 2660 2639
= 3028 3016
refl 3027
law 3030
subst 3029 91 2658 2791 3031
+ 1 2639
= 2973 3033
refl 2972
law 3035
subst 3034 1067 2657 2801 3036
subst 2975 3027 2976 3032 3037
subst 2975 2976 2971 3026 3038
subst 2974 2972 2971 3039 3036
+ 2969 13
+ 105 215
+ 5 17
+ 3042 3043
= 3044 1
+ 1 2657
+ 90 3046
+ 5 2660
+ 105 3048
= 3049 1
+ 90 2657
+ 1 3051
+ 105 2660
+ 5 3053
= 3054 8
+ 105 25
+ 17 106
= 3056 3057
spec 1484 5 1485
spec 3058 184 3059
refl 3052
law 3061
subst 3055 3051 2970 3060 3062
+ 105 8
+ 5 106
= 3064 3065
spec 1484 1 1485
spec 3066 2657 3067
subst 3050 3052 2971 3063 3068
+ 184 13
+ 90 3070
+ 215 3043
+ 105 3072
= 3073 106
= 3072 1
+ 1 1067
+ 5 2625
= 3077 8
refl 3076
law 3079
subst 3078 1067 2657 2801 3080
spec 3003 5 3010
subst 3075 3076 3046 3081 3082
refl 3071
law 3084
subst 3074 3070 3046 3083 3085
+ 3042 1
+ 105 2797
= 3087 3088
spec 1505 184 1506
spec 3089 13 3090
subst 3045 3071 3047 3086 3091
subst 3045 3047 2971 3069 3092
+ 2969 8
+ 3042 18
= 3095 3087
+ 1 17
= 25 3097
spec 15 5 247
spec 3098 1 3099
refl 3094
law 3101
subst 3096 8 13 3100 3102
+ 1 18
= 2964 3104
refl 2961
law 3106
subst 3105 2949 2969 2997 3107
subst 2968 3094 3041 3103 3108
subst 2968 3041 2971 3093 3109
subst 2968 2971 2972 3040 3110
subst 2967 91 17 2646 3111
subst 2965 1067 105 2632 3112
mp 2962 2963 3113
intro 3114
mp 2960 247 3115
intro 3116
gen 3117
mp 94 247 3118
intro 3119
dne 3120
mp 2954 247 3121
intro 3122
gen 3123
mp 109 247 3124
intro 3125
dne 3126
intro 3127
intro 3128
gen 3129
gen 3130
gen 3131
gen 3132
mp 123 2948 3133
intro 3134
= 106 17
imp 3136 77
all 3137
imp 3138 77
= 3064 17
spec 862 8 247
+ 184 18
= 3142 1
= 3142 13
= 1 105
+ 184 17
= 1 3146
refl 2639
law 3148
subst 3147 2639 90 247 3149
refl 90
law 3151
subst 3145 90 2639 3150 3152
+ 1 2661
+ 2639 1
+ 3146 5
= 1 3156
= 3156 1
+ 2661 1
+ 17 184
+ 3160 5
= 3161 1
+ 5 1493
spec 32 105 2986
+ 17 1067
= 3165 25
+ 1 184
= 860 3167
spec 15 105 247
spec 3168 1 3169
refl 3065
law 3171
subst 3166 106 1493 3170 3172
+ 3160 1
+ 17 860
= 3174 3175
spec 3021 105 3022
spec 3176 1 3177
subst 3162 3065 3163 3173 3178
subst 3162 3163 3154 3164 3179
= 3156 13
spec 3168 5 3169
refl 3155
law 3183
subst 3181 2639 2661 3182 3184
subst 3158 3159 3154 3180 3185
subst 3157 3155 3154 3186 3184
+ 105 13
+ 184 3043
= 3189 1
+ 5 3146
= 3191 8
refl 3033
law 3193
subst 3192 2639 2661 3182 3194
all 3003
spec 34 105 247
spec 3196 1 3197
spec 1483 5 3198
subst 3190 3033 3154 3195 3199
= 3142 860
refl 3064
law 3202
subst 3201 8 13 3100 3203
subst 3143 3188 3154 3200 3204
subst 3143 3154 3155 3187 3205
subst 3144 2639 90 3153 3206
subst 3143 91 17 2646 3207
mp 3140 3141 3208
intro 3209
mp 864 247 3210
intro 3211
gen 3212
mp 94 247 3213
intro 3214
dne 3215
mp 3139 247 3216
intro 3217
gen 3218
mp 94 247 3219
intro 3220
dne 3221
intro 3222
intro 3223
gen 3224
gen 3225
gen 3226
mp 104 3135 3227
intro 3228
+ 5 0
= 3230 1
spec 84 0 247
+ 17 0
= 3233 1
add0 5
law 3235
subst 3234 5 1 247 3236
mp 3231 3232 3237
intro 3238
intro 3239
gen 3240
gen 3241
mp 89 3229 3242
intro 3243
+ 1 0
= 3245 1
spec 78 0 247
add0 1
law 3248
mp 3246 3247 3249
intro 3250
gen 3251
mp 81 3244 3252
intro 3253
* 57 631
* 5 631
* 17 3256
= 3255 3257
imp 72 3258
all 3259
* 47 0
* 1 0
* 5 3262
= 3261 3263
ind 72
* 57 0
= 3266 1
= 0 1
* 5 0
* 17 0
= 3270 58
= 1 3269
mul0 1
law 3273
refl 3262
law 3275
subst 3272 3262 0 3274 3276
refl 3269
law 3278
subst 3271 0 3262 3277 3279
= 1 3270
mul0 5
law 3282
subst 3281 3269 0 3283 3279
subst 3268 3269 3263 3280 3284
mul0 47
law 3286
subst 3267 0 3263 3285 3287
mp 3264 3265 3288
* 559 6
= 3290 1
+ 70 57
* 559 5
+ 3293 559
= 3294 1
+ 71 57
* 90 57
+ 3297 559
= 3298 1
+ 47 5
* 17 3300
+ 57 17
* 90 3302
= 3303 503
* 17 6
= 1 3305
mulS 5 1
law 3307
refl 3256
law 3309
subst 3306 3256 3300 3308 3310
refl 3301
law 3312
subst 3304 3300 3256 3311 3313
= 1 3303
+ 57 1
* 90 3316
+ 3297 503
= 3317 3318
* 105 8
+ 575 564
= 3320 3321
all 3322
spec 62 17 247
spec 3323 47 3324
spec 3319 5 3325
subst 3315 3301 3296 3326 3313
subst 3299 3301 3257 3314 3327
+ 1 559
= 3294 3329
refl 3292
law 3331
subst 3330 70 71 247 3332
subst 3295 3296 3257 3328 3333
mulS 57 1
law 3335
subst 3291 3292 3257 3334 3336
intro 3337
gen 3338
mp 3260 3289 3339
gen 3340
gen 3341
mp 75 3254 3342
intro 3343
+ 90 17
* 3345 5
= 3346 1
* 1 18
* 5 3345
= 3349 1
+ 780 52
+ 746 714
= 3352 1
+ 58 52
+ 126 714
+ 126 1
= 3355 3356
spec 54 1 247
spec 53 5 3358
refl 3354
law 3360
subst 3357 52 47 3359 3361
+ 1 714
= 3352 3363
spec 53 17 3358
refl 3351
law 3366
subst 3364 780 58 3365 3367
subst 3353 3354 65 3362 3368
* 5 91
+ 746 47
= 3370 3371
spec 61 17 1124
spec 3372 5 3373
subst 3350 3351 65 3369 3374
* 3345 1
* 1 3345
= 3376 3377
spec 54 18 247
spec 3378 1 3379
subst 3347 3348 65 3375 3380
gen 3381
gen 3382
gen 3383
mp 69 3344 3384
intro 3385
+ 5 631
* 17 3387
* 17 631
+ 57 3389
= 3388 3390
imp 60 3391
all 3392
* 5 3245
+ 47 3269
= 3394 3395
ind 60
* 17 3230
= 3398 1
= 57 1
+ 47 0
+ 57 0
= 3402 3316
refl 3401
law 3404
subst 3403 0 3269 3284 3405
= 1 3402
add0 47
law 3408
subst 3407 3401 47 3409 3405
subst 3400 3401 3395 3406 3410
= 3398 58
refl 3394
law 3413
subst 3412 3245 1 3249 3414
subst 3399 47 3395 3411 3415
mp 3396 3397 3416
+ 17 6
* 90 3418
= 3419 1
* 17 9
s 18
* 90 3422
= 3423 1
+ 56 17
* 90 18
+ 3426 90
= 3427 1
+ 59 17
+ 559 126
+ 3430 90
= 3431 1
+ 58 17
+ 57 3433
+ 126 90
+ 559 3435
+ 559 1
= 3436 3437
* 90 6
= 1 3439
mulS 17 1
law 3441
refl 3389
law 3443
subst 3440 3389 3433 3442 3444
refl 3434
law 3446
subst 3438 3433 3389 3445 3447
+ 3430 1
+ 559 3356
= 3449 3450
+ 561 5
+ 3452 1
+ 561 8
= 3453 3454
all 3455
spec 23 57 247
spec 3456 58 3457
spec 3451 17 3458
subst 3432 3434 3390 3448 3459
= 3427 2658
refl 3425
law 3462
subst 3461 56 59 247 3463
subst 3428 3429 3390 3460 3464
mulS 17 8
law 3466
subst 3424 3425 3390 3465 3467
= 3419 503
addS 5 1
law 3470
refl 3388
law 3472
subst 3469 3387 9 3471 3473
subst 3420 3421 3390 3468 3474
intro 3475
gen 3476
mp 3393 3417 3477
gen 3478
gen 3479
mp 63 3386 3480
intro 3481
* 631 5
= 3256 3483
imp 53 3484
all 3485
= 3262 36
ind 53
= 3269 1
* 0 5
= 1 3490
spec 37 1 247
refl 36
law 3493
subst 3491 36 0 3492 3494
subst 3489 0 36 3495 3274
mp 3487 3488 3496
= 3305 1
= 3302 1
+ 52 5
* 6 17
= 1 3501
spec 50 1 247
spec 49 5 3503
refl 3483
law 3505
subst 3502 3483 3500 3504 3506
= 3302 3097
refl 3300
law 3509
subst 3508 47 52 247 3510
subst 3499 3500 3483 3507 3511
subst 3498 3300 3483 3512 3308
intro 3513
gen 3514
mp 3486 3497 3515
gen 3516
mp 55 3482 3517
intro 3518
* 6 631
+ 3256 631
= 3520 3521
imp 49 3522
all 3523
* 631 0
+ 3262 0
= 3525 3526
ind 49
* 6 0
= 3529 1
+ 3269 0
= 1 3531
add0 3262
law 3533
refl 3526
law 3535
subst 3532 3526 3262 3534 3536
subst 3268 3262 3526 3537 3277
mul0 631
law 3539
subst 3530 0 3526 3538 3540
mp 3527 3528 3541
s 17
* 3543 6
= 3544 1
+ 46 6
* 3543 5
+ 3547 3543
= 3548 1
+ 48 6
+ 57 5
+ 3551 3543
= 3552 1
+ 48 5
s 3554
+ 3551 17
s 3556
= 3557 1
+ 3300 1
s 3559
+ 3302 5
s 3561
= 3562 1
+ 3300 631
+ 3302 6
+ 1 6
= 3565 3566
refl 3564
law 3568
subst 3567 3300 3256 3311 3569
= 1 3565
addS 3300 1
law 3572
subst 3571 3564 3560 3573 3569
subst 3563 3564 3521 3570 3574
= 3557 631
+ 3551 1
+ 3316 5
= 3577 3578
+ 559 5
+ 3580 1
+ 3437 5
= 3581 3582
all 3583
spec 29 47 247
spec 3584 1 3585
spec 3579 5 3586
refl 3555
law 3588
subst 3576 3554 3559 3587 3589
subst 3558 3560 3521 3575 3590
addS 48 5
law 3592
subst 3553 3555 3521 3591 3593
+ 1 3543
= 3548 3595
refl 3546
law 3597
subst 3596 46 48 247 3598
subst 3549 3550 3521 3594 3599
mulS 6 1
law 3601
subst 3545 3546 3521 3600 3602
intro 3603
gen 3604
mp 3524 3542 3605
gen 3606
mp 51 3519 3607
intro 3608
* 39 631
= 3610 631
imp 44 3611
all 3612
* 39 0
= 3614 0
ind 44
mul0 39
law 3617
mp 3615 3616 3618
* 39 6
= 3620 1
+ 43 39
* 39 5
+ 3623 39
= 3624 1
+ 43 0
s 3626
+ 3623 0
s 3628
= 3629 1
s 43
s 3623
= 3632 631
refl 3631
law 3634
subst 3633 43 1 247 3635
= 3629 631
add0 43
law 3638
refl 3627
law 3640
subst 3637 3626 43 3639 3641
subst 3630 3631 631 3636 3642
addS 43 0
law 3644
subst 3625 3627 631 3643 3645
mulS 39 1
law 3647
subst 3621 3622 631 3646 3648
intro 3649
gen 3650
mp 3613 3619 3651
mp 45 3609 3652
intro 3653
* 5 39
= 3655 1
+ 3262 1
+ 3269 5
= 3658 1
spec 3 1 247
= 3658 13
refl 3657
law 3662
subst 3661 3262 0 3274 3663
subst 3659 2 1 3660 3664
mulS 1 0
law 3666
subst 3656 3657 1 3665 3667
gen 3668
mp 42 3654 3669
intro 3670
* 0 631
= 3672 0
imp 37 3673
all 3674
* 0 0
= 3676 0
ind 37
mul0 0
law 3679
mp 3677 3678 3680
* 0 6
= 3682 1
+ 36 0
+ 3490 0
= 3685 1
add0 36
law 3687
subst 3686 36 0 247 3688
mulS 0 1
law 3690
subst 3683 3684 0 3689 3691
intro 3692
gen 3693
mp 3675 3681 3694
mp 38 3671 3695
intro 3696
+ 90 18
= 3698 1
+ 3345 5
= 3700 1
+ 3043 1
+ 17 90
+ 3703 1
+ 17 91
= 3704 3705
spec 3021 17 3022
spec 3706 1 3707
= 3700 13
= 91 2658
spec 15 17 247
spec 3710 5 3711
refl 19
law 3713
subst 3709 18 3043 3712 3714
subst 3701 3702 31 3708 3715
= 1 3700
+ 3345 1
+ 90 25
= 3718 3719
= 3155 3064
all 3721
spec 23 17 247
spec 3722 5 3723
spec 3720 1 3724
subst 3717 19 20 3725 3714
subst 3699 19 31 3716 3726
gen 3727
gen 3728
gen 3729
mp 35 3697 3730
intro 3731
+ 17 13
+ 113 17
= 1 3734
spec 3722 1 3723
spec 3020 5 3736
refl 26
law 3738
subst 3735 26 3733 3737 3739
= 3698 91
refl 20
law 3742
subst 3741 8 13 3100 3743
subst 3699 3733 26 3740 3744
subst 3701 20 26 3745 3725
gen 3746
gen 3747
gen 3748
mp 30 3732 3749
intro 3750
+ 18 631
+ 17 3387
= 3752 3753
imp 21 3754
all 3755
+ 8 0
+ 5 3245
= 3757 3758
ind 21
+ 18 0
= 3761 1
= 18 25
= 1 3230
refl 3245
law 3765
subst 3764 3245 1 3249 3766
refl 8
law 3768
subst 3763 1 3245 3767 3769
add0 8
law 3771
subst 3762 8 3758 3770 3772
mp 3759 3760 3773
+ 3345 6
= 3775 1
s 19
s 3700
= 3778 1
s 20
s 3698
= 3781 1
+ 17 9
+ 90 3422
= 3784 91
= 1 3418
refl 3387
law 3787
subst 3786 3387 9 3471 3788
refl 3783
law 3790
subst 3785 9 3387 3789 3791
= 1 3784
addS 17 8
law 3794
subst 3793 3783 3780 3795 3791
subst 3782 3783 3753 3792 3796
= 3778 631
refl 3777
law 3799
subst 3798 19 20 247 3800
subst 3779 3780 3753 3797 3801
addS 18 1
law 3803
subst 3776 3777 3753 3802 3804
intro 3805
gen 3806
mp 3756 3774 3807
gen 3808
gen 3809
mp 24 3751 3810
intro 3811
+ 631 5
= 3387 3813
imp 14 3814
all 3815
= 3245 2
ind 14
+ 0 5
= 1 3819
refl 2
law 3821
subst 3820 2 1 3660 3822
subst 3231 1 2 3823 3249
mp 3817 3818 3824
= 3418 1
= 3422 1
s 13
+ 6 17
= 1 3829
spec 11 1 247
spec 10 5 3831
refl 3813
law 3833
subst 3830 3813 3828 3832 3834
= 3422 631
refl 9
law 3837
subst 3836 8 13 247 3838
subst 3827 3828 3813 3835 3839
subst 3826 9 3813 3840 3471
intro 3841
gen 3842
mp 3816 3825 3843
gen 3844
mp 16 3812 3845
intro 3846
+ 6 631
s 3387
= 3848 3849
imp 10 3850
all 3851
+ 631 0
s 3245
= 3853 3854
ind 10
+ 6 0
= 3857 1
= 6 631
refl 631
law 3860
subst 3859 1 3245 3767 3861
add0 631
law 3863
subst 3858 631 3854 3862 3864
mp 3855 3856 3865
+ 3543 6
= 3867 1
s 7
+ 3543 5
s 3870
= 3871 1
s 9
s 3422
= 3874 631
refl 3873
law 3876
subst 3875 9 3387 3789 3877
= 3871 631
refl 3869
law 3880
subst 3879 7 9 247 3881
subst 3872 3873 3849 3878 3882
addS 6 1
law 3884
subst 3868 3869 3849 3883 3885
intro 3886
gen 3887
mp 3852 3866 3888
gen 3889
mp 12 3847 3890
intro 3891
+ 0 631
= 3893 631
imp 3 3894
all 3895
+ 0 0
= 3897 0
ind 3
add0 0
law 3900
mp 3898 3899 3901
+ 0 6
= 3903 1
s 2
s 3819
= 3906 631
refl 3905
law 3908
subst 3907 2 1 247 3909
addS 0 1
law 3911
subst 3904 3905 631 3910 3912
intro 3913
gen 3914
mp 3896 3902 3915
mp 4 3892 3916"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((((((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n2) * n1)) + (n1 * n1)) + ((((Nat.succ (Nat.succ 0)) * (n0 * (n1 * n1))) + (Nat.succ 0)) * (n2 * n2))) + n4) = ((n1 * n1) * (((((Nat.succ (Nat.succ 0)) * n0) * n3) * n1) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n3 * n3)))))) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, ((n2 + n4) = n3)) → (∃ n4 : Nat, ((((((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n2) * n1)) + (n1 * n1)) + ((((Nat.succ (Nat.succ 0)) * (n0 * (n1 * n1))) + (Nat.succ 0)) * (n2 * n2))) + n4) = ((n1 * n1) * (((((Nat.succ (Nat.succ 0)) * n0) * n3) * n1) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n3 * n3))))))))))))) :=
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
