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
  peanis_table% "v n3
v n0
+ 0 1
v n5
v n4
* 4 4
* 3 5
= 2 6
bot
imp 7 8
all 9
imp 10 8
* 0 0
+ 12 1
* 5 5
* 3 14
= 13 15
imp 16 8
all 17
imp 18 8
v n2
* 5 20
s 21
+ 22 1
v n1
* 0 24
+ 25 4
= 23 26
imp 27 8
all 28
imp 29 8
* 20 20
* 14 31
s 32
+ 33 1
* 24 24
* 3 35
* 14 36
z
s 38
s 39
* 6 24
* 41 4
* 40 42
+ 43 5
+ 37 44
= 34 45
imp 46 8
all 47
imp 48 8
imp 30 49
imp 19 50
imp 11 51
all 52
all 53
all 54
all 55
all 56"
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
* 5 5
s 137
+ 138 1
* 6 6
= 139 140
imp 141 77
all 142
imp 143 77
all 144
* 105 105
* 146 17
* 147 147
s 148
+ 149 1
* 146 146
v n5
* 152 137
* 151 153
s 39
* 152 146
* 156 5
* 157 105
* 155 158
+ 159 146
+ 154 160
= 150 161
imp 162 77
all 163
imp 164 77
* 17 17
* 151 166
s 167
+ 168 1
= 169 149
imp 170 77
all 171
imp 172 77
* 152 152
* 174 174
* 90 90
* 175 176
s 177
+ 178 1
* 174 90
* 180 180
s 181
= 179 182
imp 183 77
all 184
imp 185 77
+ 182 1
= 187 5
imp 188 77
all 189
imp 190 77
= 179 5
imp 192 77
all 193
imp 194 77
imp 191 195
imp 186 196
* 176 176
* 1 1
* 105 199
* 198 200
* 105 176
* 202 1
* 203 90
* 155 204
+ 205 176
+ 201 206
v n6
* 208 208
* 209 209
* 210 146
s 211
+ 212 1
= 213 17
imp 214 77
all 215
imp 216 77
= 213 5
imp 218 77
all 219
imp 220 77
imp 86 221
imp 217 222
all 223
* 176 5
* 225 225
s 226
* 198 137
s 228
hyp
spec 103 229 230
spec 224 227 231
spec 197 207 232
= 229 227
= 168 1
imp 235 195
spec 88 229 230
spec 236 227 237
* 90 176
* 90 239
* 5 240
* 5 241
+ 39 242
= 1 149
= 149 1
+ 242 39
* 105 146
* 105 247
* 17 248
* 17 249
+ 250 1
+ 1 250
= 251 252
spec 15 242 230
spec 253 39 254
s 242
+ 250 39
= 1 257
= 257 1
+ 242 0
s 260
+ 250 0
s 262
s 1
= 263 264
add0 242
law 266
refl 261
law 268
subst 265 260 242 267 269
addS 242 0
law 271
subst 259 261 256 270 272
refl 246
law 274
subst 258 246 256 273 275
= 149 264
= 148 1
* 5 176
* 279 279
* 17 146
* 281 281
= 282 1
* 176 279
* 5 284
* 146 281
* 17 286
= 287 58
= 286 1
* 5 239
* 90 290
* 17 247
* 105 292
= 293 1
* 5 90
* 295 239
* 17 105
* 297 1
* 105 1
* 17 299
= 298 300
* 126 1
* 90 47
= 302 303
all 304
spec 74 5 230
spec 305 90 306
spec 301 239 307
* 126 239
* 124 247
* 1 247
= 310 311
* 1 105
= 299 313
spec 54 90 230
spec 314 5 315
refl 309
law 317
subst 312 126 295 316 318
= 1 310
* 124 1
* 105 58
= 321 322
* 152 5
* 324 1
* 152 47
= 325 326
all 327
spec 74 90 230
spec 328 5 329
spec 323 239 330
subst 320 309 291 331 318
subst 294 309 296 319 332
subst 294 296 241 308 333
* 90 279
* 90 335
* 105 281
* 105 337
= 338 299
= 337 1
* 295 176
spec 301 176 307
* 126 176
* 124 146
* 1 146
= 344 345
refl 343
law 347
subst 346 126 295 316 348
= 1 344
spec 323 176 330
subst 350 343 335 351 348
subst 340 343 341 349 352
subst 340 341 290 342 353
refl 336
law 355
subst 339 335 290 354 356
* 146 1
* 105 299
= 358 359
spec 328 90 329
spec 360 279 361
subst 289 336 291 357 362
subst 289 291 241 334 363
refl 285
law 365
subst 288 284 241 364 366
* 281 1
* 17 358
= 368 369
spec 305 176 306
spec 370 279 371
subst 283 285 242 367 372
* 279 225
* 281 147
= 375 368
= 147 1
* 90 295
* 105 297
= 379 1
* 295 90
spec 301 90 307
* 126 90
* 124 105
= 384 313
refl 383
law 386
subst 385 126 295 316 387
= 1 384
spec 323 90 330
subst 389 383 378 390 387
subst 380 383 381 388 391
subst 380 381 279 382 392
* 90 126
* 105 124
= 395 299
refl 394
law 397
subst 396 126 295 316 398
spec 360 5 361
subst 377 394 378 399 400
subst 377 378 279 393 401
refl 374
law 403
subst 376 225 279 402 404
* 1 147
= 148 406
refl 226
law 408
subst 407 225 279 402 409
subst 278 374 280 405 410
subst 278 280 242 373 411
refl 227
law 413
subst 277 226 242 412 414
subst 245 256 246 276 415
subst 245 246 243 255 416
subst 244 227 243 417 414
= 168 264
= 167 1
* 240 137
* 248 166
= 422 1
* 5 290
* 90 424
* 17 292
* 105 426
= 427 1
* 5 291
* 17 293
= 430 58
refl 429
law 432
subst 431 291 241 334 433
* 295 290
spec 301 290 307
* 126 290
* 124 292
* 1 292
= 438 439
refl 437
law 441
subst 440 126 295 316 442
= 1 438
spec 323 290 330
subst 444 437 425 445 442
subst 428 437 435 443 446
subst 428 435 429 436 447
subst 428 429 242 434 448
* 239 137
* 90 450
* 247 166
* 105 452
= 453 299
= 452 1
* 5 279
* 90 456
* 17 281
* 105 458
= 459 1
* 5 335
* 17 337
= 462 58
refl 461
law 464
subst 463 335 290 354 465
* 295 279
spec 301 279 307
* 126 279
* 124 281
* 1 281
= 470 471
refl 469
law 473
subst 472 126 295 316 474
= 1 470
spec 323 279 330
subst 476 469 457 477 474
subst 460 469 467 475 478
subst 460 467 461 468 479
subst 460 461 424 466 480
* 176 137
* 90 482
* 146 166
* 105 484
= 485 299
= 484 1
* 5 295
* 90 488
* 17 297
* 105 490
= 491 1
* 5 378
* 17 379
= 494 58
refl 493
law 496
subst 495 378 279 393 497
* 295 295
spec 301 295 307
* 126 295
* 124 297
* 1 297
= 502 503
refl 501
law 505
subst 504 126 295 316 506
= 1 502
spec 323 295 330
subst 508 501 489 509 506
subst 492 501 499 507 510
subst 492 499 493 500 511
subst 492 493 456 498 512
* 90 137
* 90 514
* 105 166
* 105 516
= 517 299
= 516 1
* 5 126
* 17 124
= 521 58
refl 520
law 523
subst 522 126 295 316 524
* 295 5
spec 301 5 307
* 126 5
* 124 17
* 1 17
= 529 530
refl 528
law 532
subst 531 126 295 316 533
= 1 529
spec 323 5 330
subst 535 528 514 536 533
subst 519 528 526 534 537
subst 519 526 520 527 538
subst 519 520 488 525 539
refl 515
law 541
subst 518 514 488 540 542
spec 360 137 361
subst 487 515 489 543 544
subst 487 489 456 513 545
refl 483
law 547
subst 486 482 456 546 548
* 247 1
* 105 358
= 550 551
spec 328 176 329
spec 552 137 553
subst 455 483 457 549 554
subst 455 457 424 481 555
refl 451
law 557
subst 454 450 424 556 558
* 248 1
* 105 550
= 560 561
spec 328 239 329
spec 562 137 563
subst 423 451 425 559 564
subst 423 425 242 449 565
* 1 166
= 167 567
spec 360 176 361
refl 228
law 570
subst 568 198 240 569 571
subst 420 421 242 566 572
refl 229
law 574
subst 419 228 242 573 575
subst 235 256 246 276 576
subst 235 246 243 255 577
subst 235 243 227 418 578
mp 234 238 579
mp 173 233 580
+ 161 1
= 582 161
imp 583 77
all 584
imp 585 77
* 208 166
* 175 587
* 208 174
* 589 17
* 590 152
* 155 591
+ 592 174
+ 588 593
= 187 594
imp 595 77
all 596
imp 597 77
+ 594 1
= 599 5
imp 600 77
all 601
imp 602 77
imp 603 191
imp 598 604
* 209 105
* 606 606
s 607
+ 608 1
= 609 17
imp 610 77
all 611
imp 612 77
= 609 5
imp 614 77
all 615
imp 616 77
imp 86 617
imp 613 618
all 619
spec 103 227 230
spec 620 207 621
spec 605 207 622
+ 126 105
* 624 624
+ 625 1
= 626 161
imp 627 77
all 628
imp 629 77
= 150 625
imp 631 77
all 632
imp 633 77
+ 124 152
* 635 635
= 187 636
imp 637 77
all 638
imp 639 77
+ 636 1
= 641 5
imp 642 77
all 643
imp 644 77
imp 645 191
imp 640 646
+ 58 90
* 648 648
spec 620 649 621
spec 647 207 650
s 147
* 652 652
+ 653 1
= 654 625
imp 655 77
all 656
imp 657 77
= 150 653
imp 659 77
all 660
imp 661 77
s 180
* 663 663
= 187 664
imp 665 77
all 666
imp 667 77
+ 664 1
= 669 5
imp 670 77
all 671
imp 672 77
imp 673 191
imp 668 674
s 225
* 676 676
spec 620 677 621
spec 675 649 678
spec 144 225 230
mp 662 679 680
+ 652 1
= 682 624
imp 683 77
all 684
imp 685 77
+ 663 1
= 687 635
imp 688 77
all 689
imp 690 77
= 687 5
imp 692 77
all 693
imp 694 77
* 635 5
= 669 696
imp 697 77
all 698
imp 699 77
imp 695 700
imp 691 701
s 606
+ 703 1
* 152 90
+ 705 208
= 704 706
imp 707 77
all 708
imp 709 77
* 703 17
+ 711 1
* 706 5
= 712 713
imp 714 77
all 715
imp 716 77
imp 86 717
imp 710 718
all 719
v n7
* 721 721
* 722 152
s 723
+ 724 1
= 725 90
imp 726 77
all 727
imp 728 77
* 724 17
+ 730 1
= 731 126
imp 732 77
all 733
imp 734 77
imp 86 735
imp 729 736
all 737
all 738
spec 135 676 230
spec 739 648 740
spec 720 676 741
spec 702 648 742
mp 686 743 230
mp 686 744 230
mp 658 681 745
mp 634 651 746
* 126 126
* 126 105
* 155 749
+ 750 146
+ 748 751
+ 752 1
= 753 161
imp 754 77
all 755
imp 756 77
= 626 752
imp 758 77
all 759
imp 760 77
* 124 124
* 124 152
* 155 763
+ 764 174
+ 762 765
= 641 766
imp 767 77
all 768
imp 769 77
+ 766 1
= 771 5
imp 772 77
all 773
imp 774 77
imp 775 645
imp 770 776
* 706 706
+ 778 1
= 779 17
imp 780 77
all 781
imp 782 77
= 779 5
imp 784 77
all 785
imp 786 77
imp 86 787
imp 783 788
all 789
* 58 58
* 58 90
* 155 792
+ 793 176
+ 791 794
spec 103 649 230
spec 790 795 796
spec 777 207 797
= 649 795
= 625 1
imp 800 645
spec 88 649 230
spec 801 795 802
* 1 567
* 17 90
* 1 805
+ 806 176
+ 806 807
+ 804 808
= 1 752
= 752 1
+ 804 794
+ 456 751
+ 456 1
= 813 814
= 751 1
+ 806 806
+ 817 176
* 90 105
* 5 819
+ 820 820
+ 821 1
+ 820 1
+ 820 823
= 822 824
* 105 152
* 17 826
+ 827 5
+ 828 1
+ 827 8
= 829 830
all 831
spec 23 806 230
spec 832 806 833
spec 825 176 834
+ 1 146
= 751 836
= 750 1
+ 39 39
* 839 806
* 839 820
= 841 1
* 39 806
+ 843 843
* 39 820
+ 845 845
= 846 1
+ 806 843
+ 820 845
= 849 823
spec 44 806 230
refl 848
law 852
subst 850 843 806 851 853
+ 1 845
= 846 855
refl 844
law 857
subst 856 843 806 851 858
subst 847 848 817 854 859
* 839 1
+ 43 43
= 861 862
+ 39 5
* 864 1
+ 43 47
= 865 866
all 867
spec 68 39 230
spec 868 39 869
spec 863 806 870
subst 842 844 817 860 871
* 839 792
* 839 749
= 874 861
= 749 1
* 530 90
* 295 1
* 90 1
* 5 879
= 878 880
spec 74 1 230
spec 73 17 882
spec 881 90 883
= 749 313
* 1 90
= 879 886
spec 54 17 230
spec 887 1 888
refl 792
law 890
subst 885 58 530 889 891
subst 876 877 806 884 892
refl 873
law 894
subst 875 792 806 893 895
* 1 749
= 750 897
= 1 839
= 839 1
+ 39 0
s 901
= 902 264
add0 39
law 904
refl 902
law 906
subst 903 901 39 905 907
addS 39 0
law 909
subst 900 902 155 908 910
refl 839
law 912
subst 899 839 155 911 913
refl 793
law 915
subst 898 155 839 914 916
subst 838 873 840 896 917
subst 838 840 817 872 918
refl 794
law 920
subst 837 793 817 919 921
subst 816 818 808 835 922
refl 812
law 924
subst 815 794 808 923 925
+ 1 751
= 752 927
= 748 1
* 530 530
= 499 1
* 17 530
* 1 932
= 493 47
= 378 1
* 530 17
spec 881 17 883
* 58 17
= 383 886
refl 938
law 940
subst 939 58 530 889 941
= 1 383
* 105 5
* 944 1
* 105 47
= 945 946
all 947
spec 74 17 230
spec 948 1 949
spec 304 17 950
subst 943 938 932 951 941
subst 935 938 936 942 952
subst 935 936 567 937 953
refl 933
law 955
subst 934 932 567 954 956
spec 881 530 883
subst 931 933 804 957 958
* 530 58
* 295 126
= 961 878
refl 960
law 963
subst 962 58 530 889 964
* 1 126
= 748 966
refl 791
law 968
subst 967 58 530 889 969
subst 929 960 930 965 970
subst 929 930 804 959 971
refl 795
law 973
subst 928 791 804 972 974
subst 811 812 809 926 975
subst 810 795 809 976 974
+ 530 90
* 978 978
+ 295 105
* 980 980
= 981 1
+ 804 806
+ 983 807
+ 456 820
+ 985 1
+ 456 823
= 986 987
+ 458 5
+ 989 1
+ 458 8
= 990 991
all 992
spec 23 804 230
spec 993 806 994
spec 988 807 995
* 530 978
* 90 978
+ 997 998
* 295 980
* 105 980
+ 1000 1001
= 1002 1
+ 983 998
+ 985 1001
= 1005 986
= 1001 1
* 90 530
+ 1008 176
* 105 295
+ 1010 146
= 1011 836
= 1010 1
* 90 17
* 1 1014
* 105 90
* 5 1016
= 1017 47
spec 314 17 315
refl 1015
law 1020
subst 1018 1014 805 1019 1021
* 886 17
* 5 105
* 1024 1
* 5 299
= 1025 1026
spec 73 90 882
spec 1027 17 1028
* 879 17
* 944 90
= 1031 886
spec 314 1 315
refl 1030
law 1034
subst 1032 879 886 1033 1035
= 1 1031
spec 328 1 329
spec 947 17 1038
subst 1037 1030 1008 1039 1035
subst 1013 1030 1023 1036 1040
subst 1013 1023 1015 1029 1041
subst 1013 1015 806 1022 1042
refl 1009
law 1044
subst 1012 1008 806 1043 1045
+ 295 1
* 105 1047
+ 1010 299
= 1048 1049
* 152 8
* 152 1
+ 324 1052
= 1051 1053
all 1054
spec 62 90 230
spec 1055 530 1056
spec 1050 90 1057
subst 1007 1009 807 1046 1058
refl 1004
law 1060
subst 1006 998 807 1059 1061
+ 1 1001
= 1002 1063
= 1000 1
+ 930 877
* 295 105
+ 499 1067
= 1068 1
+ 804 877
+ 456 1067
= 1071 814
refl 1070
law 1073
subst 1072 877 806 884 1074
+ 1 1067
= 1068 1076
refl 1066
law 1078
subst 1077 930 804 959 1079
subst 1069 1070 983 1075 1080
* 295 1047
+ 499 878
= 1082 1083
* 297 8
* 297 5
+ 1086 298
= 1085 1087
all 1088
spec 62 530 230
spec 1089 530 1090
spec 1084 90 1091
subst 1065 1066 983 1081 1092
refl 999
law 1094
subst 1064 997 983 1093 1095
subst 1003 1004 984 1062 1096
* 980 1
+ 878 299
= 1098 1099
+ 297 5
* 1101 1
+ 298 47
= 1102 1103
all 1104
spec 68 530 230
spec 1105 90 1106
spec 1100 978 1107
subst 982 999 984 1097 1108
subst 982 984 809 996 1109
* 978 648
* 980 624
= 1112 1098
+ 1 105
= 624 1114
refl 648
law 1116
subst 1115 58 530 889 1117
refl 1111
law 1119
subst 1113 648 978 1118 1120
* 1 624
= 625 1122
refl 649
law 1124
subst 1123 648 978 1118 1125
subst 800 1111 979 1121 1126
subst 800 979 809 1110 1127
subst 800 809 795 977 1128
mp 799 803 1129
mp 761 798 1130
= 771 594
imp 1132 77
all 1133
imp 1134 77
imp 603 775
imp 1135 1136
* 705 705
* 705 208
* 155 1139
+ 1140 209
+ 1138 1141
+ 1142 1
= 1143 17
imp 1144 77
all 1145
imp 1146 77
= 1143 5
imp 1148 77
all 1149
imp 1150 77
imp 86 1151
imp 1147 1152
all 1153
spec 103 795 230
spec 1154 207 1155
spec 1137 207 1156
+ 751 1
= 1158 160
imp 1159 77
all 1160
imp 1161 77
+ 748 1
= 1163 154
imp 1164 77
all 1165
imp 1166 77
+ 762 1
= 1168 588
imp 1169 77
all 1170
imp 1171 77
+ 765 1
= 1173 5
imp 1174 77
all 1175
imp 1176 77
+ 588 5
= 771 1178
imp 1179 77
all 1180
imp 1181 77
imp 1177 1182
imp 1172 1183
+ 1138 1
* 721 176
* 210 1186
= 1185 1187
imp 1188 77
all 1189
imp 1190 77
+ 1138 17
+ 1192 1
+ 1187 5
= 1193 1194
imp 1195 77
all 1196
imp 1197 77
imp 86 1198
imp 1191 1199
all 1200
* 208 105
* 1202 1202
+ 1203 1
= 1204 90
imp 1205 77
all 1206
imp 1207 77
+ 1203 17
+ 1209 1
= 1210 113
imp 1211 77
all 1212
imp 1213 77
imp 86 1214
imp 1208 1215
all 1216
all 1217
spec 122 791 230
spec 1218 201 1219
spec 1201 794 1220
spec 1184 206 1221
+ 482 1
= 1223 154
imp 1224 77
all 1225
imp 1226 77
= 1163 482
imp 1228 77
all 1229
imp 1230 77
= 1168 484
imp 1232 77
all 1233
imp 1234 77
+ 484 1
= 1236 5
imp 1237 77
all 1238
imp 1239 77
= 1168 5
imp 1241 77
all 1242
imp 1243 77
imp 1240 1244
imp 1235 1245
= 1185 17
imp 1247 77
all 1248
imp 1249 77
= 1185 5
imp 1251 77
all 1252
imp 1253 77
imp 86 1254
imp 1250 1255
all 1256
* 166 199
spec 103 791 230
spec 1257 1258 1259
spec 1246 201 1260
= 791 1258
imp 929 1244
spec 88 791 230
spec 1263 1258 1264
= 1 482
= 482 1
* 1 530
* 17 1268
= 489 1
* 58 530
* 1 295
= 501 1272
refl 1271
law 1274
subst 1273 58 530 889 1275
= 1 501
spec 304 530 950
subst 1277 1271 1269 1278 1275
subst 1270 1271 930 1276 1279
subst 1270 930 933 958 1280
subst 1270 933 804 957 1281
* 17 199
* 17 1283
= 515 879
= 514 1
* 1 58
= 520 47
refl 1287
law 1289
subst 1288 58 530 889 1290
* 530 1
spec 881 1 883
* 58 1
= 528 52
refl 1294
law 1296
subst 1295 58 530 889 1297
= 1 528
spec 304 1 950
subst 1299 1294 1283 1300 1297
subst 1286 1294 1292 1298 1301
subst 1286 1292 1287 1293 1302
subst 1286 1287 1268 1291 1303
refl 1284
law 1305
subst 1285 1283 1268 1304 1306
* 176 1
* 90 879
= 1308 1309
spec 948 17 949
spec 1310 199 1311
subst 1267 1284 1269 1307 1312
subst 1267 1269 804 1282 1313
refl 1258
law 1315
subst 1266 1258 804 1314 1316
subst 929 804 1258 1317 972
mp 1262 1265 1318
mp 1231 1261 1319
* 152 151
* 1321 137
+ 1322 1
= 1323 154
imp 1324 77
all 1325
imp 1326 77
= 1223 1322
imp 1328 77
all 1329
imp 1330 77
* 208 175
* 1332 166
= 1236 1333
imp 1334 77
all 1335
imp 1336 77
+ 1333 1
= 1338 5
imp 1339 77
all 1340
imp 1341 77
imp 1342 1240
imp 1337 1343
* 174 176
+ 1345 1
= 1346 17
imp 1347 77
all 1348
imp 1349 77
= 1346 5
imp 1351 77
all 1352
imp 1353 77
imp 86 1354
imp 1350 1355
all 1356
* 105 198
* 1358 199
spec 103 1258 230
spec 1357 1359 1360
spec 1344 201 1361
+ 137 1
= 1363 137
imp 1364 77
all 1365
imp 1366 77
+ 176 1
= 1368 1321
imp 1369 77
all 1370
imp 1371 77
+ 146 1
= 1373 1332
imp 1374 77
all 1375
imp 1376 77
+ 166 1
= 1378 5
imp 1379 77
all 1380
imp 1381 77
* 1332 5
= 1236 1383
imp 1384 77
all 1385
imp 1386 77
imp 1382 1387
imp 1377 1388
+ 174 1
* 721 210
= 1390 1391
imp 1392 77
all 1393
imp 1394 77
* 174 17
+ 1396 1
* 1391 5
= 1397 1398
imp 1399 77
all 1400
imp 1401 77
imp 86 1402
imp 1395 1403
all 1404
+ 209 1
= 1406 90
imp 1407 77
all 1408
imp 1409 77
* 209 17
+ 1411 1
= 1412 126
imp 1413 77
all 1414
imp 1415 77
imp 86 1416
imp 1410 1417
all 1418
all 1419
spec 135 166 230
spec 1420 1358 1421
spec 1405 199 1422
spec 1389 199 1423
mp 1372 1424 230
spec 80 199 230
mp 1367 1425 1426
mp 1331 1362 1427
= 1359 201
= 1322 1
imp 1430 1342
spec 88 1359 230
spec 1431 201 1432
* 90 819
* 90 1434
* 90 1435
* 1 1436
* 1 1437
= 1 154
= 154 1
* 1 313
* 240 1441
* 5 152
* 5 1443
* 248 1444
= 1445 1
* 1 1435
* 1 1447
* 90 1448
* 105 826
* 105 1450
* 5 1451
* 5 1452
* 105 1453
= 1454 1
* 90 1447
* 1 1456
* 105 1452
* 5 1458
= 1459 47
= 1458 1
* 886 1435
spec 1027 1435 1028
* 879 1435
* 944 1451
* 1 1451
= 1465 1466
refl 1464
law 1468
subst 1467 879 886 1033 1469
= 1 1465
spec 947 1435 1038
subst 1471 1464 1456 1472 1469
subst 1461 1464 1462 1470 1473
subst 1461 1462 1437 1463 1474
refl 1457
law 1476
subst 1460 1456 1437 1475 1477
* 886 1447
spec 1027 1447 1028
* 879 1447
* 944 1452
* 1 1452
= 1482 1483
refl 1481
law 1485
subst 1484 879 886 1033 1486
= 1 1482
spec 947 1447 1038
subst 1488 1481 1449 1489 1486
subst 1455 1481 1479 1487 1490
subst 1455 1479 1457 1480 1491
subst 1455 1457 1438 1478 1492
* 239 1441
* 90 1494
* 247 1444
* 105 1496
= 1497 299
= 1496 1
* 1 1434
* 1 1500
* 90 1501
* 5 1450
* 5 1503
* 105 1504
= 1505 1
* 90 1500
* 1 1507
* 105 1503
* 5 1509
= 1510 47
= 1509 1
* 886 1434
spec 1027 1434 1028
* 879 1434
* 944 1450
* 1 1450
= 1516 1517
refl 1515
law 1519
subst 1518 879 886 1033 1520
= 1 1516
spec 947 1434 1038
subst 1522 1515 1507 1523 1520
subst 1512 1515 1513 1521 1524
subst 1512 1513 1447 1514 1525
refl 1508
law 1527
subst 1511 1507 1447 1526 1528
* 886 1500
spec 1027 1500 1028
* 879 1500
* 944 1503
* 1 1503
= 1533 1534
refl 1532
law 1536
subst 1535 879 886 1033 1537
= 1 1533
spec 947 1500 1038
subst 1539 1532 1502 1540 1537
subst 1506 1532 1530 1538 1541
subst 1506 1530 1508 1531 1542
subst 1506 1508 1448 1529 1543
* 176 1441
* 90 1545
* 146 1444
* 105 1547
= 1548 299
= 1547 1
* 1 819
* 1 1551
* 90 1552
* 5 826
* 5 1554
* 105 1555
= 1556 1
* 90 1551
* 1 1558
* 105 1554
* 5 1560
= 1561 47
= 1560 1
* 886 819
spec 1027 819 1028
* 879 819
* 944 826
* 1 826
= 1567 1568
refl 1566
law 1570
subst 1569 879 886 1033 1571
= 1 1567
spec 947 819 1038
subst 1573 1566 1558 1574 1571
subst 1563 1566 1564 1572 1575
subst 1563 1564 1500 1565 1576
refl 1559
law 1578
subst 1562 1558 1500 1577 1579
* 886 1551
spec 1027 1551 1028
* 879 1551
* 944 1554
* 1 1554
= 1584 1585
refl 1583
law 1587
subst 1586 879 886 1033 1588
= 1 1584
spec 947 1551 1038
subst 1590 1583 1553 1591 1588
subst 1557 1583 1581 1589 1592
subst 1557 1581 1559 1582 1593
subst 1557 1559 1501 1580 1594
* 90 1441
* 90 1596
* 105 1444
* 105 1598
= 1599 299
= 1598 1
* 90 313
* 1 1602
* 105 1443
* 5 1604
= 1605 47
= 1604 1
* 886 105
spec 1027 105 1028
* 879 105
* 944 152
* 1 152
= 1611 1612
refl 1610
law 1614
subst 1613 879 886 1033 1615
= 1 1611
spec 947 105 1038
subst 1617 1610 1602 1618 1615
subst 1607 1610 1608 1616 1619
subst 1607 1608 1551 1609 1620
refl 1603
law 1622
subst 1606 1602 1551 1621 1623
* 886 313
spec 1027 313 1028
* 879 313
* 944 1443
* 1 1443
= 1628 1629
refl 1627
law 1631
subst 1630 879 886 1033 1632
= 1 1628
spec 947 313 1038
subst 1634 1627 1596 1635 1632
subst 1601 1627 1625 1633 1636
subst 1601 1625 1603 1626 1637
subst 1601 1603 1552 1624 1638
refl 1597
law 1640
subst 1600 1596 1552 1639 1641
spec 360 1441 361
subst 1550 1597 1553 1642 1643
subst 1550 1553 1501 1595 1644
refl 1546
law 1646
subst 1549 1545 1501 1645 1647
spec 552 1441 553
subst 1499 1546 1502 1648 1649
subst 1499 1502 1448 1544 1650
refl 1495
law 1652
subst 1498 1494 1448 1651 1653
spec 562 1441 563
subst 1446 1495 1449 1654 1655
subst 1446 1449 1438 1493 1656
* 240 200
* 248 153
= 1659 560
= 153 1
* 1 299
* 5 324
= 1663 47
= 1052 1612
spec 54 105 230
spec 1665 1 1666
refl 1662
law 1668
subst 1664 299 313 1667 1669
* 313 1
* 1443 1
* 5 1052
= 1672 1673
spec 73 105 882
spec 1674 1 1675
* 299 1
* 324 5
= 1678 52
refl 1677
law 1680
subst 1679 299 313 1667 1681
= 1 1678
* 208 5
* 1684 1
* 208 47
= 1685 1686
all 1687
spec 74 105 230
spec 1688 1 1689
spec 327 1 1690
subst 1683 1677 200 1691 1681
subst 1661 1677 1671 1682 1692
subst 1661 1671 1662 1676 1693
subst 1661 1662 1441 1670 1694
refl 1658
law 1696
subst 1660 200 1441 1695 1697
* 1 153
= 154 1699
refl 201
law 1701
subst 1700 198 240 569 1702
subst 1440 1658 1442 1698 1703
subst 1440 1442 1438 1657 1704
subst 1439 201 1438 1705 1702
* 1436 199
* 105 1451
* 1708 137
= 1709 1
* 1435 199
* 90 1711
* 1451 137
* 105 1713
= 1714 299
= 1713 1
* 1434 199
* 90 1717
* 1450 137
* 105 1719
= 1720 299
= 1719 1
* 819 199
* 90 1723
* 826 137
* 105 1725
= 1726 299
= 1725 1
* 90 200
* 105 153
= 1730 299
refl 1729
law 1732
subst 1731 200 1441 1695 1733
* 826 1
* 105 1052
= 1735 1736
spec 328 105 329
spec 1737 199 1738
subst 1728 1729 1596 1734 1739
subst 1728 1596 1552 1639 1740
refl 1724
law 1742
subst 1727 1723 1552 1741 1743
* 1450 1
* 105 1735
= 1745 1746
spec 328 819 329
spec 1747 199 1748
subst 1722 1724 1553 1744 1749
subst 1722 1553 1501 1595 1750
refl 1718
law 1752
subst 1721 1717 1501 1751 1753
* 1451 1
* 105 1745
= 1755 1756
spec 328 1434 329
spec 1757 199 1758
subst 1716 1718 1502 1754 1759
subst 1716 1502 1448 1544 1760
refl 1712
law 1762
subst 1715 1711 1448 1761 1763
* 1708 1
* 105 1755
= 1765 1766
spec 328 1435 329
spec 1767 199 1768
subst 1710 1712 1449 1764 1769
subst 1710 1449 1438 1493 1770
* 1 137
= 1322 1772
= 1321 1
* 105 240
* 152 248
= 1776 1
* 105 239
* 90 1778
* 152 247
* 105 1780
= 1781 299
= 1780 1
* 90 202
* 105 156
= 1785 299
= 156 1
* 90 1016
* 152 105
* 105 1789
= 1790 299
spec 1665 90 1666
refl 1788
law 1793
subst 1791 1016 819 1792 1794
* 819 90
spec 1737 90 1738
* 1016 90
* 1789 105
= 1799 313
refl 1798
law 1801
subst 1800 1016 819 1792 1802
= 1 1799
* 1789 1
* 152 299
= 1805 1806
spec 1688 90 1689
spec 1807 90 1808
subst 1804 1798 202 1809 1802
subst 1787 1798 1796 1803 1810
subst 1787 1796 1788 1797 1811
subst 1787 1788 1434 1795 1812
refl 1784
law 1814
subst 1786 202 1434 1813 1815
* 819 176
spec 1737 176 1738
* 1016 176
* 1789 146
= 1820 345
refl 1819
law 1822
subst 1821 1016 819 1792 1823
= 1 1820
spec 1807 176 1808
subst 1825 1819 1778 1826 1823
subst 1783 1819 1817 1824 1827
subst 1783 1817 1784 1818 1828
subst 1783 1784 1435 1816 1829
refl 1779
law 1831
subst 1782 1778 1435 1830 1832
* 819 239
spec 1737 239 1738
* 1016 239
* 1789 247
= 1837 311
refl 1836
law 1839
subst 1838 1016 819 1792 1840
= 1 1837
spec 1807 239 1808
subst 1842 1836 1775 1843 1840
subst 1777 1836 1834 1841 1844
subst 1777 1834 1779 1835 1845
subst 1777 1779 1436 1833 1846
= 1321 1052
refl 1358
law 1849
subst 1848 198 240 569 1850
subst 1774 1775 1436 1847 1851
refl 1359
law 1853
subst 1773 1358 1436 1852 1854
subst 1430 1707 1438 1771 1855
subst 1430 1438 201 1706 1856
mp 1429 1433 1857
mp 1327 1428 1858
mp 1227 1320 1859
mp 1167 1222 1860
= 1373 146
imp 1862 77
all 1863
imp 1864 77
+ 750 1
= 1866 159
imp 1867 77
all 1868
imp 1869 77
+ 764 1
= 1871 592
imp 1872 77
all 1873
imp 1874 77
= 1390 5
imp 1876 77
all 1877
imp 1878 77
+ 592 5
= 1173 1880
imp 1881 77
all 1882
imp 1883 77
imp 1879 1884
imp 1875 1885
+ 1140 1
* 721 209
* 1888 90
* 1889 208
* 155 1890
= 1887 1891
imp 1892 77
all 1893
imp 1894 77
+ 1140 17
+ 1896 1
+ 1891 5
= 1897 1898
imp 1899 77
all 1900
imp 1901 77
imp 86 1902
imp 1895 1903
all 1904
* 1202 721
* 155 1906
+ 1907 1
= 1908 90
imp 1909 77
all 1910
imp 1911 77
+ 1907 17
+ 1913 1
= 1914 113
imp 1915 77
all 1916
imp 1917 77
imp 86 1918
imp 1912 1919
all 1920
all 1921
spec 122 793 230
spec 1922 205 1923
spec 1905 176 1924
spec 1886 176 1925
* 155 1024
* 90 1927
+ 1928 1
= 1929 159
imp 1930 77
all 1931
imp 1932 77
= 1866 1928
imp 1934 77
all 1935
imp 1936 77
* 17 152
* 155 1938
* 105 1939
= 1871 1940
imp 1941 77
all 1942
imp 1943 77
+ 1940 1
= 1945 5
imp 1946 77
all 1947
imp 1948 77
= 1871 5
imp 1950 77
all 1951
imp 1952 77
imp 1949 1953
imp 1944 1954
= 1887 17
imp 1956 77
all 1957
imp 1958 77
= 1887 5
imp 1960 77
all 1961
imp 1962 77
imp 86 1963
imp 1959 1964
all 1965
* 155 886
* 17 1967
spec 103 793 230
spec 1966 1968 1969
spec 1955 205 1970
= 793 1968
imp 838 1953
spec 88 793 230
spec 1973 1968 1974
= 1 1928
= 1928 1
+ 886 886
* 17 1978
+ 1024 1024
* 90 1980
= 1981 1
* 17 886
+ 1983 1983
* 90 1024
+ 1985 1985
= 1986 1
+ 806 1983
+ 820 1985
= 1989 823
= 1985 1
= 1 749
spec 304 90 950
subst 1992 792 1983 1993 891
subst 1991 792 877 892 1994
subst 1991 877 806 884 1995
refl 1988
law 1997
subst 1990 1983 806 1996 1998
+ 1 1985
= 1986 2000
refl 1984
law 2002
subst 2001 1983 806 1996 2003
subst 1987 1988 817 1999 2004
+ 1024 1
* 90 2006
+ 1985 879
= 2007 2008
* 105 8
+ 944 299
= 2010 2011
all 2012
spec 62 17 230
spec 2013 886 2014
spec 2009 886 2015
subst 1982 1984 817 2005 2016
= 1928 879
= 1927 1
* 839 886
* 839 1024
= 2021 1
* 39 886
+ 2023 2023
* 39 1024
+ 2025 2025
= 2026 1
+ 886 2023
+ 1024 2025
= 2029 2006
spec 44 886 230
refl 2028
law 2032
subst 2030 2023 886 2031 2033
+ 1 2025
= 2026 2035
refl 2024
law 2037
subst 2036 2023 886 2031 2038
subst 2027 2028 1978 2034 2039
spec 863 886 870
subst 2022 2024 1978 2040 2041
* 1 1024
= 1927 2043
refl 1967
law 2045
subst 2044 155 839 914 2046
subst 2019 2020 1978 2042 2047
refl 1968
law 2049
subst 2018 1967 1978 2048 2050
subst 1977 1979 817 2017 2051
subst 1976 1968 817 2052 2050
subst 838 817 1968 2053 919
mp 1972 1975 2054
mp 1937 1971 2055
* 156 1927
+ 2057 1
= 2058 159
imp 2059 77
all 2060
imp 2061 77
= 1929 2057
imp 2063 77
all 2064
imp 2065 77
* 589 1939
= 1945 2067
imp 2068 77
all 2069
imp 2070 77
+ 2067 1
= 2072 5
imp 2073 77
all 2074
imp 2075 77
imp 2076 1949
imp 2071 2077
* 90 208
* 155 2079
* 152 2080
+ 2081 1
= 2082 17
imp 2083 77
all 2084
imp 2085 77
= 2082 5
imp 2087 77
all 2088
imp 2089 77
imp 86 2090
imp 2086 2091
all 2092
* 202 1967
spec 103 1968 230
spec 2093 2094 2095
spec 2078 205 2096
+ 1927 1
= 2098 1927
imp 2099 77
all 2100
imp 2101 77
= 91 156
imp 2103 77
all 2104
imp 2105 77
= 106 589
imp 2107 77
all 2108
imp 2109 77
+ 1939 1
= 2111 5
imp 2112 77
all 2113
imp 2114 77
* 589 5
= 1945 2116
imp 2117 77
all 2118
imp 2119 77
imp 2115 2120
imp 2110 2121
+ 152 1
= 2123 1888
imp 2124 77
all 2125
imp 2126 77
* 152 17
+ 2128 1
* 1888 5
= 2129 2130
imp 2131 77
all 2132
imp 2133 77
imp 86 2134
imp 2127 2135
all 2136
+ 208 1
= 2138 90
imp 2139 77
all 2140
imp 2141 77
* 208 17
+ 2143 1
= 2144 126
imp 2145 77
all 2146
imp 2147 77
imp 86 2148
imp 2142 2149
all 2150
all 2151
spec 135 17 230
spec 2152 202 2153
spec 2137 1967 2154
spec 2122 1967 2155
mp 2106 2156 230
spec 80 1967 230
mp 2102 2157 2158
mp 2066 2097 2159
= 2094 205
= 2057 1
imp 2162 2076
spec 88 2094 230
spec 2163 205 2164
+ 1447 1447
= 1 159
= 159 1
* 839 1447
* 839 1452
= 2170 1
* 39 1447
+ 2172 2172
* 39 1452
+ 2174 2174
= 2175 1
+ 1447 2172
+ 1452 2174
+ 1452 1
= 2178 2179
spec 44 1447 230
refl 2177
law 2182
subst 2180 2172 1447 2181 2183
+ 1 2174
= 2175 2185
refl 2173
law 2187
subst 2186 2172 1447 2181 2188
subst 2176 2177 2166 2184 2189
spec 863 1447 870
subst 2171 2173 2166 2190 2191
* 839 204
* 839 158
= 2194 861
= 158 1
* 1500 90
* 1503 105
= 2198 1
* 1434 90
* 1 2200
* 1450 105
* 5 2202
= 2203 47
= 2202 1
* 90 1796
* 826 105
* 105 2207
= 2208 299
= 2207 1
subst 2210 1788 1434 1795 1797
refl 2206
law 2212
subst 2209 1796 1434 2211 2213
spec 1747 90 1748
subst 2205 2206 1435 2214 2215
refl 2201
law 2217
subst 2204 2200 1435 2216 2218
* 1503 1
* 5 1745
= 2220 2221
spec 73 1434 882
spec 2222 90 2223
subst 2199 2201 1447 2219 2224
= 158 313
= 157 1
* 1434 1
* 1450 5
= 2229 1
* 819 1
* 90 2231
* 826 5
* 105 2233
= 2234 299
= 2233 1
* 90 299
* 105 324
= 2238 299
refl 2237
law 2240
subst 2239 299 313 1667 2241
spec 1737 1 1738
subst 2236 2237 1602 2242 2243
subst 2236 1602 1551 1621 2244
refl 2232
law 2246
subst 2235 2231 1551 2245 2247
spec 1747 1 1748
subst 2230 2232 1558 2248 2249
subst 2230 1558 1500 1577 2250
= 157 52
refl 203
law 2253
subst 2252 202 1434 1813 2254
subst 2227 2228 1500 2251 2255
refl 204
law 2257
subst 2226 203 1500 2256 2258
subst 2196 2197 1447 2225 2259
refl 2193
law 2261
subst 2195 204 1447 2260 2262
* 1 158
= 159 2264
refl 205
law 2266
subst 2265 155 839 914 2267
subst 2168 2193 2169 2263 2268
subst 2168 2169 2166 2192 2269
subst 2167 205 2166 2270 2267
* 1434 1978
* 1450 1980
= 2273 1
* 1434 886
+ 2275 2275
* 1450 1024
+ 2277 2277
= 2278 1
+ 1447 2275
+ 1452 2277
= 2281 2179
= 2277 1
* 819 886
* 90 2284
* 826 1024
* 105 2286
= 2287 299
= 2286 1
* 105 886
* 90 2290
* 152 1024
* 105 2292
= 2293 299
= 2292 1
* 1 1016
* 5 1789
= 2297 47
refl 2296
law 2299
subst 2298 1016 819 1792 2300
* 313 90
spec 1674 90 1675
* 299 90
* 324 105
= 2305 313
refl 2304
law 2307
subst 2306 299 313 1667 2308
= 1 2305
spec 327 90 1690
subst 2310 2304 2290 2311 2308
subst 2295 2304 2302 2309 2312
subst 2295 2302 2296 2303 2313
subst 2295 2296 1551 2301 2314
refl 2291
law 2316
subst 2294 2290 1551 2315 2317
spec 1737 886 1738
subst 2289 2291 1558 2318 2319
subst 2289 1558 1500 1577 2320
refl 2285
law 2322
subst 2288 2284 1500 2321 2323
spec 1747 886 1748
subst 2283 2285 1507 2324 2325
subst 2283 1507 1447 1526 2326
refl 2280
law 2328
subst 2282 2275 1447 2327 2329
+ 1 2277
= 2278 2331
refl 2276
law 2333
subst 2332 2275 1447 2327 2334
subst 2279 2280 2166 2330 2335
* 1450 2006
+ 2277 1745
= 2337 2338
* 152 208
* 152 2340
* 2341 8
* 2341 5
* 2341 1
+ 2343 2344
= 2342 2345
all 2346
spec 62 1434 230
spec 2347 886 2348
spec 2339 886 2349
subst 2274 2276 2166 2336 2350
* 1434 1967
* 1450 1927
= 2353 1745
refl 2352
law 2355
subst 2354 1967 1978 2048 2356
* 1 1927
= 2057 2358
refl 2094
law 2360
subst 2359 202 1434 1813 2361
subst 2162 2352 2272 2357 2362
subst 2162 2272 2166 2351 2363
subst 2162 2166 205 2271 2364
mp 2161 2165 2365
mp 2062 2160 2366
mp 1933 2056 2367
mp 1870 1926 2368
spec 80 176 230
mp 1865 2369 2370
mp 1162 1861 2371
mp 757 1157 2372
= 207 207
= 161 1
imp 2375 603
spec 88 207 230
spec 2376 207 2377
refl 207
law 2379
mp 2374 2378 2380
mp 586 2373 2381
mp 757 1131 2382
mp 630 747 2383
mp 165 623 2384
mp 586 2385 2381
mp 165 581 2386
intro 2387
intro 2388
intro 2389
gen 2390
gen 2391
gen 2392
gen 2393
gen 2394
intro 2395
s 199
+ 1 1
+ 2397 2398
* 264 264
= 2399 2400
spec 142 2398 230
+ 5 5
+ 138 2403
= 2404 1
+ 1 199
+ 1 2406
+ 39 2407
= 1 140
= 140 1
+ 39 1
* 2411 2411
* 864 864
= 2413 1
+ 2411 2406
+ 864 1
+ 39 8
= 2416 2417
all 2418
spec 23 39 230
spec 2419 1 2420
spec 2418 2406 2421
* 39 2411
* 1 2411
+ 2423 2424
* 39 864
* 5 864
+ 2426 2427
= 2428 1
+ 2411 2424
+ 864 2427
= 2431 2416
= 2427 1
+ 40 199
* 5 39
+ 2435 137
+ 1 137
= 2436 2437
spec 41 1 230
refl 2434
law 2440
subst 2438 40 1 2439 2441
* 5 2411
+ 2435 47
= 2443 2444
spec 62 1 230
spec 61 39 2446
spec 2445 1 2447
subst 2433 2434 2406 2442 2448
refl 2430
law 2450
subst 2432 2424 2406 2449 2451
+ 1 2427
= 2428 2453
= 2426 1
* 39 39
+ 2456 43
* 39 5
+ 2456 2458
= 2459 1
+ 39 43
+ 39 2458
= 2462 2411
spec 44 1 230
refl 2461
law 2465
subst 2463 43 1 2464 2466
+ 1 2458
= 2459 2468
spec 44 39 230
refl 2457
law 2471
subst 2469 2456 39 2470 2472
subst 2460 2461 2411 2467 2473
= 2423 2457
* 39 8
+ 2458 43
= 2476 2477
all 2478
spec 62 39 230
spec 2479 39 2480
spec 2475 1 2481
subst 2455 2457 2411 2474 2482
refl 2425
law 2484
subst 2454 2423 2411 2483 2485
subst 2429 2430 2415 2452 2486
spec 868 1 869
spec 867 2411 2488
subst 2414 2425 2415 2487 2489
subst 2414 2415 2408 2422 2490
* 2411 264
* 864 6
= 2493 865
= 6 1
+ 1 39
spec 15 1 230
spec 14 39 2497
+ 5 39
= 1 2499
= 2499 1
+ 1 0
s 2502
+ 5 0
s 2504
= 2505 264
add0 1
law 2507
refl 2503
law 2509
subst 2506 2502 1 2508 2510
addS 1 0
law 2512
subst 2501 2503 264 2511 2513
refl 2496
law 2515
subst 2500 2496 264 2514 2516
subst 2495 2496 2411 2498 2517
refl 2492
law 2519
subst 2494 264 2411 2518 2520
* 1 6
= 140 2522
refl 2400
law 2524
subst 2523 264 2411 2518 2525
subst 2410 2492 2412 2521 2526
subst 2410 2412 2408 2491 2527
subst 2409 2400 2408 2528 2525
+ 39 199
+ 2530 2398
+ 39 137
+ 2532 2403
= 2533 1
+ 199 2398
+ 39 2535
+ 137 2403
+ 39 2537
= 2538 2411
= 2537 1
+ 199 1
+ 1 2541
+ 137 5
+ 5 2543
= 2544 8
= 1363 2437
spec 15 199 230
spec 2546 1 2547
refl 2542
law 2549
subst 2545 2541 2406 2548 2550
+ 137 8
+ 5 1363
= 2552 2553
+ 166 8
+ 5 1378
= 2555 2556
all 2557
spec 34 199 230
spec 2558 1 2559
spec 2554 1 2560
subst 2540 2542 2407 2551 2561
refl 2536
law 2563
subst 2539 2535 2407 2562 2564
+ 2532 1
+ 39 1363
= 2566 2567
spec 2419 199 2420
spec 2568 2398 2569
subst 2534 2536 2408 2565 2570
+ 1 2403
= 2404 2572
= 138 1
+ 199 39
spec 2546 39 2547
+ 137 39
= 1 2577
= 2577 1
+ 199 0
s 2580
+ 137 0
s 2582
= 2583 264
add0 199
law 2585
refl 2581
law 2587
subst 2584 2580 199 2586 2588
addS 199 0
law 2590
subst 2579 2581 2397 2589 2591
refl 2575
law 2593
subst 2578 2575 2397 2592 2594
subst 2574 2575 2530 2576 2595
refl 2399
law 2597
subst 2573 2397 2530 2596 2598
subst 2405 2531 2408 2571 2599
subst 2405 2408 2400 2529 2600
mp 2401 2402 2601
intro 2602
gen 2603
mp 145 2396 2604
intro 2605
+ 705 1
= 2607 124
imp 2608 77
all 2609
imp 2610 77
+ 1202 1
= 2612 705
imp 2613 77
all 2614
imp 2615 77
+ 295 299
+ 705 2617
= 2618 124
spec 2614 2617 230
+ 297 52
+ 1202 2621
= 2622 886
+ 152 5
= 1 152
+ 208 17
= 1 2626
refl 2624
law 2628
subst 2627 2624 105 230 2629
refl 105
law 2631
subst 2625 105 2624 2630 2632
* 2626 5
+ 297 2634
+ 1202 2635
* 2626 1
= 2636 2637
= 1 90
+ 105 5
= 1 2640
refl 91
law 2642
subst 2641 91 17 230 2643
refl 17
law 2645
subst 2639 17 91 2644 2646
= 2636 1
* 90 152
+ 295 2649
+ 1612 2650
+ 52 2651
* 2624 91
* 2626 2640
= 1 2654
= 2654 1
+ 5 152
+ 1 90
* 2657 2658
+ 17 208
+ 5 105
* 2660 2661
= 2662 1
+ 52 295
+ 1612 2649
+ 2664 2665
* 5 17
+ 2667 297
* 5 208
* 105 208
+ 2669 2670
+ 2668 2671
= 2672 1
+ 295 2665
+ 52 2674
+ 297 2671
+ 2667 2676
+ 2667 1
= 2677 2678
+ 2669 1
+ 297 2680
+ 297 1
+ 2669 2682
= 2681 2683
+ 2649 8
+ 2649 1
+ 5 2686
= 2685 2687
all 2688
spec 34 295 230
spec 2689 1612 2690
spec 2684 2649 2691
refl 2675
law 2693
subst 2679 2674 2651 2692 2694
+ 2668 1
+ 2667 2682
= 2696 2697
+ 805 5
+ 2699 1
+ 805 8
= 2700 2701
all 2702
spec 23 52 230
spec 2703 295 2704
spec 2698 2665 2705
subst 2673 2675 2652 2695 2706
* 5 2658
* 152 2658
+ 2708 2709
* 17 2661
* 208 2661
+ 2711 2712
= 2713 1
+ 2664 2709
+ 2668 2712
= 2716 2696
= 2712 1
+ 1052 705
+ 1684 1202
= 2720 1
+ 1612 705
+ 2669 1202
= 2723 2680
* 208 1
* 1 208
= 2725 2726
spec 54 152 230
spec 2727 90 2728
refl 2722
law 2730
subst 2724 705 2649 2729 2731
+ 1 1202
= 2720 2733
spec 2727 1 2728
refl 2719
law 2736
subst 2734 1052 1612 2735 2737
subst 2721 2722 2665 2732 2738
* 208 8
+ 1684 2725
= 2740 2741
* 721 8
* 721 5
* 721 1
+ 2744 2745
= 2743 2746
all 2747
spec 62 152 230
spec 2748 1 2749
spec 2742 90 2750
subst 2718 2719 2665 2739 2751
refl 2715
law 2753
subst 2717 2709 2665 2752 2754
+ 1 2712
= 2713 2756
= 2711 1
+ 47 295
+ 57 297
+ 1 297
= 2760 2761
= 58 530
spec 54 5 230
spec 2763 1 2764
refl 2759
law 2766
subst 2762 47 52 2765 2767
* 90 8
+ 126 879
= 2769 2770
all 2771
spec 62 5 230
spec 2772 1 2773
spec 60 90 2774
subst 2758 2759 2664 2768 2775
refl 2710
law 2777
subst 2757 2708 2664 2776 2778
subst 2714 2715 2666 2755 2779
* 2660 1
+ 58 2725
= 2781 2782
* 113 1
+ 879 47
= 2784 2785
all 2786
spec 68 5 230
spec 2787 152 2788
spec 2783 2658 2789
subst 2663 2710 2666 2780 2790
subst 2663 2666 2652 2707 2791
* 2657 91
* 2660 2640
= 2794 2781
= 106 1114
spec 15 90 230
spec 2796 1 2797
refl 2793
law 2799
subst 2795 91 2658 2798 2800
* 1 2640
= 2654 2802
+ 1 208
= 2138 2804
spec 15 152 230
spec 2805 5 2806
refl 2653
law 2808
subst 2803 2624 2657 2807 2809
subst 2656 2793 2659 2801 2810
subst 2656 2659 2652 2792 2811
subst 2655 2653 2652 2812 2809
+ 1612 295
+ 52 2814
+ 2649 2815
+ 2669 297
+ 2667 2817
+ 2670 2818
= 2819 1
+ 2649 2814
+ 52 2821
+ 2670 2817
+ 2667 2823
= 2824 2678
= 2823 1
+ 2649 295
+ 1612 2827
+ 2670 297
+ 2669 2829
= 2830 2680
+ 2670 1
+ 1 2670
= 2832 2833
spec 15 2649 230
spec 2834 295 2835
refl 2828
law 2837
subst 2831 2827 2650 2836 2838
+ 2670 2680
+ 2669 2832
= 2840 2841
* 152 721
+ 2843 8
+ 2843 1
+ 5 2845
= 2844 2846
all 2847
spec 34 2649 230
spec 2848 1612 2849
spec 2842 295 2850
subst 2826 2828 2651 2839 2851
refl 2822
law 2853
subst 2825 2821 2651 2852 2854
+ 2670 2678
+ 2667 2832
= 2856 2857
spec 2848 52 2849
spec 2858 2814 2859
subst 2820 2822 2652 2855 2860
* 2624 1
+ 295 2862
+ 2649 2863
+ 2670 2635
= 2865 2832
= 2635 1
+ 52 1612
+ 295 2868
+ 2667 2669
+ 297 2870
= 2871 1
+ 295 1612
+ 52 2873
+ 297 2669
+ 2667 2875
= 2876 2678
= 2682 2761
spec 15 295 230
spec 2878 1612 2879
refl 2874
law 2881
subst 2877 2873 2814 2880 2882
+ 297 2678
= 2884 2697
spec 2689 52 2690
spec 2885 1612 2886
subst 2872 2874 2815 2883 2887
= 2635 2682
= 2634 1
* 2657 1
* 2660 5
= 2892 1
+ 47 1052
+ 57 1684
= 2895 1
+ 52 1052
+ 2667 1684
= 2898 2678
refl 2897
law 2900
subst 2899 1052 1612 2735 2901
+ 1 1684
= 2895 2903
refl 2894
law 2905
subst 2904 47 52 2765 2906
subst 2896 2897 2868 2902 2907
spec 2783 1 2789
subst 2893 2894 2868 2908 2909
= 2634 52
refl 2862
law 2912
subst 2911 2624 2657 2807 2913
subst 2890 2891 2868 2910 2914
refl 2863
law 2916
subst 2889 2862 2868 2915 2917
subst 2867 2869 2815 2888 2918
refl 2864
law 2920
subst 2866 2863 2815 2919 2921
+ 1 2635
= 2636 2923
+ 705 2863
refl 2925
law 2926
subst 2924 705 2649 2729 2927
subst 2648 2864 2816 2922 2928
subst 2648 2816 2652 2861 2929
subst 2648 2652 2653 2813 2930
subst 2638 91 17 2647 2931
subst 2623 2624 105 2633 2932
mp 2619 2620 2933
intro 2934
mp 2616 230 2935
intro 2936
gen 2937
mp 94 230 2938
intro 2939
dne 2940
mp 2611 230 2941
intro 2942
gen 2943
mp 109 230 2944
intro 2945
dne 2946
intro 2947
intro 2948
gen 2949
gen 2950
gen 2951
gen 2952
mp 136 2606 2953
intro 2954
+ 152 90
+ 2956 1
= 2957 111
imp 2958 77
all 2959
imp 2960 77
+ 208 105
+ 2962 1
= 2963 2956
imp 2964 77
all 2965
imp 2966 77
+ 2956 8
= 2968 111
spec 2965 8 230
+ 2962 18
= 2971 2658
+ 2626 1
= 2971 2973
= 2971 1
+ 90 152
+ 5 2976
+ 1 2977
+ 2624 91
+ 2626 2640
= 1 2980
= 2980 1
+ 2657 2658
+ 2660 2661
= 2984 1
+ 1 2976
+ 5 2986
+ 90 8
+ 5 91
= 2988 2989
all 2990
spec 34 5 230
spec 2991 1 2992
spec 32 2976 2993
+ 152 2658
+ 5 2995
+ 208 2661
+ 17 2997
= 2998 25
= 2997 1
+ 1 2956
+ 5 2962
= 3002 8
spec 2805 90 2806
refl 3001
law 3005
subst 3003 2956 2976 3004 3006
+ 208 8
+ 5 2138
= 3008 3009
+ 721 8
+ 721 1
+ 5 3012
= 3011 3013
all 3014
spec 34 152 230
spec 3015 1 3016
spec 3010 90 3017
subst 3000 3001 2986 3007 3018
refl 2996
law 3020
subst 2999 2995 2986 3019 3021
+ 2660 1
+ 17 2138
= 3023 3024
+ 113 1
= 3026 2988
all 3027
spec 23 5 230
spec 3028 152 3029
spec 3025 2658 3030
subst 2985 2996 2987 3022 3031
subst 2985 2987 2978 2994 3032
+ 2657 91
+ 2660 2640
= 3035 3023
refl 3034
law 3037
subst 3036 91 2658 2798 3038
+ 1 2640
= 2980 3040
refl 2979
law 3042
subst 3041 2624 2657 2807 3043
subst 2982 3034 2983 3039 3044
subst 2982 2983 2978 3033 3045
subst 2981 2979 2978 3046 3043
+ 2976 13
+ 105 208
+ 5 17
+ 3049 3050
= 3051 1
+ 1 2657
+ 90 3053
+ 5 2660
+ 105 3055
= 3056 1
+ 90 2657
+ 1 3058
+ 105 2660
+ 5 3060
= 3061 8
+ 105 25
+ 17 106
= 3063 3064
+ 152 8
+ 5 2123
= 3066 3067
all 3068
spec 34 90 230
spec 3069 5 3070
spec 3065 152 3071
refl 3059
law 3073
subst 3062 3058 2977 3072 3074
+ 105 8
+ 5 106
= 3076 3077
spec 3069 1 3070
spec 3078 2657 3079
subst 3057 3059 2978 3075 3080
+ 152 13
+ 90 3082
+ 208 3050
+ 105 3084
= 3085 106
= 3084 1
+ 1 2624
+ 5 2626
= 3089 8
refl 3088
law 3091
subst 3090 2624 2657 2807 3092
spec 3010 5 3017
subst 3087 3088 3053 3093 3094
refl 3083
law 3096
subst 3086 3082 3053 3095 3097
+ 3049 1
+ 105 2138
= 3099 3100
+ 2624 1
= 3102 3066
all 3103
spec 23 90 230
spec 3104 152 3105
spec 3101 13 3106
subst 3052 3083 3054 3098 3107
subst 3052 3054 2978 3081 3108
+ 2976 8
+ 3049 18
= 3111 3099
+ 1 17
= 25 3113
spec 15 5 230
spec 3114 1 3115
refl 3110
law 3117
subst 3112 8 13 3116 3118
+ 1 18
= 2971 3120
refl 2968
law 3122
subst 3121 2956 2976 3004 3123
subst 2975 3110 3048 3119 3124
subst 2975 3048 2978 3109 3125
subst 2975 2978 2979 3047 3126
subst 2974 91 17 2647 3127
subst 2972 2624 105 2633 3128
mp 2969 2970 3129
intro 3130
mp 2967 230 3131
intro 3132
gen 3133
mp 94 230 3134
intro 3135
dne 3136
mp 2961 230 3137
intro 3138
gen 3139
mp 109 230 3140
intro 3141
dne 3142
intro 3143
intro 3144
gen 3145
gen 3146
gen 3147
gen 3148
mp 123 2955 3149
intro 3150
= 106 17
imp 3152 77
all 3153
imp 3154 77
= 2123 90
imp 3156 77
all 3157
imp 3158 77
= 3076 17
spec 3157 8 230
+ 152 18
= 3162 1
= 3162 13
= 1 105
+ 152 17
= 1 3166
refl 2640
law 3168
subst 3167 2640 90 230 3169
refl 90
law 3171
subst 3165 90 2640 3170 3172
+ 1 2661
+ 2640 1
+ 3166 5
= 1 3176
= 3176 1
+ 2661 1
+ 17 152
+ 3180 5
= 3181 1
+ 5 1114
spec 32 105 2993
+ 17 2624
= 3185 25
+ 1 152
= 2123 3187
spec 15 105 230
spec 3188 1 3189
refl 3077
law 3191
subst 3186 106 1114 3190 3192
+ 3180 1
+ 17 2123
= 3194 3195
spec 3028 105 3029
spec 3196 1 3197
subst 3182 3077 3183 3193 3198
subst 3182 3183 3174 3184 3199
= 3176 13
spec 3188 5 3189
refl 3175
law 3203
subst 3201 2640 2661 3202 3204
subst 3178 3179 3174 3200 3205
subst 3177 3175 3174 3206 3204
+ 105 13
+ 152 3050
= 3209 1
+ 5 3166
= 3211 8
refl 3040
law 3213
subst 3212 2640 2661 3202 3214
all 3010
spec 34 105 230
spec 3216 1 3217
spec 3068 5 3218
subst 3210 3040 3174 3215 3219
= 3162 2123
refl 3076
law 3222
subst 3221 8 13 3116 3223
subst 3163 3208 3174 3220 3224
subst 3163 3174 3175 3207 3225
subst 3164 2640 90 3173 3226
subst 3163 91 17 2647 3227
mp 3160 3161 3228
intro 3229
mp 3159 230 3230
intro 3231
gen 3232
mp 94 230 3233
intro 3234
dne 3235
mp 3155 230 3236
intro 3237
gen 3238
mp 94 230 3239
intro 3240
dne 3241
intro 3242
intro 3243
gen 3244
gen 3245
gen 3246
mp 104 3151 3247
intro 3248
= 2504 1
spec 84 0 230
+ 17 0
= 3252 1
add0 5
law 3254
subst 3253 5 1 230 3255
mp 3250 3251 3256
intro 3257
intro 3258
gen 3259
gen 3260
mp 89 3249 3261
intro 3262
= 2502 1
spec 78 0 230
mp 3264 3265 2508
intro 3266
gen 3267
mp 81 3263 3268
intro 3269
* 57 264
* 5 264
* 17 3272
= 3271 3273
imp 72 3274
all 3275
* 47 0
* 1 0
* 5 3278
= 3277 3279
ind 72
* 57 0
= 3282 1
= 0 1
* 5 0
* 17 0
= 3286 58
= 1 3285
mul0 1
law 3289
refl 3278
law 3291
subst 3288 3278 0 3290 3292
refl 3285
law 3294
subst 3287 0 3278 3293 3295
= 1 3286
mul0 5
law 3298
subst 3297 3285 0 3299 3295
subst 3284 3285 3279 3296 3300
mul0 47
law 3302
subst 3283 0 3279 3301 3303
mp 3280 3281 3304
* 1014 6
= 3306 1
+ 70 57
* 1014 5
+ 3309 1014
= 3310 1
+ 71 57
* 90 57
+ 3313 1014
= 3314 1
+ 47 5
* 17 3316
+ 57 17
* 90 3318
= 3319 879
* 17 6
= 1 3321
mulS 5 1
law 3323
refl 3272
law 3325
subst 3322 3272 3316 3324 3326
refl 3317
law 3328
subst 3320 3316 3272 3327 3329
= 1 3319
+ 57 1
* 90 3332
+ 3313 879
= 3333 3334
spec 2013 47 2014
spec 3335 5 3336
subst 3331 3317 3312 3337 3329
subst 3315 3317 3273 3330 3338
+ 1 1014
= 3310 3340
refl 3308
law 3342
subst 3341 70 71 230 3343
subst 3311 3312 3273 3339 3344
mulS 57 1
law 3346
subst 3307 3308 3273 3345 3347
intro 3348
gen 3349
mp 3276 3305 3350
gen 3351
gen 3352
mp 75 3270 3353
intro 3354
+ 90 17
* 3356 5
= 3357 1
* 1 18
* 5 3356
= 3360 1
+ 530 52
+ 295 2667
= 3363 1
+ 58 52
+ 126 2667
+ 126 1
= 3366 3367
spec 54 1 230
spec 53 5 3369
refl 3365
law 3371
subst 3368 52 47 3370 3372
+ 1 2667
= 3363 3374
spec 53 17 3369
refl 3362
law 3377
subst 3375 530 58 3376 3378
subst 3364 3365 65 3373 3379
* 5 91
+ 295 47
= 3381 3382
spec 61 17 2446
spec 3383 5 3384
subst 3361 3362 65 3380 3385
* 3356 1
* 1 3356
= 3387 3388
spec 54 18 230
spec 3389 1 3390
subst 3358 3359 65 3386 3391
gen 3392
gen 3393
gen 3394
mp 69 3355 3395
intro 3396
+ 5 264
* 17 3398
* 17 264
+ 57 3400
= 3399 3401
imp 60 3402
all 3403
* 5 2502
+ 47 3285
= 3405 3406
ind 60
* 17 2504
= 3409 1
= 57 1
+ 47 0
+ 57 0
= 3413 3332
refl 3412
law 3415
subst 3414 0 3285 3300 3416
= 1 3413
add0 47
law 3419
subst 3418 3412 47 3420 3416
subst 3411 3412 3406 3417 3421
= 3409 58
refl 3405
law 3424
subst 3423 2502 1 2508 3425
subst 3410 47 3406 3422 3426
mp 3407 3408 3427
+ 17 6
* 90 3429
= 3430 1
* 17 9
s 18
* 90 3433
= 3434 1
+ 56 17
* 90 18
+ 3437 90
= 3438 1
+ 59 17
+ 1014 126
+ 3441 90
= 3442 1
+ 58 17
+ 57 3444
+ 126 90
+ 1014 3446
+ 1014 1
= 3447 3448
* 90 6
= 1 3450
mulS 17 1
law 3452
refl 3400
law 3454
subst 3451 3400 3444 3453 3455
refl 3445
law 3457
subst 3449 3444 3400 3456 3458
+ 3441 1
+ 1014 3367
= 3460 3461
+ 1016 5
+ 3463 1
+ 1016 8
= 3464 3465
all 3466
spec 23 57 230
spec 3467 58 3468
spec 3462 17 3469
subst 3443 3445 3401 3459 3470
= 3438 2658
refl 3436
law 3473
subst 3472 56 59 230 3474
subst 3439 3440 3401 3471 3475
mulS 17 8
law 3477
subst 3435 3436 3401 3476 3478
= 3430 879
addS 5 1
law 3481
refl 3399
law 3483
subst 3480 3398 9 3482 3484
subst 3431 3432 3401 3479 3485
intro 3486
gen 3487
mp 3404 3428 3488
gen 3489
gen 3490
mp 63 3397 3491
intro 3492
* 264 5
= 3272 3494
imp 53 3495
all 3496
= 3278 36
ind 53
= 3285 1
* 0 5
= 1 3501
spec 37 1 230
refl 36
law 3504
subst 3502 36 0 3503 3505
subst 3500 0 36 3506 3290
mp 3498 3499 3507
= 3321 1
= 3318 1
+ 52 5
* 6 17
= 1 3512
spec 50 1 230
spec 49 5 3514
refl 3494
law 3516
subst 3513 3494 3511 3515 3517
= 3318 3113
refl 3316
law 3520
subst 3519 47 52 230 3521
subst 3510 3511 3494 3518 3522
subst 3509 3316 3494 3523 3324
intro 3524
gen 3525
mp 3497 3508 3526
gen 3527
mp 55 3493 3528
intro 3529
* 6 264
+ 3272 264
= 3531 3532
imp 49 3533
all 3534
* 264 0
+ 3278 0
= 3536 3537
ind 49
* 6 0
= 3540 1
+ 3285 0
= 1 3542
add0 3278
law 3544
refl 3537
law 3546
subst 3543 3537 3278 3545 3547
subst 3284 3278 3537 3548 3293
mul0 264
law 3550
subst 3541 0 3537 3549 3551
mp 3538 3539 3552
s 17
* 3554 6
= 3555 1
+ 46 6
* 3554 5
+ 3558 3554
= 3559 1
+ 48 6
+ 57 5
+ 3562 3554
= 3563 1
+ 48 5
s 3565
+ 3562 17
s 3567
= 3568 1
+ 3316 1
s 3570
+ 3318 5
s 3572
= 3573 1
+ 3316 264
+ 3318 6
+ 1 6
= 3576 3577
refl 3575
law 3579
subst 3578 3316 3272 3327 3580
= 1 3576
addS 3316 1
law 3583
subst 3582 3575 3571 3584 3580
subst 3574 3575 3532 3581 3585
= 3568 264
+ 3562 1
+ 3332 5
= 3588 3589
+ 1014 5
+ 3591 1
+ 3448 5
= 3592 3593
all 3594
spec 29 47 230
spec 3595 1 3596
spec 3590 5 3597
refl 3566
law 3599
subst 3587 3565 3570 3598 3600
subst 3569 3571 3532 3586 3601
addS 48 5
law 3603
subst 3564 3566 3532 3602 3604
+ 1 3554
= 3559 3606
refl 3557
law 3608
subst 3607 46 48 230 3609
subst 3560 3561 3532 3605 3610
mulS 6 1
law 3612
subst 3556 3557 3532 3611 3613
intro 3614
gen 3615
mp 3535 3553 3616
gen 3617
mp 51 3530 3618
intro 3619
* 39 264
= 3621 264
imp 44 3622
all 3623
* 39 0
= 3625 0
ind 44
mul0 39
law 3628
mp 3626 3627 3629
* 39 6
= 3631 1
+ 43 39
+ 2458 39
= 3634 1
+ 43 0
s 3636
+ 2458 0
s 3638
= 3639 1
s 43
s 2458
= 3642 264
refl 3641
law 3644
subst 3643 43 1 230 3645
= 3639 264
add0 43
law 3648
refl 3637
law 3650
subst 3647 3636 43 3649 3651
subst 3640 3641 264 3646 3652
addS 43 0
law 3654
subst 3635 3637 264 3653 3655
mulS 39 1
law 3657
subst 3632 3633 264 3656 3658
intro 3659
gen 3660
mp 3624 3630 3661
mp 45 3620 3662
intro 3663
= 2435 1
+ 3278 1
+ 3285 5
= 3667 1
spec 3 1 230
= 3667 13
refl 3666
law 3671
subst 3670 3278 0 3290 3672
subst 3668 2 1 3669 3673
mulS 1 0
law 3675
subst 3665 3666 1 3674 3676
gen 3677
mp 42 3664 3678
intro 3679
* 0 264
= 3681 0
imp 37 3682
all 3683
* 0 0
= 3685 0
ind 37
mul0 0
law 3688
mp 3686 3687 3689
* 0 6
= 3691 1
+ 36 0
+ 3501 0
= 3694 1
add0 36
law 3696
subst 3695 36 0 230 3697
mulS 0 1
law 3699
subst 3692 3693 0 3698 3700
intro 3701
gen 3702
mp 3684 3690 3703
mp 38 3680 3704
intro 3705
+ 90 18
= 3707 1
+ 3356 5
= 3709 1
+ 3050 1
+ 17 90
+ 3712 1
+ 17 91
= 3713 3714
spec 3028 17 3029
spec 3715 1 3716
= 3709 13
= 91 2658
spec 15 17 230
spec 3719 5 3720
refl 19
law 3722
subst 3718 18 3050 3721 3723
subst 3710 3711 31 3717 3724
= 1 3709
+ 3356 1
+ 90 25
= 3727 3728
= 3175 3076
all 3730
spec 23 17 230
spec 3731 5 3732
spec 3729 1 3733
subst 3726 19 20 3734 3723
subst 3708 19 31 3725 3735
gen 3736
gen 3737
gen 3738
mp 35 3706 3739
intro 3740
+ 17 13
+ 113 17
= 1 3743
spec 3731 1 3732
spec 3027 5 3745
refl 26
law 3747
subst 3744 26 3742 3746 3748
= 3707 91
refl 20
law 3751
subst 3750 8 13 3116 3752
subst 3708 3742 26 3749 3753
subst 3710 20 26 3754 3734
gen 3755
gen 3756
gen 3757
mp 30 3741 3758
intro 3759
+ 18 264
+ 17 3398
= 3761 3762
imp 21 3763
all 3764
+ 8 0
+ 5 2502
= 3766 3767
ind 21
+ 18 0
= 3770 1
= 18 25
= 1 2504
refl 2502
law 3774
subst 3773 2502 1 2508 3775
refl 8
law 3777
subst 3772 1 2502 3776 3778
add0 8
law 3780
subst 3771 8 3767 3779 3781
mp 3768 3769 3782
+ 3356 6
= 3784 1
s 19
s 3709
= 3787 1
s 20
s 3707
= 3790 1
+ 17 9
+ 90 3433
= 3793 91
= 1 3429
refl 3398
law 3796
subst 3795 3398 9 3482 3797
refl 3792
law 3799
subst 3794 9 3398 3798 3800
= 1 3793
addS 17 8
law 3803
subst 3802 3792 3789 3804 3800
subst 3791 3792 3762 3801 3805
= 3787 264
refl 3786
law 3808
subst 3807 19 20 230 3809
subst 3788 3789 3762 3806 3810
addS 18 1
law 3812
subst 3785 3786 3762 3811 3813
intro 3814
gen 3815
mp 3765 3783 3816
gen 3817
gen 3818
mp 24 3760 3819
intro 3820
+ 264 5
= 3398 3822
imp 14 3823
all 3824
= 2502 2
ind 14
+ 0 5
= 1 3828
refl 2
law 3830
subst 3829 2 1 3669 3831
subst 3250 1 2 3832 2508
mp 3826 3827 3833
= 3429 1
= 3433 1
s 13
+ 6 17
= 1 3838
spec 11 1 230
spec 10 5 3840
refl 3822
law 3842
subst 3839 3822 3837 3841 3843
= 3433 264
refl 9
law 3846
subst 3845 8 13 230 3847
subst 3836 3837 3822 3844 3848
subst 3835 9 3822 3849 3482
intro 3850
gen 3851
mp 3825 3834 3852
gen 3853
mp 16 3821 3854
intro 3855
+ 6 264
s 3398
= 3857 3858
imp 10 3859
all 3860
+ 264 0
= 3862 2503
ind 10
+ 6 0
= 3865 1
= 6 264
refl 264
law 3868
subst 3867 1 2502 3776 3869
add0 264
law 3871
subst 3866 264 2503 3870 3872
mp 3863 3864 3873
+ 3554 6
= 3875 1
s 7
+ 3554 5
s 3878
= 3879 1
s 9
s 3433
= 3882 264
refl 3881
law 3884
subst 3883 9 3398 3798 3885
= 3879 264
refl 3877
law 3888
subst 3887 7 9 230 3889
subst 3880 3881 3858 3886 3890
addS 6 1
law 3892
subst 3876 3877 3858 3891 3893
intro 3894
gen 3895
mp 3861 3874 3896
gen 3897
mp 12 3856 3898
intro 3899
+ 0 264
= 3901 264
imp 3 3902
all 3903
+ 0 0
= 3905 0
ind 3
add0 0
law 3908
mp 3906 3907 3909
+ 0 6
= 3911 1
s 2
s 3828
= 3914 264
refl 3913
law 3916
subst 3915 2 1 230 3917
addS 0 1
law 3919
subst 3912 3913 264 3918 3920
intro 3921
gen 3922
mp 3904 3910 3923
mp 4 3900 3924"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + n5) = (n0 * (n1 * n1))) → False)) → False) → (((∀ n5 : Nat, ((((n2 * n2) + n5) = (n0 * ((n1 * n1) * (n1 * n1)))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ ((n1 * n1) * n3)) + n5) = ((n2 * n4) + n1)) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ (((n1 * n1) * (n1 * n1)) * (n3 * n3))) + n5) = ((((n1 * n1) * (n1 * n1)) * (n0 * (n4 * n4))) + (((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n4) * n1)) + (n1 * n1)))) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((n2 + n5) = (n0 * (n1 * n1)))) → ((∃ n5 : Nat, (((n2 * n2) + n5) = (n0 * ((n1 * n1) * (n1 * n1))))) → ((∃ n5 : Nat, (((Nat.succ ((n1 * n1) * n3)) + n5) = ((n2 * n4) + n1))) → (∃ n5 : Nat, (((Nat.succ (((n1 * n1) * (n1 * n1)) * (n3 * n3))) + n5) = ((((n1 * n1) * (n1 * n1)) * (n0 * (n4 * n4))) + (((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n4) * n1)) + (n1 * n1))))))))))))) :=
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
