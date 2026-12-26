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
* 17 18
* 19 12
+ 19 1
* 12 12
* 21 22
+ 1 23
+ 20 24
s 25
+ 26 2
= 27 4
imp 28 6
all 29
imp 30 6
* 4 4
* 18 32
* 33 10
* 34 4
* 17 35
+ 36 32
s 37
+ 38 2
* 32 32
= 39 40
imp 41 6
all 42
imp 43 6
* 17 33
+ 45 1
* 10 10
* 46 47
+ 37 48
s 49
+ 50 2
= 51 40
imp 52 6
all 53
imp 54 6
imp 55 6
imp 44 56
imp 57 6
imp 31 58
imp 16 59
imp 9 60
all 61
all 62
all 63
all 64
= 3 18
imp 66 6
all 67
imp 68 6
v n5
* 17 70
* 71 12
+ 71 1
* 73 22
+ 1 74
+ 72 75
s 76
+ 77 2
= 78 18
imp 79 6
all 80
imp 81 6
* 18 18
* 83 83
* 84 32
s 85
+ 86 2
* 70 47
* 84 88
* 70 83
* 90 10
* 91 18
* 17 92
+ 93 83
+ 89 94
= 87 95
imp 96 6
all 97
imp 98 6
s 89
+ 100 2
* 17 90
+ 102 1
* 103 47
+ 94 104
+ 85 105
= 101 106
imp 107 6
all 108
imp 109 6
* 18 22
= 47 111
imp 110 112
imp 99 113
imp 82 114
imp 16 115
imp 69 116
all 117
all 118
all 119
all 120
all 121
imp 65 122"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 8 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 2 5
imp 91 86
all 92
imp 93 86
all 94
= 8 6
imp 96 86
all 97
imp 98 86
all 99
= 5 1
= 25 5
imp 102 86
all 103
imp 104 86
imp 101 105
all 106
all 107
v n3
+ 109 1
= 110 17
imp 111 86
all 112
imp 113 86
= 110 5
imp 115 86
all 116
imp 117 86
imp 105 118
imp 114 119
all 120
all 121
all 122
v n4
+ 124 1
= 125 109
imp 126 86
all 127
imp 128 86
+ 124 17
+ 130 1
+ 109 5
= 131 132
imp 133 86
all 134
imp 135 86
imp 105 136
imp 129 137
all 138
all 139
all 140
all 141
* 124 17
+ 143 1
* 109 5
= 144 145
imp 146 86
all 147
imp 148 86
imp 105 149
imp 129 150
all 151
all 152
all 153
all 154
+ 132 1
= 156 18
imp 157 86
all 158
imp 159 86
imp 160 114
all 161
all 162
all 163
s 17
+ 165 1
= 166 6
imp 167 86
all 168
imp 169 86
imp 105 170
all 171
all 172
= 7 5
imp 174 86
all 175
imp 176 86
imp 177 86
all 178
= 1 0
imp 180 86
s 1
= 5 182
imp 183 86
all 184
imp 185 86
imp 181 186
all 187
imp 105 86
= 8 17
imp 190 86
all 191
imp 192 86
imp 189 193
all 194
all 195
imp 101 86
= 166 5
imp 198 86
all 199
imp 200 86
imp 197 201
imp 105 202
all 203
all 204
imp 193 101
imp 105 206
all 207
all 208
+ 51 1
= 210 109
imp 211 86
all 212
imp 213 86
s 51
* 215 124
* 216 5
+ 216 51
* 5 5
* 218 219
+ 51 220
+ 217 221
s 222
+ 223 1
= 224 109
imp 225 86
all 226
imp 227 86
* 109 109
* 124 229
* 230 17
* 231 109
* 215 232
+ 233 229
s 234
+ 235 1
* 229 229
= 236 237
imp 238 86
all 239
imp 240 86
* 215 230
+ 242 51
* 17 17
* 243 244
+ 234 245
s 246
+ 247 1
= 248 237
imp 249 86
all 250
imp 251 86
imp 252 86
imp 241 253
imp 254 86
imp 228 255
imp 105 256
imp 214 257
all 258
all 259
all 260
all 261
imp 262 262
imp 170 105
all 264
all 265
= 7 17
imp 267 86
all 268
imp 269 86
imp 189 270
all 271
all 272
s 145
+ 274 1
= 275 66
imp 276 86
all 277
imp 278 86
s 109
+ 280 1
= 281 17
imp 282 86
all 283
imp 284 86
imp 279 285
all 286
all 287
all 288
v n5
* 124 124
* 290 291
* 292 17
* 293 124
* 215 294
+ 295 291
s 296
+ 297 1
* 291 291
= 298 299
imp 300 86
all 301
imp 302 86
* 215 292
+ 304 51
* 305 244
+ 296 306
s 307
+ 308 1
= 309 299
imp 310 86
all 311
imp 312 86
imp 313 86
imp 303 314
imp 315 86
* 290 244
+ 317 1
= 318 229
imp 319 86
all 320
imp 321 86
+ 229 1
= 323 317
imp 324 86
all 325
imp 326 86
+ 291 1
= 328 5
imp 329 86
all 330
imp 331 86
= 8 291
imp 333 86
all 334
imp 335 86
= 229 1
imp 336 337
imp 332 338
* 124 219
hyp
spec 208 244 341
spec 339 340 342
s 229
+ 344 1
s 317
= 345 346
imp 347 86
all 348
imp 349 86
s 291
+ 351 1
= 352 6
imp 353 86
all 354
imp 355 86
imp 356 332
spec 265 244 341
spec 357 340 358
* 229 299
s 360
+ 361 1
* 346 299
= 362 363
imp 364 86
all 365
imp 366 86
* 291 5
s 368
+ 369 1
v n6
* 371 229
s 372
* 373 5
= 370 374
imp 375 86
all 376
imp 377 86
= 352 373
imp 379 86
all 380
imp 381 86
imp 378 382
* 290 290
* 384 5
s 385
+ 386 1
= 387 66
imp 388 86
all 389
imp 390 86
s 384
+ 392 1
= 393 17
imp 394 86
all 395
imp 396 86
imp 391 397
all 398
s 340
spec 288 244 341
spec 399 400 401
spec 383 237 402
* 299 229
s 404
+ 405 1
= 406 363
imp 407 86
all 408
imp 409 86
= 362 405
imp 411 86
all 412
imp 413 86
* 384 384
* 291 415
s 416
+ 417 1
* 415 291
s 419
= 418 420
imp 421 86
all 422
imp 423 86
+ 420 1
= 425 5
imp 426 86
all 427
imp 428 86
= 418 5
imp 430 86
all 431
imp 432 86
imp 429 433
imp 424 434
* 400 237
* 371 371
* 437 437
* 384 438
s 439
+ 440 1
= 441 17
imp 442 86
all 443
imp 444 86
= 441 5
imp 446 86
all 447
imp 448 86
imp 105 449
imp 445 450
all 451
* 237 244
s 453
* 244 237
s 455
spec 122 456 341
spec 452 454 457
spec 435 436 458
= 456 454
= 361 1
imp 461 433
spec 107 456 341
spec 462 454 463
* 109 229
* 109 465
* 17 466
* 17 467
+ 51 468
= 1 405
= 405 1
+ 468 51
* 124 291
* 124 473
* 109 474
* 109 475
+ 476 1
+ 1 476
= 477 478
spec 15 468 341
spec 479 51 480
s 468
+ 476 51
= 1 483
= 483 1
+ 468 0
s 486
+ 476 0
s 488
= 489 182
add0 468
law 491
refl 487
law 493
subst 490 486 468 492 494
addS 468 0
law 496
subst 485 487 482 495 497
refl 472
law 499
subst 484 472 482 498 500
= 405 182
= 404 1
* 466 244
* 474 229
= 505 1
* 17 465
* 17 507
* 109 508
* 109 473
* 109 510
* 124 511
= 512 1
* 109 507
* 17 514
* 124 510
* 109 516
* 109 1
= 517 518
= 516 1
* 17 109
* 521 465
* 109 124
* 523 1
* 124 1
* 109 525
= 524 526
* 124 5
* 528 1
* 124 56
= 529 530
all 531
spec 83 17 341
spec 532 109 533
spec 527 465 534
* 109 17
* 536 465
* 124 109
* 538 473
* 1 473
= 539 540
* 1 124
= 525 542
spec 63 109 341
spec 543 17 544
refl 537
law 546
subst 541 536 521 545 547
= 1 539
* 538 1
* 124 518
= 550 551
* 290 5
* 553 1
* 290 56
= 554 555
all 556
spec 83 109 341
spec 557 17 558
spec 552 465 559
subst 549 537 514 560 547
subst 520 537 522 548 561
subst 520 522 467 535 562
refl 515
law 564
subst 519 514 467 563 565
* 521 507
spec 527 507 534
* 536 507
* 538 510
* 1 510
= 570 571
refl 569
law 573
subst 572 536 521 545 574
= 1 570
spec 552 507 559
subst 576 569 509 577 574
subst 513 569 567 575 578
subst 513 567 515 568 579
subst 513 515 468 566 580
* 465 244
* 109 582
* 473 229
* 124 584
= 585 525
= 584 1
* 17 229
* 17 588
* 109 589
* 109 291
* 109 591
* 124 592
= 593 1
* 109 588
* 17 595
* 124 591
* 109 597
= 598 518
= 597 1
* 521 229
spec 527 229 534
* 536 229
* 538 291
* 1 291
= 604 605
refl 603
law 607
subst 606 536 521 545 608
= 1 604
spec 552 229 559
subst 610 603 595 611 608
subst 600 603 601 609 612
subst 600 601 507 602 613
refl 596
law 615
subst 599 595 507 614 616
* 521 588
spec 527 588 534
* 536 588
* 538 591
* 1 591
= 621 622
refl 620
law 624
subst 623 536 521 545 625
= 1 621
spec 552 588 559
subst 627 620 590 628 625
subst 594 620 618 626 629
subst 594 618 596 619 630
subst 594 596 508 617 631
* 229 244
* 109 633
* 291 229
* 124 635
= 636 525
= 635 1
* 17 521
* 109 639
* 109 523
* 124 641
= 642 1
* 109 521
* 17 644
* 124 523
* 109 646
= 647 518
= 646 1
* 521 109
spec 527 109 534
* 536 109
* 538 124
= 653 542
refl 652
law 655
subst 654 536 521 545 656
= 1 653
spec 552 109 559
subst 658 652 644 659 656
subst 649 652 650 657 660
subst 649 650 588 651 661
refl 645
law 663
subst 648 644 588 662 664
* 521 521
spec 527 521 534
* 536 521
* 538 523
* 1 523
= 669 670
refl 668
law 672
subst 671 536 521 545 673
= 1 669
spec 552 521 559
subst 675 668 640 676 673
subst 643 668 666 674 677
subst 643 666 645 667 678
subst 643 645 589 665 679
* 109 244
* 109 681
* 124 230
= 683 525
= 230 1
* 17 536
* 109 538
= 687 518
refl 686
law 689
subst 688 536 521 545 690
* 521 17
spec 527 17 534
* 536 17
* 538 109
* 1 109
= 695 696
refl 694
law 698
subst 697 536 521 545 699
= 1 695
spec 552 17 559
subst 701 694 681 702 699
subst 685 694 692 700 703
subst 685 692 686 693 704
subst 685 686 639 691 705
refl 682
law 707
subst 684 681 639 706 708
* 291 1
* 124 525
= 710 711
spec 557 109 558
spec 712 244 713
subst 638 682 640 709 714
subst 638 640 589 680 715
refl 634
law 717
subst 637 633 589 716 718
* 473 1
* 124 710
= 720 721
spec 557 229 558
spec 722 244 723
subst 587 634 590 719 724
subst 587 590 508 632 725
refl 583
law 727
subst 586 582 508 726 728
* 474 1
* 124 720
= 730 731
spec 557 465 558
spec 732 244 733
subst 506 583 509 729 734
subst 506 509 468 581 735
* 1 229
= 404 737
spec 712 229 713
refl 453
law 740
subst 738 237 466 739 741
subst 503 504 468 736 742
refl 454
law 744
subst 502 453 468 743 745
subst 471 482 472 501 746
subst 471 472 469 481 747
subst 470 454 469 748 745
= 361 182
= 360 1
* 244 466
* 229 1
* 109 518
= 753 754
spec 532 17 533
spec 755 466 756
= 360 753
refl 455
law 759
subst 758 237 466 739 760
subst 751 752 468 757 761
refl 456
law 763
subst 750 455 468 762 764
subst 461 482 472 501 765
subst 461 472 469 481 766
subst 461 469 454 749 767
mp 460 464 768
mp 414 459 769
* 299 317
+ 771 299
+ 772 1
= 773 363
imp 774 86
all 775
imp 776 86
= 406 772
imp 778 86
all 779
imp 780 86
* 415 372
+ 782 415
= 425 783
imp 784 86
all 785
imp 786 86
+ 783 1
= 788 5
imp 789 86
all 790
imp 791 86
imp 792 429
imp 787 793
* 438 384
s 795
+ 796 1
= 797 17
imp 798 86
all 799
imp 800 86
= 797 5
imp 802 86
all 803
imp 804 86
imp 105 805
imp 801 806
all 807
* 237 340
+ 809 237
spec 122 454 341
spec 808 810 811
spec 794 436 812
+ 771 296
+ 814 1
= 815 772
imp 816 86
all 817
imp 818 86
= 406 814
imp 820 86
all 821
imp 822 86
* 371 384
* 824 109
* 825 290
* 215 826
+ 827 384
+ 782 828
= 425 829
imp 830 86
all 831
imp 832 86
+ 829 1
= 834 5
imp 835 86
all 836
imp 837 86
imp 838 429
imp 833 839
* 230 5
* 841 109
* 215 842
+ 843 229
+ 809 844
spec 808 845 811
spec 840 810 846
mp 823 847 341
+ 296 1
= 849 299
imp 850 86
all 851
imp 852 86
+ 771 1
= 854 771
imp 855 86
all 856
imp 857 86
+ 782 1
= 859 782
imp 860 86
all 861
imp 862 86
+ 828 1
= 864 5
imp 865 86
all 866
imp 867 86
+ 782 5
= 834 869
imp 870 86
all 871
imp 872 86
imp 868 873
imp 863 874
v n7
* 876 291
* 438 877
+ 878 1
= 879 878
imp 880 86
all 881
imp 882 86
+ 878 17
+ 884 1
+ 878 5
= 885 886
imp 887 86
all 888
imp 889 86
imp 105 890
imp 883 891
all 892
* 876 876
* 894 894
v n8
* 896 384
* 895 897
+ 898 1
= 899 109
imp 900 86
all 901
imp 902 86
+ 898 17
+ 904 1
= 905 132
imp 906 86
all 907
imp 908 86
imp 105 909
imp 903 910
all 911
all 912
spec 141 809 341
spec 913 809 914
spec 893 844 915
spec 875 237 916
spec 89 809 341
mp 858 917 918
= 849 297
imp 920 86
all 921
imp 922 86
s 828
= 864 924
imp 925 86
all 926
imp 927 86
+ 924 1
= 929 5
imp 930 86
all 931
imp 932 86
imp 933 868
imp 928 934
* 876 437
* 936 124
* 937 371
* 215 938
+ 939 437
+ 940 1
= 941 17
imp 942 86
all 943
imp 944 86
= 941 5
imp 946 86
all 947
imp 948 86
imp 105 949
imp 945 950
all 951
s 844
spec 122 844 341
spec 952 953 954
spec 935 237 955
spec 99 844 341
mp 923 956 957
mp 303 958 341
mp 853 919 959
mp 819 848 960
mp 781 813 961
= 810 436
= 772 1
imp 964 792
spec 107 810 341
spec 965 436 966
* 109 641
* 109 968
* 5 969
* 5 970
+ 971 466
= 1 363
= 363 1
* 5 124
* 5 975
+ 51 976
* 977 466
* 17 290
* 17 979
+ 51 980
* 981 474
= 982 1
+ 466 971
+ 474 1
+ 1 474
= 985 986
spec 15 466 341
spec 987 971 988
* 51 466
* 976 466
+ 990 991
* 51 474
* 980 474
+ 993 994
= 995 1
+ 466 991
+ 474 994
= 998 985
= 994 1
* 975 466
* 5 1001
* 979 474
* 17 1003
= 1004 67
= 1003 1
* 124 466
* 5 1007
* 290 474
* 17 1009
= 1010 67
= 1009 1
* 124 465
* 109 1013
* 290 473
* 124 1015
= 1016 525
= 1015 1
* 109 230
* 124 292
= 1020 525
= 292 1
* 290 124
* 124 1023
= 1024 525
* 290 1
* 1 290
= 1026 1027
spec 63 124 341
spec 1028 109 1029
refl 687
law 1031
subst 1025 538 523 1030 1032
* 523 109
* 124 290
* 1035 1
* 124 1026
= 1036 1037
spec 557 124 558
spec 1038 109 1039
* 1023 124
= 1041 542
refl 695
law 1043
subst 1042 538 523 1030 1044
= 1 1041
* 1023 1
* 290 525
= 1047 1048
* 371 5
* 1050 1
* 371 56
= 1051 1052
all 1053
spec 83 124 341
spec 1054 109 1055
spec 1049 109 1056
subst 1046 695 230 1057 1044
subst 1022 695 1034 1045 1058
subst 1022 1034 687 1040 1059
subst 1022 687 641 1033 1060
refl 1019
law 1062
subst 1021 230 641 1061 1063
* 523 229
spec 1038 229 1039
* 538 229
* 1023 291
= 1068 605
refl 1067
law 1070
subst 1069 538 523 1030 1071
= 1 1068
spec 1049 229 1056
subst 1073 1067 1013 1074 1071
subst 1018 1067 1065 1072 1075
subst 1018 1065 1019 1066 1076
subst 1018 1019 968 1064 1077
refl 1014
law 1079
subst 1017 1013 968 1078 1080
* 523 465
spec 1038 465 1039
* 538 465
* 1023 473
= 1085 540
refl 1084
law 1087
subst 1086 538 523 1030 1088
= 1 1085
spec 1049 465 1056
subst 1090 1084 1007 1091 1088
subst 1012 1084 1082 1089 1092
subst 1012 1082 1014 1083 1093
subst 1012 1014 969 1081 1094
refl 1008
law 1096
subst 1011 1007 969 1095 1097
* 979 1
* 17 1026
= 1099 1100
* 145 1
* 109 56
= 1102 1103
all 1104
spec 83 5 341
spec 1105 124 1106
spec 1101 466 1107
subst 1006 1008 970 1098 1108
refl 1002
law 1110
subst 1005 1001 970 1109 1111
* 980 1
* 17 1099
= 1113 1114
spec 1105 975 1106
spec 1115 466 1116
subst 1000 1002 971 1112 1117
refl 997
law 1119
subst 999 991 971 1118 1120
+ 1 994
= 995 1122
spec 53 466 341
refl 992
law 1125
subst 1123 990 466 1124 1126
subst 996 997 984 1121 1127
* 981 1
+ 52 1113
= 1129 1130
+ 51 5
* 1132 1
+ 52 56
= 1133 1134
all 1135
spec 77 51 341
spec 1136 976 1137
spec 1131 466 1138
subst 983 992 984 1128 1139
subst 983 984 972 989 1140
* 977 237
* 981 299
= 1143 1129
refl 1142
law 1145
subst 1144 237 466 739 1146
* 1 299
= 363 1148
= 346 1
+ 976 51
+ 980 1
+ 1 980
= 1152 1153
spec 15 976 341
spec 1154 51 1155
s 976
+ 980 51
= 1 1158
= 1158 1
+ 976 0
s 1161
+ 980 0
s 1163
= 1164 182
add0 976
law 1166
refl 1162
law 1168
subst 1165 1161 976 1167 1169
addS 976 0
law 1171
subst 1160 1162 1157 1170 1172
refl 1151
law 1174
subst 1159 1151 1157 1173 1175
= 346 182
= 317 1
* 5 528
* 290 17
* 17 1180
= 1181 67
spec 1028 5 1029
refl 1179
law 1184
subst 1182 528 975 1183 1185
* 975 5
spec 1101 5 1107
* 528 5
* 1180 17
* 1 17
= 1190 1191
refl 1189
law 1193
subst 1192 528 975 1183 1194
= 1 1190
* 1180 1
* 290 67
= 1197 1198
spec 1054 5 1055
spec 1199 5 1200
subst 1196 1189 340 1201 1194
subst 1178 1189 1187 1195 1202
subst 1178 1187 1179 1188 1203
subst 1178 1179 976 1186 1204
refl 400
law 1206
subst 1177 340 976 1205 1207
subst 1150 1157 1151 1176 1208
subst 1150 1151 977 1156 1209
refl 436
law 1211
subst 1149 400 977 1210 1212
subst 974 1142 978 1147 1213
subst 974 978 972 1141 1214
subst 973 436 972 1215 1212
+ 971 237
* 124 1035
* 124 1218
* 124 1219
* 17 1220
* 17 1221
+ 1222 299
+ 1222 1
= 1223 1224
refl 1217
law 1226
subst 1225 237 466 739 1227
+ 1 299
= 772 1229
= 771 1
* 466 976
* 474 980
= 1233 1
* 5 968
* 5 1235
* 109 1236
* 17 1219
* 17 1238
* 124 1239
= 1240 1
* 109 1235
* 5 1242
* 124 1238
* 17 1244
= 1245 67
= 1244 1
* 5 109
* 1248 968
* 17 124
* 1250 1
* 17 525
= 1251 1252
spec 1105 109 1106
spec 1253 968 1254
* 145 968
* 143 1219
* 1 1219
= 1257 1258
spec 543 5 544
refl 1256
law 1261
subst 1259 145 1248 1260 1262
= 1 1257
* 143 1
* 124 67
= 1265 1266
spec 557 5 558
spec 1267 968 1268
subst 1264 1256 1242 1269 1262
subst 1247 1256 1249 1263 1270
subst 1247 1249 970 1255 1271
refl 1243
law 1273
subst 1246 1242 970 1272 1274
* 1248 1235
spec 1253 1235 1254
* 145 1235
* 143 1238
* 1 1238
= 1279 1280
refl 1278
law 1282
subst 1281 145 1248 1260 1283
= 1 1279
spec 1267 1235 1268
subst 1285 1278 1237 1286 1283
subst 1241 1278 1276 1284 1287
subst 1241 1276 1243 1277 1288
subst 1241 1243 971 1275 1289
* 465 976
* 109 1291
* 473 980
* 124 1293
= 1294 525
= 1293 1
* 5 641
* 5 1297
* 109 1298
* 17 1218
* 17 1300
* 124 1301
= 1302 1
* 109 1297
* 5 1304
* 124 1300
* 17 1306
= 1307 67
= 1306 1
* 1248 641
spec 1253 641 1254
* 145 641
* 143 1218
* 1 1218
= 1313 1314
refl 1312
law 1316
subst 1315 145 1248 1260 1317
= 1 1313
spec 1267 641 1268
subst 1319 1312 1304 1320 1317
subst 1309 1312 1310 1318 1321
subst 1309 1310 1235 1311 1322
refl 1305
law 1324
subst 1308 1304 1235 1323 1325
* 1248 1297
spec 1253 1297 1254
* 145 1297
* 143 1300
* 1 1300
= 1330 1331
refl 1329
law 1333
subst 1332 145 1248 1260 1334
= 1 1330
spec 1267 1297 1268
subst 1336 1329 1299 1337 1334
subst 1303 1329 1327 1335 1338
subst 1303 1327 1305 1328 1339
subst 1303 1305 1236 1326 1340
* 229 976
* 109 1342
* 291 980
* 124 1344
= 1345 525
= 1344 1
* 5 523
* 5 1348
* 109 1349
* 17 1035
* 17 1351
* 124 1352
= 1353 1
* 109 1348
* 5 1355
* 124 1351
* 17 1357
= 1358 67
= 1357 1
* 1248 523
spec 1253 523 1254
* 145 523
* 143 1035
* 1 1035
= 1364 1365
refl 1363
law 1367
subst 1366 145 1248 1260 1368
= 1 1364
spec 1267 523 1268
subst 1370 1363 1355 1371 1368
subst 1360 1363 1361 1369 1372
subst 1360 1361 1297 1362 1373
refl 1356
law 1375
subst 1359 1355 1297 1374 1376
* 1248 1348
spec 1253 1348 1254
* 145 1348
* 143 1351
* 1 1351
= 1381 1382
refl 1380
law 1384
subst 1383 145 1248 1260 1385
= 1 1381
spec 1267 1348 1268
subst 1387 1380 1350 1388 1385
subst 1354 1380 1378 1386 1389
subst 1354 1378 1356 1379 1390
subst 1354 1356 1298 1377 1391
* 109 976
* 109 1393
* 124 980
* 124 1395
= 1396 525
= 1395 1
* 109 975
* 5 1399
* 124 979
* 17 1401
= 1402 67
= 1401 1
* 1248 124
spec 1253 124 1254
* 145 124
* 143 290
= 1408 1027
refl 1407
law 1410
subst 1409 145 1248 1260 1411
= 1 1408
spec 1267 124 1268
subst 1413 1407 1399 1414 1411
subst 1404 1407 1405 1412 1415
subst 1404 1405 1348 1406 1416
refl 1400
law 1418
subst 1403 1399 1348 1417 1419
* 1248 975
spec 1253 975 1254
* 145 975
* 143 979
* 1 979
= 1424 1425
refl 1423
law 1427
subst 1426 145 1248 1260 1428
= 1 1424
spec 1267 975 1268
subst 1430 1423 1393 1431 1428
subst 1398 1423 1421 1429 1432
subst 1398 1421 1400 1422 1433
subst 1398 1400 1349 1420 1434
refl 1394
law 1436
subst 1397 1393 1349 1435 1437
spec 712 976 713
subst 1347 1394 1350 1438 1439
subst 1347 1350 1298 1392 1440
refl 1343
law 1442
subst 1346 1342 1298 1441 1443
spec 722 976 723
subst 1296 1343 1299 1444 1445
subst 1296 1299 1236 1341 1446
refl 1292
law 1448
subst 1295 1291 1236 1447 1449
spec 732 976 733
subst 1234 1292 1237 1450 1451
subst 1234 1237 971 1290 1452
* 466 340
* 474 317
= 1455 730
refl 1454
law 1457
subst 1456 340 976 1205 1458
* 1 317
= 771 1460
refl 809
law 1462
subst 1461 237 466 739 1463
subst 1231 1454 1232 1459 1464
subst 1231 1232 971 1453 1465
refl 810
law 1467
subst 1230 809 971 1466 1468
subst 964 1217 972 1228 1469
subst 964 972 436 1216 1470
mp 963 967 1471
mp 777 962 1472
mp 410 770 1473
mp 367 403 1474
mp 350 359 1475
mp 327 343 1476
+ 346 1
= 1478 344
imp 1479 86
all 1480
imp 1481 86
+ 373 1
= 1483 6
imp 1484 86
all 1485
imp 1486 86
+ 372 1
= 1488 5
imp 1489 86
all 1490
imp 1491 86
imp 1487 1492
spec 265 340 341
spec 1493 244 1494
* 317 299
s 1496
+ 1497 1
* 344 299
= 1498 1499
imp 1500 86
all 1501
imp 1502 86
* 372 5
s 1504
+ 1505 1
* 351 5
= 1506 1507
imp 1508 86
all 1509
imp 1510 86
= 1483 351
imp 1512 86
all 1513
imp 1514 86
imp 1511 1515
* 877 5
s 1517
+ 1518 1
= 1519 66
imp 1520 86
all 1521
imp 1522 86
s 877
+ 1524 1
= 1525 17
imp 1526 86
all 1527
imp 1528 86
imp 1523 1529
all 1530
s 244
spec 288 340 341
spec 1531 1532 1533
spec 1516 237 1534
s 771
+ 1536 1
= 1537 1499
imp 1538 86
all 1539
imp 1540 86
= 1498 1536
imp 1542 86
all 1543
imp 1544 86
* 372 415
s 1546
+ 1547 1
s 782
= 1548 1549
imp 1550 86
all 1551
imp 1552 86
+ 1549 1
= 1554 5
imp 1555 86
all 1556
imp 1557 86
= 1548 5
imp 1559 86
all 1560
imp 1561 86
imp 1558 1562
imp 1553 1563
* 1532 237
* 877 438
s 1566
+ 1567 1
= 1568 17
imp 1569 86
all 1570
imp 1571 86
= 1568 5
imp 1573 86
all 1574
imp 1575 86
imp 105 1576
imp 1572 1577
all 1578
s 809
* 340 237
s 1581
spec 122 1582 341
spec 1579 1580 1583
spec 1564 1565 1584
= 1582 1580
= 1497 1
imp 1587 1562
spec 107 1582 341
spec 1588 1580 1589
+ 51 971
= 1 1536
= 1536 1
+ 971 51
+ 1 1222
= 1224 1595
spec 15 971 341
spec 1596 51 1597
s 971
+ 1222 51
= 1 1600
= 1600 1
+ 971 0
s 1603
+ 1222 0
s 1605
= 1606 182
add0 971
law 1608
refl 1604
law 1610
subst 1607 1603 971 1609 1611
addS 971 0
law 1613
subst 1602 1604 1599 1612 1614
refl 1594
law 1616
subst 1601 1594 1599 1615 1617
= 1536 182
refl 1580
law 1620
subst 1619 809 971 1466 1621
subst 1593 1599 1594 1618 1622
subst 1593 1594 1591 1598 1623
subst 1592 1580 1591 1624 1621
= 1497 182
= 1496 1
* 976 237
* 980 299
= 1629 1113
refl 1628
law 1631
subst 1630 237 466 739 1632
= 1496 1148
refl 1581
law 1635
subst 1634 340 976 1205 1636
subst 1627 1628 991 1633 1637
subst 1627 991 971 1118 1638
refl 1582
law 1640
subst 1626 1581 971 1639 1641
subst 1587 1599 1594 1618 1642
subst 1587 1594 1591 1598 1643
subst 1587 1591 1580 1625 1644
mp 1586 1590 1645
mp 1545 1585 1646
+ 404 299
+ 1648 1
= 1649 1499
imp 1650 86
all 1651
imp 1652 86
= 1537 1648
imp 1654 86
all 1655
imp 1656 86
+ 419 415
= 1554 1658
imp 1659 86
all 1660
imp 1661 86
+ 1658 1
= 1663 5
imp 1664 86
all 1665
imp 1666 86
imp 1667 1558
imp 1662 1668
s 878
+ 1670 1
= 1671 17
imp 1672 86
all 1673
imp 1674 86
= 1671 5
imp 1676 86
all 1677
imp 1678 86
imp 105 1679
imp 1675 1680
all 1681
+ 453 237
spec 122 1580 341
spec 1682 1683 1684
spec 1669 1565 1685
+ 404 307
+ 1687 1
= 1688 1648
imp 1689 86
all 1690
imp 1691 86
= 1537 1687
imp 1693 86
all 1694
imp 1695 86
* 215 824
+ 1697 51
* 1698 229
+ 828 1699
+ 419 1700
= 1554 1701
imp 1702 86
all 1703
imp 1704 86
+ 1701 1
= 1706 5
imp 1707 86
all 1708
imp 1709 86
imp 1710 1558
imp 1705 1711
* 243 219
+ 844 1713
+ 453 1714
spec 1682 1715 1684
spec 1712 1683 1716
mp 1696 1717 341
+ 307 1
= 1719 299
imp 1720 86
all 1721
imp 1722 86
+ 404 1
= 1724 404
imp 1725 86
all 1726
imp 1727 86
+ 419 1
= 1729 419
imp 1730 86
all 1731
imp 1732 86
+ 1700 1
= 1734 5
imp 1735 86
all 1736
imp 1737 86
+ 419 5
= 1706 1739
imp 1740 86
all 1741
imp 1742 86
imp 1738 1743
imp 1733 1744
+ 795 1
= 1746 795
imp 1747 86
all 1748
imp 1749 86
+ 795 17
+ 1751 1
+ 795 5
= 1752 1753
imp 1754 86
all 1755
imp 1756 86
imp 105 1757
imp 1750 1758
all 1759
* 895 437
+ 1761 1
= 1762 109
imp 1763 86
all 1764
imp 1765 86
+ 1761 17
+ 1767 1
= 1768 132
imp 1769 86
all 1770
imp 1771 86
imp 105 1772
imp 1766 1773
all 1774
all 1775
spec 141 453 341
spec 1776 453 1777
spec 1760 1714 1778
spec 1745 237 1779
spec 89 453 341
mp 1728 1780 1781
= 1719 308
imp 1783 86
all 1784
imp 1785 86
s 1700
= 1734 1787
imp 1788 86
all 1789
imp 1790 86
+ 1787 1
= 1792 5
imp 1793 86
all 1794
imp 1795 86
imp 1796 1738
imp 1791 1797
* 215 936
+ 1799 51
* 1800 291
+ 940 1801
+ 1802 1
= 1803 17
imp 1804 86
all 1805
imp 1806 86
= 1803 5
imp 1808 86
all 1809
imp 1810 86
imp 105 1811
imp 1807 1812
all 1813
s 1714
spec 122 1714 341
spec 1814 1815 1816
spec 1798 237 1817
spec 99 1714 341
mp 1786 1818 1819
mp 313 1820 341
mp 1723 1782 1821
mp 1692 1718 1822
mp 1657 1686 1823
= 1683 1565
= 1648 1
imp 1826 1667
spec 107 1683 341
spec 1827 1565 1828
+ 468 466
= 1 1499
= 1499 1
+ 51 244
* 1833 466
+ 51 229
* 1835 474
= 1836 1
+ 466 468
spec 987 468 988
+ 990 752
* 229 474
+ 993 1841
= 1842 1
+ 466 752
+ 474 1841
= 1845 985
refl 1844
law 1847
subst 1846 752 468 757 1848
+ 1 1841
= 1842 1850
refl 1840
law 1852
subst 1851 990 466 1124 1853
subst 1843 1844 1838 1849 1854
* 1835 1
+ 52 753
= 1856 1857
spec 1136 244 1137
spec 1858 466 1859
subst 1837 1840 1838 1855 1860
subst 1837 1838 1830 1839 1861
* 1833 237
* 1835 299
= 1864 1856
refl 1863
law 1866
subst 1865 237 466 739 1867
= 1499 1148
= 344 1
+ 244 51
+ 1 229
= 323 1872
spec 15 244 341
spec 1873 51 1874
+ 229 51
= 1 1876
= 1876 1
+ 244 0
s 1879
+ 229 0
s 1881
= 1882 182
add0 244
law 1884
refl 1880
law 1886
subst 1883 1879 244 1885 1887
addS 244 0
law 1889
subst 1878 1880 1532 1888 1890
refl 1871
law 1892
subst 1877 1871 1532 1891 1893
subst 1870 1871 1833 1875 1894
refl 1565
law 1896
subst 1869 1532 1833 1895 1897
subst 1832 1863 1834 1868 1898
subst 1832 1834 1830 1862 1899
subst 1831 1565 1830 1900 1897
+ 468 237
+ 476 299
= 1903 477
refl 1902
law 1905
subst 1904 237 466 739 1906
= 1648 1229
refl 1683
law 1909
subst 1908 453 468 743 1910
subst 1826 1902 1830 1907 1911
subst 1826 1830 1565 1901 1912
mp 1825 1829 1913
mp 1653 1824 1914
mp 1541 1647 1915
mp 1503 1535 1916
mp 1482 1495 1917
mp 322 1477 1918
intro 1919
mp 313 341 341
intro 1921
intro 1922
mp 315 341 1923
intro 1924
dne 1925
mp 313 1920 1926
intro 1927
mp 303 341 341
intro 1929
intro 1930
mp 315 341 1931
intro 1932
dne 1933
mp 303 1928 1934
intro 1935
* 215 290
* 1937 5
+ 1937 51
* 1939 219
+ 51 1940
+ 1938 1941
s 1942
+ 1943 1
= 1944 124
imp 1945 86
all 1946
imp 1947 86
= 210 124
imp 1949 86
all 1950
imp 1951 86
= 210 290
imp 1953 86
all 1954
imp 1955 86
* 215 371
* 1957 5
+ 1957 51
* 1959 219
+ 51 1960
+ 1958 1961
s 1962
+ 1963 1
= 1964 290
imp 1965 86
all 1966
imp 1967 86
= 929 415
imp 1969 86
all 1970
imp 1971 86
= 1792 415
imp 1973 86
all 1974
imp 1975 86
imp 1976 86
imp 1972 1977
imp 1978 86
imp 1968 1979
imp 118 1980
imp 1956 1981
= 210 371
imp 1983 86
all 1984
imp 1985 86
* 215 876
* 1987 5
+ 1987 51
* 1989 219
+ 51 1990
+ 1988 1991
s 1992
+ 1993 1
= 1994 371
imp 1995 86
all 1996
imp 1997 86
* 936 17
* 1999 371
* 215 2000
+ 2001 437
s 2002
+ 2003 1
= 2004 438
imp 2005 86
all 2006
imp 2007 86
* 1800 244
+ 2002 2009
s 2010
+ 2011 1
= 2012 438
imp 2013 86
all 2014
imp 2015 86
imp 2016 86
imp 2008 2017
imp 2018 86
imp 1998 2019
imp 105 2020
imp 1986 2021
all 2022
* 215 896
* 2024 5
+ 2024 51
* 2026 219
+ 51 2027
+ 2025 2028
s 2029
+ 2030 1
= 2031 109
imp 2032 86
all 2033
imp 2034 86
* 896 229
* 2036 17
* 2037 109
* 215 2038
+ 2039 229
s 2040
+ 2041 1
= 2042 237
imp 2043 86
all 2044
imp 2045 86
* 215 2036
+ 2047 51
* 2048 244
+ 2040 2049
s 2050
+ 2051 1
= 2052 237
imp 2053 86
all 2054
imp 2055 86
imp 2056 86
imp 2046 2057
imp 2058 86
imp 2035 2059
imp 105 2060
imp 214 2061
all 2062
all 2063
mp 262 341 341
spec 261 124 2065
spec 2064 109 2066
spec 2023 5 2067
spec 1982 1 2068
mp 1952 2069 341
mp 105 2070 341
mp 1948 2071 341
mp 316 1936 2072
intro 2073
intro 2074
intro 2075
intro 2076
intro 2077
gen 2078
gen 2079
gen 2080
gen 2081
gen 2082
intro 2083
intro 2084
= 25 109
imp 2086 86
all 2087
imp 2088 86
imp 2089 86
imp 118 86
= 7 109
imp 2092 86
all 2093
imp 2094 86
imp 2091 2095
spec 272 5 341
spec 2096 17 2097
= 275 145
imp 2099 86
all 2100
imp 2101 86
spec 178 67 341
+ 66 1
= 2104 145
imp 2105 86
all 2106
imp 2107 86
s 143
+ 2109 1
= 2110 536
imp 2111 86
all 2112
imp 2113 86
+ 536 1
= 2115 5
imp 2116 86
all 2117
imp 2118 86
= 2110 5
imp 2120 86
all 2121
imp 2122 86
imp 2119 2123
imp 2114 2124
* 290 109
s 2126
+ 2127 1
= 2128 17
imp 2129 86
all 2130
imp 2131 86
= 2128 5
imp 2133 86
all 2134
imp 2135 86
imp 105 2136
imp 2132 2137
all 2138
s 67
spec 122 2140 341
spec 2139 56 2141
spec 2125 67 2142
mp 279 2143 341
= 110 124
imp 2145 86
all 2146
imp 2147 86
= 2115 528
imp 2149 86
all 2150
imp 2151 86
imp 105 2152
imp 2148 2153
= 125 290
imp 2155 86
all 2156
imp 2157 86
= 144 553
imp 2159 86
all 2160
imp 2161 86
imp 105 2162
imp 2158 2163
all 2164
+ 290 1
= 2166 109
imp 2167 86
all 2168
imp 2169 86
+ 1180 1
= 2171 145
imp 2172 86
all 2173
imp 2174 86
imp 105 2175
imp 2170 2176
all 2177
all 2178
spec 154 5 341
spec 2179 17 2180
spec 2165 1 2181
spec 2154 1 2182
mp 2089 2183 341
spec 89 1 341
mp 89 2184 2185
mp 2108 2144 2186
mp 2102 2103 2187
intro 2188
mp 2090 2098 2189
intro 2190
gen 2191
gen 2192
gen 2193
mp 289 2085 2194
intro 2195
= 1 5
imp 2197 86
spec 204 1 341
spec 203 5 2199
= 8 109
imp 2201 86
all 2202
imp 2203 86
imp 2091 2204
spec 195 5 341
spec 2205 1 2206
mp 189 2207 341
mp 193 2200 2208
= 17 1
imp 2210 118
spec 107 5 341
spec 2211 1 2212
refl 1
law 2214
subst 2197 1 5 341 2215
mp 101 2213 2216
mp 105 341 2217
intro 2218
mp 2198 2209 2219
intro 2220
gen 2221
gen 2222
mp 273 2196 2223
intro 2224
+ 17 51
+ 2226 1
+ 5 51
= 2227 2228
imp 2229 86
all 2230
imp 2231 86
+ 124 5
+ 2233 1
= 2234 18
imp 2235 86
all 2236
imp 2237 86
= 125 17
imp 2239 86
all 2240
imp 2241 86
imp 2238 2242
all 2243
spec 163 5 341
spec 2244 1 2245
spec 161 51 2246
= 166 2228
imp 2248 86
all 2249
imp 2250 86
= 2227 165
imp 2252 86
all 2253
imp 2254 86
+ 109 51
+ 2256 1
= 2257 280
imp 2258 86
all 2259
imp 2260 86
= 281 5
imp 2262 86
all 2263
imp 2264 86
= 2257 5
imp 2266 86
all 2267
imp 2268 86
imp 2265 2269
imp 2261 2270
+ 1 51
+ 124 51
+ 2273 1
= 2274 17
imp 2275 86
all 2276
imp 2277 86
= 2274 5
imp 2279 86
all 2280
imp 2281 86
imp 105 2282
imp 2278 2283
all 2284
spec 122 2228 341
spec 2285 6 2286
spec 2271 2272 2287
= 2228 6
= 2226 1
imp 2290 2269
spec 107 2228 341
spec 2291 6 2292
= 1 165
= 165 1
= 25 42
spec 15 5 341
spec 2296 51 2297
= 1 2226
+ 5 0
s 2300
+ 17 0
s 2302
= 2303 182
add0 5
law 2305
refl 2301
law 2307
subst 2304 2300 5 2306 2308
addS 5 0
law 2310
subst 2290 2301 6 2309 2311
refl 2228
law 2313
subst 2299 2228 6 2312 2314
subst 2295 2228 1132 2298 2315
refl 6
law 2317
subst 2294 6 1132 2316 2318
subst 2290 1132 6 2319 2298
mp 2289 2293 2320
mp 2255 2288 2321
= 7 2228
imp 2323 86
all 2324
imp 2325 86
= 281 165
imp 2327 86
all 2328
imp 2329 86
imp 201 2265
imp 2330 2331
s 124
+ 2333 1
= 2334 17
imp 2335 86
all 2336
imp 2337 86
= 2334 5
imp 2339 86
all 2340
imp 2341 86
imp 105 2342
imp 2338 2343
all 2344
spec 122 6 341
spec 2345 182 2346
spec 2332 2272 2347
mp 170 2348 341
= 182 2272
= 6 1
imp 2351 201
spec 107 182 341
spec 2352 2272 2353
= 1 2228
spec 15 1 341
spec 14 51 2356
refl 2272
law 2358
subst 2355 2272 210 2357 2359
= 2228 1
+ 1 0
s 2362
= 2301 182
add0 1
law 2365
refl 2363
law 2367
subst 2364 2362 1 2366 2368
addS 1 0
law 2370
subst 2361 2363 182 2369 2371
subst 2355 2272 182 2372 2359
subst 2351 2272 210 2357 2373
subst 2351 210 2272 2360 2374
mp 2350 2354 2375
mp 2326 2349 2376
mp 2251 2322 2377
mp 2232 2247 2378
intro 2379
gen 2380
gen 2381
mp 266 2225 2382
intro 2383
intro 341
mp 263 2384 2385
intro 2386
= 166 17
imp 2388 86
all 2389
imp 2390 86
spec 178 5 341
imp 105 2265
imp 285 2393
spec 2345 1 2346
spec 2394 5 2395
imp 2210 86
imp 2397 2265
imp 118 2398
spec 204 5 341
spec 2399 1 2400
mp 105 2401 341
mp 197 2402 341
mp 201 2396 2403
mp 193 2404 341
mp 2391 2392 2405
intro 2406
dne 2407
intro 2408
intro 2409
gen 2410
gen 2411
mp 209 2387 2412
intro 2413
spec 187 1 341
mp 181 2415 341
= 2334 109
imp 2417 86
all 2418
imp 2419 86
spec 2418 1 341
+ 2333 5
= 2422 1
= 1 109
= 1 130
refl 132
law 2426
subst 2425 132 17 341 2427
refl 17
law 2429
subst 2424 17 132 2428 2430
= 2422 125
= 1 17
refl 5
law 2434
subst 2433 5 182 341 2435
+ 1 109
+ 51 2437
+ 109 182
+ 124 6
= 1 2440
= 2440 1
+ 109 210
+ 124 1132
= 2444 1
+ 51 110
+ 51 2233
= 2447 210
+ 1 124
= 125 2449
spec 15 109 341
spec 2450 1 2451
refl 2446
law 2453
subst 2448 110 2437 2452 2454
+ 124 210
+ 51 125
= 2456 2457
+ 290 8
+ 5 2166
= 2459 2460
all 2461
spec 34 109 341
spec 2462 51 2463
spec 2458 1 2464
subst 2445 2446 2438 2455 2465
= 2440 125
refl 2439
law 2468
subst 2467 182 210 2374 2469
subst 2442 2443 2438 2466 2470
subst 2441 2439 2438 2471 2469
+ 51 109
+ 2473 1
+ 51 124
+ 2475 5
= 2476 1
+ 2475 1
= 2478 2457
+ 1132 1
+ 51 8
= 2480 2481
all 2482
spec 23 51 341
spec 2483 109 2484
spec 2479 1 2485
subst 2477 2446 2438 2455 2486
= 2422 13
= 2333 1
spec 2450 51 2451
= 1 2273
= 2273 1
+ 109 0
s 2493
+ 124 0
s 2495
= 2496 182
add0 109
law 2498
refl 2494
law 2500
subst 2497 2493 109 2499 2501
addS 109 0
law 2503
subst 2492 2494 280 2502 2504
refl 2256
law 2506
subst 2491 2256 280 2505 2507
subst 2489 2256 2473 2490 2508
refl 281
law 2510
subst 2488 280 2473 2509 2511
subst 2423 2474 2438 2487 2512
subst 2423 2438 2439 2472 2513
subst 2432 182 5 2436 2514
subst 2423 132 17 2431 2515
mp 282 2421 2516
intro 2517
mp 2420 341 2518
intro 2519
gen 2520
mp 185 2416 2521
intro 2522
dne 2523
mp 285 341 2524
intro 2525
= 109 1
= 109 110
subst 2197 1 0 341 2215
= 1 2493
add0 17
law 2531
refl 2302
law 2533
subst 2530 2302 17 2532 2534
subst 2528 0 1 2529 2535
subst 2527 25 5 341 2536
mp 37 341 2537
intro 2538
dne 2539
mp 285 341 2540
intro 2541
mp 181 2526 2542
intro 2543
dne 2544
mp 285 341 2545
intro 2546
gen 2547
mp 104 341 2548
intro 2549
dne 2550
intro 2551
intro 2552
gen 2553
gen 2554
mp 205 2414 2555
intro 2556
imp 201 86
= 8 165
imp 2559 86
all 2560
imp 2561 86
imp 2558 2562
all 2563
imp 195 2564
all 2565
imp 94 86
= 8 0
imp 2568 86
all 2569
imp 2570 86
imp 2567 2571
all 2572
ind 195
spec 94 1 341
mp 94 341 2575
intro 2576
dne 2577
intro 2578
gen 2579
mp 2573 2574 2580
= 25 280
imp 2582 86
all 2583
imp 2584 86
= 8 2333
imp 2586 86
all 2587
imp 2588 86
spec 172 1 341
spec 171 17 2590
= 125 5
imp 2592 86
all 2593
imp 2594 86
imp 2595 86
= 8 124
imp 2597 86
all 2598
imp 2599 86
imp 2596 2600
spec 2601 1 341
= 2334 6
imp 2603 86
all 2604
imp 2605 86
imp 2595 2606
spec 172 17 341
spec 2607 1 2608
mp 118 2609 341
subst 2342 182 5 2436 2610
mp 285 341 2611
intro 2612
mp 2091 2602 2613
mp 2204 2591 2614
subst 2589 182 5 2436 2615
mp 2585 341 2616
intro 2617
gen 2618
mp 185 2416 2619
intro 2620
dne 2621
mp 2562 341 2622
intro 2623
= 8 280
imp 2625 86
all 2626
imp 2627 86
spec 94 6 341
subst 2628 0 1 2529 2629
mp 2562 341 2630
intro 2631
mp 181 2624 2632
intro 2633
dne 2634
intro 2635
gen 2636
intro 2637
gen 2638
mp 2566 2581 2639
mp 196 2557 2640
intro 2641
= 182 0
imp 2643 86
= 6 182
imp 2645 86
all 2646
imp 2647 86
imp 2644 2648
imp 187 2649
all 2650
= 0 0
imp 2652 86
= 0 182
imp 2654 86
all 2655
imp 2656 86
imp 2653 2657
ind 187
refl 0
law 2660
mp 2652 341 2661
intro 2662
dne 2663
intro 2664
mp 2658 2659 2665
= 182 182
spec 2646 1 341
refl 182
law 2669
mp 2667 2668 2670
intro 2671
intro 2672
intro 2673
gen 2674
mp 2651 2666 2675
mp 188 2642 2676
intro 2677
nz 1
law 2679
+ 5 182
= 2681 2300
+ 1 6
= 2683 2362
= 6 0
imp 2684 2685
+ 1 165
= 2687 13
= 165 5
imp 2688 2689
all 2690
spec 46 182 341
spec 2691 0 2692
spec 2686 5 2693
+ 17 6
= 2695 1
+ 165 5
= 2697 1
= 1 2302
refl 2300
law 2700
subst 2699 2300 5 2306 2701
subst 2698 5 2300 2702 341
+ 51 13
= 1 2697
+ 51 17
+ 2706 5
= 2707 1
+ 51 18
= 2709 210
spec 2296 1 2297
refl 2481
law 2712
subst 2710 8 13 2711 2713
+ 2706 1
+ 51 25
= 2715 2716
spec 2483 5 2484
spec 2717 1 2718
subst 2708 2481 2704 2714 2719
= 2697 13
refl 7
law 2722
subst 2721 6 1132 2316 2723
subst 2698 2480 2704 2720 2724
subst 2705 7 2704 2725 2723
+ 5 210
+ 17 1132
= 2728 1
+ 17 210
= 2730 2716
+ 109 8
+ 5 110
= 2732 2733
all 2734
spec 34 5 341
spec 2735 51 2736
spec 2731 1 2737
subst 2729 2481 2704 2714 2738
= 2695 25
refl 2681
law 2741
subst 2740 182 210 2374 2742
subst 2696 2727 2704 2739 2743
subst 2696 2704 7 2726 2744
subst 2696 7 2300 2703 2745
mp 2682 2694 2746
mp 2643 2680 2747
mp 86 341 2748
intro 2749
gen 2750
mp 176 341 2751
intro 2752
dne 2753
intro 2754
gen 2755
mp 179 2678 2756
intro 2757
spec 2328 1 341
+ 280 5
= 2760 182
= 1 132
refl 25
law 2763
subst 2762 25 5 341 2764
subst 2433 5 25 2765 2435
= 2760 1
+ 51 42
s 25
s 132
= 1 2770
= 2770 1
+ 42 51
+ 5 109
+ 2774 51
= 2775 1
+ 1 2706
= 2727 2481
spec 34 1 341
spec 33 51 2779
spec 2778 17 2780
+ 1 2226
+ 5 2256
= 2783 8
= 110 2437
spec 15 17 341
spec 2785 51 2786
refl 2782
law 2788
subst 2784 2226 2706 2787 2789
+ 2774 1
= 2791 2733
spec 23 1 341
spec 22 17 2793
spec 2792 51 2794
subst 2776 2782 2777 2790 2795
subst 2776 2777 2768 2781 2796
s 42
= 1 2775
+ 42 0
s 2800
+ 2774 0
s 2802
= 2803 182
add0 42
law 2805
refl 2801
law 2807
subst 2804 2800 42 2806 2808
addS 42 0
law 2810
subst 2776 2801 2798 2809 2811
refl 2773
law 2813
subst 2799 2773 2798 2812 2814
= 2770 182
spec 2785 1 2786
refl 2769
law 2818
subst 2816 25 42 2817 2819
subst 2772 2798 2773 2815 2820
subst 2772 2773 2768 2797 2821
subst 2771 2769 2768 2822 2819
+ 2473 5
= 2824 1
+ 51 132
= 2826 210
refl 2716
law 2828
subst 2827 25 42 2817 2829
= 2474 2446
spec 2483 17 2484
spec 2831 1 2832
subst 2825 2716 2768 2830 2833
= 2760 13
= 280 1
= 1 2256
= 2256 1
= 2494 182
refl 2303
law 2840
subst 2839 2302 17 2532 2841
addS 17 0
law 2843
subst 2838 2303 165 2842 2844
refl 2226
law 2846
subst 2837 2226 165 2845 2847
subst 2836 2226 2706 2787 2848
refl 166
law 2850
subst 2835 165 2706 2849 2851
subst 2767 2715 2768 2834 2852
subst 2767 2768 2769 2823 2853
subst 2761 25 5 2766 2854
mp 167 2759 2855
intro 2856
mp 2330 341 2857
intro 2858
gen 2859
mp 104 341 2860
intro 2861
dne 2862
intro 2863
gen 2864
gen 2865
mp 173 2758 2866
intro 2867
spec 127 1 341
+ 110 5
= 2870 18
= 2234 110
= 2233 109
imp 2872 2873
+ 290 17
+ 2875 1
= 2876 8
= 2875 5
imp 2877 2878
all 2879
spec 40 110 341
spec 2880 17 2881
spec 2874 5 2882
+ 2233 17
= 2884 1
+ 1 2774
+ 130 5
= 1 2887
= 2887 1
+ 17 124
+ 2890 5
= 2891 1
+ 5 2437
spec 2735 1 2736
spec 32 109 2894
+ 17 2233
= 2896 25
refl 2733
law 2898
subst 2897 110 2437 2452 2899
+ 2890 1
+ 17 125
= 2901 2902
= 156 2732
all 2904
spec 23 5 341
spec 2905 109 2906
spec 2903 1 2907
subst 2892 2733 2893 2900 2908
subst 2892 2893 2886 2895 2909
= 2887 13
spec 2450 5 2451
refl 156
law 2913
subst 2911 132 2774 2912 2914
subst 2889 2791 2886 2910 2915
subst 2888 156 2886 2916 2914
+ 2437 5
+ 5 124
+ 2919 17
= 2920 1
+ 1 132
+ 5 130
= 2923 8
refl 2922
law 2925
subst 2924 132 2774 2912 2926
+ 2919 1
+ 5 125
= 2928 2929
spec 22 109 2793
spec 2930 5 2931
subst 2921 2922 2886 2927 2932
= 2884 42
refl 2870
law 2935
subst 2934 110 2437 2452 2936
subst 2885 2918 2886 2933 2937
subst 2885 2886 156 2917 2938
subst 2885 156 18 341 2939
mp 2871 2883 2940
mp 111 2869 2941
intro 2942
mp 129 341 2943
intro 2944
gen 2945
mp 159 341 2946
intro 2947
dne 2948
intro 2949
gen 2950
gen 2951
gen 2952
mp 164 2868 2953
intro 2954
+ 2126 1
= 2956 143
imp 2957 86
all 2958
imp 2959 86
* 371 124
+ 2961 1
= 2962 2126
imp 2963 86
all 2964
imp 2965 86
+ 1248 525
+ 2126 2967
= 2968 143
spec 2964 2967 341
+ 1250 61
+ 2961 2971
= 2972 696
+ 290 5
= 1 290
+ 371 17
= 1 2976
refl 2974
law 2978
subst 2977 2974 124 341 2979
refl 124
law 2981
subst 2975 124 2974 2980 2982
* 2976 5
+ 1250 2984
+ 2961 2985
* 2976 1
= 2986 2987
= 1 2233
refl 110
law 2990
subst 2989 110 17 341 2991
subst 2424 17 110 2992 2430
= 2986 1
* 109 290
+ 1248 2995
+ 1027 2996
+ 61 2997
* 2974 110
* 2976 2233
= 1 3000
= 3000 1
+ 5 290
* 3003 2437
+ 17 371
* 3005 2919
= 3006 1
+ 61 1248
+ 1027 2995
+ 3008 3009
* 5 17
+ 3011 1250
* 5 371
* 124 371
+ 3013 3014
+ 3012 3015
= 3016 1
+ 1248 3009
+ 61 3018
+ 1250 3015
+ 3011 3020
+ 3011 1
= 3021 3022
+ 3013 1
+ 1250 3024
+ 1250 1
+ 3013 3026
= 3025 3027
+ 2995 8
+ 2995 1
+ 5 3030
= 3029 3031
all 3032
spec 34 1248 341
spec 3033 1027 3034
spec 3028 2995 3035
refl 3019
law 3037
subst 3023 3018 2997 3036 3038
+ 3012 1
+ 3011 3026
= 3040 3041
+ 521 5
+ 3043 1
+ 521 8
= 3044 3045
all 3046
spec 23 61 341
spec 3047 1248 3048
spec 3042 3009 3049
subst 3017 3019 2998 3039 3050
* 5 2437
* 290 2437
+ 3052 3053
* 17 2919
* 371 2919
+ 3055 3056
= 3057 1
+ 3008 3053
+ 3012 3056
= 3060 3040
= 3056 1
+ 1026 2126
+ 1050 2961
= 3064 1
+ 1027 2126
+ 3013 2961
= 3067 3024
* 371 1
* 1 371
= 3069 3070
spec 63 290 341
spec 3071 109 3072
refl 3066
law 3074
subst 3068 2126 2995 3073 3075
+ 1 2961
= 3064 3077
spec 3071 1 3072
refl 3063
law 3080
subst 3078 1026 1027 3079 3081
subst 3065 3066 3009 3076 3082
* 371 8
+ 1050 3069
= 3084 3085
* 876 8
* 876 5
* 876 1
+ 3088 3089
= 3087 3090
all 3091
spec 71 290 341
spec 3092 1 3093
spec 3086 109 3094
subst 3062 3063 3009 3083 3095
refl 3059
law 3097
subst 3061 3053 3009 3096 3098
+ 1 3056
= 3057 3100
= 3055 1
+ 56 1248
+ 66 1250
+ 1 1250
= 3104 3105
= 67 1191
spec 63 5 341
spec 3107 1 3108
refl 3103
law 3110
subst 3106 56 61 3109 3111
* 109 8
+ 145 518
= 3113 3114
all 3115
spec 71 5 341
spec 3116 1 3117
spec 69 109 3118
subst 3102 3103 3008 3112 3119
refl 3054
law 3121
subst 3101 3052 3008 3120 3122
subst 3058 3059 3010 3099 3123
* 3005 1
+ 67 3069
= 3125 3126
* 132 1
+ 518 56
= 3128 3129
all 3130
spec 77 5 341
spec 3131 290 3132
spec 3127 2437 3133
subst 3007 3054 3010 3124 3134
subst 3007 3010 2998 3051 3135
* 3003 110
* 3005 2233
= 3138 3125
refl 3137
law 3140
subst 3139 110 2437 2452 3141
* 1 2233
= 3000 3143
+ 371 1
+ 1 371
= 3145 3146
spec 15 290 341
spec 3147 5 3148
refl 2999
law 3150
subst 3144 2974 3003 3149 3151
subst 3002 3137 3004 3142 3152
subst 3002 3004 2998 3136 3153
subst 3001 2999 2998 3154 3151
+ 1027 1248
+ 61 3156
+ 2995 3157
+ 3013 1250
+ 3011 3159
+ 3014 3160
= 3161 1
+ 2995 3156
+ 61 3163
+ 3014 3159
+ 3011 3165
= 3166 3022
= 3165 1
+ 2995 1248
+ 1027 3169
+ 3014 1250
+ 3013 3171
= 3172 3024
+ 3014 1
+ 1 3014
= 3174 3175
spec 15 2995 341
spec 3176 1248 3177
refl 3170
law 3179
subst 3173 3169 2996 3178 3180
+ 3014 3024
+ 3013 3174
= 3182 3183
* 290 876
+ 3185 8
+ 3185 1
+ 5 3187
= 3186 3188
all 3189
spec 34 2995 341
spec 3190 1027 3191
spec 3184 1248 3192
subst 3168 3170 2997 3181 3193
refl 3164
law 3195
subst 3167 3163 2997 3194 3196
+ 3014 3022
+ 3011 3174
= 3198 3199
spec 3190 61 3191
spec 3200 3156 3201
subst 3162 3164 2998 3197 3202
* 2974 1
+ 1248 3204
+ 2995 3205
+ 3014 2985
= 3207 3174
= 2985 1
+ 61 1027
+ 1248 3210
+ 3011 3013
+ 1250 3212
= 3213 1
+ 1248 1027
+ 61 3215
+ 1250 3013
+ 3011 3217
= 3218 3022
= 3026 3105
spec 15 1248 341
spec 3220 1027 3221
refl 3216
law 3223
subst 3219 3215 3156 3222 3224
+ 1250 3022
= 3226 3041
spec 3033 61 3034
spec 3227 1027 3228
subst 3214 3216 3157 3225 3229
= 2985 3026
= 2984 1
* 3003 1
* 3005 5
= 3234 1
+ 56 1026
+ 66 1050
= 3237 1
+ 61 1026
+ 3011 1050
= 3240 3022
refl 3239
law 3242
subst 3241 1026 1027 3079 3243
+ 1 1050
= 3237 3245
refl 3236
law 3247
subst 3246 56 61 3109 3248
subst 3238 3239 3210 3244 3249
spec 3127 1 3133
subst 3235 3236 3210 3250 3251
= 2984 61
refl 3204
law 3254
subst 3253 2974 3003 3149 3255
subst 3232 3233 3210 3252 3256
refl 3205
law 3258
subst 3231 3204 3210 3257 3259
subst 3209 3211 3157 3230 3260
refl 3206
law 3262
subst 3208 3205 3157 3261 3263
+ 1 2985
= 2986 3265
+ 2126 3205
refl 3267
law 3268
subst 3266 2126 2995 3073 3269
subst 2994 3206 3158 3264 3270
subst 2994 3158 2998 3203 3271
subst 2994 2998 2999 3155 3272
subst 2988 110 17 2993 3273
subst 2973 2974 124 2983 3274
mp 2969 2970 3275
intro 3276
mp 2966 341 3277
intro 3278
gen 3279
mp 113 341 3280
intro 3281
dne 3282
mp 2960 341 3283
intro 3284
gen 3285
mp 128 341 3286
intro 3287
dne 3288
intro 3289
intro 3290
gen 3291
gen 3292
gen 3293
gen 3294
mp 155 2955 3295
intro 3296
+ 290 109
+ 3298 1
= 3299 130
imp 3300 86
all 3301
imp 3302 86
+ 371 124
+ 3304 1
= 3305 3298
imp 3306 86
all 3307
imp 3308 86
+ 3298 8
= 3310 130
spec 3307 8 341
+ 3304 18
= 3313 2437
+ 2976 1
= 3313 3315
= 3313 1
+ 109 290
+ 5 3318
+ 1 3319
+ 2974 110
+ 2976 2233
= 1 3322
= 3322 1
+ 3003 2437
+ 3005 2919
= 3326 1
+ 1 3318
+ 5 3328
spec 32 3318 2894
+ 290 2437
+ 5 3331
+ 371 2919
+ 17 3333
= 3334 25
= 3333 1
+ 1 3298
+ 5 3304
= 3338 8
spec 3147 109 3148
refl 3337
law 3341
subst 3339 3298 3318 3340 3342
+ 371 8
+ 5 3145
= 3344 3345
+ 876 8
+ 876 1
+ 5 3348
= 3347 3349
all 3350
spec 34 290 341
spec 3351 1 3352
spec 3346 109 3353
subst 3336 3337 3328 3343 3354
refl 3332
law 3356
subst 3335 3331 3328 3355 3357
+ 3005 1
+ 17 3145
= 3359 3360
spec 2905 290 2906
spec 3361 2437 3362
subst 3327 3332 3329 3358 3363
subst 3327 3329 3320 3330 3364
+ 3003 110
+ 3005 2233
= 3367 3359
refl 3366
law 3369
subst 3368 110 2437 2452 3370
+ 1 2233
= 3322 3372
refl 3321
law 3374
subst 3373 2974 3003 3149 3375
subst 3324 3366 3325 3371 3376
subst 3324 3325 3320 3365 3377
subst 3323 3321 3320 3378 3375
+ 3318 13
+ 124 371
+ 5 17
+ 3381 3382
= 3383 1
+ 1 3003
+ 109 3385
+ 5 3005
+ 124 3387
= 3388 1
+ 109 3003
+ 1 3390
+ 124 3005
+ 5 3392
= 3393 8
+ 124 25
= 3395 2902
spec 2462 5 2463
spec 3396 290 3397
refl 3391
law 3399
subst 3394 3390 3319 3398 3400
+ 124 8
= 3402 2929
spec 2462 1 2463
spec 3403 3003 3404
subst 3389 3391 3320 3401 3405
+ 290 13
+ 109 3407
+ 371 3382
+ 124 3409
= 3410 125
= 3409 1
+ 1 2974
+ 5 2976
= 3414 8
refl 3413
law 3416
subst 3415 2974 3003 3149 3417
spec 3346 5 3353
subst 3412 3413 3385 3418 3419
refl 3408
law 3421
subst 3411 3407 3385 3420 3422
+ 3381 1
+ 124 3145
= 3424 3425
+ 2974 1
= 3427 2459
all 3428
spec 23 109 341
spec 3429 290 3430
spec 3426 13 3431
subst 3384 3408 3386 3423 3432
subst 3384 3386 3320 3406 3433
+ 3318 8
+ 3381 18
= 3436 3424
refl 3435
law 3438
subst 3437 8 13 2711 3439
+ 1 18
= 3313 3441
refl 3310
law 3443
subst 3442 3298 3318 3340 3444
subst 3317 3435 3380 3440 3445
subst 3317 3380 3320 3434 3446
subst 3317 3320 3321 3379 3447
subst 3316 110 17 2993 3448
subst 3314 2974 124 2983 3449
mp 3311 3312 3450
intro 3451
mp 3309 341 3452
intro 3453
gen 3454
mp 113 341 3455
intro 3456
dne 3457
mp 3303 341 3458
intro 3459
gen 3460
mp 128 341 3461
intro 3462
dne 3463
intro 3464
intro 3465
gen 3466
gen 3467
gen 3468
gen 3469
mp 142 3297 3470
intro 3471
= 3402 17
spec 2168 8 341
+ 290 18
= 3475 1
= 3475 13
= 1 124
= 1 2875
refl 2233
law 3480
subst 3479 2233 109 341 3481
refl 109
law 3483
subst 3478 109 2233 3482 3484
+ 1 2919
+ 2875 5
= 1 3487
= 3487 1
+ 17 290
+ 3490 5
= 3491 1
+ 5 2449
spec 32 124 2894
+ 17 2974
= 3495 25
+ 1 290
= 2166 3497
spec 15 124 341
spec 3498 1 3499
refl 2929
law 3501
subst 3496 125 2449 3500 3502
+ 3490 1
+ 17 2166
= 3504 3505
spec 2905 124 2906
spec 3506 1 3507
subst 3492 2929 3493 3503 3508
subst 3492 3493 3486 3494 3509
= 3487 13
spec 3498 5 3499
refl 2234
law 3513
subst 3511 2233 2919 3512 3514
subst 3489 2928 3486 3510 3515
subst 3488 2234 3486 3516 3514
+ 124 13
+ 290 3382
= 3519 1
+ 5 2875
= 3521 8
refl 3372
law 3523
subst 3522 2233 2919 3512 3524
all 3346
spec 34 124 341
spec 3526 1 3527
spec 2461 5 3528
subst 3520 3372 3486 3525 3529
= 3475 2166
refl 3402
law 3532
subst 3531 8 13 2711 3533
subst 3476 3518 3486 3530 3534
subst 3476 3486 2234 3517 3535
subst 3477 2233 109 3485 3536
subst 3476 110 17 2993 3537
mp 3473 3474 3538
intro 3539
mp 2170 341 3540
intro 3541
gen 3542
mp 113 341 3543
intro 3544
dne 3545
mp 2242 341 3546
intro 3547
gen 3548
mp 113 341 3549
intro 3550
dne 3551
intro 3552
intro 3553
gen 3554
gen 3555
gen 3556
mp 123 3472 3557
intro 3558
= 2300 1
spec 103 0 341
= 2302 1
subst 3562 5 1 341 2306
mp 3560 3561 3563
intro 3564
intro 3565
gen 3566
gen 3567
mp 108 3559 3568
intro 3569
= 2272 182
spec 97 51 341
= 1 6
subst 3573 182 210 2374 2670
subst 2361 210 182 3574 2357
mp 3571 3572 3575
intro 3576
gen 3577
mp 100 3570 3578
intro 3579
spec 92 1 341
spec 3 1 341
mp 3 3581 3582
intro 3583
gen 3584
mp 95 3580 3585
intro 3586
= 2362 1
spec 87 0 341
mp 3588 3589 2366
intro 3590
gen 3591
mp 90 3587 3592
intro 3593
* 66 182
* 5 182
* 17 3596
= 3595 3597
imp 81 3598
all 3599
* 56 0
* 1 0
* 5 3602
= 3601 3603
ind 81
* 66 0
= 3606 1
= 0 1
* 5 0
* 17 0
= 3610 67
= 1 3609
mul0 1
law 3613
refl 3602
law 3615
subst 3612 3602 0 3614 3616
refl 3609
law 3618
subst 3611 0 3602 3617 3619
= 1 3610
mul0 5
law 3622
subst 3621 3609 0 3623 3619
subst 3608 3609 3603 3620 3624
mul0 56
law 3626
subst 3607 0 3603 3625 3627
mp 3604 3605 3628
* 536 6
= 3630 1
+ 79 66
* 536 5
+ 3633 536
= 3634 1
+ 80 66
* 109 66
+ 3637 536
= 3638 1
+ 56 5
* 17 3640
+ 66 17
* 109 3642
= 3643 518
* 17 6
= 1 3645
mulS 5 1
law 3647
refl 3596
law 3649
subst 3646 3596 3640 3648 3650
refl 3641
law 3652
subst 3644 3640 3596 3651 3653
= 1 3643
* 109 2104
+ 3637 518
= 3656 3657
* 124 8
+ 528 525
= 3659 3660
all 3661
spec 71 17 341
spec 3662 56 3663
spec 3658 5 3664
subst 3655 3641 3636 3665 3653
subst 3639 3641 3597 3654 3666
+ 1 536
= 3634 3668
refl 3632
law 3670
subst 3669 79 80 341 3671
subst 3635 3636 3597 3667 3672
mulS 66 1
law 3674
subst 3631 3632 3597 3673 3675
intro 3676
gen 3677
mp 3600 3629 3678
gen 3679
gen 3680
mp 84 3594 3681
intro 3682
+ 109 17
* 3684 5
= 3685 1
* 1 18
* 5 3684
= 3688 1
+ 1191 61
+ 1248 3011
= 3691 1
+ 67 61
+ 145 3011
+ 145 1
= 3694 3695
spec 63 1 341
spec 62 5 3697
refl 3693
law 3699
subst 3696 61 56 3698 3700
+ 1 3011
= 3691 3702
spec 62 17 3697
refl 3690
law 3705
subst 3703 1191 67 3704 3706
subst 3692 3693 74 3701 3707
* 5 110
+ 1248 56
= 3709 3710
spec 71 1 341
spec 70 17 3712
spec 3711 5 3713
subst 3689 3690 74 3708 3714
* 3684 1
* 1 3684
= 3716 3717
spec 63 18 341
spec 3718 1 3719
subst 3686 3687 74 3715 3720
gen 3721
gen 3722
gen 3723
mp 78 3683 3724
intro 3725
* 17 2681
* 17 182
+ 66 3728
= 3727 3729
imp 69 3730
all 3731
* 5 2362
+ 56 3609
= 3733 3734
ind 69
* 17 2300
= 3737 1
= 66 1
+ 56 0
+ 66 0
= 3741 2104
refl 3740
law 3743
subst 3742 0 3609 3624 3744
= 1 3741
add0 56
law 3747
subst 3746 3740 56 3748 3744
subst 3739 3740 3734 3745 3749
= 3737 67
refl 3733
law 3752
subst 3751 2362 1 2366 3753
subst 3738 56 3734 3750 3754
mp 3735 3736 3755
* 109 2695
= 3757 1
* 17 9
s 18
* 109 3760
= 3761 1
+ 65 17
* 109 18
+ 3764 109
= 3765 1
+ 68 17
+ 536 145
+ 3768 109
= 3769 1
+ 67 17
+ 66 3771
+ 145 109
+ 536 3773
= 3774 2115
* 109 6
= 1 3776
mulS 17 1
law 3778
refl 3728
law 3780
subst 3777 3728 3771 3779 3781
refl 3772
law 3783
subst 3775 3771 3728 3782 3784
+ 3768 1
+ 536 3695
= 3786 3787
+ 538 5
+ 3789 1
+ 538 8
= 3790 3791
all 3792
spec 23 66 341
spec 3793 67 3794
spec 3788 17 3795
subst 3770 3772 3729 3785 3796
= 3765 2437
refl 3763
law 3799
subst 3798 65 68 341 3800
subst 3766 3767 3729 3797 3801
mulS 17 8
law 3803
subst 3762 3763 3729 3802 3804
= 3757 518
addS 5 1
law 3807
refl 3727
law 3809
subst 3806 2681 9 3808 3810
subst 3758 3759 3729 3805 3811
intro 3812
gen 3813
mp 3732 3756 3814
gen 3815
gen 3816
mp 72 3726 3817
intro 3818
* 182 5
= 3596 3820
imp 62 3821
all 3822
= 3602 48
ind 62
= 3609 1
* 0 5
= 1 3827
spec 49 1 341
refl 48
law 3830
subst 3828 48 0 3829 3831
subst 3826 0 48 3832 3614
mp 3824 3825 3833
= 3645 1
= 3642 1
+ 61 5
* 6 17
= 1 3838
spec 59 1 341
spec 58 5 3840
refl 3820
law 3842
subst 3839 3820 3837 3841 3843
= 3642 42
refl 3640
law 3846
subst 3845 56 61 341 3847
subst 3836 3837 3820 3844 3848
subst 3835 3640 3820 3849 3648
intro 3850
gen 3851
mp 3823 3834 3852
gen 3853
mp 64 3819 3854
intro 3855
* 6 182
+ 3596 182
= 3857 3858
imp 58 3859
all 3860
* 182 0
+ 3602 0
= 3862 3863
ind 58
* 6 0
= 3866 1
+ 3609 0
= 1 3868
add0 3602
law 3870
refl 3863
law 3872
subst 3869 3863 3602 3871 3873
subst 3608 3602 3863 3874 3617
mul0 182
law 3876
subst 3867 0 3863 3875 3877
mp 3864 3865 3878
* 165 6
= 3880 1
+ 55 6
* 165 5
+ 3883 165
= 3884 1
+ 57 6
+ 66 5
+ 3887 165
= 3888 1
+ 57 5
s 3890
+ 3887 17
s 3892
= 3893 1
+ 3640 1
s 3895
+ 3642 5
s 3897
= 3898 1
+ 3640 182
+ 3642 6
= 3901 2683
refl 3900
law 3903
subst 3902 3640 3596 3651 3904
= 1 3901
addS 3640 1
law 3907
subst 3906 3900 3896 3908 3904
subst 3899 3900 3858 3905 3909
= 3893 182
+ 3887 1
+ 2104 5
= 3912 3913
+ 536 5
+ 3915 1
+ 2115 5
= 3916 3917
all 3918
spec 29 56 341
spec 3919 1 3920
spec 3914 5 3921
refl 3891
law 3923
subst 3911 3890 3895 3922 3924
subst 3894 3896 3858 3910 3925
addS 57 5
law 3927
subst 3889 3891 3858 3926 3928
= 3884 2687
refl 3882
law 3931
subst 3930 55 57 341 3932
subst 3885 3886 3858 3929 3933
mulS 6 1
law 3935
subst 3881 3882 3858 3934 3936
intro 3937
gen 3938
mp 3861 3879 3939
gen 3940
mp 60 3856 3941
intro 3942
* 51 182
= 3944 182
imp 53 3945
all 3946
* 51 0
= 3948 0
ind 53
mul0 51
law 3951
mp 3949 3950 3952
* 51 6
= 3954 1
+ 52 51
* 51 5
+ 3957 51
= 3958 1
+ 52 0
s 3960
+ 3957 0
s 3962
= 3963 1
s 52
s 3957
= 3966 182
refl 3965
law 3968
subst 3967 52 1 341 3969
= 3963 182
add0 52
law 3972
refl 3961
law 3974
subst 3971 3960 52 3973 3975
subst 3964 3965 182 3970 3976
addS 52 0
law 3978
subst 3959 3961 182 3977 3979
mulS 51 1
law 3981
subst 3955 3956 182 3980 3982
intro 3983
gen 3984
mp 3947 3953 3985
mp 54 3943 3986
intro 3987
* 0 182
= 3989 0
imp 49 3990
all 3991
* 0 0
= 3993 0
ind 49
mul0 0
law 3996
mp 3994 3995 3997
* 0 6
= 3999 1
+ 48 0
+ 3827 0
= 4002 1
add0 48
law 4004
subst 4003 48 0 341 4005
mulS 0 1
law 4007
subst 4000 4001 0 4006 4008
intro 4009
gen 4010
mp 3992 3998 4011
mp 50 3988 4012
intro 4013
= 110 25
= 109 17
imp 4015 4016
= 125 8
= 124 5
imp 4018 4019
all 4020
spec 40 17 341
spec 4021 5 4022
spec 4017 1 4023
= 132 1
= 2774 1
spec 14 5 2356
subst 4026 13 8 4027 341
subst 4025 42 8 4028 2817
mp 36 4024 4029
intro 4030
gen 4031
gen 4032
gen 4033
mp 47 4014 4034
intro 4035
+ 17 182
= 4037 2681
imp 4038 37
imp 38 4039
all 4040
= 2300 2362
imp 4042 101
ind 38
subst 3562 2362 1 2366 341
subst 2210 2300 1 4045 2702
intro 4046
mp 4043 4044 4047
= 2769 9
inj 25 8
law 4050
+ 109 6
= 4052 1
subst 4053 2681 9 3808 341
= 1 4052
addS 17 1
law 4056
refl 4037
law 4058
subst 4055 4037 2769 4057 4059
subst 2772 4037 9 4054 4060
mp 4049 4051 4061
mp 36 341 4062
intro 4063
intro 4064
gen 4065
mp 4041 4048 4066
gen 4067
gen 4068
mp 41 4036 4069
intro 4070
+ 109 18
= 4072 1
+ 3684 5
= 4074 1
+ 3382 1
+ 17 109
+ 4077 1
+ 17 110
= 4078 4079
spec 2905 17 2906
spec 4080 1 4081
= 4074 13
spec 2785 5 2786
refl 19
law 4085
subst 4083 18 3382 4084 4086
subst 4075 4076 31 4082 4087
= 1 4074
+ 3684 1
+ 109 25
= 4090 4091
= 2234 3402
all 4093
spec 23 17 341
spec 4094 5 4095
spec 4092 1 4096
subst 4089 19 20 4097 4086
subst 4073 19 31 4088 4098
gen 4099
gen 4100
gen 4101
mp 35 4071 4102
intro 4103
+ 17 13
+ 132 17
= 1 4106
spec 4094 1 4095
spec 2904 5 4108
refl 26
law 4110
subst 4107 26 4105 4109 4111
= 4072 110
refl 20
law 4114
subst 4113 8 13 2711 4115
subst 4073 4105 26 4112 4116
subst 4075 20 26 4117 4097
gen 4118
gen 4119
gen 4120
mp 30 4104 4121
intro 4122
+ 18 182
+ 17 2681
= 4124 4125
imp 21 4126
all 4127
+ 8 0
+ 5 2362
= 4129 4130
ind 21
+ 18 0
= 4133 1
= 18 25
= 1 2300
refl 2362
law 4137
subst 4136 2362 1 2366 4138
refl 8
law 4140
subst 4135 1 2362 4139 4141
add0 8
law 4143
subst 4134 8 4130 4142 4144
mp 4131 4132 4145
+ 3684 6
= 4147 1
s 19
s 4074
= 4150 1
s 20
s 4072
= 4153 1
+ 17 9
+ 109 3760
= 4156 110
= 1 2695
subst 4158 2681 9 3808 2742
refl 4155
law 4160
subst 4157 9 2681 4159 4161
= 1 4156
addS 17 8
law 4164
subst 4163 4155 4152 4165 4161
subst 4154 4155 4125 4162 4166
= 4150 182
refl 4149
law 4169
subst 4168 19 20 341 4170
subst 4151 4152 4125 4167 4171
addS 18 1
law 4173
subst 4148 4149 4125 4172 4174
intro 4175
gen 4176
mp 4128 4146 4177
gen 4178
gen 4179
mp 24 4123 4180
intro 4181
+ 182 5
= 2681 4183
imp 14 4184
all 4185
= 2362 2
ind 14
+ 0 5
= 1 4189
refl 2
law 4191
subst 4190 2 1 3582 4192
subst 3560 1 2 4193 2366
mp 4187 4188 4194
= 3760 1
s 13
+ 6 17
= 1 4198
spec 11 1 341
spec 10 5 4200
refl 4183
law 4202
subst 4199 4183 4197 4201 4203
= 3760 182
refl 9
law 4206
subst 4205 8 13 341 4207
subst 4196 4197 4183 4204 4208
subst 2696 9 4183 4209 3808
intro 4210
gen 4211
mp 4186 4195 4212
gen 4213
mp 16 4182 4214
intro 4215
+ 6 182
s 2681
= 4217 4218
imp 10 4219
all 4220
+ 182 0
= 4222 2363
ind 10
+ 6 0
= 4225 1
subst 2645 1 2362 4139 2670
add0 182
law 4228
subst 4226 182 2363 4227 4229
mp 4223 4224 4230
+ 165 6
= 4232 1
s 7
s 2697
= 4235 1
s 9
s 3760
= 4238 182
refl 4237
law 4240
subst 4239 9 2681 4159 4241
= 4235 182
refl 4234
law 4244
subst 4243 7 9 341 4245
subst 4236 4237 4218 4242 4246
addS 6 1
law 4248
subst 4233 4234 4218 4247 4249
intro 4250
gen 4251
mp 4221 4231 4252
gen 4253
mp 12 4216 4254
intro 4255
+ 0 182
= 4257 182
imp 3 4258
all 4259
+ 0 0
= 4261 0
ind 3
add0 0
law 4264
mp 4262 4263 4265
+ 0 6
= 4267 1
s 2
s 4189
= 4270 182
refl 4269
law 4272
subst 4271 2 1 341 4273
addS 0 1
law 4275
subst 4268 4269 182 4274 4276
intro 4277
gen 4278
mp 4260 4266 4279
mp 4 4256 4280"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ ((((Nat.succ (Nat.succ 0)) * n0) * n3) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n3 * n3))))) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n2) * n1)) + (n1 * n1))) + n4) = ((n1 * n1) * (n1 * n1))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ ((((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n2) * n1)) + (n1 * n1)) + ((((Nat.succ (Nat.succ 0)) * (n0 * (n1 * n1))) + (Nat.succ 0)) * (n2 * n2)))) + n4) = ((n1 * n1) * (n1 * n1))) → False)) → False) → False)) → False)))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ ((((Nat.succ (Nat.succ 0)) * n0) * n4) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n4 * n4))))) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (((n1 * n1) * (n1 * n1)) * (n2 * n2))) + n5) = ((((n1 * n1) * (n1 * n1)) * (n0 * (n3 * n3))) + (((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n3) * n1)) + (n1 * n1)))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (((n1 * n1) * (n1 * n1)) * (n0 * (n3 * n3)))) + n5) = ((((n1 * n1) * (n1 * n1)) * (n2 * n2)) + ((((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n3) * n1)) + (n1 * n1)) + ((((Nat.succ (Nat.succ 0)) * (n0 * (n1 * n1))) + (Nat.succ 0)) * (n3 * n3))))) → False)) → False) → ((n2 * n2) = (n0 * (n3 * n3)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, ((n2 + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ ((((Nat.succ (Nat.succ 0)) * n0) * n3) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n3 * n3))))) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ (((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n2) * n1)) + (n1 * n1))) + n4) = ((n1 * n1) * (n1 * n1)))) ∧ (∃ n4 : Nat, (((Nat.succ ((((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n2) * n1)) + (n1 * n1)) + ((((Nat.succ (Nat.succ 0)) * (n0 * (n1 * n1))) + (Nat.succ 0)) * (n2 * n2)))) + n4) = ((n1 * n1) * (n1 * n1)))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → ((∃ n5 : Nat, ((n3 + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ ((((Nat.succ (Nat.succ 0)) * n0) * n4) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n4 * n4))))) + n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ (((n1 * n1) * (n1 * n1)) * (n2 * n2))) + n5) = ((((n1 * n1) * (n1 * n1)) * (n0 * (n3 * n3))) + (((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n3) * n1)) + (n1 * n1))))) → ((∃ n5 : Nat, (((Nat.succ (((n1 * n1) * (n1 * n1)) * (n0 * (n3 * n3)))) + n5) = ((((n1 * n1) * (n1 * n1)) * (n2 * n2)) + ((((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n3) * n1)) + (n1 * n1)) + ((((Nat.succ (Nat.succ 0)) * (n0 * (n1 * n1))) + (Nat.succ 0)) * (n3 * n3)))))) → ((n2 * n2) = (n0 * (n3 * n3)))))))))))))) :=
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
