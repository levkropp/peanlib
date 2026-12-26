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
= 3 10
imp 11 6
all 12
imp 13 6
v n1
* 15 15
+ 16 2
* 10 10
* 18 18
* 4 19
= 17 20
imp 21 6
all 22
imp 23 6
s 20
+ 25 2
s 15
* 27 27
= 26 28
imp 29 6
all 30
imp 31 6
+ 15 2
* 4 18
= 33 34
imp 35 6
all 36
imp 37 6
imp 32 38
imp 24 39
imp 14 40
imp 9 41
all 42
all 43
all 44"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
* 122 17
+ 128 1
* 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 89
all 144
imp 145 89
imp 103 146
all 147
all 148
= 7 5
imp 150 89
all 151
imp 152 89
imp 153 89
all 154
= 1 0
imp 156 89
s 1
= 5 158
imp 159 89
all 160
imp 161 89
imp 157 162
all 163
imp 103 89
= 8 17
imp 166 89
all 167
imp 168 89
imp 165 169
all 170
all 171
imp 99 89
= 142 5
imp 174 89
all 175
imp 176 89
imp 173 177
imp 103 178
all 179
all 180
= 7 17
imp 182 89
all 183
imp 184 89
imp 165 185
all 186
all 187
imp 177 89
imp 189 169
all 190
all 191
* 5 5
s 193
+ 194 1
* 6 6
= 195 196
imp 197 89
all 198
imp 199 89
all 200
* 17 17
* 107 202
s 203
+ 204 1
= 205 5
imp 206 89
all 207
imp 208 89
imp 209 89
* 107 107
* 122 211
s 212
+ 213 1
= 214 5
imp 215 89
all 216
imp 217 89
imp 218 89
= 8 212
imp 220 89
all 221
imp 222 89
imp 219 223
* 17 193
hyp
spec 191 225 226
spec 224 1 227
* 203 203
s 229
+ 230 1
= 231 229
imp 232 89
all 233
imp 234 89
* 225 225
spec 154 236 226
+ 193 1
= 238 229
imp 239 89
all 240
imp 241 89
= 231 193
imp 243 89
all 244
imp 245 89
* 212 212
s 247
+ 248 1
= 249 202
imp 250 89
all 251
imp 252 89
+ 202 1
= 254 5
imp 255 89
all 256
imp 257 89
= 249 5
imp 259 89
all 260
imp 261 89
imp 258 262
imp 253 263
v n5
* 122 122
* 265 266
* 267 267
s 268
+ 269 1
= 270 17
imp 271 89
all 272
imp 273 89
= 270 5
imp 275 89
all 276
imp 277 89
imp 103 278
imp 274 279
all 280
* 1 1
s 236
spec 120 283 226
spec 281 282 284
spec 264 236 285
* 204 204
+ 287 1
= 288 193
imp 289 89
all 290
imp 291 89
= 231 287
imp 293 89
all 294
imp 295 89
* 213 213
= 249 297
imp 298 89
all 299
imp 300 89
+ 297 1
= 302 5
imp 303 89
all 304
imp 305 89
imp 306 262
imp 301 307
s 225
* 309 309
spec 281 310 284
spec 308 282 311
spec 200 225 226
mp 296 312 313
= 214 17
imp 315 89
all 316
imp 317 89
= 302 69
imp 319 89
all 320
imp 321 89
imp 218 322
imp 318 323
s 267
+ 325 1
= 326 107
imp 327 89
all 328
imp 329 89
* 325 17
+ 331 1
= 332 130
imp 333 89
all 334
imp 335 89
imp 103 336
imp 330 337
all 338
v n6
* 265 265
* 340 341
s 342
+ 343 1
= 344 107
imp 345 89
all 346
imp 347 89
* 343 17
+ 349 1
= 350 130
imp 351 89
all 352
imp 353 89
imp 103 354
imp 348 355
all 356
all 357
spec 139 309 226
spec 358 1 359
spec 339 309 360
spec 324 1 361
mp 209 362 226
mp 209 363 226
mp 292 314 364
mp 246 286 365
* 202 202
* 107 367
+ 368 1
= 369 229
imp 370 89
all 371
imp 372 89
= 238 368
imp 374 89
all 375
imp 376 89
* 211 211
* 122 378
= 254 379
imp 380 89
all 381
imp 382 89
+ 379 1
= 384 5
imp 385 89
all 386
imp 387 89
imp 388 258
imp 383 389
+ 211 1
= 391 17
imp 392 89
all 393
imp 394 89
= 391 5
imp 396 89
all 397
imp 398 89
imp 103 399
imp 395 400
all 401
* 193 193
* 17 403
spec 120 282 226
spec 402 404 405
spec 390 236 406
mp 377 407 226
= 369 368
imp 409 89
all 410
imp 411 89
= 384 379
imp 413 89
all 414
imp 415 89
imp 388 388
imp 416 417
* 266 266
* 265 419
+ 420 1
= 421 17
imp 422 89
all 423
imp 424 89
= 421 5
imp 426 89
all 427
imp 428 89
imp 103 429
imp 425 430
all 431
spec 120 404 226
spec 432 404 433
spec 418 236 434
= 404 404
= 368 1
imp 437 388
spec 105 404 226
spec 438 404 439
refl 404
law 441
mp 436 440 442
mp 412 435 443
* 211 367
+ 445 1
= 446 229
imp 447 89
all 448
imp 449 89
= 369 445
imp 451 89
all 452
imp 453 89
* 266 378
= 384 455
imp 456 89
all 457
imp 458 89
+ 455 1
= 460 5
imp 461 89
all 462
imp 463 89
imp 464 388
imp 459 465
* 202 403
spec 432 467 433
spec 466 236 468
+ 367 1
= 470 367
imp 471 89
all 472
imp 473 89
= 108 211
imp 475 89
all 476
imp 477 89
= 123 266
imp 479 89
all 480
imp 481 89
+ 378 1
= 483 5
imp 484 89
all 485
imp 486 89
* 266 5
= 384 488
imp 489 89
all 490
imp 491 89
imp 487 492
imp 482 493
+ 265 1
= 495 341
imp 496 89
all 497
imp 498 89
* 265 17
+ 500 1
* 341 5
= 501 502
imp 503 89
all 504
imp 505 89
imp 103 506
imp 499 507
all 508
+ 340 1
= 510 107
imp 511 89
all 512
imp 513 89
* 340 17
+ 515 1
= 516 130
imp 517 89
all 518
imp 519 89
imp 103 520
imp 514 521
all 522
all 523
spec 139 17 226
spec 524 202 525
spec 509 403 526
spec 494 403 527
* 51 107
+ 529 1
= 530 211
imp 531 89
all 532
imp 533 89
= 108 529
imp 535 89
all 536
imp 537 89
* 51 122
= 123 539
imp 540 89
all 541
imp 542 89
+ 539 1
= 544 5
imp 545 89
all 546
imp 547 89
= 123 5
imp 549 89
all 550
imp 551 89
imp 548 552
imp 543 553
= 495 17
imp 555 89
all 556
imp 557 89
= 495 5
imp 559 89
all 560
imp 561 89
imp 103 562
imp 558 563
all 564
* 51 17
spec 120 17 226
spec 565 566 567
spec 554 202 568
= 17 566
= 107 1
imp 571 552
spec 105 17 226
spec 572 566 573
= 1 529
spec 56 17 226
refl 566
law 577
subst 575 566 17 576 578
mp 570 574 579
mp 538 569 580
= 391 211
imp 582 89
all 583
imp 584 89
= 544 266
imp 586 89
all 587
imp 588 89
+ 266 1
= 590 5
imp 591 89
all 592
imp 593 89
imp 594 548
imp 589 595
* 51 265
+ 597 1
= 598 17
imp 599 89
all 600
imp 601 89
= 598 5
imp 603 89
all 604
imp 605 89
imp 103 606
imp 602 607
all 608
spec 120 566 226
spec 609 202 610
spec 596 202 611
= 108 107
imp 613 89
all 614
imp 615 89
+ 51 1
= 617 107
imp 618 89
all 619
imp 620 89
= 617 122
imp 622 89
all 623
imp 624 89
* 122 5
= 544 626
imp 627 89
all 628
imp 629 89
imp 552 630
imp 625 631
= 617 265
imp 633 89
all 634
imp 635 89
+ 566 1
* 265 5
= 637 638
imp 639 89
all 640
imp 641 89
imp 103 642
imp 636 643
all 644
= 637 130
imp 646 89
all 647
imp 648 89
imp 103 649
imp 621 650
all 651
all 652
spec 139 51 226
spec 653 17 654
spec 645 17 655
spec 632 17 656
mp 621 657 226
spec 92 17 226
mp 616 658 659
mp 534 612 660
= 202 202
= 211 1
imp 663 594
spec 105 202 226
spec 664 202 665
refl 202
law 667
mp 662 666 668
mp 585 661 669
mp 534 581 670
mp 478 528 671
spec 92 403 226
mp 474 672 673
mp 454 469 674
= 467 236
= 445 1
imp 677 464
spec 105 467 226
spec 678 236 679
* 5 202
* 5 681
* 5 682
* 5 683
= 1 229
= 229 1
* 5 17
* 5 687
* 688 688
* 17 107
* 17 690
* 691 691
= 692 1
* 687 688
* 5 694
* 690 691
* 17 696
= 697 70
= 696 1
* 17 688
* 5 700
* 107 691
* 17 702
= 703 70
= 702 1
* 17 687
* 5 706
* 107 690
* 17 708
= 709 70
= 708 1
* 687 17
* 690 1
* 107 1
* 17 714
= 713 715
* 130 1
* 107 59
= 717 718
all 719
spec 86 5 226
spec 720 17 721
spec 716 17 722
* 69 17
* 107 17
* 725 107
* 1 107
= 726 727
= 714 727
spec 66 17 226
spec 729 5 730
refl 724
law 732
subst 728 69 687 731 733
= 1 726
* 725 1
* 107 70
= 736 737
* 626 1
* 122 59
= 739 740
all 741
spec 86 17 226
spec 742 5 743
spec 738 17 744
subst 735 724 706 745 733
subst 711 724 712 734 746
subst 711 712 681 723 747
refl 707
law 749
subst 710 706 681 748 750
* 687 687
spec 716 687 722
* 69 687
* 725 690
* 1 690
= 755 756
refl 754
law 758
subst 757 69 687 731 759
= 1 755
spec 738 687 744
subst 761 754 700 762 759
subst 705 754 752 760 763
subst 705 752 707 753 764
subst 705 707 682 751 765
refl 701
law 767
subst 704 700 682 766 768
spec 716 688 722
subst 699 701 683 769 770
refl 695
law 772
subst 698 694 683 771 773
* 691 1
* 17 713
= 775 776
spec 720 687 721
spec 777 688 778
subst 693 695 684 774 779
* 688 225
* 691 203
= 782 775
= 203 1
* 5 69
* 17 725
= 786 70
refl 785
law 788
subst 787 69 687 731 789
* 687 5
spec 716 5 722
* 69 5
* 725 17
* 1 17
= 794 795
refl 793
law 797
subst 796 69 687 731 798
= 1 794
spec 738 5 744
subst 800 793 225 801 798
subst 784 793 791 799 802
subst 784 791 785 792 803
subst 784 785 688 790 804
refl 781
law 806
subst 783 225 688 805 807
* 1 203
= 229 809
refl 236
law 811
subst 810 225 688 805 812
subst 686 781 689 808 813
subst 686 689 684 780 814
subst 685 236 684 815 812
* 5 193
* 5 817
* 202 818
* 17 202
* 17 820
* 211 821
= 822 1
* 5 688
* 5 824
* 17 825
* 17 691
* 17 827
* 107 828
= 829 1
* 17 824
* 5 831
* 107 827
* 17 833
= 834 70
= 833 1
* 69 688
* 725 691
* 1 691
= 838 839
refl 837
law 841
subst 840 69 687 731 842
= 1 838
spec 738 688 744
subst 844 837 831 845 842
subst 836 837 694 843 846
subst 836 694 701 770 847
subst 836 701 683 769 848
refl 832
law 850
subst 835 831 683 849 851
* 687 824
spec 716 824 722
* 69 824
* 725 827
* 1 827
= 856 857
refl 855
law 859
subst 858 69 687 731 860
= 1 856
spec 738 824 744
subst 862 855 826 863 860
subst 830 855 853 861 864
subst 830 853 832 854 865
subst 830 832 684 852 866
* 17 818
* 17 868
* 107 821
* 107 870
= 871 714
= 870 1
* 17 817
* 5 874
* 107 820
* 17 876
= 877 70
= 876 1
* 5 225
* 17 203
= 881 70
refl 880
law 883
subst 882 225 688 805 884
* 687 193
spec 716 193 722
* 69 193
* 725 202
* 1 202
= 889 890
refl 888
law 892
subst 891 69 687 731 893
= 1 889
spec 738 193 744
subst 895 888 874 896 893
subst 879 888 886 894 897
subst 879 886 880 887 898
subst 879 880 824 885 899
refl 875
law 901
subst 878 874 824 900 902
* 687 817
spec 716 817 722
* 69 817
* 725 820
* 1 820
= 907 908
refl 906
law 910
subst 909 69 687 731 911
= 1 907
spec 738 817 744
subst 913 906 868 914 911
subst 873 906 904 912 915
subst 873 904 875 905 916
subst 873 875 825 903 917
refl 869
law 919
subst 872 868 825 918 920
* 211 1
* 107 714
= 922 923
spec 742 17 743
spec 924 818 925
subst 823 869 826 921 926
subst 823 826 684 867 927
= 445 922
* 202 1
* 17 70
= 930 931
spec 720 5 721
spec 932 193 933
refl 467
law 935
subst 929 403 818 934 936
subst 677 819 684 928 937
subst 677 684 236 816 938
mp 676 680 939
mp 450 675 940
mp 373 444 941
mp 373 408 942
mp 242 366 943
mp 235 237 944
intro 945
mp 210 228 946
intro 947
intro 948
intro 949
intro 950
gen 951
gen 952
gen 953
intro 954
s 282
+ 1 1
+ 956 957
* 158 158
= 958 959
spec 198 957 226
+ 5 5
+ 194 962
= 963 1
+ 1 282
+ 1 965
+ 51 966
= 1 196
= 196 1
* 617 617
+ 51 5
* 971 971
= 972 1
+ 617 965
+ 971 1
+ 51 8
= 975 976
all 977
spec 23 51 226
spec 978 1 979
spec 977 965 980
* 51 617
* 1 617
+ 982 983
* 51 971
* 5 971
+ 985 986
= 987 1
+ 617 983
+ 971 986
= 990 975
= 986 1
+ 52 282
* 5 51
+ 994 193
+ 1 193
= 995 996
spec 53 1 226
refl 993
law 999
subst 997 52 1 998 1000
* 5 617
+ 994 59
= 1002 1003
spec 74 1 226
spec 73 51 1005
spec 1004 1 1006
subst 992 993 965 1001 1007
refl 989
law 1009
subst 991 983 965 1008 1010
+ 1 986
= 987 1012
= 985 1
* 51 51
+ 1015 55
* 51 5
+ 1015 1017
= 1018 1
+ 51 55
+ 51 1017
= 1021 617
spec 56 1 226
refl 1020
law 1024
subst 1022 55 1 1023 1025
+ 1 1017
= 1018 1027
spec 56 51 226
refl 1016
law 1030
subst 1028 1015 51 1029 1031
subst 1019 1020 617 1026 1032
= 982 1016
* 51 8
+ 1017 55
= 1035 1036
all 1037
spec 74 51 226
spec 1038 51 1039
spec 1034 1 1040
subst 1014 1016 617 1033 1041
refl 984
law 1043
subst 1013 982 617 1042 1044
subst 988 989 974 1011 1045
* 971 1
+ 55 59
= 1047 1048
all 1049
spec 80 51 226
spec 1050 1 1051
spec 1049 617 1052
subst 973 984 974 1046 1053
subst 973 974 967 981 1054
* 617 158
* 971 6
= 1057 1047
= 6 1
+ 1 51
spec 15 1 226
spec 14 51 1061
+ 5 51
= 1 1063
= 1063 1
+ 1 0
s 1066
+ 5 0
s 1068
= 1069 158
add0 1
law 1071
refl 1067
law 1073
subst 1070 1066 1 1072 1074
addS 1 0
law 1076
subst 1065 1067 158 1075 1077
refl 1060
law 1079
subst 1064 1060 158 1078 1080
subst 1059 1060 617 1062 1081
refl 1056
law 1083
subst 1058 158 617 1082 1084
* 1 6
= 196 1086
refl 959
law 1088
subst 1087 158 617 1082 1089
subst 969 1056 970 1085 1090
subst 969 970 967 1055 1091
subst 968 959 967 1092 1089
+ 51 282
+ 1094 957
+ 51 193
+ 1096 962
= 1097 1
+ 282 957
+ 51 1099
+ 193 962
+ 51 1101
= 1102 617
= 1101 1
+ 282 1
+ 1 1105
+ 193 5
+ 5 1107
= 1108 8
= 238 996
spec 15 282 226
spec 1110 1 1111
refl 1106
law 1113
subst 1109 1105 965 1112 1114
+ 193 8
+ 5 238
= 1116 1117
+ 202 8
+ 5 254
= 1119 1120
all 1121
spec 34 282 226
spec 1122 1 1123
spec 1118 1 1124
subst 1104 1106 966 1115 1125
refl 1100
law 1127
subst 1103 1099 966 1126 1128
+ 1096 1
+ 51 238
= 1130 1131
spec 978 282 979
spec 1132 957 1133
subst 1098 1100 967 1129 1134
+ 1 962
= 963 1136
= 194 1
+ 282 51
spec 1110 51 1111
+ 193 51
= 1 1141
= 1141 1
+ 282 0
s 1144
+ 193 0
s 1146
= 1147 158
add0 282
law 1149
refl 1145
law 1151
subst 1148 1144 282 1150 1152
addS 282 0
law 1154
subst 1143 1145 956 1153 1155
refl 1139
law 1157
subst 1142 1139 956 1156 1158
subst 1138 1139 1094 1140 1159
refl 958
law 1161
subst 1137 956 1094 1160 1162
subst 964 1095 967 1135 1163
subst 964 967 959 1093 1164
mp 960 961 1165
intro 1166
gen 1167
mp 201 955 1168
intro 1169
imp 169 89
spec 187 1 226
spec 186 5 1172
mp 1171 1173 226
mp 177 226 1174
intro 1175
dne 1176
intro 1177
gen 1178
gen 1179
mp 192 1170 1180
intro 1181
= 1 5
imp 1183 89
spec 180 1 226
spec 179 5 1185
imp 116 89
= 8 107
imp 1188 89
all 1189
imp 1190 89
imp 1187 1191
spec 171 5 226
spec 1192 1 1193
mp 165 1194 226
mp 169 1186 1195
= 17 1
imp 1197 116
spec 105 5 226
spec 1198 1 1199
refl 1
law 1201
subst 1183 1 5 226 1202
mp 99 1200 1203
mp 103 226 1204
intro 1205
mp 1184 1196 1206
intro 1207
gen 1208
gen 1209
mp 188 1182 1210
intro 1211
s 107
+ 1213 1
= 1214 17
imp 1215 89
all 1216
imp 1217 89
spec 163 1 226
mp 157 1219 226
s 122
+ 1221 1
= 1222 107
imp 1223 89
all 1224
imp 1225 89
spec 1224 1 226
+ 1221 5
= 1228 1
+ 107 5
= 1 107
+ 122 17
= 1 1232
refl 1230
law 1234
subst 1233 1230 17 226 1235
refl 17
law 1237
subst 1231 17 1230 1236 1238
= 1228 123
= 1 17
refl 5
law 1242
subst 1241 5 158 226 1243
+ 1 107
+ 51 1245
+ 107 158
+ 122 6
= 1 1248
= 1248 1
+ 107 617
+ 122 971
= 1252 1
+ 51 108
+ 122 5
+ 51 1255
= 1256 617
+ 1 122
= 123 1258
spec 15 107 226
spec 1259 1 1260
refl 1254
law 1262
subst 1257 108 1245 1261 1263
+ 122 617
+ 51 123
= 1265 1266
+ 265 8
+ 5 495
= 1268 1269
all 1270
spec 34 107 226
spec 1271 51 1272
spec 1267 1 1273
subst 1253 1254 1246 1264 1274
= 1248 123
refl 1247
law 1277
subst 1276 158 617 1082 1278
subst 1250 1251 1246 1275 1279
subst 1249 1247 1246 1280 1278
+ 51 107
+ 1282 1
+ 51 122
+ 1284 5
= 1285 1
+ 1284 1
= 1287 1266
spec 978 107 979
spec 1288 1 1289
subst 1286 1254 1246 1264 1290
= 1228 13
= 1221 1
+ 107 51
spec 1259 51 1260
+ 122 51
= 1 1296
= 1296 1
+ 107 0
s 1299
+ 122 0
s 1301
= 1302 158
add0 107
law 1304
refl 1300
law 1306
subst 1303 1299 107 1305 1307
addS 107 0
law 1309
subst 1298 1300 1213 1308 1310
refl 1294
law 1312
subst 1297 1294 1213 1311 1313
subst 1293 1294 1282 1295 1314
refl 1214
law 1316
subst 1292 1213 1282 1315 1317
subst 1229 1283 1246 1291 1318
subst 1229 1246 1247 1281 1319
subst 1240 158 5 1244 1320
subst 1229 1230 17 1239 1321
mp 1215 1227 1322
intro 1323
mp 1226 226 1324
intro 1325
gen 1326
mp 161 1220 1327
intro 1328
dne 1329
mp 1218 226 1330
intro 1331
= 107 108
subst 1183 1 0 226 1202
= 1 1299
+ 17 0
add0 17
law 1337
refl 1336
law 1339
subst 1335 1336 17 1338 1340
subst 1333 0 1 1334 1341
subst 571 25 5 226 1342
mp 37 226 1343
intro 1344
dne 1345
mp 1218 226 1346
intro 1347
mp 157 1332 1348
intro 1349
dne 1350
mp 1218 226 1351
intro 1352
gen 1353
mp 102 226 1354
intro 1355
dne 1356
intro 1357
intro 1358
gen 1359
gen 1360
mp 181 1212 1361
intro 1362
= 8 141
imp 1364 89
all 1365
imp 1366 89
imp 189 1367
all 1368
imp 171 1369
all 1370
imp 97 89
= 8 0
imp 1373 89
all 1374
imp 1375 89
imp 1372 1376
all 1377
ind 171
spec 97 1 226
mp 97 226 1380
intro 1381
dne 1382
intro 1383
gen 1384
mp 1378 1379 1385
= 25 1213
imp 1387 89
all 1388
imp 1389 89
= 8 1221
imp 1391 89
all 1392
imp 1393 89
spec 148 1 226
spec 147 17 1395
imp 552 89
= 8 122
imp 1398 89
all 1399
imp 1400 89
imp 1397 1401
spec 1402 1 226
= 1222 5
imp 1404 89
all 1405
imp 1406 89
= 1222 6
imp 1408 89
all 1409
imp 1410 89
imp 552 1411
spec 148 17 226
spec 1412 1 1413
mp 116 1414 226
subst 1407 158 5 1244 1415
mp 1218 226 1416
intro 1417
mp 1187 1403 1418
mp 1191 1396 1419
subst 1394 158 5 1244 1420
mp 1390 226 1421
intro 1422
gen 1423
mp 161 1220 1424
intro 1425
dne 1426
mp 1367 226 1427
intro 1428
= 8 1213
imp 1430 89
all 1431
imp 1432 89
spec 97 6 226
subst 1433 0 1 1334 1434
mp 1367 226 1435
intro 1436
mp 157 1429 1437
intro 1438
dne 1439
intro 1440
gen 1441
intro 1442
gen 1443
mp 1371 1386 1444
mp 172 1363 1445
intro 1446
= 158 0
imp 1448 89
= 6 158
imp 1450 89
all 1451
imp 1452 89
imp 1449 1453
imp 163 1454
all 1455
= 0 0
imp 1457 89
= 0 158
imp 1459 89
all 1460
imp 1461 89
imp 1458 1462
ind 163
refl 0
law 1465
mp 1457 226 1466
intro 1467
dne 1468
intro 1469
mp 1463 1464 1470
= 158 158
spec 1451 1 226
refl 158
law 1474
mp 1472 1473 1475
intro 1476
intro 1477
intro 1478
gen 1479
mp 1456 1471 1480
mp 164 1447 1481
intro 1482
nz 1
law 1484
+ 5 158
= 1486 1068
+ 1 6
= 1488 1066
= 6 0
imp 1489 1490
+ 1 141
= 1492 13
= 141 5
imp 1493 1494
all 1495
spec 46 158 226
spec 1496 0 1497
spec 1491 5 1498
+ 17 6
= 1500 1
+ 141 5
= 1502 1
= 1 1336
add0 5
law 1505
refl 1068
law 1507
subst 1504 1068 5 1506 1508
subst 1503 5 1068 1509 226
+ 51 13
= 1 1502
+ 51 17
+ 1513 5
= 1514 1
+ 51 18
= 1516 617
= 25 42
spec 15 5 226
spec 1518 1 1519
refl 976
law 1521
subst 1517 8 13 1520 1522
+ 1513 1
+ 51 25
= 1524 1525
spec 978 5 979
spec 1526 1 1527
subst 1515 976 1511 1523 1528
= 1502 13
= 141 1
spec 1518 51 1519
+ 17 51
= 1 1533
= 1533 1
s 1336
= 1536 158
refl 1069
law 1538
subst 1537 1068 5 1506 1539
addS 5 0
law 1541
subst 1535 1069 6 1540 1542
refl 1063
law 1544
subst 1534 1063 6 1543 1545
subst 1531 1063 971 1532 1546
refl 7
law 1548
subst 1530 6 971 1547 1549
subst 1503 975 1511 1529 1550
subst 1512 7 1511 1551 1549
+ 5 617
+ 17 971
= 1554 1
+ 17 617
= 1556 1525
+ 107 8
+ 5 108
= 1558 1559
all 1560
spec 34 5 226
spec 1561 51 1562
spec 1557 1 1563
subst 1555 976 1511 1523 1564
= 1500 25
refl 1486
law 1567
subst 1566 158 617 1082 1568
subst 1501 1553 1511 1565 1569
subst 1501 1511 7 1552 1570
subst 1501 7 1068 1510 1571
mp 1487 1499 1572
mp 1448 1485 1573
mp 89 226 1574
intro 1575
gen 1576
mp 152 226 1577
intro 1578
dne 1579
intro 1580
gen 1581
mp 155 1483 1582
intro 1583
= 1214 141
imp 1585 89
all 1586
imp 1587 89
spec 1586 1 226
+ 1213 5
= 1590 158
= 1 1230
refl 25
law 1593
subst 1592 25 5 226 1594
subst 1241 5 25 1595 1243
= 1590 1
+ 51 42
s 25
s 1230
= 1 1600
= 1600 1
+ 42 51
+ 5 107
+ 1604 51
= 1605 1
+ 1 1513
= 1553 976
spec 34 1 226
spec 33 51 1609
spec 1608 17 1610
+ 1 1533
+ 5 1294
= 1613 8
= 108 1245
spec 15 17 226
spec 1615 51 1616
refl 1612
law 1618
subst 1614 1533 1513 1617 1619
+ 1604 1
= 1621 1559
spec 23 1 226
spec 22 17 1623
spec 1622 51 1624
subst 1606 1612 1607 1620 1625
subst 1606 1607 1598 1611 1626
s 42
= 1 1605
+ 42 0
s 1630
+ 1604 0
s 1632
= 1633 158
add0 42
law 1635
refl 1631
law 1637
subst 1634 1630 42 1636 1638
addS 42 0
law 1640
subst 1606 1631 1628 1639 1641
refl 1603
law 1643
subst 1629 1603 1628 1642 1644
= 1600 158
spec 1615 1 1616
refl 1599
law 1648
subst 1646 25 42 1647 1649
subst 1602 1628 1603 1645 1650
subst 1602 1603 1598 1627 1651
subst 1601 1599 1598 1652 1649
+ 1282 5
= 1654 1
+ 51 1230
= 1656 617
refl 1525
law 1658
subst 1657 25 42 1647 1659
= 1283 1254
spec 978 17 979
spec 1661 1 1662
subst 1655 1525 1598 1660 1663
= 1590 13
= 1213 1
= 1 1294
= 1294 1
= 1300 158
refl 1536
law 1670
subst 1669 1336 17 1338 1671
addS 17 0
law 1673
subst 1668 1536 141 1672 1674
refl 1533
law 1676
subst 1667 1533 141 1675 1677
subst 1666 1533 1513 1617 1678
refl 142
law 1680
subst 1665 141 1513 1679 1681
subst 1597 1524 1598 1664 1682
subst 1597 1598 1599 1653 1683
subst 1591 25 5 1596 1684
mp 143 1589 1685
intro 1686
mp 1588 226 1687
intro 1688
gen 1689
mp 102 226 1690
intro 1691
dne 1692
intro 1693
gen 1694
gen 1695
mp 149 1584 1696
intro 1697
* 265 107
+ 1699 1
= 1700 128
imp 1701 89
all 1702
imp 1703 89
* 340 122
+ 1705 1
= 1706 1699
imp 1707 89
all 1708
imp 1709 89
* 5 107
* 122 1
+ 1711 1712
+ 1699 1713
= 1714 128
spec 1708 1713 226
* 17 122
+ 1717 64
+ 1705 1718
= 1719 727
+ 265 5
= 1 265
+ 340 17
= 1 1723
refl 1721
law 1725
subst 1724 1721 122 226 1726
refl 122
law 1728
subst 1722 122 1721 1727 1729
* 1723 5
+ 1717 1731
+ 1705 1732
* 1723 1
= 1733 1734
= 1 1255
refl 108
law 1737
subst 1736 108 17 226 1738
subst 1231 17 108 1739 1238
= 1733 1
* 1 265
* 107 265
+ 1711 1743
+ 1742 1744
+ 64 1745
* 1721 108
* 1723 1255
= 1 1748
= 1748 1
+ 5 265
* 1751 1245
+ 17 340
+ 5 122
* 1753 1754
= 1755 1
+ 64 1711
+ 1742 1743
+ 1757 1758
+ 687 1717
* 5 340
* 122 340
+ 1761 1762
+ 1760 1763
= 1764 1
+ 1711 1758
+ 64 1766
+ 1717 1763
+ 687 1768
+ 687 1
= 1769 1770
+ 1761 1
+ 1717 1772
+ 1717 1
+ 1761 1774
= 1773 1775
+ 1743 8
+ 1743 1
+ 5 1778
= 1777 1779
all 1780
spec 34 1711 226
spec 1781 1742 1782
spec 1776 1743 1783
refl 1767
law 1785
subst 1771 1766 1745 1784 1786
+ 1760 1
+ 687 1774
= 1788 1789
+ 690 5
+ 1791 1
+ 690 8
= 1792 1793
all 1794
spec 23 64 226
spec 1795 1711 1796
spec 1790 1758 1797
subst 1765 1767 1746 1787 1798
* 5 1245
* 265 1245
+ 1800 1801
* 17 1754
* 340 1754
+ 1803 1804
= 1805 1
+ 1757 1801
+ 1760 1804
= 1808 1788
= 1804 1
* 265 1
+ 1811 1699
* 340 5
+ 1813 1705
= 1814 1
+ 1742 1699
+ 1761 1705
= 1817 1772
* 340 1
* 1 340
= 1819 1820
spec 66 265 226
spec 1821 107 1822
refl 1816
law 1824
subst 1818 1699 1743 1823 1825
+ 1 1705
= 1814 1827
spec 1821 1 1822
refl 1812
law 1830
subst 1828 1811 1742 1829 1831
subst 1815 1816 1758 1826 1832
* 340 8
+ 1813 1819
= 1834 1835
v n7
* 1837 8
* 1837 5
* 1837 1
+ 1839 1840
= 1838 1841
all 1842
spec 74 265 226
spec 1843 1 1844
spec 1836 107 1845
subst 1810 1812 1758 1833 1846
refl 1807
law 1848
subst 1809 1801 1758 1847 1849
+ 1 1804
= 1805 1851
= 1803 1
+ 59 1711
+ 69 1717
+ 1 1717
= 1855 1856
= 70 795
spec 66 5 226
spec 1858 1 1859
refl 1854
law 1861
subst 1857 59 64 1860 1862
* 107 8
+ 130 714
= 1864 1865
all 1866
spec 74 5 226
spec 1867 1 1868
spec 72 107 1869
subst 1853 1854 1757 1863 1870
refl 1802
law 1872
subst 1852 1800 1757 1871 1873
subst 1806 1807 1759 1850 1874
* 1753 1
+ 70 1819
= 1876 1877
* 1230 1
+ 714 59
= 1879 1880
all 1881
spec 80 5 226
spec 1882 265 1883
spec 1878 1245 1884
subst 1756 1802 1759 1875 1885
subst 1756 1759 1746 1799 1886
* 1751 108
* 1753 1255
= 1889 1876
refl 1888
law 1891
subst 1890 108 1245 1261 1892
* 1 1255
= 1748 1894
+ 1 340
= 510 1896
spec 15 265 226
spec 1897 5 1898
refl 1747
law 1900
subst 1895 1721 1751 1899 1901
subst 1750 1888 1752 1893 1902
subst 1750 1752 1746 1887 1903
subst 1749 1747 1746 1904 1901
+ 1742 1711
+ 64 1906
+ 1743 1907
+ 1761 1717
+ 687 1909
+ 1762 1910
= 1911 1
+ 1743 1906
+ 64 1913
+ 1762 1909
+ 687 1915
= 1916 1770
= 1915 1
+ 1743 1711
+ 1742 1919
+ 1762 1717
+ 1761 1921
= 1922 1772
+ 1762 1
+ 1 1762
= 1924 1925
spec 15 1743 226
spec 1926 1711 1927
refl 1920
law 1929
subst 1923 1919 1744 1928 1930
+ 1762 1772
+ 1761 1924
= 1932 1933
* 265 1837
+ 1935 8
+ 1935 1
+ 5 1937
= 1936 1938
all 1939
spec 34 1743 226
spec 1940 1742 1941
spec 1934 1711 1942
subst 1918 1920 1745 1931 1943
refl 1914
law 1945
subst 1917 1913 1745 1944 1946
+ 1762 1770
+ 687 1924
= 1948 1949
spec 1940 64 1941
spec 1950 1906 1951
subst 1912 1914 1746 1947 1952
* 1721 1
+ 1711 1954
+ 1743 1955
+ 1762 1732
= 1957 1924
= 1732 1
+ 64 1742
+ 1711 1960
+ 687 1761
+ 1717 1962
= 1963 1
+ 1711 1742
+ 64 1965
+ 1717 1761
+ 687 1967
= 1968 1770
= 1774 1856
spec 15 1711 226
spec 1970 1742 1971
refl 1966
law 1973
subst 1969 1965 1906 1972 1974
+ 1717 1770
= 1976 1789
spec 1781 64 1782
spec 1977 1742 1978
subst 1964 1966 1907 1975 1979
= 1732 1774
= 1731 1
* 1751 1
* 1753 5
= 1984 1
+ 59 1811
+ 69 1813
= 1987 1
+ 64 1811
+ 687 1813
= 1990 1770
refl 1989
law 1992
subst 1991 1811 1742 1829 1993
+ 1 1813
= 1987 1995
refl 1986
law 1997
subst 1996 59 64 1860 1998
subst 1988 1989 1960 1994 1999
spec 1878 1 1884
subst 1985 1986 1960 2000 2001
= 1731 64
refl 1954
law 2004
subst 2003 1721 1751 1899 2005
subst 1982 1983 1960 2002 2006
refl 1955
law 2008
subst 1981 1954 1960 2007 2009
subst 1959 1961 1907 1980 2010
refl 1956
law 2012
subst 1958 1955 1907 2011 2013
+ 1 1732
= 1733 2015
+ 1699 1955
refl 2017
law 2018
subst 2016 1699 1743 1823 2019
subst 1741 1956 1908 2014 2020
subst 1741 1908 1746 1953 2021
subst 1741 1746 1747 1905 2022
subst 1735 108 17 1740 2023
subst 1720 1721 122 1730 2024
mp 1715 1716 2025
intro 2026
mp 1710 226 2027
intro 2028
gen 2029
mp 111 226 2030
intro 2031
dne 2032
mp 1704 226 2033
intro 2034
gen 2035
mp 126 226 2036
intro 2037
dne 2038
intro 2039
intro 2040
gen 2041
gen 2042
gen 2043
gen 2044
mp 140 1698 2045
intro 2046
= 123 17
imp 2048 89
all 2049
imp 2050 89
= 495 107
imp 2052 89
all 2053
imp 2054 89
+ 122 8
= 2056 17
spec 2053 8 226
+ 265 18
= 2059 1
= 2059 13
= 1 122
+ 265 17
= 1 2063
refl 1255
law 2065
subst 2064 1255 107 226 2066
refl 107
law 2068
subst 2062 107 1255 2067 2069
+ 1 1754
+ 1255 1
+ 2063 5
= 1 2073
= 2073 1
+ 1754 1
+ 17 265
+ 2077 5
= 2078 1
+ 5 1258
spec 1561 1 1562
spec 32 122 2081
+ 5 123
+ 17 1721
= 2084 25
+ 1 265
= 495 2086
spec 15 122 226
spec 2087 1 2088
refl 2083
law 2090
subst 2085 123 1258 2089 2091
+ 2077 1
+ 17 495
= 2093 2094
+ 1230 1
= 2096 1558
all 2097
spec 23 5 226
spec 2098 122 2099
spec 2095 1 2100
subst 2079 2083 2080 2092 2101
subst 2079 2080 2071 2082 2102
= 2073 13
spec 2087 5 2088
refl 2072
law 2106
subst 2104 1255 1754 2105 2107
subst 2075 2076 2071 2103 2108
subst 2074 2072 2071 2109 2107
+ 122 13
+ 5 17
+ 265 2112
= 2113 1
+ 1 1255
+ 5 2063
= 2116 8
refl 2115
law 2118
subst 2117 1255 1754 2105 2119
+ 340 8
+ 5 510
= 2121 2122
all 2123
spec 34 122 226
spec 2124 1 2125
spec 1270 5 2126
subst 2114 2115 2071 2120 2127
= 2059 495
refl 2056
law 2130
subst 2129 8 13 1520 2131
subst 2060 2111 2071 2128 2132
subst 2060 2071 2072 2110 2133
subst 2061 1255 107 2070 2134
subst 2060 108 17 1740 2135
mp 2057 2058 2136
intro 2137
mp 2055 226 2138
intro 2139
gen 2140
mp 111 226 2141
intro 2142
dne 2143
mp 2051 226 2144
intro 2145
gen 2146
mp 111 226 2147
intro 2148
dne 2149
intro 2150
intro 2151
gen 2152
gen 2153
gen 2154
mp 121 2047 2155
intro 2156
= 1068 1
spec 101 0 226
= 1336 1
subst 2160 5 1 226 1506
mp 2158 2159 2161
intro 2162
intro 2163
gen 2164
gen 2165
mp 106 2157 2166
intro 2167
spec 95 1 226
spec 3 1 226
mp 3 2169 2170
intro 2171
gen 2172
mp 98 2168 2173
intro 2174
= 1066 1
spec 90 0 226
mp 2176 2177 1072
intro 2178
gen 2179
mp 93 2175 2180
intro 2181
* 69 158
* 5 158
* 17 2184
= 2183 2185
imp 84 2186
all 2187
* 59 0
* 1 0
* 5 2190
= 2189 2191
ind 84
* 69 0
= 2194 1
= 0 1
* 5 0
* 17 0
= 2198 70
= 1 2197
mul0 1
law 2201
refl 2190
law 2203
subst 2200 2190 0 2202 2204
refl 2197
law 2206
subst 2199 0 2190 2205 2207
= 1 2198
mul0 5
law 2210
subst 2209 2197 0 2211 2207
subst 2196 2197 2191 2208 2212
mul0 59
law 2214
subst 2195 0 2191 2213 2215
mp 2192 2193 2216
* 725 6
= 2218 1
+ 82 69
* 725 5
+ 2221 725
= 2222 1
+ 83 69
* 107 69
+ 2225 725
= 2226 1
+ 59 5
* 17 2228
+ 69 17
* 107 2230
= 2231 714
* 17 6
= 1 2233
mulS 5 1
law 2235
refl 2184
law 2237
subst 2234 2184 2228 2236 2238
refl 2229
law 2240
subst 2232 2228 2184 2239 2241
= 1 2231
+ 69 1
* 107 2244
+ 2225 714
= 2245 2246
* 122 8
+ 626 1712
= 2248 2249
all 2250
spec 74 17 226
spec 2251 59 2252
spec 2247 5 2253
subst 2243 2229 2224 2254 2241
subst 2227 2229 2185 2242 2255
+ 1 725
= 2222 2257
refl 2220
law 2259
subst 2258 82 83 226 2260
subst 2223 2224 2185 2256 2261
mulS 69 1
law 2263
subst 2219 2220 2185 2262 2264
intro 2265
gen 2266
mp 2188 2217 2267
gen 2268
gen 2269
mp 87 2182 2270
intro 2271
+ 107 17
* 2273 5
= 2274 1
* 1 18
* 5 2273
= 2277 1
+ 795 64
+ 1711 687
= 2280 1
+ 70 64
+ 130 687
+ 130 1
= 2283 2284
spec 66 1 226
spec 65 5 2286
refl 2282
law 2288
subst 2285 64 59 2287 2289
+ 1 687
= 2280 2291
spec 65 17 2286
refl 2279
law 2294
subst 2292 795 70 2293 2295
subst 2281 2282 77 2290 2296
* 5 108
+ 1711 59
= 2298 2299
spec 73 17 1005
spec 2300 5 2301
subst 2278 2279 77 2297 2302
* 2273 1
* 1 2273
= 2304 2305
spec 66 18 226
spec 2306 1 2307
subst 2275 2276 77 2303 2308
gen 2309
gen 2310
gen 2311
mp 81 2272 2312
intro 2313
* 17 1486
* 17 158
+ 69 2316
= 2315 2317
imp 72 2318
all 2319
* 5 1066
+ 59 2197
= 2321 2322
ind 72
* 17 1068
= 2325 1
= 69 1
+ 59 0
+ 69 0
= 2329 2244
refl 2328
law 2331
subst 2330 0 2197 2212 2332
= 1 2329
add0 59
law 2335
subst 2334 2328 59 2336 2332
subst 2327 2328 2322 2333 2337
= 2325 70
refl 2321
law 2340
subst 2339 1066 1 1072 2341
subst 2326 59 2322 2338 2342
mp 2323 2324 2343
* 107 1500
= 2345 1
* 17 9
s 18
* 107 2348
= 2349 1
+ 68 17
* 107 18
+ 2352 107
= 2353 1
+ 71 17
+ 725 130
+ 2356 107
= 2357 1
+ 70 17
+ 69 2359
+ 130 107
+ 725 2361
+ 725 1
= 2362 2363
* 107 6
= 1 2365
mulS 17 1
law 2367
refl 2316
law 2369
subst 2366 2316 2359 2368 2370
refl 2360
law 2372
subst 2364 2359 2316 2371 2373
+ 2356 1
+ 725 2284
= 2375 2376
* 122 107
+ 2378 5
+ 2379 1
+ 2378 8
= 2380 2381
all 2382
spec 23 69 226
spec 2383 70 2384
spec 2377 17 2385
subst 2358 2360 2317 2374 2386
= 2353 1245
refl 2351
law 2389
subst 2388 68 71 226 2390
subst 2354 2355 2317 2387 2391
mulS 17 8
law 2393
subst 2350 2351 2317 2392 2394
= 2345 714
addS 5 1
law 2397
refl 2315
law 2399
subst 2396 1486 9 2398 2400
subst 2346 2347 2317 2395 2401
intro 2402
gen 2403
mp 2320 2344 2404
gen 2405
gen 2406
mp 75 2314 2407
intro 2408
* 158 5
= 2184 2410
imp 65 2411
all 2412
= 2190 48
ind 65
= 2197 1
* 0 5
= 1 2417
spec 49 1 226
refl 48
law 2420
subst 2418 48 0 2419 2421
subst 2416 0 48 2422 2202
mp 2414 2415 2423
= 2233 1
= 2230 1
+ 64 5
* 6 17
= 1 2428
spec 62 1 226
spec 61 5 2430
refl 2410
law 2432
subst 2429 2410 2427 2431 2433
= 2230 42
refl 2228
law 2436
subst 2435 59 64 226 2437
subst 2426 2427 2410 2434 2438
subst 2425 2228 2410 2439 2236
intro 2440
gen 2441
mp 2413 2424 2442
gen 2443
mp 67 2409 2444
intro 2445
* 6 158
+ 2184 158
= 2447 2448
imp 61 2449
all 2450
* 158 0
+ 2190 0
= 2452 2453
ind 61
* 6 0
= 2456 1
+ 2197 0
= 1 2458
add0 2190
law 2460
refl 2453
law 2462
subst 2459 2453 2190 2461 2463
subst 2196 2190 2453 2464 2205
mul0 158
law 2466
subst 2457 0 2453 2465 2467
mp 2454 2455 2468
* 141 6
= 2470 1
+ 58 6
* 141 5
+ 2473 141
= 2474 1
+ 60 6
+ 69 5
+ 2477 141
= 2478 1
+ 60 5
s 2480
+ 2477 17
s 2482
= 2483 1
+ 2228 1
s 2485
+ 2230 5
s 2487
= 2488 1
+ 2228 158
+ 2230 6
= 2491 1488
refl 2490
law 2493
subst 2492 2228 2184 2239 2494
= 1 2491
addS 2228 1
law 2497
subst 2496 2490 2486 2498 2494
subst 2489 2490 2448 2495 2499
= 2483 158
+ 2477 1
+ 2244 5
= 2502 2503
+ 725 5
+ 2505 1
+ 2363 5
= 2506 2507
all 2508
spec 29 59 226
spec 2509 1 2510
spec 2504 5 2511
refl 2481
law 2513
subst 2501 2480 2485 2512 2514
subst 2484 2486 2448 2500 2515
addS 60 5
law 2517
subst 2479 2481 2448 2516 2518
= 2474 1492
refl 2472
law 2521
subst 2520 58 60 226 2522
subst 2475 2476 2448 2519 2523
mulS 6 1
law 2525
subst 2471 2472 2448 2524 2526
intro 2527
gen 2528
mp 2451 2469 2529
gen 2530
mp 63 2446 2531
intro 2532
* 51 158
= 2534 158
imp 56 2535
all 2536
* 51 0
= 2538 0
ind 56
mul0 51
law 2541
mp 2539 2540 2542
* 51 6
= 2544 1
+ 55 51
+ 1017 51
= 2547 1
+ 55 0
s 2549
+ 1017 0
s 2551
= 2552 1
s 55
s 1017
= 2555 158
refl 2554
law 2557
subst 2556 55 1 226 2558
= 2552 158
add0 55
law 2561
refl 2550
law 2563
subst 2560 2549 55 2562 2564
subst 2553 2554 158 2559 2565
addS 55 0
law 2567
subst 2548 2550 158 2566 2568
mulS 51 1
law 2570
subst 2545 2546 158 2569 2571
intro 2572
gen 2573
mp 2537 2543 2574
mp 57 2533 2575
intro 2576
= 994 1
+ 2190 1
+ 2197 5
= 2580 1
= 2580 13
refl 2579
law 2583
subst 2582 2190 0 2202 2584
subst 2581 2 1 2170 2585
mulS 1 0
law 2587
subst 2578 2579 1 2586 2588
gen 2589
mp 54 2577 2590
intro 2591
* 0 158
= 2593 0
imp 49 2594
all 2595
* 0 0
= 2597 0
ind 49
mul0 0
law 2600
mp 2598 2599 2601
* 0 6
= 2603 1
+ 48 0
+ 2417 0
= 2606 1
add0 48
law 2608
subst 2607 48 0 226 2609
mulS 0 1
law 2611
subst 2604 2605 0 2610 2612
intro 2613
gen 2614
mp 2596 2602 2615
mp 50 2592 2616
intro 2617
= 108 25
= 107 17
imp 2619 2620
= 123 8
= 122 5
imp 2622 2623
all 2624
spec 40 17 226
spec 2625 5 2626
spec 2621 1 2627
= 1230 1
= 1604 1
spec 14 5 1061
subst 2630 13 8 2631 226
subst 2629 42 8 2632 1647
mp 36 2628 2633
intro 2634
gen 2635
gen 2636
gen 2637
mp 47 2618 2638
intro 2639
+ 17 158
= 2641 1486
imp 2642 37
imp 38 2643
all 2644
= 1068 1066
imp 2646 99
ind 38
subst 2160 1066 1 1072 226
subst 1197 1068 1 2649 1509
intro 2650
mp 2647 2648 2651
= 1599 9
inj 25 8
law 2654
+ 107 6
= 2656 1
subst 2657 1486 9 2398 226
= 1 2656
addS 17 1
law 2660
refl 2641
law 2662
subst 2659 2641 1599 2661 2663
subst 1602 2641 9 2658 2664
mp 2653 2655 2665
mp 36 226 2666
intro 2667
intro 2668
gen 2669
mp 2645 2652 2670
gen 2671
gen 2672
mp 41 2640 2673
intro 2674
+ 107 18
= 2676 1
+ 2273 5
= 2678 1
+ 2112 1
+ 17 107
+ 2681 1
+ 17 108
= 2682 2683
spec 2098 17 2099
spec 2684 1 2685
= 2678 13
spec 1615 5 1616
refl 19
law 2689
subst 2687 18 2112 2688 2690
subst 2679 2680 31 2686 2691
= 1 2678
+ 2273 1
+ 107 25
= 2694 2695
= 2072 2056
all 2697
spec 23 17 226
spec 2698 5 2699
spec 2696 1 2700
subst 2693 19 20 2701 2690
subst 2677 19 31 2692 2702
gen 2703
gen 2704
gen 2705
mp 35 2675 2706
intro 2707
+ 17 13
+ 1230 17
= 1 2710
spec 2698 1 2699
spec 2097 5 2712
refl 26
law 2714
subst 2711 26 2709 2713 2715
= 2676 108
refl 20
law 2718
subst 2717 8 13 1520 2719
subst 2677 2709 26 2716 2720
subst 2679 20 26 2721 2701
gen 2722
gen 2723
gen 2724
mp 30 2708 2725
intro 2726
+ 18 158
+ 17 1486
= 2728 2729
imp 21 2730
all 2731
+ 8 0
+ 5 1066
= 2733 2734
ind 21
+ 18 0
= 2737 1
= 18 25
= 1 1068
refl 1066
law 2741
subst 2740 1066 1 1072 2742
refl 8
law 2744
subst 2739 1 1066 2743 2745
add0 8
law 2747
subst 2738 8 2734 2746 2748
mp 2735 2736 2749
+ 2273 6
= 2751 1
s 19
s 2678
= 2754 1
s 20
s 2676
= 2757 1
+ 17 9
+ 107 2348
= 2760 108
= 1 1500
subst 2762 1486 9 2398 1568
refl 2759
law 2764
subst 2761 9 1486 2763 2765
= 1 2760
addS 17 8
law 2768
subst 2767 2759 2756 2769 2765
subst 2758 2759 2729 2766 2770
= 2754 158
refl 2753
law 2773
subst 2772 19 20 226 2774
subst 2755 2756 2729 2771 2775
addS 18 1
law 2777
subst 2752 2753 2729 2776 2778
intro 2779
gen 2780
mp 2732 2750 2781
gen 2782
gen 2783
mp 24 2727 2784
intro 2785
+ 158 5
= 1486 2787
imp 14 2788
all 2789
= 1066 2
ind 14
+ 0 5
= 1 2793
refl 2
law 2795
subst 2794 2 1 2170 2796
subst 2158 1 2 2797 1072
mp 2791 2792 2798
= 2348 1
s 13
+ 6 17
= 1 2802
spec 11 1 226
spec 10 5 2804
refl 2787
law 2806
subst 2803 2787 2801 2805 2807
= 2348 158
refl 9
law 2810
subst 2809 8 13 226 2811
subst 2800 2801 2787 2808 2812
subst 1501 9 2787 2813 2398
intro 2814
gen 2815
mp 2790 2799 2816
gen 2817
mp 16 2786 2818
intro 2819
+ 6 158
s 1486
= 2821 2822
imp 10 2823
all 2824
+ 158 0
= 2826 1067
ind 10
+ 6 0
= 2829 1
subst 1450 1 1066 2743 1475
add0 158
law 2832
subst 2830 158 1067 2831 2833
mp 2827 2828 2834
+ 141 6
= 2836 1
s 7
s 1502
= 2839 1
s 9
s 2348
= 2842 158
refl 2841
law 2844
subst 2843 9 1486 2763 2845
= 2839 158
refl 2838
law 2848
subst 2847 7 9 226 2849
subst 2840 2841 2822 2846 2850
addS 6 1
law 2852
subst 2837 2838 2822 2851 2853
intro 2854
gen 2855
mp 2825 2835 2856
gen 2857
mp 12 2820 2858
intro 2859
+ 0 158
= 2861 158
imp 3 2862
all 2863
+ 0 0
= 2865 0
ind 3
add0 0
law 2868
mp 2866 2867 2869
+ 0 6
= 2871 1
s 2
s 2793
= 2874 158
refl 2873
law 2876
subst 2875 2 1 226 2877
addS 0 1
law 2879
subst 2872 2873 158 2878 2880
intro 2881
gen 2882
mp 2864 2870 2883
mp 4 2860 2884"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) + n3) = (n0 * ((n1 * n1) * (n1 * n1)))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (n0 * ((n1 * n1) * (n1 * n1)))) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = (n0 * (n1 * n1))) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((n2 * n2) + n3) = (n0 * ((n1 * n1) * (n1 * n1))))) → ((∃ n3 : Nat, (((Nat.succ (n0 * ((n1 * n1) * (n1 * n1)))) + n3) = ((Nat.succ n2) * (Nat.succ n2)))) → (∃ n3 : Nat, ((n2 + n3) = (n0 * (n1 * n1))))))))))) :=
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
