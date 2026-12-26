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
all 44
v n6
= 3 46
imp 47 6
all 48
imp 49 6
+ 4 2
= 51 46
imp 52 6
all 53
imp 54 6
s 10
+ 56 2
= 57 46
imp 58 6
all 59
imp 60 6
+ 27 2
= 62 46
imp 63 6
all 64
imp 65 6
v n5
* 67 67
* 68 4
+ 69 15
v n4
* 71 10
+ 72 2
= 70 73
* 46 46
* 75 71
s 76
+ 77 2
* 67 4
+ 79 46
= 78 80
imp 81 6
all 82
imp 83 6
s 79
+ 85 2
+ 76 46
= 86 87
imp 88 6
all 89
imp 90 6
imp 91 6
imp 84 92
imp 93 6
imp 74 94
imp 66 95
imp 61 96
imp 55 97
imp 9 98
imp 50 99
all 100
all 101
all 102
all 103
all 104
all 105
= 3 71
imp 107 6
all 108
imp 109 6
* 71 71
* 67 111
= 51 112
imp 113 6
all 114
imp 115 6
* 111 10
s 117
+ 118 2
* 4 15
+ 120 71
= 119 121
imp 122 6
all 123
imp 124 6
+ 10 2
* 67 15
= 126 127
imp 128 6
all 129
imp 130 6
imp 125 131
imp 116 132
imp 110 133
all 134
all 135
all 136
all 137
all 138
* 4 4
+ 140 2
* 111 111
* 67 142
= 141 143
imp 144 6
all 145
imp 146 6
* 142 18
s 148
+ 149 2
* 67 16
* 142 151
s 1
* 112 15
* 154 71
* 153 155
+ 156 111
+ 152 157
= 150 158
imp 159 6
all 160
imp 161 6
imp 125 162
imp 147 163
imp 116 164
all 165
all 166
all 167
all 168
all 169
s 143
+ 171 2
s 4
* 173 173
= 172 174
imp 175 6
all 176
imp 177 6
= 3 15
imp 179 6
all 180
imp 181 6
s 120
+ 183 2
+ 117 71
= 184 185
imp 186 6
all 187
imp 188 6
s 152
+ 190 2
* 153 112
+ 192 1
* 193 16
+ 157 194
+ 148 195
= 191 196
imp 197 6
all 198
imp 199 6
imp 189 200
imp 182 201
imp 178 202
imp 131 203
imp 116 204
all 205
all 206
all 207
all 208
all 209
= 33 4
imp 211 6
all 212
imp 213 6
* 140 140
* 215 18
s 216
+ 217 2
* 71 16
* 215 219
* 71 140
* 221 15
* 222 4
* 153 223
+ 224 140
+ 220 225
= 218 226
imp 227 6
all 228
imp 229 6
s 220
+ 231 2
* 153 221
+ 233 1
* 234 16
+ 225 235
+ 216 236
= 232 237
imp 238 6
all 239
imp 240 6
s 18
+ 242 2
s 153
s 244
* 245 71
+ 246 153
+ 219 247
= 243 248
imp 249 6
all 250
imp 251 6
s 219
+ 253 2
+ 18 247
= 254 255
imp 256 6
all 257
imp 258 6
imp 259 6
imp 252 260
imp 261 6
imp 241 262
imp 230 263
imp 214 264
imp 9 265
all 266
all 267
all 268
all 269
= 126 15
imp 271 6
all 272
imp 273 6
* 153 67
* 275 15
+ 275 1
* 277 16
+ 1 278
+ 276 279
s 280
+ 281 2
= 282 71
imp 283 6
all 284
imp 285 6
* 142 140
s 287
+ 288 2
* 67 18
* 142 290
* 112 10
* 292 71
* 153 293
+ 294 111
+ 291 295
= 289 296
imp 297 6
all 298
imp 299 6
s 291
+ 301 2
* 193 18
+ 295 303
+ 287 304
= 302 305
imp 306 6
all 307
imp 308 6
= 18 219
imp 309 310
imp 300 311
imp 286 312
imp 274 313
imp 110 314
all 315
all 316
all 317
all 318
all 319
imp 74 6
imp 66 321
imp 322 6
imp 323 6
imp 61 324
imp 325 6
imp 326 6
imp 55 327
imp 328 6
imp 329 6
imp 9 330
imp 331 6
imp 332 6
all 333
imp 334 6
imp 335 6
all 336
imp 337 6
imp 338 6
all 339
imp 340 6
imp 341 6
all 342
imp 343 6
imp 14 344
all 345
all 346
* 2 2
= 4 348
imp 349 6
all 350
* 10 348
= 16 352
imp 353 6
imp 182 354
imp 351 355
all 356
all 357
all 358
= 10 348
imp 360 6
all 361
+ 173 2
= 363 15
imp 364 6
all 365
imp 366 6
* 153 71
* 368 4
+ 368 1
* 370 140
+ 1 371
+ 369 372
s 373
= 33 374
imp 375 6
all 376
imp 377 6
* 71 15
= 126 379
imp 380 6
all 381
imp 382 6
* 4 348
= 16 384
imp 385 6
imp 386 6
imp 259 387
imp 388 6
imp 389 6
imp 252 390
imp 391 6
imp 392 6
imp 383 393
imp 394 6
imp 395 6
imp 378 396
imp 397 6
imp 398 6
imp 367 399
imp 400 6
imp 401 6
all 402
imp 403 6
imp 404 6
all 405
imp 406 6
imp 362 407
imp 14 408
all 409
all 410
imp 359 411
imp 347 412
imp 320 413
imp 270 414
imp 210 415
imp 170 416
imp 139 417
imp 106 418
imp 45 419"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
s 17
+ 121 1
= 122 6
imp 123 83
all 124
imp 125 83
imp 102 126
all 127
all 128
= 7 5
imp 130 83
all 131
imp 132 83
imp 133 83
all 134
= 1 0
imp 136 83
s 1
= 5 138
imp 139 83
all 140
imp 141 83
imp 137 142
all 143
imp 102 83
= 8 17
imp 146 83
all 147
imp 148 83
imp 145 149
all 150
all 151
imp 98 83
= 122 5
imp 154 83
all 155
imp 156 83
imp 153 157
imp 102 158
all 159
all 160
imp 149 98
imp 102 162
all 163
all 164
* 0 0
+ 166 1
= 167 0
imp 168 83
all 169
imp 170 83
+ 51 1
* 51 51
= 172 173
imp 174 83
all 175
imp 176 83
imp 177 83
imp 171 178
imp 179 83
= 7 17
imp 181 83
all 182
imp 183 83
imp 145 184
all 185
all 186
imp 157 83
imp 188 149
all 189
all 190
* 5 5
s 192
+ 193 1
* 6 6
= 194 195
imp 196 83
all 197
imp 198 83
all 199
+ 192 1
= 201 192
imp 202 83
all 203
imp 204 83
imp 199 83
imp 205 206
imp 207 83
all 208
= 201 17
imp 210 83
all 211
imp 212 83
= 122 195
imp 214 83
all 215
imp 216 83
imp 217 83
imp 213 218
imp 219 83
s 106
= 201 221
imp 222 83
all 223
imp 224 83
s 221
+ 226 1
= 227 195
imp 228 83
all 229
imp 230 83
imp 231 83
imp 225 232
imp 233 83
imp 234 83
all 235
imp 236 83
imp 220 237
all 238
all 239
imp 220 83
all 241
imp 242 83
all 243
= 172 17
imp 245 83
all 246
imp 247 83
= 172 106
imp 249 83
all 250
imp 251 83
v n6
= 107 253
imp 254 83
all 255
imp 256 83
= 122 253
imp 258 83
all 259
imp 260 83
= 7 253
imp 262 83
all 263
imp 264 83
v n5
* 266 266
* 267 106
+ 268 5
v n4
* 270 17
+ 271 1
= 269 272
imp 273 83
imp 265 274
imp 275 83
imp 276 83
imp 261 277
imp 278 83
imp 279 83
imp 257 280
imp 281 83
imp 282 83
imp 252 283
imp 284 83
imp 285 83
all 286
imp 287 83
imp 288 83
all 289
imp 290 83
imp 291 83
all 292
imp 293 83
imp 294 83
all 295
imp 296 83
imp 248 297
all 298
all 299
imp 300 300
= 172 6
imp 302 83
all 303
imp 304 83
all 305
* 17 17
* 307 307
* 106 308
= 201 309
imp 310 83
all 311
imp 312 83
s 309
+ 314 1
= 315 195
imp 316 83
all 317
imp 318 83
* 106 307
= 8 320
imp 321 83
all 322
imp 323 83
imp 319 324
imp 313 325
imp 248 326
imp 252 327
all 328
all 329
all 330
imp 331 331
= 172 253
imp 333 83
all 334
imp 335 83
* 253 253
* 337 270
s 338
+ 339 1
* 266 106
+ 341 253
= 340 342
imp 343 83
all 344
imp 345 83
s 341
+ 347 1
+ 338 253
= 348 349
imp 350 83
all 351
imp 352 83
imp 353 83
imp 346 354
imp 355 83
imp 273 356
imp 265 357
imp 261 358
imp 257 359
imp 252 360
imp 336 361
all 362
all 363
all 364
all 365
all 366
all 367
imp 368 368
= 172 270
imp 370 83
all 371
imp 372 83
* 270 270
* 266 374
= 107 375
imp 376 83
all 377
imp 378 83
* 374 17
s 380
+ 381 1
* 106 5
+ 383 270
= 382 384
imp 385 83
all 386
imp 387 83
* 266 5
= 25 389
imp 390 83
all 391
imp 392 83
imp 388 393
imp 379 394
imp 373 395
all 396
all 397
all 398
all 399
all 400
imp 401 401
* 106 106
+ 403 1
* 374 374
* 266 405
= 404 406
imp 407 83
all 408
imp 409 83
* 405 307
s 411
+ 412 1
* 266 192
* 405 414
s 51
* 375 5
* 417 270
* 416 418
+ 419 374
+ 415 420
= 413 421
imp 422 83
all 423
imp 424 83
imp 388 425
imp 410 426
imp 379 427
all 428
all 429
all 430
all 431
all 432
imp 433 433
s 406
+ 435 1
* 221 221
= 436 437
imp 438 83
all 439
imp 440 83
= 172 5
imp 442 83
all 443
imp 444 83
s 383
+ 446 1
+ 380 270
= 447 448
imp 449 83
all 450
imp 451 83
s 415
+ 453 1
* 416 375
+ 455 51
* 456 192
+ 420 457
+ 411 458
= 454 459
imp 460 83
all 461
imp 462 83
imp 452 463
imp 445 464
imp 441 465
imp 393 466
imp 379 467
all 468
all 469
all 470
all 471
all 472
imp 473 473
= 8 106
imp 475 83
all 476
imp 477 83
* 403 403
* 479 307
s 480
+ 481 1
* 270 192
* 479 483
* 270 403
* 485 5
* 486 106
* 416 487
+ 488 403
+ 484 489
= 482 490
imp 491 83
all 492
imp 493 83
s 484
+ 495 1
* 416 485
+ 497 51
* 498 192
+ 489 499
+ 480 500
= 496 501
imp 502 83
all 503
imp 504 83
s 307
+ 506 1
s 416
s 508
* 509 270
+ 510 416
+ 483 511
= 507 512
imp 513 83
all 514
imp 515 83
s 483
+ 517 1
+ 307 511
= 518 519
imp 520 83
all 521
imp 522 83
imp 523 83
imp 516 524
imp 525 83
imp 505 526
imp 494 527
imp 478 528
imp 252 529
all 530
all 531
all 532
all 533
imp 534 534
* 1 1
= 106 536
imp 537 83
all 538
* 17 536
= 192 540
imp 541 83
imp 445 542
imp 539 543
all 544
all 545
all 546
imp 547 547
* 416 266
* 549 5
+ 549 51
* 551 192
+ 51 552
+ 550 553
s 554
+ 555 1
= 556 270
imp 557 83
all 558
imp 559 83
* 405 403
s 561
+ 562 1
* 266 307
* 405 564
* 375 17
* 566 270
* 416 567
+ 568 374
+ 565 569
= 563 570
imp 571 83
all 572
imp 573 83
s 565
+ 575 1
* 456 307
+ 569 577
+ 561 578
= 576 579
imp 580 83
all 581
imp 582 83
= 307 483
imp 583 584
imp 574 585
imp 560 586
imp 102 587
imp 373 588
all 589
all 590
all 591
all 592
all 593
imp 594 594
* 416 106
* 596 17
+ 596 51
* 598 307
+ 51 599
+ 597 600
s 601
* 602 602
* 603 603
* 106 604
= 201 605
imp 606 83
all 607
imp 608 83
s 605
+ 610 1
= 611 195
imp 612 83
all 613
imp 614 83
imp 615 83
imp 609 616
imp 617 83
imp 618 83
all 619
* 416 5
* 621 1
+ 621 51
* 623 536
+ 51 624
+ 622 625
s 626
* 627 627
* 628 628
* 5 629
hyp
spec 243 630 631
s 270
+ 633 1
= 634 5
imp 635 83
all 636
imp 637 83
* 549 270
* 551 374
+ 51 640
+ 639 641
s 642
= 8 643
imp 644 83
all 645
imp 646 83
* 509 266
+ 648 416
+ 414 649
= 507 650
imp 651 83
all 652
imp 653 83
s 414
+ 655 1
+ 307 649
= 656 657
imp 658 83
all 659
imp 660 83
* 270 536
= 192 662
imp 663 83
imp 664 83
imp 661 665
imp 666 83
imp 667 83
imp 654 668
imp 669 83
imp 670 83
imp 393 671
imp 672 83
imp 673 83
imp 647 674
imp 675 83
imp 676 83
imp 638 677
imp 678 83
imp 679 83
all 680
imp 681 83
imp 682 83
all 683
imp 684 83
v n7
* 416 686
* 687 253
+ 687 51
* 689 337
+ 51 690
+ 688 691
s 692
= 107 693
imp 694 83
all 695
imp 696 83
= 122 693
imp 698 83
all 699
imp 700 83
= 7 693
imp 702 83
all 703
imp 704 83
* 416 253
* 706 266
+ 706 51
* 708 267
+ 51 709
+ 707 710
s 711
* 712 712
* 713 106
+ 714 5
= 715 272
imp 716 83
imp 705 717
imp 718 83
imp 719 83
imp 701 720
imp 721 83
imp 722 83
imp 697 723
imp 724 83
imp 725 83
imp 252 726
imp 727 83
imp 728 83
all 729
imp 730 83
imp 731 83
all 732
imp 733 83
imp 734 83
all 735
imp 736 83
imp 737 83
all 738
= 172 602
imp 740 83
all 741
imp 742 83
* 416 270
* 744 106
+ 744 51
* 746 403
+ 51 747
+ 745 748
s 749
= 172 750
imp 751 83
all 752
imp 753 83
v n8
* 416 755
* 756 686
+ 756 51
* 686 686
* 758 759
+ 51 760
+ 757 761
s 762
= 107 763
imp 764 83
all 765
imp 766 83
= 122 763
imp 768 83
all 769
imp 770 83
= 7 763
imp 772 83
all 773
imp 774 83
* 693 693
* 776 106
+ 777 5
= 778 272
imp 779 83
imp 775 780
imp 781 83
imp 782 83
imp 771 783
imp 784 83
imp 785 83
imp 767 786
imp 787 83
imp 788 83
imp 252 789
imp 790 83
imp 791 83
all 792
imp 793 83
imp 794 83
all 795
imp 796 83
imp 797 83
all 798
imp 799 83
imp 800 83
all 801
imp 802 83
imp 754 803
* 416 17
* 805 5
+ 805 51
* 807 192
+ 51 808
+ 806 809
s 810
mp 300 631 631
spec 299 811 812
spec 804 1 813
spec 305 810 631
mp 743 814 815
s 266
+ 817 1
= 818 5
imp 819 83
all 820
imp 821 83
= 8 712
imp 823 83
all 824
imp 825 83
* 253 5
= 25 827
imp 828 83
all 829
imp 830 83
* 253 192
* 509 253
+ 833 416
+ 832 834
= 507 835
imp 836 83
all 837
imp 838 83
s 832
+ 840 1
+ 307 834
= 841 842
imp 843 83
all 844
imp 845 83
* 266 536
= 192 847
imp 848 83
imp 849 83
imp 846 850
imp 851 83
imp 852 83
imp 839 853
imp 854 83
imp 855 83
imp 831 856
imp 857 83
imp 858 83
imp 826 859
imp 860 83
imp 861 83
imp 822 862
imp 863 83
imp 864 83
all 865
imp 866 83
imp 867 83
all 868
imp 869 83
s 253
+ 871 1
= 872 5
imp 873 83
all 874
imp 875 83
= 8 693
imp 877 83
all 878
imp 879 83
* 686 5
= 25 881
imp 882 83
all 883
imp 884 83
* 686 192
* 509 686
+ 887 416
+ 886 888
= 507 889
imp 890 83
all 891
imp 892 83
s 886
+ 894 1
+ 307 888
= 895 896
imp 897 83
all 898
imp 899 83
* 253 536
= 192 901
imp 902 83
imp 903 83
imp 900 904
imp 905 83
imp 906 83
imp 893 907
imp 908 83
imp 909 83
imp 885 910
imp 911 83
imp 912 83
imp 880 913
imp 914 83
imp 915 83
imp 876 916
imp 917 83
imp 918 83
all 919
imp 920 83
imp 921 83
all 922
imp 923 83
s 686
+ 925 1
= 926 5
imp 927 83
all 928
imp 929 83
= 8 763
imp 931 83
all 932
imp 933 83
* 755 5
= 25 935
imp 936 83
all 937
imp 938 83
* 755 192
* 509 755
+ 941 416
+ 940 942
= 507 943
imp 944 83
all 945
imp 946 83
s 940
+ 948 1
+ 307 942
= 949 950
imp 951 83
all 952
imp 953 83
* 686 536
= 192 955
imp 956 83
imp 957 83
imp 954 958
imp 959 83
imp 960 83
imp 947 961
imp 962 83
imp 963 83
imp 939 964
imp 965 83
imp 966 83
imp 934 967
imp 968 83
imp 969 83
imp 930 970
imp 971 83
imp 972 83
all 973
imp 974 83
imp 975 83
all 976
imp 977 83
s 755
+ 979 1
= 980 5
imp 981 83
all 982
imp 983 83
v n9
* 416 985
* 986 755
+ 986 51
* 755 755
* 988 989
+ 51 990
+ 987 991
s 992
= 8 993
imp 994 83
all 995
imp 996 83
* 985 5
= 25 998
imp 999 83
all 1000
imp 1001 83
* 985 192
* 509 985
+ 1004 416
+ 1003 1005
= 507 1006
imp 1007 83
all 1008
imp 1009 83
s 1003
+ 1011 1
+ 307 1005
= 1012 1013
imp 1014 83
all 1015
imp 1016 83
* 755 536
= 192 1018
imp 1019 83
imp 1020 83
imp 1017 1021
imp 1022 83
imp 1023 83
imp 1010 1024
imp 1025 83
imp 1026 83
imp 1002 1027
imp 1028 83
imp 1029 83
imp 997 1030
imp 1031 83
imp 1032 83
imp 984 1033
imp 1034 83
imp 1035 83
all 1036
imp 1037 83
imp 1038 83
all 1039
imp 1040 83
+ 266 1
* 686 776
= 1042 1043
imp 1044 83
all 1045
imp 1046 83
* 776 270
s 1048
+ 1049 1
+ 341 693
= 1050 1051
imp 1052 83
all 1053
imp 1054 83
+ 1048 693
= 348 1056
imp 1057 83
all 1058
imp 1059 83
imp 1060 83
imp 1055 1061
imp 1062 83
+ 270 1
* 686 106
= 1064 1065
imp 1066 83
all 1067
imp 1068 83
* 776 776
* 1070 374
s 1071
+ 1072 1
* 686 403
* 1070 1074
* 1043 106
* 1076 693
* 416 1077
+ 1078 776
+ 1075 1079
= 1073 1080
imp 1081 83
all 1082
imp 1083 83
s 1075
+ 1085 1
* 416 1043
+ 1087 51
* 1088 403
+ 1079 1089
+ 1071 1090
= 1086 1091
imp 1092 83
all 1093
imp 1094 83
s 374
+ 1096 1
+ 1074 888
= 1097 1098
imp 1099 83
all 1100
imp 1101 83
s 1074
+ 1103 1
+ 374 888
= 1104 1105
imp 1106 83
all 1107
imp 1108 83
imp 1109 83
imp 1102 1110
imp 1111 83
* 253 307
= 403 1113
imp 1114 83
= 1042 935
imp 1116 83
all 1117
imp 1118 83
s 267
+ 1120 1
= 1121 943
imp 1122 83
all 1123
imp 1124 83
+ 267 942
= 949 1126
imp 1127 83
all 1128
imp 1129 83
= 374 955
imp 1131 83
imp 1132 83
imp 1130 1133
imp 1134 83
imp 1135 83
imp 1125 1136
imp 1137 83
imp 1138 83
imp 1119 1139
imp 1140 83
imp 1141 83
imp 934 1142
imp 1143 83
imp 1144 83
imp 930 1145
imp 1146 83
imp 1147 83
all 1148
imp 1149 83
spec 1039 106 631
= 872 106
imp 1152 83
all 1153
imp 1154 83
imp 1115 83
imp 1109 1156
imp 1157 83
imp 1158 83
imp 1102 1159
imp 1160 83
imp 1161 83
imp 1069 1162
imp 1163 83
imp 1164 83
imp 697 1165
imp 1166 83
imp 1167 83
imp 1155 1168
imp 1169 83
spec 1148 17 631
imp 257 83
= 1064 5
imp 1173 83
all 1174
imp 1175 83
imp 1176 83
= 7 270
imp 1178 83
all 1179
imp 1180 83
imp 1177 1181
spec 186 17 631
spec 1182 266 1183
+ 693 1
= 1185 693
imp 1186 83
all 1187
imp 1188 83
= 172 693
imp 1190 83
all 1191
imp 1192 83
= 172 763
imp 1194 83
all 1195
imp 1196 83
* 756 5
* 758 192
+ 51 1199
+ 1198 1200
s 1201
+ 1202 1
= 1203 763
imp 1204 83
all 1205
imp 1206 83
* 763 763
* 1208 1208
* 1209 267
s 1210
+ 1211 1
* 755 374
* 1209 1213
* 755 1208
* 1215 270
* 1216 763
* 416 1217
+ 1218 1208
+ 1214 1219
= 1212 1220
imp 1221 83
all 1222
imp 1223 83
s 1214
+ 1225 1
* 416 1215
+ 1227 51
* 1228 374
+ 1219 1229
+ 1210 1230
= 1226 1231
imp 1232 83
all 1233
imp 1234 83
= 374 1074
imp 1235 1236
imp 1224 1237
imp 1207 1238
imp 1176 1239
imp 1197 1240
= 172 993
imp 1242 83
all 1243
imp 1244 83
* 986 5
* 988 192
+ 51 1247
+ 1246 1248
s 1249
+ 1250 1
= 1251 993
imp 1252 83
all 1253
imp 1254 83
* 993 993
* 1256 1256
* 1257 337
s 1258
+ 1259 1
* 985 307
* 1257 1261
* 985 1256
* 1263 17
* 1264 993
* 416 1265
+ 1266 1256
+ 1262 1267
= 1260 1268
imp 1269 83
all 1270
imp 1271 83
s 1262
+ 1273 1
* 416 1263
+ 1275 51
* 1276 307
+ 1267 1277
+ 1258 1278
= 1274 1279
imp 1280 83
all 1281
imp 1282 83
= 267 940
imp 1283 1284
imp 1272 1285
imp 1255 1286
imp 102 1287
imp 1245 1288
all 1289
v n10
* 416 1291
* 1292 985
+ 1292 51
* 985 985
* 1294 1295
+ 51 1296
+ 1293 1297
s 1298
= 172 1299
imp 1300 83
all 1301
imp 1302 83
* 1292 5
* 1294 192
+ 51 1305
+ 1304 1306
s 1307
+ 1308 1
= 1309 1299
imp 1310 83
all 1311
imp 1312 83
* 1299 1299
* 1314 1314
* 1315 403
s 1316
+ 1317 1
* 1291 307
* 1315 1319
* 1291 1314
* 1321 17
* 1322 1299
* 416 1323
+ 1324 1314
+ 1320 1325
= 1318 1326
imp 1327 83
all 1328
imp 1329 83
s 1320
+ 1331 1
* 416 1321
+ 1333 51
* 1334 307
+ 1325 1335
+ 1316 1336
= 1332 1337
imp 1338 83
all 1339
imp 1340 83
= 307 1003
imp 1341 1342
imp 1330 1343
imp 1313 1344
imp 102 1345
imp 1303 1346
all 1347
all 1348
v n11
* 416 1350
* 1351 5
+ 1351 51
* 1353 192
+ 51 1354
+ 1352 1355
s 1356
+ 1357 1
= 1358 270
imp 1359 83
all 1360
imp 1361 83
* 1350 307
* 405 1363
* 1350 374
* 1365 17
* 1366 270
* 416 1367
+ 1368 374
+ 1364 1369
= 563 1370
imp 1371 83
all 1372
imp 1373 83
s 1364
+ 1375 1
* 416 1365
+ 1377 51
* 1378 307
+ 1369 1379
+ 561 1380
= 1376 1381
imp 1382 83
all 1383
imp 1384 83
* 1291 192
= 307 1386
imp 1385 1387
imp 1374 1388
imp 1362 1389
imp 102 1390
imp 373 1391
all 1392
all 1393
all 1394
mp 594 631 631
spec 593 253 1396
spec 1395 712 1397
spec 1349 106 1398
spec 1290 17 1399
spec 1241 266 1400
spec 305 711 631
mp 1193 1401 1402
mp 257 1403 631
spec 86 712 631
mp 1189 1404 1405
mp 1084 1406 631
mp 1095 1407 631
mp 1114 631 1408
intro 1409
mp 1172 1184 1410
mp 1155 631 1411
mp 697 631 631
mp 1069 631 631
mp 1102 631 631
mp 1109 631 631
mp 1115 1416 631
intro 1417
mp 1158 1415 1418
intro 1419
mp 1161 1414 1420
intro 1421
mp 1164 1413 1422
intro 1423
mp 1167 1412 1424
intro 1425
mp 1170 1171 1426
intro 1427
mp 1150 1151 1428
intro 1429
intro 1430
= 686 536
imp 1432 83
all 1433
= 755 536
imp 1435 83
all 1436
imp 445 1132
imp 1437 1438
= 985 536
imp 1440 83
all 1441
imp 445 1020
imp 1442 1443
all 1444
mp 547 631 631
spec 546 253 1446
spec 1445 106 1447
spec 1439 17 1448
mp 1434 1449 631
mp 252 1450 631
mp 1115 1431 1451
intro 1452
intro 1416
intro 1454
mp 1111 631 1455
intro 1456
dne 1457
mp 1109 1453 1458
intro 1459
intro 1415
intro 1461
mp 1111 631 1462
intro 1463
dne 1464
mp 1102 1460 1465
intro 1466
* 1209 940
* 1215 5
* 1469 763
* 416 1470
+ 1471 1208
+ 1468 1472
= 1212 1473
imp 1474 83
all 1475
imp 1476 83
s 1468
+ 1478 1
* 1228 192
+ 1472 1480
+ 1210 1481
= 1479 1482
imp 1483 83
all 1484
imp 1485 83
imp 1130 83
imp 1125 1487
imp 1488 83
imp 1486 1489
imp 1477 1490
imp 934 1491
imp 1197 1492
* 1257 307
s 1494
+ 1495 1
* 1257 1003
* 1263 5
* 1498 993
* 416 1499
+ 1500 1256
+ 1497 1501
= 1496 1502
imp 1503 83
all 1504
imp 1505 83
s 1497
+ 1507 1
* 1276 192
+ 1501 1509
+ 1494 1510
= 1508 1511
imp 1512 83
all 1513
imp 1514 83
imp 1017 83
imp 1010 1516
imp 1517 83
imp 1515 1518
imp 1506 1519
imp 997 1520
imp 1245 1521
all 1522
* 479 1386
* 1291 403
* 1525 5
* 1526 106
* 416 1527
+ 1528 403
+ 1524 1529
= 482 1530
imp 1531 83
all 1532
imp 1533 83
s 1524
+ 1535 1
* 416 1525
+ 1537 51
* 1538 192
+ 1529 1539
+ 480 1540
= 1536 1541
imp 1542 83
all 1543
imp 1544 83
* 509 1291
+ 1546 416
+ 1386 1547
= 507 1548
imp 1549 83
all 1550
imp 1551 83
s 1386
+ 1553 1
+ 307 1547
= 1554 1555
imp 1556 83
all 1557
imp 1558 83
imp 1559 83
imp 1552 1560
imp 1561 83
imp 1545 1562
imp 1534 1563
imp 478 1564
imp 252 1565
all 1566
all 1567
mp 534 631 631
spec 533 253 1569
spec 1568 712 1570
spec 1523 106 1571
spec 1493 17 1572
mp 1193 1573 1402
mp 697 1574 631
mp 1084 1575 631
mp 1095 1576 631
mp 1112 1467 1577
intro 1578
* 686 1070
s 1580
+ 1581 1
* 817 817
= 1582 1583
imp 1584 83
all 1585
imp 1586 83
+ 253 1
= 1588 1215
imp 1589 83
all 1590
imp 1591 83
* 755 1209
s 1593
+ 1594 1
* 871 871
= 1595 1596
imp 1597 83
all 1598
imp 1599 83
s 827
+ 1601 1
* 1208 266
+ 1603 763
= 1602 1604
imp 1605 83
all 1606
imp 1607 83
imp 1608 1486
imp 445 1609
imp 1600 1610
imp 1119 1611
imp 1592 1612
+ 686 1
= 1614 1263
imp 1615 83
all 1616
imp 1617 83
* 985 1257
s 1619
+ 1620 1
* 925 925
= 1621 1622
imp 1623 83
all 1624
imp 1625 83
s 881
+ 1627 1
* 1256 17
+ 1629 993
= 1628 1630
imp 1631 83
all 1632
imp 1633 83
imp 1634 1515
imp 445 1635
imp 1626 1636
imp 1002 1637
imp 1618 1638
all 1639
= 107 1321
imp 1641 83
all 1642
imp 1643 83
* 1291 5
= 25 1645
imp 1646 83
all 1647
imp 1648 83
* 1291 1315
s 1650
+ 1651 1
= 1652 437
imp 1653 83
all 1654
imp 1655 83
* 1314 17
+ 1657 1299
= 447 1658
imp 1659 83
all 1660
imp 1661 83
* 1315 1386
s 1663
+ 1664 1
* 1315 307
* 1321 5
* 1667 1299
* 416 1668
+ 1669 1314
* 1334 192
+ 1670 1671
+ 1666 1672
= 1665 1673
imp 1674 83
all 1675
imp 1676 83
imp 1662 1677
imp 445 1678
imp 1656 1679
imp 1649 1680
imp 1644 1681
all 1682
all 1683
= 107 1365
imp 1685 83
all 1686
imp 1687 83
* 1350 5
= 25 1689
imp 1690 83
all 1691
imp 1692 83
* 1350 405
s 1694
+ 1695 1
= 1696 437
imp 1697 83
all 1698
imp 1699 83
* 1350 192
* 405 1701
s 1702
+ 1703 1
* 1365 5
* 1705 270
* 416 1706
+ 1707 374
* 1378 192
+ 1708 1709
+ 411 1710
= 1704 1711
imp 1712 83
all 1713
imp 1714 83
imp 452 1715
imp 445 1716
imp 1700 1717
imp 1693 1718
imp 1688 1719
all 1720
all 1721
all 1722
mp 473 631 631
spec 472 253 1724
spec 1723 712 1725
spec 1684 270 1726
spec 1640 106 1727
spec 1613 17 1728
mp 1047 1729 631
mp 1069 1730 631
mp 1587 1731 631
mp 252 1732 631
mp 1060 1733 631
mp 1095 1579 1734
intro 1735
+ 267 1
= 1737 1580
imp 1738 83
all 1739
imp 1740 83
+ 337 1
= 1742 1593
imp 1743 83
all 1744
imp 1745 83
s 1603
+ 1747 1
+ 827 763
= 1748 1749
imp 1750 83
all 1751
imp 1752 83
imp 1753 1477
imp 1746 1754
imp 1592 1755
+ 759 1
= 1757 1619
imp 1758 83
all 1759
imp 1760 83
s 1629
+ 1762 1
+ 881 993
= 1763 1764
imp 1765 83
all 1766
imp 1767 83
imp 1768 1506
imp 1761 1769
imp 1618 1770
all 1771
= 404 1650
imp 1773 83
all 1774
imp 1775 83
s 1657
+ 1777 1
+ 383 1299
= 1778 1779
imp 1780 83
all 1781
imp 1782 83
s 1666
+ 1784 1
+ 1663 1670
= 1785 1786
imp 1787 83
all 1788
imp 1789 83
imp 1783 1790
imp 1776 1791
imp 1644 1792
all 1793
all 1794
= 404 1694
imp 1796 83
all 1797
imp 1798 83
+ 1702 1708
= 413 1800
imp 1801 83
all 1802
imp 1803 83
imp 388 1804
imp 1799 1805
imp 1688 1806
all 1807
all 1808
all 1809
mp 433 631 631
spec 432 253 1811
spec 1810 712 1812
spec 1795 270 1813
spec 1772 106 1814
spec 1756 17 1815
mp 1047 1816 631
mp 1741 1817 631
mp 1055 1818 631
mp 1084 1736 1819
intro 1820
imp 1753 1119
imp 1592 1822
imp 1197 1823
imp 1768 1002
imp 1618 1825
imp 1245 1826
all 1827
imp 1783 1649
imp 1644 1829
imp 1303 1830
all 1831
all 1832
imp 388 1693
imp 1688 1834
imp 373 1835
all 1836
all 1837
all 1838
mp 401 631 631
spec 400 253 1840
spec 1839 712 1841
spec 1833 270 1842
spec 1828 106 1843
spec 1824 17 1844
mp 1193 1845 1402
mp 1047 1846 631
mp 1055 1847 631
mp 1069 1821 1848
intro 1849
mp 1060 631 631
intro 1851
intro 1852
mp 1062 631 1853
intro 1854
dne 1855
mp 1060 1850 1856
intro 1857
mp 1055 631 631
intro 1859
intro 1860
mp 1062 631 1861
intro 1862
dne 1863
mp 1055 1858 1864
intro 1865
= 1064 763
imp 1867 83
all 1868
imp 1869 83
+ 221 1
= 1871 763
imp 1872 83
all 1873
imp 1874 83
+ 1048 17
+ 341 1
= 1876 1877
* 253 270
+ 1879 763
= 1748 1880
imp 1881 83
all 1882
imp 1883 83
s 1879
+ 1885 1
= 1886 1604
imp 1887 83
all 1888
imp 1889 83
imp 1890 83
imp 1884 1891
imp 1892 83
imp 1878 1893
imp 775 1894
imp 1875 1895
imp 1870 1896
imp 373 1897
imp 1197 1898
= 172 266
imp 1900 83
all 1901
imp 1902 83
= 1042 993
imp 1904 83
all 1905
imp 1906 83
= 122 993
imp 1908 83
all 1909
imp 1910 83
= 7 993
imp 1912 83
all 1913
imp 1914 83
+ 1603 5
+ 1879 1
= 1916 1917
* 1256 253
s 1919
+ 1920 1
* 686 266
+ 1922 993
= 1921 1923
imp 1924 83
all 1925
imp 1926 83
s 1922
+ 1928 1
+ 1919 993
= 1929 1930
imp 1931 83
all 1932
imp 1933 83
imp 1934 83
imp 1927 1935
imp 1936 83
imp 1918 1937
imp 1915 1938
imp 1911 1939
imp 1907 1940
imp 1903 1941
imp 1245 1942
all 1943
= 107 1299
imp 1945 83
all 1946
imp 1947 83
= 122 1299
imp 1949 83
all 1950
imp 1951 83
= 7 1299
imp 1953 83
all 1954
imp 1955 83
+ 1919 5
* 686 17
+ 1958 1
= 1957 1959
* 1314 686
s 1961
+ 1962 1
* 755 106
+ 1964 1299
= 1963 1965
imp 1966 83
all 1967
imp 1968 83
s 1964
+ 1970 1
+ 1961 1299
= 1971 1972
imp 1973 83
all 1974
imp 1975 83
imp 1976 83
imp 1969 1977
imp 1978 83
imp 1960 1979
imp 1956 1980
imp 1952 1981
imp 1948 1982
imp 252 1983
imp 1303 1984
all 1985
all 1986
* 1351 1291
* 1291 1291
* 1353 1989
+ 51 1990
+ 1988 1991
s 1992
= 172 1993
imp 1994 83
all 1995
imp 1996 83
= 107 1993
imp 1998 83
all 1999
imp 2000 83
= 122 1993
imp 2002 83
all 2003
imp 2004 83
= 7 1993
imp 2006 83
all 2007
imp 2008 83
* 1314 106
+ 2010 5
* 755 17
+ 2012 1
= 2011 2013
* 1993 1993
* 2015 270
s 2016
+ 2017 1
* 985 106
+ 2019 1993
= 2018 2020
imp 2021 83
all 2022
imp 2023 83
s 2019
+ 2025 1
+ 2016 1993
= 2026 2027
imp 2028 83
all 2029
imp 2030 83
imp 2031 83
imp 2024 2032
imp 2033 83
imp 2014 2034
imp 2009 2035
imp 2005 2036
imp 2001 2037
imp 252 2038
imp 1997 2039
all 2040
all 2041
all 2042
v n12
* 416 2044
* 2045 1350
+ 2045 51
* 1350 1350
* 2047 2048
+ 51 2049
+ 2046 2050
s 2051
= 172 2052
imp 2053 83
all 2054
imp 2055 83
= 107 2052
imp 2057 83
all 2058
imp 2059 83
= 122 2052
imp 2061 83
all 2062
imp 2063 83
= 7 2052
imp 2065 83
all 2066
imp 2067 83
* 2015 106
+ 2069 5
= 2070 272
* 2052 2052
* 2072 270
s 2073
+ 2074 1
+ 341 2052
= 2075 2076
imp 2077 83
all 2078
imp 2079 83
+ 2073 2052
= 348 2081
imp 2082 83
all 2083
imp 2084 83
imp 2085 83
imp 2080 2086
imp 2087 83
imp 2071 2088
imp 2068 2089
imp 2064 2090
imp 2060 2091
imp 252 2092
imp 2056 2093
all 2094
all 2095
all 2096
all 2097
mp 368 631 631
spec 367 712 2099
spec 2098 270 2100
spec 2043 106 2101
spec 1987 17 2102
spec 1944 5 2103
spec 1899 1 2104
mp 1193 2105 1402
mp 252 2106 631
mp 697 2107 631
mp 701 2108 631
mp 705 2109 631
mp 716 2110 631
mp 1063 1866 2111
intro 2112
= 172 686
imp 2114 83
all 2115
imp 2116 83
= 172 755
imp 2118 83
all 2119
imp 2120 83
= 201 1593
imp 2122 83
all 2123
imp 2124 83
= 1595 195
imp 2126 83
all 2127
imp 2128 83
= 8 1215
imp 2130 83
all 2131
imp 2132 83
imp 2129 2133
imp 2125 2134
imp 1197 2135
imp 2121 2136
= 172 985
imp 2138 83
all 2139
imp 2140 83
* 985 308
= 201 2142
imp 2143 83
all 2144
imp 2145 83
s 2142
+ 2147 1
= 2148 195
imp 2149 83
all 2150
imp 2151 83
= 8 1261
imp 2153 83
all 2154
imp 2155 83
imp 2152 2156
imp 2146 2157
imp 248 2158
imp 2141 2159
all 2160
mp 331 631 631
spec 330 253 2162
spec 2161 712 2163
spec 2137 270 2164
mp 2117 2165 631
mp 1193 2166 1402
mp 1741 2167 631
mp 1587 2168 631
mp 1047 2113 2169
intro 2170
mp 716 631 631
intro 2172
intro 2173
mp 718 631 2174
intro 2175
dne 2176
mp 716 2171 2177
intro 2178
mp 705 631 631
intro 2180
intro 2181
mp 718 631 2182
intro 2183
dne 2184
mp 705 2179 2185
intro 2186
mp 719 631 631
intro 2188
intro 2189
mp 721 631 2190
intro 2191
dne 2192
mp 719 2187 2193
intro 2194
mp 701 631 631
intro 2196
intro 2197
mp 721 631 2198
intro 2199
dne 2200
mp 701 2195 2201
intro 2202
mp 722 631 631
intro 2204
intro 2205
mp 724 631 2206
intro 2207
dne 2208
mp 722 2203 2209
intro 2210
intro 1413
intro 2212
mp 724 631 2213
intro 2214
dne 2215
mp 697 2211 2216
intro 2217
mp 725 631 631
intro 2219
intro 2220
mp 727 631 2221
intro 2222
dne 2223
mp 725 2218 2224
intro 2225
mp 252 631 631
intro 2227
intro 2228
mp 727 631 2229
intro 2230
dne 2231
mp 252 2226 2232
intro 2233
mp 728 2234 631
mp 1041 631 2235
intro 2236
gen 2237
mp 730 631 2238
intro 2239
dne 2240
mp 978 631 2241
intro 2242
gen 2243
mp 733 631 2244
intro 2245
dne 2246
mp 924 631 2247
intro 2248
gen 2249
mp 736 631 2250
intro 2251
dne 2252
mp 870 631 2253
intro 2254
gen 2255
mp 739 816 2256
intro 2257
dne 2258
intro 2259
mp 615 631 631
intro 2261
intro 2262
mp 617 631 2263
intro 2264
dne 2265
mp 615 2260 2266
intro 2267
mp 609 631 631
intro 2269
intro 2270
mp 617 631 2271
intro 2272
dne 2273
mp 609 2268 2274
intro 2275
mp 618 2276 631
mp 685 631 2277
intro 2278
gen 2279
mp 620 632 2280
intro 2281
dne 2282
intro 2283
intro 2284
gen 2285
gen 2286
intro 2287
intro 2288
intro 2289
intro 2290
intro 2291
intro 2292
intro 2293
intro 2294
intro 2295
intro 2296
intro 631
mp 595 2297 2298
intro 2299
mp 548 2300 2298
intro 2301
mp 535 2302 2298
intro 2303
mp 474 2304 2298
intro 2305
mp 434 2306 2298
intro 2307
mp 402 2308 2298
intro 2309
mp 369 2310 2298
intro 2311
mp 332 2312 2298
intro 2313
imp 91 305
spec 128 0 631
spec 2315 1 2316
spec 91 1 631
mp 91 2317 2318
gen 2319
mp 306 2314 2320
intro 2321
mp 301 2322 2298
intro 2323
= 201 121
imp 2325 83
all 2326
imp 2327 83
s 121
+ 2329 1
= 2330 195
imp 2331 83
all 2332
imp 2333 83
imp 2334 83
imp 2328 2335
imp 2336 83
imp 2337 83
all 2338
imp 2339 83
imp 243 2340
all 2341
= 201 0
imp 2343 83
all 2344
imp 2345 83
= 172 195
imp 2347 83
all 2348
imp 2349 83
imp 2350 83
imp 2346 2351
imp 2352 83
imp 2353 83
all 2354
imp 2355 83
ind 243
spec 2354 0 631
mp 180 2358 631
intro 2359
mp 2356 2357 2360
= 201 106
imp 2362 83
all 2363
imp 2364 83
= 1871 195
imp 2366 83
all 2367
imp 2368 83
imp 2369 83
imp 2365 2370
imp 2371 83
= 201 633
imp 2373 83
all 2374
imp 2375 83
s 633
+ 2377 1
= 2378 195
imp 2379 83
all 2380
imp 2381 83
imp 2382 83
imp 2376 2383
imp 2384 83
imp 2385 83
all 2386
imp 2387 83
imp 2372 2388
spec 239 5 631
spec 2389 1 2390
mp 220 2391 631
mp 237 631 2392
intro 2393
gen 2394
mp 242 631 2395
intro 2396
dne 2397
intro 2398
gen 2399
mp 2342 2361 2400
mp 244 2324 2401
intro 2402
+ 195 1
= 2404 121
imp 2405 83
all 2406
imp 2407 83
s 6
* 2409 2409
= 2330 2410
imp 2411 83
all 2412
imp 2413 83
imp 2414 83
imp 2408 2415
imp 2416 83
spec 235 138 631
* 121 121
+ 2419 1
= 2420 5
imp 2421 83
all 2422
imp 2423 83
* 2329 2329
= 7 2425
imp 2426 83
all 2427
imp 2428 83
imp 2429 83
imp 2424 2430
imp 2431 83
* 138 138
= 8 2419
imp 2434 83
all 2435
imp 2436 83
= 195 1
imp 2437 2438
imp 2424 2439
spec 164 2433 631
spec 2440 6 2441
= 227 5
imp 2443 83
all 2444
imp 2445 83
imp 2446 83
= 8 221
imp 2448 83
all 2449
imp 2450 83
imp 2447 2451
spec 190 6 631
spec 2452 2433 2453
mp 2335 2454 631
mp 2408 2442 2455
mp 217 631 631
intro 2457
intro 2458
mp 219 631 2459
intro 2460
dne 2461
mp 217 2456 2462
spec 208 138 631
subst 2432 2433 6 2463 2464
mp 2417 2418 2465
intro 2466
mp 237 631 2467
intro 2468
spec 235 1 631
= 25 121
imp 2471 83
all 2472
imp 2473 83
+ 307 1
= 2475 106
imp 2476 83
all 2477
imp 2478 83
= 2475 5
imp 2480 83
all 2481
imp 2482 83
imp 115 2483
imp 2479 2484
= 404 17
imp 2486 83
all 2487
imp 2488 83
= 404 5
imp 2490 83
all 2491
imp 2492 83
imp 102 2493
imp 2489 2494
all 2495
spec 119 536 631
spec 2496 5 2497
spec 2485 6 2498
mp 213 631 631
intro 2500
intro 2501
mp 219 631 2502
intro 2503
dne 2504
mp 213 2499 2505
spec 96 5 631
mp 2474 2506 2507
mp 2328 631 2508
mp 2334 2509 631
intro 2510
mp 2337 2470 2511
intro 2512
mp 237 631 2513
intro 2514
mp 2335 2469 2515
intro 2516
dne 2517
intro 2518
gen 2519
gen 2520
mp 240 2403 2521
intro 2522
spec 86 536 631
mp 205 631 2524
spec 199 1 631
mp 199 2525 2526
intro 2527
gen 2528
mp 209 2523 2529
intro 2530
s 536
+ 1 1
+ 2532 2533
= 2534 2433
spec 197 2533 631
+ 5 5
+ 193 2537
= 2538 1
+ 1 536
+ 1 2540
+ 51 2541
= 1 195
* 172 172
+ 51 5
* 2545 2545
= 2546 1
+ 172 2540
+ 2545 1
+ 51 8
= 2549 2550
all 2551
spec 23 51 631
spec 2552 1 2553
spec 2551 2540 2554
* 51 172
* 1 172
+ 2556 2557
* 51 2545
* 5 2545
+ 2559 2560
= 2561 1
+ 172 2557
+ 2545 2560
= 2564 2549
= 2560 1
+ 52 536
* 5 51
+ 2568 192
+ 1 192
= 2569 2570
spec 53 1 631
refl 2567
law 2573
subst 2571 52 1 2572 2574
* 5 172
+ 2568 59
= 2576 2577
spec 74 1 631
spec 73 51 2579
spec 2578 1 2580
subst 2566 2567 2540 2575 2581
refl 2563
law 2583
subst 2565 2557 2540 2582 2584
+ 1 2560
= 2561 2586
= 2559 1
+ 173 55
* 51 5
+ 173 2590
= 2591 1
+ 51 55
+ 51 2590
= 2594 172
spec 56 1 631
refl 2593
law 2597
subst 2595 55 1 2596 2598
+ 1 2590
= 2591 2600
spec 56 51 631
refl 2589
law 2603
subst 2601 173 51 2602 2604
subst 2592 2593 172 2599 2605
= 2556 2589
* 51 8
+ 2590 55
= 2608 2609
all 2610
spec 74 51 631
spec 2611 51 2612
spec 2607 1 2613
subst 2588 2589 172 2606 2614
refl 2558
law 2616
subst 2587 2556 172 2615 2617
subst 2562 2563 2548 2585 2618
* 2545 1
+ 55 59
= 2620 2621
all 2622
spec 80 51 631
spec 2623 1 2624
spec 2622 172 2625
subst 2547 2558 2548 2619 2626
subst 2547 2548 2542 2555 2627
* 172 138
* 2545 6
= 2630 2620
= 6 1
+ 1 51
spec 15 1 631
spec 14 51 2634
+ 5 51
= 1 2636
= 2636 1
+ 1 0
s 2639
+ 5 0
s 2641
= 2642 138
add0 1
law 2644
refl 2640
law 2646
subst 2643 2639 1 2645 2647
addS 1 0
law 2649
subst 2638 2640 138 2648 2650
refl 2633
law 2652
subst 2637 2633 138 2651 2653
subst 2632 2633 172 2635 2654
refl 2629
law 2656
subst 2631 138 172 2655 2657
* 1 6
= 195 2659
refl 2433
law 2661
subst 2660 138 172 2655 2662
subst 2438 2629 2544 2658 2663
subst 2438 2544 2542 2628 2664
subst 2543 2433 2542 2665 2662
+ 51 536
+ 2667 2533
+ 51 192
+ 2669 2537
= 2670 1
+ 536 2533
+ 51 2672
+ 192 2537
+ 51 2674
= 2675 172
= 2674 1
+ 536 1
+ 1 2678
+ 192 5
+ 5 2680
= 2681 8
= 201 2570
spec 15 536 631
spec 2683 1 2684
refl 2679
law 2686
subst 2682 2678 2540 2685 2687
+ 192 8
+ 5 201
= 2689 2690
+ 307 8
+ 5 2475
= 2692 2693
all 2694
spec 34 536 631
spec 2695 1 2696
spec 2691 1 2697
subst 2677 2679 2541 2688 2698
refl 2673
law 2700
subst 2676 2672 2541 2699 2701
+ 2669 1
+ 51 201
= 2703 2704
spec 2552 536 2553
spec 2705 2533 2706
subst 2671 2673 2542 2702 2707
+ 1 2537
= 2538 2709
= 193 1
+ 536 51
spec 2683 51 2684
+ 192 51
= 1 2714
= 2714 1
+ 536 0
s 2717
+ 192 0
s 2719
= 2720 138
add0 536
law 2722
refl 2718
law 2724
subst 2721 2717 536 2723 2725
addS 536 0
law 2727
subst 2716 2718 2532 2726 2728
refl 2712
law 2730
subst 2715 2712 2532 2729 2731
subst 2711 2712 2667 2713 2732
refl 2534
law 2734
subst 2710 2532 2667 2733 2735
subst 2539 2668 2542 2708 2736
subst 2539 2542 2433 2666 2737
mp 2535 2536 2738
intro 2739
gen 2740
mp 200 2531 2741
intro 2742
imp 149 83
spec 186 1 631
spec 185 5 2745
mp 2744 2746 631
mp 157 631 2747
intro 2748
dne 2749
intro 2750
gen 2751
gen 2752
mp 191 2743 2753
intro 2754
= 1 5
imp 2756 83
spec 160 1 631
spec 159 5 2758
imp 115 83
imp 2760 478
spec 151 5 631
spec 2761 1 2762
mp 145 2763 631
mp 149 2759 2764
= 17 1
imp 2766 115
spec 104 5 631
spec 2767 1 2768
refl 1
law 2770
subst 2756 1 5 631 2771
mp 98 2769 2772
mp 102 631 2773
intro 2774
mp 2757 2765 2775
intro 2776
gen 2777
gen 2778
mp 187 2755 2779
intro 2780
+ 166 0
= 2782 0
spec 169 0 631
= 2782 1
+ 0 0
add0 0
law 2787
= 2782 2639
mul0 0
law 2790
refl 2782
law 2792
subst 2789 166 0 2791 2793
subst 2785 2786 0 2788 2794
mp 2783 2784 2795
intro 2796
mp 171 631 2797
+ 51 0
= 2799 173
spec 175 0 631
= 2799 1
= 1 173
refl 173
law 2804
subst 2803 173 51 2602 2805
add0 51
law 2807
subst 2802 51 173 2806 2808
mp 2800 2801 2809
intro 2810
mp 177 2798 2811
intro 2812
mp 180 2781 2813
intro 2814
= 122 17
imp 2816 83
all 2817
imp 2818 83
spec 134 5 631
= 1871 17
imp 2821 83
all 2822
imp 2823 83
= 1871 5
imp 2825 83
all 2826
imp 2827 83
imp 102 2828
imp 2824 2829
= 634 17
imp 2831 83
all 2832
imp 2833 83
imp 102 638
imp 2834 2835
all 2836
spec 119 6 631
spec 2837 1 2838
spec 2830 5 2839
imp 2766 83
imp 2841 2828
imp 115 2842
spec 160 5 631
spec 2843 1 2844
mp 102 2845 631
mp 153 2846 631
mp 157 2840 2847
mp 149 2848 631
mp 2819 2820 2849
intro 2850
dne 2851
intro 2852
intro 2853
gen 2854
gen 2855
mp 165 2815 2856
intro 2857
spec 143 1 631
mp 137 2859 631
= 634 106
imp 2861 83
all 2862
imp 2863 83
spec 2862 1 631
+ 633 5
= 2866 1
+ 106 5
= 1 106
+ 270 17
= 1 2870
refl 2868
law 2872
subst 2871 2868 17 631 2873
refl 17
law 2875
subst 2869 17 2868 2874 2876
= 2866 1064
= 1 17
refl 5
law 2880
subst 2879 5 138 631 2881
+ 1 106
+ 51 2883
+ 106 138
+ 270 6
= 1 2886
= 2886 1
+ 106 172
+ 270 2545
= 2890 1
+ 51 107
+ 270 5
+ 51 2893
= 2894 172
+ 1 270
= 1064 2896
spec 15 106 631
spec 2897 1 2898
refl 2892
law 2900
subst 2895 107 2883 2899 2901
+ 270 172
+ 51 1064
= 2903 2904
+ 266 8
+ 5 1042
= 2906 2907
all 2908
spec 34 106 631
spec 2909 51 2910
spec 2905 1 2911
subst 2891 2892 2884 2902 2912
= 2886 1064
refl 2885
law 2915
subst 2914 138 172 2655 2916
subst 2888 2889 2884 2913 2917
subst 2887 2885 2884 2918 2916
+ 51 106
+ 2920 1
+ 51 270
+ 2922 5
= 2923 1
+ 2922 1
= 2925 2904
spec 2552 106 2553
spec 2926 1 2927
subst 2924 2892 2884 2902 2928
= 2866 13
= 633 1
+ 106 51
spec 2897 51 2898
+ 270 51
= 1 2934
= 2934 1
+ 106 0
s 2937
+ 270 0
s 2939
= 2940 138
add0 106
law 2942
refl 2938
law 2944
subst 2941 2937 106 2943 2945
addS 106 0
law 2947
subst 2936 2938 221 2946 2948
refl 2932
law 2950
subst 2935 2932 221 2949 2951
subst 2931 2932 2920 2933 2952
refl 1871
law 2954
subst 2930 221 2920 2953 2955
subst 2867 2921 2884 2929 2956
subst 2867 2884 2885 2919 2957
subst 2878 138 5 2882 2958
subst 2867 2868 17 2877 2959
mp 2821 2865 2960
intro 2961
mp 2864 631 2962
intro 2963
gen 2964
mp 141 2860 2965
intro 2966
dne 2967
mp 2824 631 2968
intro 2969
= 106 1
= 106 107
subst 2756 1 0 631 2771
= 1 2937
+ 17 0
add0 17
law 2976
refl 2975
law 2978
subst 2974 2975 17 2977 2979
subst 2972 0 1 2973 2980
subst 2971 25 5 631 2981
mp 37 631 2982
intro 2983
dne 2984
mp 2824 631 2985
intro 2986
mp 137 2970 2987
intro 2988
dne 2989
mp 2824 631 2990
intro 2991
gen 2992
mp 101 631 2993
intro 2994
dne 2995
intro 2996
intro 2997
gen 2998
gen 2999
mp 161 2858 3000
intro 3001
= 8 121
imp 3003 83
all 3004
imp 3005 83
imp 188 3006
all 3007
imp 151 3008
all 3009
imp 91 83
= 8 0
imp 3012 83
all 3013
imp 3014 83
imp 3011 3015
all 3016
ind 151
mp 91 631 2318
intro 3019
dne 3020
intro 3021
gen 3022
mp 3017 3018 3023
= 25 221
imp 3025 83
all 3026
imp 3027 83
= 8 633
imp 3029 83
all 3030
imp 3031 83
spec 128 1 631
spec 127 17 3033
= 8 270
imp 3035 83
all 3036
imp 3037 83
imp 1177 3038
spec 3039 1 631
= 634 6
imp 3041 83
all 3042
imp 3043 83
imp 1176 3044
spec 128 17 631
spec 3045 1 3046
mp 115 3047 631
subst 638 138 5 2882 3048
mp 2824 631 3049
intro 3050
mp 2760 3040 3051
mp 478 3034 3052
subst 3032 138 5 2882 3053
mp 3028 631 3054
intro 3055
gen 3056
mp 141 2860 3057
intro 3058
dne 3059
mp 3006 631 3060
intro 3061
spec 91 6 631
subst 2451 0 1 2973 3063
mp 3006 631 3064
intro 3065
mp 137 3062 3066
intro 3067
dne 3068
intro 3069
gen 3070
intro 3071
gen 3072
mp 3010 3024 3073
mp 152 3002 3074
intro 3075
= 138 0
imp 3077 83
= 6 138
imp 3079 83
all 3080
imp 3081 83
imp 3078 3082
imp 143 3083
all 3084
= 0 0
imp 3086 83
= 0 138
imp 3088 83
all 3089
imp 3090 83
imp 3087 3091
ind 143
refl 0
law 3094
mp 3086 631 3095
intro 3096
dne 3097
intro 3098
mp 3092 3093 3099
= 138 138
spec 3080 1 631
refl 138
law 3103
mp 3101 3102 3104
intro 3105
intro 3106
intro 3107
gen 3108
mp 3085 3100 3109
mp 144 3076 3110
intro 3111
nz 1
law 3113
+ 5 138
= 3115 2641
+ 1 6
= 3117 2639
= 6 0
imp 3118 3119
+ 1 121
= 3121 13
= 121 5
imp 3122 3123
all 3124
spec 46 138 631
spec 3125 0 3126
spec 3120 5 3127
+ 17 6
= 3129 1
+ 121 5
= 3131 1
= 1 2975
add0 5
law 3134
refl 2641
law 3136
subst 3133 2641 5 3135 3137
subst 3132 5 2641 3138 631
+ 51 13
= 1 3131
+ 51 17
+ 3142 5
= 3143 1
+ 51 18
= 3145 172
= 25 42
spec 15 5 631
spec 3147 1 3148
refl 2550
law 3150
subst 3146 8 13 3149 3151
+ 3142 1
+ 51 25
= 3153 3154
spec 2552 5 2553
spec 3155 1 3156
subst 3144 2550 3140 3152 3157
= 3131 13
= 121 1
spec 3147 51 3148
+ 17 51
= 1 3162
= 3162 1
s 2975
= 3165 138
refl 2642
law 3167
subst 3166 2641 5 3135 3168
addS 5 0
law 3170
subst 3164 2642 6 3169 3171
refl 2636
law 3173
subst 3163 2636 6 3172 3174
subst 3160 2636 2545 3161 3175
refl 7
law 3177
subst 3159 6 2545 3176 3178
subst 3132 2549 3140 3158 3179
subst 3141 7 3140 3180 3178
+ 5 172
+ 17 2545
= 3183 1
+ 17 172
= 3185 3154
+ 106 8
+ 5 107
= 3187 3188
all 3189
spec 34 5 631
spec 3190 51 3191
spec 3186 1 3192
subst 3184 2550 3140 3152 3193
= 3129 25
refl 3115
law 3196
subst 3195 138 172 2655 3197
subst 3130 3182 3140 3194 3198
subst 3130 3140 7 3181 3199
subst 3130 7 2641 3139 3200
mp 3116 3128 3201
mp 3077 3114 3202
mp 83 631 3203
intro 3204
gen 3205
mp 132 631 3206
intro 3207
dne 3208
intro 3209
gen 3210
mp 135 3112 3211
intro 3212
= 1871 121
imp 3214 83
all 3215
imp 3216 83
spec 3215 1 631
+ 221 5
= 3219 138
= 1 2868
refl 25
law 3222
subst 3221 25 5 631 3223
subst 2879 5 25 3224 2881
= 3219 1
+ 51 42
s 25
s 2868
= 1 3229
= 3229 1
+ 42 51
+ 5 106
+ 3233 51
= 3234 1
+ 1 3142
= 3182 2550
spec 34 1 631
spec 33 51 3238
spec 3237 17 3239
+ 1 3162
+ 5 2932
= 3242 8
= 107 2883
spec 15 17 631
spec 3244 51 3245
refl 3241
law 3247
subst 3243 3162 3142 3246 3248
+ 3233 1
= 3250 3188
spec 23 1 631
spec 22 17 3252
spec 3251 51 3253
subst 3235 3241 3236 3249 3254
subst 3235 3236 3227 3240 3255
s 42
= 1 3234
+ 42 0
s 3259
+ 3233 0
s 3261
= 3262 138
add0 42
law 3264
refl 3260
law 3266
subst 3263 3259 42 3265 3267
addS 42 0
law 3269
subst 3235 3260 3257 3268 3270
refl 3232
law 3272
subst 3258 3232 3257 3271 3273
= 3229 138
spec 3244 1 3245
refl 3228
law 3277
subst 3275 25 42 3276 3278
subst 3231 3257 3232 3274 3279
subst 3231 3232 3227 3256 3280
subst 3230 3228 3227 3281 3278
+ 2920 5
= 3283 1
+ 51 2868
= 3285 172
refl 3154
law 3287
subst 3286 25 42 3276 3288
= 2921 2892
spec 2552 17 2553
spec 3290 1 3291
subst 3284 3154 3227 3289 3292
= 3219 13
= 221 1
= 1 2932
= 2932 1
= 2938 138
refl 3165
law 3299
subst 3298 2975 17 2977 3300
addS 17 0
law 3302
subst 3297 3165 121 3301 3303
refl 3162
law 3305
subst 3296 3162 121 3304 3306
subst 3295 3162 3142 3246 3307
refl 122
law 3309
subst 3294 121 3142 3308 3310
subst 3226 3153 3227 3293 3311
subst 3226 3227 3228 3282 3312
subst 3220 25 5 3225 3313
mp 123 3218 3314
intro 3315
mp 3217 631 3316
intro 3317
gen 3318
mp 101 631 3319
intro 3320
dne 3321
intro 3322
gen 3323
gen 3324
mp 129 3213 3325
intro 3326
= 1064 17
imp 3328 83
all 3329
imp 3330 83
= 1042 106
imp 3332 83
all 3333
imp 3334 83
+ 270 8
= 3336 17
spec 3333 8 631
+ 266 18
= 3339 1
= 1 2893
refl 107
law 3342
subst 3341 107 17 631 3343
subst 2869 17 107 3344 2876
= 3339 13
= 1 270
+ 266 17
= 1 3348
refl 2893
law 3350
subst 3349 2893 106 631 3351
refl 106
law 3353
subst 3347 106 2893 3352 3354
+ 5 270
+ 1 3356
+ 2893 1
+ 3348 5
= 1 3359
= 3359 1
+ 3356 1
+ 17 266
+ 3363 5
= 3364 1
+ 5 2896
spec 3190 1 3191
spec 32 270 3367
+ 5 1064
+ 266 5
+ 17 3370
= 3371 25
+ 1 266
= 1042 3373
spec 15 270 631
spec 3374 1 3375
refl 3369
law 3377
subst 3372 1064 2896 3376 3378
+ 3363 1
+ 17 1042
= 3380 3381
+ 2868 1
= 3383 3187
all 3384
spec 23 5 631
spec 3385 270 3386
spec 3382 1 3387
subst 3365 3369 3366 3379 3388
subst 3365 3366 3357 3368 3389
= 3359 13
spec 3374 5 3375
refl 3358
law 3393
subst 3391 2893 3356 3392 3394
subst 3361 3362 3357 3390 3395
subst 3360 3358 3357 3396 3394
+ 270 13
+ 5 17
+ 266 3399
= 3400 1
+ 1 2893
+ 5 3348
= 3403 8
refl 3402
law 3405
subst 3404 2893 3356 3392 3406
+ 253 8
+ 5 1588
= 3408 3409
all 3410
spec 34 270 631
spec 3411 1 3412
spec 2908 5 3413
subst 3401 3402 3357 3407 3414
= 3339 1042
refl 3336
law 3417
subst 3416 8 13 3149 3418
subst 3340 3398 3357 3415 3419
subst 3340 3357 3358 3397 3420
subst 3346 2893 106 3355 3421
subst 3340 107 17 3345 3422
mp 3337 3338 3423
intro 3424
mp 3335 631 3425
intro 3426
gen 3427
mp 110 631 3428
intro 3429
dne 3430
mp 3331 631 3431
intro 3432
gen 3433
mp 110 631 3434
intro 3435
dne 3436
intro 3437
intro 3438
gen 3439
gen 3440
gen 3441
mp 120 3327 3442
intro 3443
= 2641 1
spec 100 0 631
= 2975 1
subst 3447 5 1 631 3135
mp 3445 3446 3448
intro 3449
intro 3450
gen 3451
gen 3452
mp 105 3444 3453
intro 3454
= 2633 138
spec 94 51 631
= 1 6
subst 3458 138 172 2655 3104
subst 2638 172 138 3459 2635
mp 3456 3457 3460
intro 3461
gen 3462
mp 97 3455 3463
intro 3464
spec 89 1 631
spec 3 1 631
mp 3 3466 3467
intro 3468
gen 3469
mp 92 3465 3470
intro 3471
= 2639 1
spec 84 0 631
mp 3473 3474 2645
intro 3475
gen 3476
mp 87 3472 3477
intro 3478
+ 106 17
* 3480 5
= 3481 1
* 1 18
* 5 3480
= 3484 1
* 1 17
+ 3486 64
* 5 106
* 5 17
+ 3488 3489
= 3490 1
+ 70 64
+ 383 3489
+ 383 1
= 3493 3494
spec 66 1 631
spec 65 5 3496
refl 3492
law 3498
subst 3495 64 59 3497 3499
+ 1 3489
= 3490 3501
spec 65 17 3496
refl 3487
law 3504
subst 3502 3486 70 3503 3505
subst 3491 3492 77 3500 3506
* 5 107
+ 3488 59
= 3508 3509
spec 73 17 2579
spec 3510 5 3511
subst 3485 3487 77 3507 3512
* 3480 1
* 1 3480
= 3514 3515
spec 66 18 631
spec 3516 1 3517
subst 3482 3483 77 3513 3518
gen 3519
gen 3520
gen 3521
mp 81 3479 3522
intro 3523
* 17 3115
* 17 138
+ 69 3526
= 3525 3527
imp 72 3528
all 3529
* 5 2639
* 5 0
+ 59 3532
= 3531 3533
ind 72
* 17 2641
= 3536 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 3540 3541
* 17 0
= 1 3543
mul0 5
law 3545
refl 3532
law 3547
subst 3544 3532 0 3546 3548
refl 3539
law 3550
subst 3542 0 3532 3549 3551
= 1 3540
add0 59
law 3554
subst 3553 3539 59 3555 3551
subst 3538 3539 3533 3552 3556
= 3536 70
refl 3531
law 3559
subst 3558 2639 1 2645 3560
subst 3537 59 3533 3557 3561
mp 3534 3535 3562
* 106 3129
= 3564 1
* 17 9
s 18
* 106 3567
= 3568 1
+ 68 17
* 106 18
+ 3571 106
= 3572 1
+ 71 17
* 106 17
+ 3575 383
+ 3576 106
= 3577 1
+ 70 17
+ 69 3579
+ 383 106
+ 3575 3581
+ 3575 1
= 3582 3583
* 106 6
= 1 3585
mulS 17 1
law 3587
refl 3526
law 3589
subst 3586 3526 3579 3588 3590
refl 3580
law 3592
subst 3584 3579 3526 3591 3593
+ 3576 1
+ 3575 3494
= 3595 3596
* 270 106
+ 3598 5
+ 3599 1
+ 3598 8
= 3600 3601
all 3602
spec 23 69 631
spec 3603 70 3604
spec 3597 17 3605
subst 3578 3580 3527 3594 3606
= 3572 2883
refl 3570
law 3609
subst 3608 68 71 631 3610
subst 3573 3574 3527 3607 3611
mulS 17 8
law 3613
subst 3569 3570 3527 3612 3614
* 106 1
= 3564 3616
addS 5 1
law 3618
refl 3525
law 3620
subst 3617 3115 9 3619 3621
subst 3565 3566 3527 3615 3622
intro 3623
gen 3624
mp 3530 3563 3625
gen 3626
gen 3627
mp 75 3524 3628
intro 3629
* 5 138
* 138 5
= 3631 3632
imp 65 3633
all 3634
* 1 0
= 3636 48
ind 65
= 3532 1
* 0 5
= 1 3640
spec 49 1 631
refl 48
law 3643
subst 3641 48 0 3642 3644
mul0 1
law 3646
subst 3639 0 48 3645 3647
mp 3637 3638 3648
* 17 6
= 3650 1
+ 59 5
+ 69 17
= 3653 1
+ 64 5
* 6 17
= 1 3656
spec 62 1 631
spec 61 5 3658
refl 3632
law 3660
subst 3657 3632 3655 3659 3661
= 3653 42
refl 3652
law 3664
subst 3663 59 64 631 3665
subst 3654 3655 3632 3662 3666
mulS 5 1
law 3668
subst 3651 3652 3632 3667 3669
intro 3670
gen 3671
mp 3635 3649 3672
gen 3673
mp 67 3630 3674
intro 3675
* 6 138
+ 3631 138
= 3677 3678
imp 61 3679
all 3680
* 138 0
+ 3636 0
= 3682 3683
ind 61
* 6 0
= 3686 1
= 0 1
+ 3532 0
= 1 3689
add0 3636
law 3691
refl 3683
law 3693
subst 3690 3683 3636 3692 3694
= 1 3532
refl 3636
law 3697
subst 3696 3636 0 3647 3698
subst 3688 3636 3683 3695 3699
mul0 138
law 3701
subst 3687 0 3683 3700 3702
mp 3684 3685 3703
* 121 6
= 3705 1
+ 58 6
* 121 5
+ 3708 121
= 3709 1
+ 60 6
+ 69 5
+ 3712 121
= 3713 1
+ 60 5
s 3715
+ 3712 17
s 3717
= 3718 1
+ 3652 1
s 3720
+ 3653 5
s 3722
= 3723 1
+ 3652 138
+ 3653 6
= 3726 3117
= 1 3650
refl 3631
law 3729
subst 3728 3631 3652 3669 3730
refl 3725
law 3732
subst 3727 3652 3631 3731 3733
= 1 3726
addS 3652 1
law 3736
subst 3735 3725 3721 3737 3733
subst 3724 3725 3678 3734 3738
= 3718 138
+ 3712 1
+ 3541 5
= 3741 3742
+ 3575 5
+ 3744 1
+ 3583 5
= 3745 3746
all 3747
spec 29 59 631
spec 3748 1 3749
spec 3743 5 3750
refl 3716
law 3752
subst 3740 3715 3720 3751 3753
subst 3719 3721 3678 3739 3754
addS 60 5
law 3756
subst 3714 3716 3678 3755 3757
= 3709 3121
refl 3707
law 3760
subst 3759 58 60 631 3761
subst 3710 3711 3678 3758 3762
mulS 6 1
law 3764
subst 3706 3707 3678 3763 3765
intro 3766
gen 3767
mp 3681 3704 3768
gen 3769
mp 63 3676 3770
intro 3771
* 51 138
= 3773 138
imp 56 3774
all 3775
* 51 0
= 3777 0
ind 56
mul0 51
law 3780
mp 3778 3779 3781
* 51 6
= 3783 1
+ 55 51
+ 2590 51
= 3786 1
+ 55 0
s 3788
+ 2590 0
s 3790
= 3791 1
s 55
s 2590
= 3794 138
refl 3793
law 3796
subst 3795 55 1 631 3797
= 3791 138
add0 55
law 3800
refl 3789
law 3802
subst 3799 3788 55 3801 3803
subst 3792 3793 138 3798 3804
addS 55 0
law 3806
subst 3787 3789 138 3805 3807
mulS 51 1
law 3809
subst 3784 3785 138 3808 3810
intro 3811
gen 3812
mp 3776 3782 3813
mp 57 3772 3814
intro 3815
= 2568 1
+ 3636 1
+ 3532 5
= 3819 1
= 3819 13
refl 3818
law 3822
subst 3821 3636 0 3647 3823
subst 3820 2 1 3467 3824
mulS 1 0
law 3826
subst 3817 3818 1 3825 3827
gen 3828
mp 54 3816 3829
intro 3830
* 0 138
= 3832 0
imp 49 3833
all 3834
= 166 0
ind 49
mp 3836 3837 2791
* 0 6
= 3839 1
+ 48 0
+ 3640 0
= 3842 1
add0 48
law 3844
subst 3843 48 0 631 3845
mulS 0 1
law 3847
subst 3840 3841 0 3846 3848
intro 3849
gen 3850
mp 3835 3838 3851
mp 50 3831 3852
intro 3853
= 107 25
= 106 17
imp 3855 3856
= 1064 8
= 270 5
imp 3858 3859
all 3860
spec 40 17 631
spec 3861 5 3862
spec 3857 1 3863
= 2868 1
= 3233 1
spec 14 5 2634
subst 3866 13 8 3867 631
subst 3865 42 8 3868 3276
mp 36 3864 3869
intro 3870
gen 3871
gen 3872
gen 3873
mp 47 3854 3874
intro 3875
+ 17 138
= 3877 3115
imp 3878 37
imp 38 3879
all 3880
= 2641 2639
imp 3882 98
ind 38
subst 3447 2639 1 2645 631
subst 2766 2641 1 3885 3138
intro 3886
mp 3883 3884 3887
= 3228 9
inj 25 8
law 3890
+ 106 6
= 3892 1
subst 3893 3115 9 3619 631
= 1 3892
addS 17 1
law 3896
refl 3877
law 3898
subst 3895 3877 3228 3897 3899
subst 3231 3877 9 3894 3900
mp 3889 3891 3901
mp 36 631 3902
intro 3903
intro 3904
gen 3905
mp 3881 3888 3906
gen 3907
gen 3908
mp 41 3876 3909
intro 3910
+ 106 18
= 3912 1
+ 3480 5
= 3914 1
+ 3399 1
+ 17 106
+ 3917 1
+ 17 107
= 3918 3919
spec 3385 17 3386
spec 3920 1 3921
= 3914 13
spec 3244 5 3245
refl 19
law 3925
subst 3923 18 3399 3924 3926
subst 3915 3916 31 3922 3927
= 1 3914
+ 3480 1
+ 106 25
= 3930 3931
= 3358 3336
all 3933
spec 23 17 631
spec 3934 5 3935
spec 3932 1 3936
subst 3929 19 20 3937 3926
subst 3913 19 31 3928 3938
gen 3939
gen 3940
gen 3941
mp 35 3911 3942
intro 3943
+ 17 13
+ 2868 17
= 1 3946
spec 3934 1 3935
spec 3384 5 3948
refl 26
law 3950
subst 3947 26 3945 3949 3951
= 3912 107
refl 20
law 3954
subst 3953 8 13 3149 3955
subst 3913 3945 26 3952 3956
subst 3915 20 26 3957 3937
gen 3958
gen 3959
gen 3960
mp 30 3944 3961
intro 3962
+ 18 138
+ 17 3115
= 3964 3965
imp 21 3966
all 3967
+ 8 0
+ 5 2639
= 3969 3970
ind 21
+ 18 0
= 3973 1
= 18 25
= 1 2641
refl 2639
law 3977
subst 3976 2639 1 2645 3978
refl 8
law 3980
subst 3975 1 2639 3979 3981
add0 8
law 3983
subst 3974 8 3970 3982 3984
mp 3971 3972 3985
+ 3480 6
= 3987 1
s 19
s 3914
= 3990 1
s 20
s 3912
= 3993 1
+ 17 9
+ 106 3567
= 3996 107
= 1 3129
subst 3998 3115 9 3619 3197
refl 3995
law 4000
subst 3997 9 3115 3999 4001
= 1 3996
addS 17 8
law 4004
subst 4003 3995 3992 4005 4001
subst 3994 3995 3965 4002 4006
= 3990 138
refl 3989
law 4009
subst 4008 19 20 631 4010
subst 3991 3992 3965 4007 4011
addS 18 1
law 4013
subst 3988 3989 3965 4012 4014
intro 4015
gen 4016
mp 3968 3986 4017
gen 4018
gen 4019
mp 24 3963 4020
intro 4021
+ 138 5
= 3115 4023
imp 14 4024
all 4025
= 2639 2
ind 14
+ 0 5
= 1 4029
refl 2
law 4031
subst 4030 2 1 3467 4032
subst 3445 1 2 4033 2645
mp 4027 4028 4034
= 3567 1
s 13
+ 6 17
= 1 4038
spec 11 1 631
spec 10 5 4040
refl 4023
law 4042
subst 4039 4023 4037 4041 4043
= 3567 138
refl 9
law 4046
subst 4045 8 13 631 4047
subst 4036 4037 4023 4044 4048
subst 3130 9 4023 4049 3619
intro 4050
gen 4051
mp 4026 4035 4052
gen 4053
mp 16 4022 4054
intro 4055
+ 6 138
s 3115
= 4057 4058
imp 10 4059
all 4060
+ 138 0
= 4062 2640
ind 10
+ 6 0
= 4065 1
subst 3079 1 2639 3979 3104
add0 138
law 4068
subst 4066 138 2640 4067 4069
mp 4063 4064 4070
+ 121 6
= 4072 1
s 7
s 3131
= 4075 1
s 9
s 3567
= 4078 138
refl 4077
law 4080
subst 4079 9 3115 3999 4081
= 4075 138
refl 4074
law 4084
subst 4083 7 9 631 4085
subst 4076 4077 4058 4082 4086
addS 6 1
law 4088
subst 4073 4074 4058 4087 4089
intro 4090
gen 4091
mp 4061 4071 4092
gen 4093
mp 12 4056 4094
intro 4095
+ 0 138
= 4097 138
imp 3 4098
all 4099
= 2786 0
ind 3
mp 4101 4102 2788
+ 0 6
= 4104 1
s 2
s 4029
= 4107 138
refl 4106
law 4109
subst 4108 2 1 631 4110
addS 0 1
law 4112
subst 4105 4106 138 4111 4113
intro 4114
gen 4115
mp 4100 4103 4116
mp 4 4096 4117"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) + n3) = (n0 * ((n1 * n1) * (n1 * n1)))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (n0 * ((n1 * n1) * (n1 * n1)))) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = (n0 * (n1 * n1))) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n3 + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → (((((n0 * n0) * n2) + n4) = ((n1 * n3) + n5)) → ((((∀ n6 : Nat, ((((Nat.succ ((n0 * n0) * n2)) + n6) = ((n1 * n3) + n0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (n1 * n3)) + n6) = (((n0 * n0) * n2) + n0)) → False)) → False) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n2 + n5) = (n0 * (n1 * n1))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ ((n1 * n1) * n3)) + n5) = ((n2 * n4) + n1)) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = (n0 * n4)) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + n5) = (n0 * (n1 * n1))) → False)) → False) → (((∀ n5 : Nat, ((((n2 * n2) + n5) = (n0 * ((n1 * n1) * (n1 * n1)))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ ((n1 * n1) * n3)) + n5) = ((n2 * n4) + n1)) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ (((n1 * n1) * (n1 * n1)) * (n3 * n3))) + n5) = ((((n1 * n1) * (n1 * n1)) * (n0 * (n4 * n4))) + (((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n4) * n1)) + (n1 * n1)))) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + n5) = (n0 * (n1 * n1))) → False)) → False) → (((∀ n5 : Nat, (((n3 + n5) = (n0 * n4)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (n0 * ((n1 * n1) * (n1 * n1)))) + n5) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (n2 * n4)) + n5) = (((n1 * n1) * n3) + n1)) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ (((n1 * n1) * (n1 * n1)) * (n0 * (n4 * n4)))) + n5) = ((((n1 * n1) * (n1 * n1)) * (n3 * n3)) + ((((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n4) * n1)) + (n1 * n1)) + ((((Nat.succ (Nat.succ 0)) * (n0 * (n1 * n1))) + (Nat.succ 0)) * (n4 * n4))))) → False)) → False))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (((n1 * n1) * (n1 * n1)) * (n2 * n2))) + n4) = ((((n1 * n1) * (n1 * n1)) * (n0 * (n3 * n3))) + (((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n3) * n1)) + (n1 * n1)))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (((n1 * n1) * (n1 * n1)) * (n0 * (n3 * n3)))) + n4) = ((((n1 * n1) * (n1 * n1)) * (n2 * n2)) + ((((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n3) * n1)) + (n1 * n1)) + ((((Nat.succ (Nat.succ 0)) * (n0 * (n1 * n1))) + (Nat.succ 0)) * (n3 * n3))))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (n2 * n2)) + n4) = ((n0 * (n3 * n3)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (n0 * (n3 * n3))) + n4) = ((n2 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ ((((Nat.succ (Nat.succ 0)) * n0) * n4) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n4 * n4))))) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (((n1 * n1) * (n1 * n1)) * (n2 * n2))) + n5) = ((((n1 * n1) * (n1 * n1)) * (n0 * (n3 * n3))) + (((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n3) * n1)) + (n1 * n1)))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (((n1 * n1) * (n1 * n1)) * (n0 * (n3 * n3)))) + n5) = ((((n1 * n1) * (n1 * n1)) * (n2 * n2)) + ((((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n3) * n1)) + (n1 * n1)) + ((((Nat.succ (Nat.succ 0)) * (n0 * (n1 * n1))) + (Nat.succ 0)) * (n3 * n3))))) → False)) → False) → ((n2 * n2) = (n0 * (n3 * n3))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → (((((∀ n6 : Nat, (((n3 + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → (((((n0 * n0) * n2) + n4) = ((n1 * n3) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((n0 = (n3 * n3)) → False)) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((n1 * n1) = (n0 * (n2 * n2))) → False)))))) → (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = (Nat.succ ((((Nat.succ (Nat.succ 0)) * n0) * n1) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n1 * n1)))))) → False)) → False) → (((((∀ n4 : Nat, (((n2 + n4) = (n0 * n3)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (n2 * n2)) + n4) = ((n0 * (n3 * n3)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (n0 * (n3 * n3))) + n4) = ((n2 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → False)) → False) → ((((n2 * n2) = (n0 * (n3 * n3))) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((n2 * n2) + n3) = (n0 * ((n1 * n1) * (n1 * n1))))) → ((∃ n3 : Nat, (((Nat.succ (n0 * ((n1 * n1) * (n1 * n1)))) + n3) = ((Nat.succ n2) * (Nat.succ n2)))) → (∃ n3 : Nat, ((n2 + n3) = (n0 * (n1 * n1))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) → ((∃ n6 : Nat, ((n3 + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) → (((((n0 * n0) * n2) + n4) = ((n1 * n3) + n5)) → ((∃ n6 : Nat, (((Nat.succ ((n0 * n0) * n2)) + n6) = ((n1 * n3) + n0))) ∧ (∃ n6 : Nat, (((Nat.succ (n1 * n3)) + n6) = (((n0 * n0) * n2) + n0)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → ((∃ n5 : Nat, ((n2 + n5) = (n0 * (n1 * n1)))) → ((∃ n5 : Nat, (((Nat.succ ((n1 * n1) * n3)) + n5) = ((n2 * n4) + n1))) → (∃ n5 : Nat, ((n3 + n5) = (n0 * n4))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((n2 + n5) = (n0 * (n1 * n1)))) → ((∃ n5 : Nat, (((n2 * n2) + n5) = (n0 * ((n1 * n1) * (n1 * n1))))) → ((∃ n5 : Nat, (((Nat.succ ((n1 * n1) * n3)) + n5) = ((n2 * n4) + n1))) → (∃ n5 : Nat, (((Nat.succ (((n1 * n1) * (n1 * n1)) * (n3 * n3))) + n5) = ((((n1 * n1) * (n1 * n1)) * (n0 * (n4 * n4))) + (((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n4) * n1)) + (n1 * n1))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((n2 + n5) = (n0 * (n1 * n1)))) → ((∃ n5 : Nat, ((n3 + n5) = (n0 * n4))) → ((∃ n5 : Nat, (((Nat.succ (n0 * ((n1 * n1) * (n1 * n1)))) + n5) = ((Nat.succ n2) * (Nat.succ n2)))) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ (n2 * n4)) + n5) = (((n1 * n1) * n3) + n1))) → (∃ n5 : Nat, (((Nat.succ (((n1 * n1) * (n1 * n1)) * (n0 * (n4 * n4)))) + n5) = ((((n1 * n1) * (n1 * n1)) * (n3 * n3)) + ((((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n4) * n1)) + (n1 * n1)) + ((((Nat.succ (Nat.succ 0)) * (n0 * (n1 * n1))) + (Nat.succ 0)) * (n4 * n4)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, ((n3 + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ (((n1 * n1) * (n1 * n1)) * (n2 * n2))) + n4) = ((((n1 * n1) * (n1 * n1)) * (n0 * (n3 * n3))) + (((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n3) * n1)) + (n1 * n1))))) → ((∃ n4 : Nat, (((Nat.succ (((n1 * n1) * (n1 * n1)) * (n0 * (n3 * n3)))) + n4) = ((((n1 * n1) * (n1 * n1)) * (n2 * n2)) + ((((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n3) * n1)) + (n1 * n1)) + ((((Nat.succ (Nat.succ 0)) * (n0 * (n1 * n1))) + (Nat.succ 0)) * (n3 * n3)))))) → ((∃ n4 : Nat, (((Nat.succ (n2 * n2)) + n4) = ((n0 * (n3 * n3)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))) ∧ (∃ n4 : Nat, (((Nat.succ (n0 * (n3 * n3))) + n4) = ((n2 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → ((∃ n5 : Nat, ((n3 + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ ((((Nat.succ (Nat.succ 0)) * n0) * n4) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n4 * n4))))) + n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ (((n1 * n1) * (n1 * n1)) * (n2 * n2))) + n5) = ((((n1 * n1) * (n1 * n1)) * (n0 * (n3 * n3))) + (((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n3) * n1)) + (n1 * n1))))) → ((∃ n5 : Nat, (((Nat.succ (((n1 * n1) * (n1 * n1)) * (n0 * (n3 * n3)))) + n5) = ((((n1 * n1) * (n1 * n1)) * (n2 * n2)) + ((((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n3) * n1)) + (n1 * n1)) + ((((Nat.succ (Nat.succ 0)) * (n0 * (n1 * n1))) + (Nat.succ 0)) * (n3 * n3)))))) → ((n2 * n2) = (n0 * (n3 * n3))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) ∧ ((∃ n6 : Nat, ((n3 + n6) = n0)) ∧ ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ ((((n0 * n0) * n2) + n4) = ((n1 * n3) + n5))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((n0 = (n3 * n3)) → False)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → (((n1 * n1) = (n0 * (n2 * n2))) → False)))))) → (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n3)) ∧ ((∃ n4 : Nat, ((n3 + n4) = (Nat.succ ((((Nat.succ (Nat.succ 0)) * n0) * n1) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n1 * n1))))))) ∧ ((∃ n4 : Nat, ((n2 + n4) = (n0 * n3))) ∧ ((∃ n4 : Nat, (((Nat.succ (n2 * n2)) + n4) = ((n0 * (n3 * n3)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n4 : Nat, (((Nat.succ (n0 * (n3 * n3))) + n4) = ((n2 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))) ∧ (((n2 * n2) = (n0 * (n3 * n3))) → False))))))))))))))))))))) :=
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
