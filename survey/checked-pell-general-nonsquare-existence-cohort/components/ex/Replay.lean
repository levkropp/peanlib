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
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
+ 10 2
v n5
* 4 4
* 12 13
= 11 14
imp 15 6
all 16
imp 17 6
v n2
* 13 19
s 20
+ 21 2
v n1
* 10 23
+ 24 4
= 22 25
imp 26 6
all 27
imp 28 6
+ 19 2
* 12 23
= 30 31
imp 32 6
all 33
imp 34 6
imp 29 35
imp 18 36
imp 9 37
all 38
all 39
all 40
all 41
all 42"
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
+ 122 17
+ 128 1
+ 107 5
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
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
+ 130 1
= 154 18
imp 155 89
all 156
imp 157 89
imp 158 112
all 159
all 160
all 161
s 17
+ 163 1
= 164 6
imp 165 89
all 166
imp 167 89
imp 103 168
all 169
all 170
= 7 5
imp 172 89
all 173
imp 174 89
imp 175 89
all 176
= 1 0
imp 178 89
s 1
= 5 180
imp 181 89
all 182
imp 183 89
imp 179 184
all 185
imp 103 89
= 8 17
imp 188 89
all 189
imp 190 89
imp 187 191
all 192
all 193
imp 99 89
= 164 5
imp 196 89
all 197
imp 198 89
imp 195 199
imp 103 200
all 201
all 202
imp 168 103
all 204
all 205
= 7 17
imp 207 89
all 208
imp 209 89
imp 187 210
all 211
all 212
s 143
+ 214 1
= 215 69
imp 216 89
all 217
imp 218 89
s 107
+ 220 1
= 221 17
imp 222 89
all 223
imp 224 89
imp 219 225
all 226
all 227
all 228
v n5
* 230 5
s 231
= 164 232
imp 233 89
all 234
imp 235 89
= 221 6
imp 237 89
all 238
imp 239 89
imp 240 116
* 122 1
hyp
spec 205 5 243
spec 241 242 244
* 122 122
* 17 246
s 247
+ 248 1
* 232 246
= 249 250
imp 251 89
all 252
imp 253 89
v n6
* 255 17
s 256
* 257 5
= 215 258
imp 259 89
all 260
imp 261 89
= 221 257
imp 263 89
all 264
imp 265 89
imp 262 266
* 107 107
* 122 5
s 269
+ 270 1
= 271 69
imp 272 89
all 273
imp 274 89
s 122
+ 276 1
= 277 17
imp 278 89
all 279
imp 280 89
imp 275 281
all 282
s 242
spec 228 5 243
spec 283 284 285
spec 267 268 286
* 246 17
s 288
+ 289 1
= 290 250
imp 291 89
all 292
imp 293 89
= 249 289
imp 295 89
all 296
imp 297 89
* 230 230
* 107 299
s 300
+ 301 1
* 299 107
s 303
= 302 304
imp 305 89
all 306
imp 307 89
+ 304 1
= 309 5
imp 310 89
all 311
imp 312 89
= 302 5
imp 314 89
all 315
imp 316 89
imp 313 317
imp 308 318
* 284 268
* 255 255
* 122 321
s 322
+ 323 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 5
imp 329 89
all 330
imp 331 89
imp 103 332
imp 328 333
all 334
* 268 5
s 336
* 5 268
s 338
spec 120 339 243
spec 335 337 340
spec 319 320 341
= 339 337
= 248 1
imp 344 317
spec 105 339 243
spec 345 337 346
+ 51 338
= 1 289
= 289 1
+ 338 51
+ 247 1
+ 1 247
= 352 353
spec 15 338 243
spec 354 51 355
+ 247 51
= 1 357
= 357 1
+ 338 0
s 360
+ 247 0
s 362
= 363 180
add0 338
law 365
refl 361
law 367
subst 364 360 338 366 368
addS 338 0
law 370
subst 359 361 339 369 371
refl 351
law 373
subst 358 351 339 372 374
= 289 180
= 288 1
* 5 107
* 107 378
* 17 122
* 122 380
= 381 1
* 378 107
* 380 1
* 17 242
= 384 385
* 143 1
* 107 59
= 387 388
all 389
spec 86 5 243
spec 390 107 391
spec 386 107 392
* 143 107
* 141 122
* 1 122
= 395 396
= 242 396
spec 66 107 243
spec 398 5 399
refl 394
law 401
subst 397 143 378 400 402
= 1 395
* 141 1
* 122 70
= 405 406
* 231 1
* 230 59
= 408 409
all 410
spec 86 107 243
spec 411 5 412
spec 407 107 413
subst 404 394 379 414 402
subst 382 394 383 403 415
subst 382 383 338 393 416
* 107 143
* 122 141
= 419 242
refl 418
law 421
subst 420 143 378 400 422
* 246 1
* 122 242
= 424 425
spec 411 107 412
spec 426 5 427
subst 377 418 379 423 428
subst 377 379 338 417 429
refl 337
law 431
subst 376 336 338 430 432
subst 350 339 351 375 433
subst 350 351 348 356 434
subst 349 337 348 435 432
subst 344 351 348 356 375
subst 344 348 337 436 437
mp 343 347 438
mp 298 342 439
* 246 232
+ 441 1
= 442 250
imp 443 89
all 444
imp 445 89
= 290 441
imp 447 89
all 448
imp 449 89
* 299 257
= 309 451
imp 452 89
all 453
imp 454 89
+ 451 1
= 456 5
imp 457 89
all 458
imp 459 89
imp 460 313
imp 455 461
* 321 122
s 463
+ 464 1
= 465 17
imp 466 89
all 467
imp 468 89
= 465 5
imp 470 89
all 471
imp 472 89
imp 103 473
imp 469 474
all 475
* 268 284
spec 120 337 243
spec 476 477 478
spec 462 320 479
+ 143 122
+ 481 1
= 482 441
imp 483 89
all 484
imp 485 89
= 290 481
imp 487 89
all 488
imp 489 89
+ 141 230
= 309 491
imp 492 89
all 493
imp 494 89
+ 491 1
= 496 5
imp 497 89
all 498
imp 499 89
imp 500 313
imp 495 501
+ 70 107
spec 476 503 478
spec 502 477 504
mp 490 505 243
= 482 481
imp 507 89
all 508
imp 509 89
= 496 491
imp 511 89
all 512
imp 513 89
imp 500 500
imp 514 515
* 230 107
+ 517 255
+ 518 1
= 519 17
imp 520 89
all 521
imp 522 89
= 519 5
imp 524 89
all 525
imp 526 89
imp 103 527
imp 523 528
all 529
spec 120 503 243
spec 530 503 531
spec 516 477 532
= 503 503
= 481 1
imp 535 500
spec 105 503 243
spec 536 503 537
refl 503
law 539
mp 534 538 540
mp 510 533 541
* 230 246
* 543 5
+ 544 246
+ 545 1
= 546 441
imp 547 89
all 548
imp 549 89
= 482 545
imp 551 89
all 552
imp 553 89
* 255 299
* 555 17
+ 556 299
= 496 557
imp 558 89
all 559
imp 560 89
+ 557 1
= 562 5
imp 563 89
all 564
imp 565 89
imp 566 500
imp 561 567
* 122 268
* 569 1
+ 570 268
spec 530 571 531
spec 568 477 572
= 123 246
imp 574 89
all 575
imp 576 89
+ 143 1
= 578 544
imp 579 89
all 580
imp 581 89
= 142 556
imp 583 89
all 584
imp 585 89
+ 230 1
= 587 5
imp 588 89
all 589
imp 590 89
+ 556 5
= 496 592
imp 593 89
all 594
imp 595 89
imp 591 596
imp 586 597
+ 517 1
v n7
* 600 321
* 601 107
= 599 602
imp 603 89
all 604
imp 605 89
+ 517 17
+ 607 1
+ 602 5
= 608 609
imp 610 89
all 611
imp 612 89
imp 103 613
imp 606 614
all 615
* 255 122
+ 617 1
= 618 107
imp 619 89
all 620
imp 621 89
+ 617 17
+ 623 1
= 624 130
imp 625 89
all 626
imp 627 89
imp 103 628
imp 622 629
all 630
all 631
spec 139 70 243
spec 632 570 633
spec 616 107 634
spec 598 268 635
= 108 543
imp 637 89
all 638
imp 639 89
= 123 555
imp 641 89
all 642
imp 643 89
* 555 5
= 142 645
imp 646 89
all 647
imp 648 89
imp 103 649
imp 644 650
= 587 601
imp 652 89
all 653
imp 654 89
* 230 17
+ 656 1
* 601 5
= 657 658
imp 659 89
all 660
imp 661 89
imp 103 662
imp 655 663
all 664
+ 255 1
= 666 107
imp 667 89
all 668
imp 669 89
+ 256 1
= 671 143
imp 672 89
all 673
imp 674 89
imp 103 675
imp 670 676
all 677
all 678
spec 152 17 243
spec 679 569 680
spec 665 1 681
spec 651 1 682
mp 640 683 243
spec 92 1 243
mp 92 684 685
mp 582 636 686
* 51 122
+ 688 1
= 689 246
imp 690 89
all 691
imp 692 89
= 123 688
imp 694 89
all 695
imp 696 89
* 51 230
= 587 698
imp 699 89
all 700
imp 701 89
+ 698 1
= 703 5
imp 704 89
all 705
imp 706 89
imp 707 591
imp 702 708
= 666 17
imp 710 89
all 711
imp 712 89
= 666 5
imp 714 89
all 715
imp 716 89
imp 103 717
imp 713 718
all 719
* 51 107
spec 120 107 243
spec 720 721 722
spec 709 268 723
= 107 721
= 122 1
imp 726 591
spec 105 107 243
spec 727 721 728
= 1 688
spec 56 107 243
refl 721
law 732
subst 730 721 107 731 733
mp 725 729 734
mp 697 724 735
+ 246 1
= 737 246
imp 738 89
all 739
imp 740 89
= 703 299
imp 742 89
all 743
imp 744 89
+ 299 1
= 746 5
imp 747 89
all 748
imp 749 89
imp 750 707
imp 745 751
* 51 255
+ 753 1
= 754 17
imp 755 89
all 756
imp 757 89
= 754 5
imp 759 89
all 760
imp 761 89
imp 103 762
imp 758 763
all 764
spec 120 721 243
spec 765 268 766
spec 752 268 767
= 123 122
imp 769 89
all 770
imp 771 89
+ 51 1
= 773 122
imp 774 89
all 775
imp 776 89
= 773 230
imp 778 89
all 779
imp 780 89
= 703 231
imp 782 89
all 783
imp 784 89
imp 591 785
imp 781 786
= 773 255
imp 788 89
all 789
imp 790 89
* 51 17
+ 792 1
* 255 5
= 793 794
imp 795 89
all 796
imp 797 89
imp 103 798
imp 791 799
all 800
= 773 107
imp 802 89
all 803
imp 804 89
= 793 143
imp 806 89
all 807
imp 808 89
imp 103 809
imp 805 810
all 811
all 812
spec 152 51 243
spec 813 107 814
spec 801 107 815
spec 787 107 816
mp 777 817 243
spec 92 107 243
mp 772 818 819
mp 693 768 820
= 268 268
= 246 1
imp 823 750
spec 105 268 243
spec 824 268 825
refl 268
law 827
mp 822 826 828
mp 741 821 829
mp 693 736 830
mp 577 687 831
mp 554 573 832
= 571 477
= 545 1
imp 835 566
spec 105 571 243
spec 836 477 837
* 107 122
* 107 839
* 1 840
+ 841 268
= 1 441
= 441 1
+ 51 396
* 268 845
* 5 230
+ 51 847
* 246 848
= 849 1
+ 268 841
+ 1 246
= 737 852
spec 15 268 243
spec 853 841 854
* 268 51
* 268 396
+ 856 857
* 246 51
* 246 847
+ 859 860
= 861 1
+ 268 857
+ 246 860
= 864 737
= 860 1
* 1 839
* 107 867
* 122 230
* 5 869
* 122 870
= 871 1
* 1 107
* 873 839
* 5 122
* 875 1
* 5 242
= 876 877
spec 86 1 243
spec 85 107 879
spec 878 839 880
* 107 1
* 882 839
* 269 869
* 1 869
= 884 885
spec 398 1 399
refl 883
law 888
subst 886 882 873 887 889
= 1 884
* 269 1
* 122 59
= 892 893
spec 411 1 412
spec 894 839 895
subst 891 883 868 896 889
subst 872 883 874 890 897
subst 872 874 841 881 898
* 107 396
* 107 900
* 122 847
* 122 902
= 903 242
= 902 1
* 873 122
spec 878 122 880
* 882 122
* 269 230
* 1 230
= 909 910
refl 908
law 912
subst 911 882 873 887 913
= 1 909
spec 894 122 895
subst 915 908 900 916 913
subst 905 908 906 914 917
subst 905 906 867 907 918
refl 901
law 920
subst 904 900 867 919 921
spec 426 396 427
subst 866 901 868 922 923
subst 866 868 841 899 924
refl 863
law 926
subst 865 857 841 925 927
+ 1 860
= 861 929
spec 53 268 243
refl 858
law 932
subst 930 856 268 931 933
subst 862 863 851 928 934
* 246 773
+ 859 424
= 936 937
* 299 8
* 299 5
* 299 1
+ 940 941
= 939 942
all 943
spec 74 268 243
spec 944 51 945
spec 938 396 946
subst 850 858 851 935 947
subst 850 851 842 855 948
= 441 424
= 232 1
+ 396 51
+ 847 1
+ 1 847
= 953 954
spec 15 396 243
spec 955 51 956
s 396
+ 847 51
= 1 959
= 959 1
+ 396 0
s 962
+ 847 0
s 964
= 965 180
add0 396
law 967
refl 963
law 969
subst 966 962 396 968 970
addS 396 0
law 972
subst 961 963 958 971 973
refl 952
law 975
subst 960 952 958 974 976
= 232 180
* 230 1
= 979 910
spec 66 122 243
spec 980 1 981
refl 284
law 983
subst 978 242 396 982 984
subst 951 958 952 977 985
subst 951 952 845 957 986
refl 477
law 988
subst 950 284 845 987 989
subst 844 846 842 949 990
subst 843 477 842 991 989
= 545 852
= 544 1
* 840 1
* 122 869
* 996 5
= 997 1
* 839 1
* 107 999
* 869 5
* 122 1001
= 1002 242
= 1001 1
* 107 242
* 122 231
= 1006 242
refl 1005
law 1008
subst 1007 242 396 982 1009
* 869 1
* 122 979
= 1011 1012
spec 411 122 412
spec 1013 1 1014
subst 1004 1005 900 1010 1015
subst 1004 900 867 919 1016
refl 1000
law 1018
subst 1003 999 867 1017 1019
* 996 1
* 122 1011
= 1021 1022
spec 411 839 412
spec 1023 1 1024
subst 998 1000 868 1020 1025
subst 998 868 841 899 1026
= 544 64
= 543 1
* 122 107
* 107 1030
* 230 122
* 122 1032
= 1033 242
spec 980 107 981
refl 1031
law 1036
subst 1034 1030 839 1035 1037
* 839 107
spec 1013 107 1014
* 1030 107
* 1032 122
= 1042 396
refl 1041
law 1044
subst 1043 1030 839 1035 1045
= 1 1042
* 1032 1
* 230 242
= 1048 1049
* 794 1
* 255 59
= 1051 1052
all 1053
spec 86 122 243
spec 1054 107 1055
spec 1050 107 1056
subst 1047 1041 569 1057 1045
subst 1029 1041 1039 1046 1058
subst 1029 1039 1031 1040 1059
subst 1029 1031 840 1038 1060
refl 570
law 1062
subst 1028 569 840 1061 1063
subst 994 995 841 1027 1064
refl 571
law 1066
subst 993 570 841 1065 1067
subst 835 842 477 992 1068
mp 834 838 1069
mp 550 833 1070
mp 486 542 1071
mp 486 506 1072
mp 450 480 1073
= 477 320
imp 844 460
spec 105 477 243
spec 1076 320 1077
= 1 250
= 250 1
* 845 268
* 848 246
= 1082 1
* 51 268
* 396 268
+ 1084 1085
* 51 246
* 847 246
+ 1087 1088
= 1089 1
+ 268 1085
+ 246 1088
= 1092 737
= 1088 1
* 1 569
* 5 543
= 1096 59
refl 1095
law 1098
subst 1097 569 840 1061 1099
* 847 1
* 5 979
= 1101 1102
spec 85 122 879
spec 1103 268 1104
subst 1094 1095 841 1100 1105
refl 1091
law 1107
subst 1093 1085 841 1106 1108
+ 1 1088
= 1089 1110
spec 56 268 243
refl 1086
law 1113
subst 1111 1084 268 1112 1114
subst 1090 1091 851 1109 1115
* 848 1
+ 55 1101
= 1117 1118
+ 51 5
* 1120 1
+ 55 59
= 1121 1122
all 1123
spec 80 51 243
spec 1124 396 1125
spec 1119 268 1126
subst 1083 1086 851 1116 1127
subst 1083 851 842 855 1128
* 1 246
= 250 1130
refl 320
law 1132
subst 1131 284 845 987 1133
subst 1080 1081 842 1129 1134
subst 1079 320 842 1135 1133
subst 844 842 320 1136 991
mp 1075 1078 1137
mp 446 1074 1138
mp 294 440 1139
mp 254 287 1140
mp 236 245 1141
intro 1142
intro 1143
intro 1144
gen 1145
gen 1146
gen 1147
gen 1148
gen 1149
intro 1150
= 25 107
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 116 89
= 7 107
imp 1158 89
all 1159
imp 1160 89
imp 1157 1161
spec 212 5 243
spec 1162 17 1163
= 215 143
imp 1165 89
all 1166
imp 1167 89
spec 176 70 243
+ 69 1
= 1170 143
imp 1171 89
all 1172
imp 1173 89
s 141
+ 1175 1
* 107 17
= 1176 1177
imp 1178 89
all 1179
imp 1180 89
+ 1177 1
= 1182 5
imp 1183 89
all 1184
imp 1185 89
= 1176 5
imp 1187 89
all 1188
imp 1189 89
imp 1186 1190
imp 1181 1191
s 517
+ 1193 1
= 1194 17
imp 1195 89
all 1196
imp 1197 89
= 1194 5
imp 1199 89
all 1200
imp 1201 89
imp 103 1202
imp 1198 1203
all 1204
s 70
spec 120 1206 243
spec 1205 59 1207
spec 1192 70 1208
mp 219 1209 243
= 108 122
imp 1211 89
all 1212
imp 1213 89
= 1182 269
imp 1215 89
all 1216
imp 1217 89
imp 103 1218
imp 1214 1219
= 123 230
imp 1221 89
all 1222
imp 1223 89
= 142 231
imp 1225 89
all 1226
imp 1227 89
imp 103 1228
imp 1224 1229
all 1230
= 587 107
imp 1232 89
all 1233
imp 1234 89
= 657 143
imp 1236 89
all 1237
imp 1238 89
imp 103 1239
imp 1235 1240
all 1241
all 1242
spec 152 5 243
spec 1243 17 1244
spec 1231 1 1245
spec 1220 1 1246
mp 1155 1247 243
mp 92 1248 685
mp 1174 1210 1249
mp 1168 1169 1250
intro 1251
mp 1156 1164 1252
intro 1253
gen 1254
gen 1255
gen 1256
mp 229 1151 1257
intro 1258
= 1 5
imp 1260 89
spec 202 1 243
spec 201 5 1262
= 8 107
imp 1264 89
all 1265
imp 1266 89
imp 1157 1267
spec 193 5 243
spec 1268 1 1269
mp 187 1270 243
mp 191 1263 1271
= 17 1
imp 1273 116
spec 105 5 243
spec 1274 1 1275
refl 1
law 1277
subst 1260 1 5 243 1278
mp 99 1276 1279
mp 103 243 1280
intro 1281
mp 1261 1272 1282
intro 1283
gen 1284
gen 1285
mp 213 1259 1286
intro 1287
+ 17 51
+ 1289 1
+ 5 51
= 1290 1291
imp 1292 89
all 1293
imp 1294 89
+ 122 5
+ 1296 1
= 1297 18
imp 1298 89
all 1299
imp 1300 89
= 123 17
imp 1302 89
all 1303
imp 1304 89
imp 1301 1305
all 1306
spec 161 5 243
spec 1307 1 1308
spec 159 51 1309
= 164 1291
imp 1311 89
all 1312
imp 1313 89
= 1290 163
imp 1315 89
all 1316
imp 1317 89
+ 107 51
+ 1319 1
= 1320 220
imp 1321 89
all 1322
imp 1323 89
= 221 5
imp 1325 89
all 1326
imp 1327 89
= 1320 5
imp 1329 89
all 1330
imp 1331 89
imp 1328 1332
imp 1324 1333
+ 1 51
+ 122 51
+ 1336 1
= 1337 17
imp 1338 89
all 1339
imp 1340 89
= 1337 5
imp 1342 89
all 1343
imp 1344 89
imp 103 1345
imp 1341 1346
all 1347
spec 120 1291 243
spec 1348 6 1349
spec 1334 1335 1350
= 1291 6
= 1289 1
imp 1353 1332
spec 105 1291 243
spec 1354 6 1355
= 1 163
= 163 1
= 25 42
spec 15 5 243
spec 1359 51 1360
= 1 1289
+ 5 0
s 1363
+ 17 0
s 1365
= 1366 180
add0 5
law 1368
refl 1364
law 1370
subst 1367 1363 5 1369 1371
addS 5 0
law 1373
subst 1353 1364 6 1372 1374
refl 1291
law 1376
subst 1362 1291 6 1375 1377
subst 1358 1291 1120 1361 1378
refl 6
law 1380
subst 1357 6 1120 1379 1381
subst 1353 1120 6 1382 1361
mp 1352 1356 1383
mp 1318 1351 1384
= 7 1291
imp 1386 89
all 1387
imp 1388 89
= 221 163
imp 1390 89
all 1391
imp 1392 89
imp 199 1328
imp 1393 1394
= 277 5
imp 1396 89
all 1397
imp 1398 89
imp 103 1399
imp 281 1400
all 1401
spec 120 6 243
spec 1402 180 1403
spec 1395 1335 1404
mp 168 1405 243
= 180 1335
= 6 1
imp 1408 199
spec 105 180 243
spec 1409 1335 1410
= 1 1291
spec 15 1 243
spec 14 51 1413
refl 1335
law 1415
subst 1412 1335 773 1414 1416
= 1291 1
+ 1 0
s 1419
= 1364 180
add0 1
law 1422
refl 1420
law 1424
subst 1421 1419 1 1423 1425
addS 1 0
law 1427
subst 1418 1420 180 1426 1428
subst 1412 1335 180 1429 1416
subst 1408 1335 773 1414 1430
subst 1408 773 1335 1417 1431
mp 1407 1411 1432
mp 1389 1406 1433
mp 1314 1385 1434
mp 1295 1310 1435
intro 1436
gen 1437
gen 1438
mp 206 1288 1439
intro 1440
spec 185 1 243
mp 179 1442 243
= 277 107
imp 1444 89
all 1445
imp 1446 89
spec 1445 1 243
+ 276 5
= 1449 1
= 1 107
= 1 128
refl 130
law 1453
subst 1452 130 17 243 1454
refl 17
law 1456
subst 1451 17 130 1455 1457
= 1449 123
= 1 17
refl 5
law 1461
subst 1460 5 180 243 1462
+ 1 107
+ 51 1464
+ 107 180
+ 122 6
= 1 1467
= 1467 1
+ 107 773
+ 122 1120
= 1471 1
+ 51 108
+ 51 1296
= 1474 773
+ 1 122
= 123 1476
spec 15 107 243
spec 1477 1 1478
refl 1473
law 1480
subst 1475 108 1464 1479 1481
+ 122 773
+ 51 123
= 1483 1484
+ 230 8
+ 5 587
= 1486 1487
all 1488
spec 34 107 243
spec 1489 51 1490
spec 1485 1 1491
subst 1472 1473 1465 1482 1492
= 1467 123
refl 1466
law 1495
subst 1494 180 773 1431 1496
subst 1469 1470 1465 1493 1497
subst 1468 1466 1465 1498 1496
+ 51 107
+ 1500 1
+ 51 122
+ 1502 5
= 1503 1
+ 1502 1
= 1505 1484
+ 1120 1
+ 51 8
= 1507 1508
all 1509
spec 23 51 243
spec 1510 107 1511
spec 1506 1 1512
subst 1504 1473 1465 1482 1513
= 1449 13
= 276 1
spec 1477 51 1478
= 1 1336
= 1336 1
+ 107 0
s 1520
+ 122 0
s 1522
= 1523 180
add0 107
law 1525
refl 1521
law 1527
subst 1524 1520 107 1526 1528
addS 107 0
law 1530
subst 1519 1521 220 1529 1531
refl 1319
law 1533
subst 1518 1319 220 1532 1534
subst 1516 1319 1500 1517 1535
refl 221
law 1537
subst 1515 220 1500 1536 1538
subst 1450 1501 1465 1514 1539
subst 1450 1465 1466 1499 1540
subst 1459 180 5 1463 1541
subst 1450 130 17 1458 1542
mp 222 1448 1543
intro 1544
mp 1447 243 1545
intro 1546
gen 1547
mp 183 1443 1548
intro 1549
dne 1550
mp 225 243 1551
intro 1552
= 107 1
= 107 108
subst 1260 1 0 243 1278
= 1 1520
add0 17
law 1558
refl 1365
law 1560
subst 1557 1365 17 1559 1561
subst 1555 0 1 1556 1562
subst 1554 25 5 243 1563
mp 37 243 1564
intro 1565
dne 1566
mp 225 243 1567
intro 1568
mp 179 1553 1569
intro 1570
dne 1571
mp 225 243 1572
intro 1573
gen 1574
mp 102 243 1575
intro 1576
dne 1577
intro 1578
intro 1579
gen 1580
gen 1581
mp 203 1441 1582
intro 1583
imp 199 89
= 8 163
imp 1586 89
all 1587
imp 1588 89
imp 1585 1589
all 1590
imp 193 1591
all 1592
imp 97 89
= 8 0
imp 1595 89
all 1596
imp 1597 89
imp 1594 1598
all 1599
ind 193
spec 97 1 243
mp 97 243 1602
intro 1603
dne 1604
intro 1605
gen 1606
mp 1600 1601 1607
= 25 220
imp 1609 89
all 1610
imp 1611 89
= 8 276
imp 1613 89
all 1614
imp 1615 89
spec 170 1 243
spec 169 17 1617
= 123 5
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
= 8 122
imp 1624 89
all 1625
imp 1626 89
imp 1623 1627
spec 1628 1 243
= 277 6
imp 1630 89
all 1631
imp 1632 89
imp 1622 1633
spec 170 17 243
spec 1634 1 1635
mp 116 1636 243
subst 1399 180 5 1463 1637
mp 225 243 1638
intro 1639
mp 1157 1629 1640
mp 1267 1618 1641
subst 1616 180 5 1463 1642
mp 1612 243 1643
intro 1644
gen 1645
mp 183 1443 1646
intro 1647
dne 1648
mp 1589 243 1649
intro 1650
= 8 220
imp 1652 89
all 1653
imp 1654 89
spec 97 6 243
subst 1655 0 1 1556 1656
mp 1589 243 1657
intro 1658
mp 179 1651 1659
intro 1660
dne 1661
intro 1662
gen 1663
intro 1664
gen 1665
mp 1593 1608 1666
mp 194 1584 1667
intro 1668
= 180 0
imp 1670 89
= 6 180
imp 1672 89
all 1673
imp 1674 89
imp 1671 1675
imp 185 1676
all 1677
= 0 0
imp 1679 89
= 0 180
imp 1681 89
all 1682
imp 1683 89
imp 1680 1684
ind 185
refl 0
law 1687
mp 1679 243 1688
intro 1689
dne 1690
intro 1691
mp 1685 1686 1692
= 180 180
spec 1673 1 243
refl 180
law 1696
mp 1694 1695 1697
intro 1698
intro 1699
intro 1700
gen 1701
mp 1678 1693 1702
mp 186 1669 1703
intro 1704
nz 1
law 1706
+ 5 180
= 1708 1363
+ 1 6
= 1710 1419
= 6 0
imp 1711 1712
+ 1 163
= 1714 13
= 163 5
imp 1715 1716
all 1717
spec 46 180 243
spec 1718 0 1719
spec 1713 5 1720
+ 17 6
= 1722 1
+ 163 5
= 1724 1
= 1 1365
refl 1363
law 1727
subst 1726 1363 5 1369 1728
subst 1725 5 1363 1729 243
+ 51 13
= 1 1724
+ 51 17
+ 1733 5
= 1734 1
+ 51 18
= 1736 773
spec 1359 1 1360
refl 1508
law 1739
subst 1737 8 13 1738 1740
+ 1733 1
+ 51 25
= 1742 1743
spec 1510 5 1511
spec 1744 1 1745
subst 1735 1508 1731 1741 1746
= 1724 13
refl 7
law 1749
subst 1748 6 1120 1379 1750
subst 1725 1507 1731 1747 1751
subst 1732 7 1731 1752 1750
+ 5 773
+ 17 1120
= 1755 1
+ 17 773
= 1757 1743
+ 107 8
+ 5 108
= 1759 1760
all 1761
spec 34 5 243
spec 1762 51 1763
spec 1758 1 1764
subst 1756 1508 1731 1741 1765
= 1722 25
refl 1708
law 1768
subst 1767 180 773 1431 1769
subst 1723 1754 1731 1766 1770
subst 1723 1731 7 1753 1771
subst 1723 7 1363 1730 1772
mp 1709 1721 1773
mp 1670 1707 1774
mp 89 243 1775
intro 1776
gen 1777
mp 174 243 1778
intro 1779
dne 1780
intro 1781
gen 1782
mp 177 1705 1783
intro 1784
spec 1391 1 243
+ 220 5
= 1787 180
= 1 130
refl 25
law 1790
subst 1789 25 5 243 1791
subst 1460 5 25 1792 1462
= 1787 1
+ 51 42
s 25
s 130
= 1 1797
= 1797 1
+ 42 51
+ 5 107
+ 1801 51
= 1802 1
+ 1 1733
= 1754 1508
spec 34 1 243
spec 33 51 1806
spec 1805 17 1807
+ 1 1289
+ 5 1319
= 1810 8
= 108 1464
spec 15 17 243
spec 1812 51 1813
refl 1809
law 1815
subst 1811 1289 1733 1814 1816
+ 1801 1
= 1818 1760
spec 23 1 243
spec 22 17 1820
spec 1819 51 1821
subst 1803 1809 1804 1817 1822
subst 1803 1804 1795 1808 1823
s 42
= 1 1802
+ 42 0
s 1827
+ 1801 0
s 1829
= 1830 180
add0 42
law 1832
refl 1828
law 1834
subst 1831 1827 42 1833 1835
addS 42 0
law 1837
subst 1803 1828 1825 1836 1838
refl 1800
law 1840
subst 1826 1800 1825 1839 1841
= 1797 180
spec 1812 1 1813
refl 1796
law 1845
subst 1843 25 42 1844 1846
subst 1799 1825 1800 1842 1847
subst 1799 1800 1795 1824 1848
subst 1798 1796 1795 1849 1846
+ 1500 5
= 1851 1
+ 51 130
= 1853 773
refl 1743
law 1855
subst 1854 25 42 1844 1856
= 1501 1473
spec 1510 17 1511
spec 1858 1 1859
subst 1852 1743 1795 1857 1860
= 1787 13
= 220 1
= 1 1319
= 1319 1
= 1521 180
refl 1366
law 1867
subst 1866 1365 17 1559 1868
addS 17 0
law 1870
subst 1865 1366 163 1869 1871
refl 1289
law 1873
subst 1864 1289 163 1872 1874
subst 1863 1289 1733 1814 1875
refl 164
law 1877
subst 1862 163 1733 1876 1878
subst 1794 1742 1795 1861 1879
subst 1794 1795 1796 1850 1880
subst 1788 25 5 1793 1881
mp 165 1786 1882
intro 1883
mp 1393 243 1884
intro 1885
gen 1886
mp 102 243 1887
intro 1888
dne 1889
intro 1890
gen 1891
gen 1892
mp 171 1785 1893
intro 1894
spec 125 1 243
+ 108 5
= 1897 18
= 1297 108
= 1296 107
imp 1899 1900
+ 230 17
+ 1902 1
= 1903 8
= 1902 5
imp 1904 1905
all 1906
spec 40 108 243
spec 1907 17 1908
spec 1901 5 1909
+ 1296 17
= 1911 1
+ 1 1801
+ 128 5
= 1 1914
= 1914 1
+ 17 122
+ 1917 5
= 1918 1
+ 5 1464
spec 1762 1 1763
spec 32 107 1921
+ 17 1296
= 1923 25
refl 1760
law 1925
subst 1924 108 1464 1479 1926
+ 1917 1
+ 17 123
= 1928 1929
= 154 1759
all 1931
spec 23 5 243
spec 1932 107 1933
spec 1930 1 1934
subst 1919 1760 1920 1927 1935
subst 1919 1920 1913 1922 1936
= 1914 13
spec 1477 5 1478
refl 154
law 1940
subst 1938 130 1801 1939 1941
subst 1916 1818 1913 1937 1942
subst 1915 154 1913 1943 1941
+ 1464 5
+ 5 122
+ 1946 17
= 1947 1
+ 1 130
+ 5 128
= 1950 8
refl 1949
law 1952
subst 1951 130 1801 1939 1953
+ 1946 1
+ 5 123
= 1955 1956
spec 22 107 1820
spec 1957 5 1958
subst 1948 1949 1913 1954 1959
= 1911 42
refl 1897
law 1962
subst 1961 108 1464 1479 1963
subst 1912 1945 1913 1960 1964
subst 1912 1913 154 1944 1965
subst 1912 154 18 243 1966
mp 1898 1910 1967
mp 109 1896 1968
intro 1969
mp 127 243 1970
intro 1971
gen 1972
mp 157 243 1973
intro 1974
dne 1975
intro 1976
gen 1977
gen 1978
gen 1979
mp 162 1895 1980
intro 1981
= 599 141
imp 1983 89
all 1984
imp 1985 89
= 618 517
imp 1987 89
all 1988
imp 1989 89
+ 378 242
+ 517 1991
= 1992 141
spec 1988 1991 243
+ 380 64
+ 617 1995
= 1996 873
+ 230 5
= 1 230
+ 255 17
= 1 2000
refl 1998
law 2002
subst 2001 1998 122 243 2003
refl 122
law 2005
subst 1999 122 1998 2004 2006
* 2000 5
+ 380 2008
+ 617 2009
* 2000 1
= 2010 2011
= 1 1296
refl 108
law 2014
subst 2013 108 17 243 2015
subst 1451 17 108 2016 1457
= 2010 1
* 107 230
+ 378 2019
+ 910 2020
+ 64 2021
* 1998 108
* 2000 1296
= 1 2024
= 2024 1
+ 5 230
* 2027 1464
+ 17 255
* 2029 1946
= 2030 1
+ 64 378
+ 910 2019
+ 2032 2033
* 5 17
+ 2035 380
* 5 255
* 122 255
+ 2037 2038
+ 2036 2039
= 2040 1
+ 378 2033
+ 64 2042
+ 380 2039
+ 2035 2044
+ 2035 1
= 2045 2046
+ 2037 1
+ 380 2048
+ 380 1
+ 2037 2050
= 2049 2051
+ 2019 8
+ 2019 1
+ 5 2054
= 2053 2055
all 2056
spec 34 378 243
spec 2057 910 2058
spec 2052 2019 2059
refl 2043
law 2061
subst 2047 2042 2021 2060 2062
+ 2036 1
+ 2035 2050
= 2064 2065
* 17 107
+ 2067 5
+ 2068 1
+ 2067 8
= 2069 2070
all 2071
spec 23 64 243
spec 2072 378 2073
spec 2066 2033 2074
subst 2041 2043 2022 2063 2075
* 5 1464
* 230 1464
+ 2077 2078
* 17 1946
* 255 1946
+ 2080 2081
= 2082 1
+ 2032 2078
+ 2036 2081
= 2085 2064
= 2081 1
+ 979 517
+ 794 617
= 2089 1
+ 910 517
+ 2037 617
= 2092 2048
* 255 1
* 1 255
= 2094 2095
spec 66 230 243
spec 2096 107 2097
refl 2091
law 2099
subst 2093 517 2019 2098 2100
+ 1 617
= 2089 2102
spec 2096 1 2097
refl 2088
law 2105
subst 2103 979 910 2104 2106
subst 2090 2091 2033 2101 2107
* 255 8
+ 794 2094
= 2109 2110
* 600 8
* 600 5
* 600 1
+ 2113 2114
= 2112 2115
all 2116
spec 74 230 243
spec 2117 1 2118
spec 2111 107 2119
subst 2087 2088 2033 2108 2120
refl 2084
law 2122
subst 2086 2078 2033 2121 2123
+ 1 2081
= 2082 2125
= 2080 1
+ 59 378
+ 69 380
+ 1 380
= 2129 2130
* 1 17
= 70 2132
spec 66 5 243
spec 2133 1 2134
refl 2128
law 2136
subst 2131 59 64 2135 2137
* 107 8
+ 143 882
= 2139 2140
all 2141
spec 74 5 243
spec 2142 1 2143
spec 72 107 2144
subst 2127 2128 2032 2138 2145
refl 2079
law 2147
subst 2126 2077 2032 2146 2148
subst 2083 2084 2034 2124 2149
* 2029 1
+ 70 2094
= 2151 2152
* 130 1
+ 882 59
= 2154 2155
all 2156
spec 80 5 243
spec 2157 230 2158
spec 2153 1464 2159
subst 2031 2079 2034 2150 2160
subst 2031 2034 2022 2076 2161
* 2027 108
* 2029 1296
= 2164 2151
refl 2163
law 2166
subst 2165 108 1464 1479 2167
* 1 1296
= 2024 2169
+ 1 255
= 666 2171
spec 15 230 243
spec 2172 5 2173
refl 2023
law 2175
subst 2170 1998 2027 2174 2176
subst 2026 2163 2028 2168 2177
subst 2026 2028 2022 2162 2178
subst 2025 2023 2022 2179 2176
+ 910 378
+ 64 2181
+ 2019 2182
+ 2037 380
+ 2035 2184
+ 2038 2185
= 2186 1
+ 2019 2181
+ 64 2188
+ 2038 2184
+ 2035 2190
= 2191 2046
= 2190 1
+ 2019 378
+ 910 2194
+ 2038 380
+ 2037 2196
= 2197 2048
+ 2038 1
+ 1 2038
= 2199 2200
spec 15 2019 243
spec 2201 378 2202
refl 2195
law 2204
subst 2198 2194 2020 2203 2205
+ 2038 2048
+ 2037 2199
= 2207 2208
* 230 600
+ 2210 8
+ 2210 1
+ 5 2212
= 2211 2213
all 2214
spec 34 2019 243
spec 2215 910 2216
spec 2209 378 2217
subst 2193 2195 2021 2206 2218
refl 2189
law 2220
subst 2192 2188 2021 2219 2221
+ 2038 2046
+ 2035 2199
= 2223 2224
spec 2215 64 2216
spec 2225 2181 2226
subst 2187 2189 2022 2222 2227
* 1998 1
+ 378 2229
+ 2019 2230
+ 2038 2009
= 2232 2199
= 2009 1
+ 64 910
+ 378 2235
+ 2035 2037
+ 380 2237
= 2238 1
+ 378 910
+ 64 2240
+ 380 2037
+ 2035 2242
= 2243 2046
= 2050 2130
spec 15 378 243
spec 2245 910 2246
refl 2241
law 2248
subst 2244 2240 2181 2247 2249
+ 380 2046
= 2251 2065
spec 2057 64 2058
spec 2252 910 2253
subst 2239 2241 2182 2250 2254
= 2009 2050
= 2008 1
* 2027 1
* 2029 5
= 2259 1
+ 59 979
+ 69 794
= 2262 1
+ 64 979
+ 2035 794
= 2265 2046
refl 2264
law 2267
subst 2266 979 910 2104 2268
+ 1 794
= 2262 2270
refl 2261
law 2272
subst 2271 59 64 2135 2273
subst 2263 2264 2235 2269 2274
spec 2153 1 2159
subst 2260 2261 2235 2275 2276
= 2008 64
refl 2229
law 2279
subst 2278 1998 2027 2174 2280
subst 2257 2258 2235 2277 2281
refl 2230
law 2283
subst 2256 2229 2235 2282 2284
subst 2234 2236 2182 2255 2285
refl 2231
law 2287
subst 2233 2230 2182 2286 2288
+ 1 2009
= 2010 2290
+ 517 2230
refl 2292
law 2293
subst 2291 517 2019 2098 2294
subst 2018 2231 2183 2289 2295
subst 2018 2183 2022 2228 2296
subst 2018 2022 2023 2180 2297
subst 2012 108 17 2017 2298
subst 1997 1998 122 2007 2299
mp 1993 1994 2300
intro 2301
mp 1990 243 2302
intro 2303
gen 2304
mp 111 243 2305
intro 2306
dne 2307
mp 1986 243 2308
intro 2309
gen 2310
mp 126 243 2311
intro 2312
dne 2313
intro 2314
intro 2315
gen 2316
gen 2317
gen 2318
gen 2319
mp 153 1982 2320
intro 2321
+ 230 107
+ 2323 1
= 2324 128
imp 2325 89
all 2326
imp 2327 89
+ 255 122
+ 2329 1
= 2330 2323
imp 2331 89
all 2332
imp 2333 89
+ 2323 8
= 2335 128
spec 2332 8 243
+ 2329 18
= 2338 1464
+ 2000 1
= 2338 2340
= 2338 1
+ 107 230
+ 5 2343
+ 1 2344
+ 1998 108
+ 2000 1296
= 1 2347
= 2347 1
+ 2027 1464
+ 2029 1946
= 2351 1
+ 1 2343
+ 5 2353
spec 32 2343 1921
+ 230 1464
+ 5 2356
+ 255 1946
+ 17 2358
= 2359 25
= 2358 1
+ 1 2323
+ 5 2329
= 2363 8
spec 2172 107 2173
refl 2362
law 2366
subst 2364 2323 2343 2365 2367
+ 255 8
+ 5 666
= 2369 2370
+ 600 8
+ 600 1
+ 5 2373
= 2372 2374
all 2375
spec 34 230 243
spec 2376 1 2377
spec 2371 107 2378
subst 2361 2362 2353 2368 2379
refl 2357
law 2381
subst 2360 2356 2353 2380 2382
+ 2029 1
+ 17 666
= 2384 2385
spec 1932 230 1933
spec 2386 1464 2387
subst 2352 2357 2354 2383 2388
subst 2352 2354 2345 2355 2389
+ 2027 108
+ 2029 1296
= 2392 2384
refl 2391
law 2394
subst 2393 108 1464 1479 2395
+ 1 1296
= 2347 2397
refl 2346
law 2399
subst 2398 1998 2027 2174 2400
subst 2349 2391 2350 2396 2401
subst 2349 2350 2345 2390 2402
subst 2348 2346 2345 2403 2400
+ 2343 13
+ 122 255
+ 5 17
+ 2406 2407
= 2408 1
+ 1 2027
+ 107 2410
+ 5 2029
+ 122 2412
= 2413 1
+ 107 2027
+ 1 2415
+ 122 2029
+ 5 2417
= 2418 8
+ 122 25
= 2420 1929
spec 1489 5 1490
spec 2421 230 2422
refl 2416
law 2424
subst 2419 2415 2344 2423 2425
+ 122 8
= 2427 1956
spec 1489 1 1490
spec 2428 2027 2429
subst 2414 2416 2345 2426 2430
+ 230 13
+ 107 2432
+ 255 2407
+ 122 2434
= 2435 123
= 2434 1
+ 1 1998
+ 5 2000
= 2439 8
refl 2438
law 2441
subst 2440 1998 2027 2174 2442
spec 2371 5 2378
subst 2437 2438 2410 2443 2444
refl 2433
law 2446
subst 2436 2432 2410 2445 2447
+ 2406 1
+ 122 666
= 2449 2450
+ 1998 1
= 2452 1486
all 2453
spec 23 107 243
spec 2454 230 2455
spec 2451 13 2456
subst 2409 2433 2411 2448 2457
subst 2409 2411 2345 2431 2458
+ 2343 8
+ 2406 18
= 2461 2449
refl 2460
law 2463
subst 2462 8 13 1738 2464
+ 1 18
= 2338 2466
refl 2335
law 2468
subst 2467 2323 2343 2365 2469
subst 2342 2460 2405 2465 2470
subst 2342 2405 2345 2459 2471
subst 2342 2345 2346 2404 2472
subst 2341 108 17 2017 2473
subst 2339 1998 122 2007 2474
mp 2336 2337 2475
intro 2476
mp 2334 243 2477
intro 2478
gen 2479
mp 111 243 2480
intro 2481
dne 2482
mp 2328 243 2483
intro 2484
gen 2485
mp 126 243 2486
intro 2487
dne 2488
intro 2489
intro 2490
gen 2491
gen 2492
gen 2493
gen 2494
mp 140 2322 2495
intro 2496
= 2427 17
spec 1233 8 243
+ 230 18
= 2500 1
= 2500 13
= 1 122
= 1 1902
refl 1296
law 2505
subst 2504 1296 107 243 2506
refl 107
law 2508
subst 2503 107 1296 2507 2509
+ 1 1946
+ 1902 5
= 1 2512
= 2512 1
+ 17 230
+ 2515 5
= 2516 1
+ 5 1476
spec 32 122 1921
+ 17 1998
= 2520 25
+ 1 230
= 587 2522
spec 15 122 243
spec 2523 1 2524
refl 1956
law 2526
subst 2521 123 1476 2525 2527
+ 2515 1
+ 17 587
= 2529 2530
spec 1932 122 1933
spec 2531 1 2532
subst 2517 1956 2518 2528 2533
subst 2517 2518 2511 2519 2534
= 2512 13
spec 2523 5 2524
refl 1297
law 2538
subst 2536 1296 1946 2537 2539
subst 2514 1955 2511 2535 2540
subst 2513 1297 2511 2541 2539
+ 122 13
+ 230 2407
= 2544 1
+ 5 1902
= 2546 8
refl 2397
law 2548
subst 2547 1296 1946 2537 2549
all 2371
spec 34 122 243
spec 2551 1 2552
spec 1488 5 2553
subst 2545 2397 2511 2550 2554
= 2500 587
refl 2427
law 2557
subst 2556 8 13 1738 2558
subst 2501 2543 2511 2555 2559
subst 2501 2511 1297 2542 2560
subst 2502 1296 107 2510 2561
subst 2501 108 17 2017 2562
mp 2498 2499 2563
intro 2564
mp 1235 243 2565
intro 2566
gen 2567
mp 111 243 2568
intro 2569
dne 2570
mp 1305 243 2571
intro 2572
gen 2573
mp 111 243 2574
intro 2575
dne 2576
intro 2577
intro 2578
gen 2579
gen 2580
gen 2581
mp 121 2497 2582
intro 2583
= 1363 1
spec 101 0 243
= 1365 1
subst 2587 5 1 243 1369
mp 2585 2586 2588
intro 2589
intro 2590
gen 2591
gen 2592
mp 106 2584 2593
intro 2594
spec 95 1 243
spec 3 1 243
mp 3 2596 2597
intro 2598
gen 2599
mp 98 2595 2600
intro 2601
= 1419 1
spec 90 0 243
mp 2603 2604 1423
intro 2605
gen 2606
mp 93 2602 2607
intro 2608
* 69 180
* 5 180
* 17 2611
= 2610 2612
imp 84 2613
all 2614
* 59 0
* 1 0
* 5 2617
= 2616 2618
ind 84
* 69 0
= 2621 1
= 0 1
* 5 0
* 17 0
= 2625 70
= 1 2624
mul0 1
law 2628
refl 2617
law 2630
subst 2627 2617 0 2629 2631
refl 2624
law 2633
subst 2626 0 2617 2632 2634
= 1 2625
mul0 5
law 2637
subst 2636 2624 0 2638 2634
subst 2623 2624 2618 2635 2639
mul0 59
law 2641
subst 2622 0 2618 2640 2642
mp 2619 2620 2643
* 1177 6
= 2645 1
+ 82 69
* 1177 5
+ 2648 1177
= 2649 1
+ 83 69
* 107 69
+ 2652 1177
= 2653 1
+ 59 5
* 17 2655
+ 69 17
* 107 2657
= 2658 882
* 17 6
= 1 2660
mulS 5 1
law 2662
refl 2611
law 2664
subst 2661 2611 2655 2663 2665
refl 2656
law 2667
subst 2659 2655 2611 2666 2668
= 1 2658
* 107 1170
+ 2652 882
= 2671 2672
* 122 8
+ 269 242
= 2674 2675
all 2676
spec 74 17 243
spec 2677 59 2678
spec 2673 5 2679
subst 2670 2656 2651 2680 2668
subst 2654 2656 2612 2669 2681
+ 1 1177
= 2649 2683
refl 2647
law 2685
subst 2684 82 83 243 2686
subst 2650 2651 2612 2682 2687
mulS 69 1
law 2689
subst 2646 2647 2612 2688 2690
intro 2691
gen 2692
mp 2615 2644 2693
gen 2694
gen 2695
mp 87 2609 2696
intro 2697
+ 107 17
* 2699 5
= 2700 1
* 1 18
* 5 2699
= 2703 1
+ 2132 64
+ 378 2035
= 2706 1
+ 70 64
+ 143 2035
= 2709 578
spec 66 1 243
spec 65 5 2711
refl 2708
law 2713
subst 2710 64 59 2712 2714
+ 1 2035
= 2706 2716
spec 65 17 2711
refl 2705
law 2719
subst 2717 2132 70 2718 2720
subst 2707 2708 77 2715 2721
* 5 108
+ 378 59
= 2723 2724
spec 74 1 243
spec 73 17 2726
spec 2725 5 2727
subst 2704 2705 77 2722 2728
* 2699 1
* 1 2699
= 2730 2731
spec 66 18 243
spec 2732 1 2733
subst 2701 2702 77 2729 2734
gen 2735
gen 2736
gen 2737
mp 81 2698 2738
intro 2739
* 17 1708
* 17 180
+ 69 2742
= 2741 2743
imp 72 2744
all 2745
* 5 1419
+ 59 2624
= 2747 2748
ind 72
* 17 1363
= 2751 1
= 69 1
+ 59 0
+ 69 0
= 2755 1170
refl 2754
law 2757
subst 2756 0 2624 2639 2758
= 1 2755
add0 59
law 2761
subst 2760 2754 59 2762 2758
subst 2753 2754 2748 2759 2763
= 2751 70
refl 2747
law 2766
subst 2765 1419 1 1423 2767
subst 2752 59 2748 2764 2768
mp 2749 2750 2769
* 107 1722
= 2771 1
* 17 9
s 18
* 107 2774
= 2775 1
+ 68 17
* 107 18
+ 2778 107
= 2779 1
+ 71 17
+ 1177 143
+ 2782 107
= 2783 1
+ 70 17
+ 69 2785
+ 143 107
+ 1177 2787
= 2788 1182
* 107 6
= 1 2790
mulS 17 1
law 2792
refl 2742
law 2794
subst 2791 2742 2785 2793 2795
refl 2786
law 2797
subst 2789 2785 2742 2796 2798
+ 2782 1
+ 1177 578
= 2800 2801
+ 1030 5
+ 2803 1
+ 1030 8
= 2804 2805
all 2806
spec 23 69 243
spec 2807 70 2808
spec 2802 17 2809
subst 2784 2786 2743 2799 2810
= 2779 1464
refl 2777
law 2813
subst 2812 68 71 243 2814
subst 2780 2781 2743 2811 2815
mulS 17 8
law 2817
subst 2776 2777 2743 2816 2818
= 2771 882
addS 5 1
law 2821
refl 2741
law 2823
subst 2820 1708 9 2822 2824
subst 2772 2773 2743 2819 2825
intro 2826
gen 2827
mp 2746 2770 2828
gen 2829
gen 2830
mp 75 2740 2831
intro 2832
* 180 5
= 2611 2834
imp 65 2835
all 2836
= 2617 48
ind 65
= 2624 1
* 0 5
= 1 2841
spec 49 1 243
refl 48
law 2844
subst 2842 48 0 2843 2845
subst 2840 0 48 2846 2629
mp 2838 2839 2847
= 2660 1
= 2657 1
+ 64 5
* 6 17
= 1 2852
spec 62 1 243
spec 61 5 2854
refl 2834
law 2856
subst 2853 2834 2851 2855 2857
= 2657 42
refl 2655
law 2860
subst 2859 59 64 243 2861
subst 2850 2851 2834 2858 2862
subst 2849 2655 2834 2863 2663
intro 2864
gen 2865
mp 2837 2848 2866
gen 2867
mp 67 2833 2868
intro 2869
* 6 180
+ 2611 180
= 2871 2872
imp 61 2873
all 2874
* 180 0
+ 2617 0
= 2876 2877
ind 61
* 6 0
= 2880 1
+ 2624 0
= 1 2882
add0 2617
law 2884
refl 2877
law 2886
subst 2883 2877 2617 2885 2887
subst 2623 2617 2877 2888 2632
mul0 180
law 2890
subst 2881 0 2877 2889 2891
mp 2878 2879 2892
* 163 6
= 2894 1
+ 58 6
* 163 5
+ 2897 163
= 2898 1
+ 60 6
+ 69 5
+ 2901 163
= 2902 1
+ 60 5
s 2904
+ 2901 17
s 2906
= 2907 1
+ 2655 1
s 2909
+ 2657 5
s 2911
= 2912 1
+ 2655 180
+ 2657 6
= 2915 1710
refl 2914
law 2917
subst 2916 2655 2611 2666 2918
= 1 2915
addS 2655 1
law 2921
subst 2920 2914 2910 2922 2918
subst 2913 2914 2872 2919 2923
= 2907 180
+ 2901 1
+ 1170 5
= 2926 2927
+ 1177 5
+ 2929 1
+ 1182 5
= 2930 2931
all 2932
spec 29 59 243
spec 2933 1 2934
spec 2928 5 2935
refl 2905
law 2937
subst 2925 2904 2909 2936 2938
subst 2908 2910 2872 2924 2939
addS 60 5
law 2941
subst 2903 2905 2872 2940 2942
= 2898 1714
refl 2896
law 2945
subst 2944 58 60 243 2946
subst 2899 2900 2872 2943 2947
mulS 6 1
law 2949
subst 2895 2896 2872 2948 2950
intro 2951
gen 2952
mp 2875 2893 2953
gen 2954
mp 63 2870 2955
intro 2956
* 51 180
= 2958 180
imp 56 2959
all 2960
* 51 0
= 2962 0
ind 56
mul0 51
law 2965
mp 2963 2964 2966
* 51 6
= 2968 1
+ 55 51
* 51 5
+ 2971 51
= 2972 1
+ 55 0
s 2974
+ 2971 0
s 2976
= 2977 1
s 55
s 2971
= 2980 180
refl 2979
law 2982
subst 2981 55 1 243 2983
= 2977 180
add0 55
law 2986
refl 2975
law 2988
subst 2985 2974 55 2987 2989
subst 2978 2979 180 2984 2990
addS 55 0
law 2992
subst 2973 2975 180 2991 2993
mulS 51 1
law 2995
subst 2969 2970 180 2994 2996
intro 2997
gen 2998
mp 2961 2967 2999
mp 57 2957 3000
intro 3001
* 5 51
= 3003 1
+ 2617 1
+ 2624 5
= 3006 1
= 3006 13
refl 3005
law 3009
subst 3008 2617 0 2629 3010
subst 3007 2 1 2597 3011
mulS 1 0
law 3013
subst 3004 3005 1 3012 3014
gen 3015
mp 54 3002 3016
intro 3017
* 0 180
= 3019 0
imp 49 3020
all 3021
* 0 0
= 3023 0
ind 49
mul0 0
law 3026
mp 3024 3025 3027
* 0 6
= 3029 1
+ 48 0
+ 2841 0
= 3032 1
add0 48
law 3034
subst 3033 48 0 243 3035
mulS 0 1
law 3037
subst 3030 3031 0 3036 3038
intro 3039
gen 3040
mp 3022 3028 3041
mp 50 3018 3042
intro 3043
= 108 25
= 107 17
imp 3045 3046
= 123 8
= 122 5
imp 3048 3049
all 3050
spec 40 17 243
spec 3051 5 3052
spec 3047 1 3053
= 130 1
= 1801 1
spec 14 5 1413
subst 3056 13 8 3057 243
subst 3055 42 8 3058 1844
mp 36 3054 3059
intro 3060
gen 3061
gen 3062
gen 3063
mp 47 3044 3064
intro 3065
+ 17 180
= 3067 1708
imp 3068 37
imp 38 3069
all 3070
= 1363 1419
imp 3072 99
ind 38
subst 2587 1419 1 1423 243
subst 1273 1363 1 3075 1729
intro 3076
mp 3073 3074 3077
= 1796 9
inj 25 8
law 3080
+ 107 6
= 3082 1
subst 3083 1708 9 2822 243
= 1 3082
addS 17 1
law 3086
refl 3067
law 3088
subst 3085 3067 1796 3087 3089
subst 1799 3067 9 3084 3090
mp 3079 3081 3091
mp 36 243 3092
intro 3093
intro 3094
gen 3095
mp 3071 3078 3096
gen 3097
gen 3098
mp 41 3066 3099
intro 3100
+ 107 18
= 3102 1
+ 2699 5
= 3104 1
+ 2407 1
+ 17 107
+ 3107 1
+ 17 108
= 3108 3109
spec 1932 17 1933
spec 3110 1 3111
= 3104 13
spec 1812 5 1813
refl 19
law 3115
subst 3113 18 2407 3114 3116
subst 3105 3106 31 3112 3117
= 1 3104
+ 2699 1
+ 107 25
= 3120 3121
= 1297 2427
all 3123
spec 23 17 243
spec 3124 5 3125
spec 3122 1 3126
subst 3119 19 20 3127 3116
subst 3103 19 31 3118 3128
gen 3129
gen 3130
gen 3131
mp 35 3101 3132
intro 3133
+ 17 13
+ 130 17
= 1 3136
spec 3124 1 3125
spec 1931 5 3138
refl 26
law 3140
subst 3137 26 3135 3139 3141
= 3102 108
refl 20
law 3144
subst 3143 8 13 1738 3145
subst 3103 3135 26 3142 3146
subst 3105 20 26 3147 3127
gen 3148
gen 3149
gen 3150
mp 30 3134 3151
intro 3152
+ 18 180
+ 17 1708
= 3154 3155
imp 21 3156
all 3157
+ 8 0
+ 5 1419
= 3159 3160
ind 21
+ 18 0
= 3163 1
= 18 25
= 1 1363
refl 1419
law 3167
subst 3166 1419 1 1423 3168
refl 8
law 3170
subst 3165 1 1419 3169 3171
add0 8
law 3173
subst 3164 8 3160 3172 3174
mp 3161 3162 3175
+ 2699 6
= 3177 1
s 19
s 3104
= 3180 1
s 20
s 3102
= 3183 1
+ 17 9
+ 107 2774
= 3186 108
= 1 1722
subst 3188 1708 9 2822 1769
refl 3185
law 3190
subst 3187 9 1708 3189 3191
= 1 3186
addS 17 8
law 3194
subst 3193 3185 3182 3195 3191
subst 3184 3185 3155 3192 3196
= 3180 180
refl 3179
law 3199
subst 3198 19 20 243 3200
subst 3181 3182 3155 3197 3201
addS 18 1
law 3203
subst 3178 3179 3155 3202 3204
intro 3205
gen 3206
mp 3158 3176 3207
gen 3208
gen 3209
mp 24 3153 3210
intro 3211
+ 180 5
= 1708 3213
imp 14 3214
all 3215
= 1419 2
ind 14
+ 0 5
= 1 3219
refl 2
law 3221
subst 3220 2 1 2597 3222
subst 2585 1 2 3223 1423
mp 3217 3218 3224
= 2774 1
s 13
+ 6 17
= 1 3228
spec 11 1 243
spec 10 5 3230
refl 3213
law 3232
subst 3229 3213 3227 3231 3233
= 2774 180
refl 9
law 3236
subst 3235 8 13 243 3237
subst 3226 3227 3213 3234 3238
subst 1723 9 3213 3239 2822
intro 3240
gen 3241
mp 3216 3225 3242
gen 3243
mp 16 3212 3244
intro 3245
+ 6 180
s 1708
= 3247 3248
imp 10 3249
all 3250
+ 180 0
= 3252 1420
ind 10
+ 6 0
= 3255 1
subst 1672 1 1419 3169 1697
add0 180
law 3258
subst 3256 180 1420 3257 3259
mp 3253 3254 3260
+ 163 6
= 3262 1
s 7
s 1724
= 3265 1
s 9
s 2774
= 3268 180
refl 3267
law 3270
subst 3269 9 1708 3189 3271
= 3265 180
refl 3264
law 3274
subst 3273 7 9 243 3275
subst 3266 3267 3248 3272 3276
addS 6 1
law 3278
subst 3263 3264 3248 3277 3279
intro 3280
gen 3281
mp 3251 3261 3282
gen 3283
mp 12 3246 3284
intro 3285
+ 0 180
= 3287 180
imp 3 3288
all 3289
+ 0 0
= 3291 0
ind 3
add0 0
law 3294
mp 3292 3293 3295
+ 0 6
= 3297 1
s 2
s 3219
= 3300 180
refl 3299
law 3302
subst 3301 2 1 243 3303
addS 0 1
law 3305
subst 3298 3299 180 3304 3306
intro 3307
gen 3308
mp 3290 3296 3309
mp 4 3286 3310"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n2 + n5) = (n0 * (n1 * n1))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ ((n1 * n1) * n3)) + n5) = ((n2 * n4) + n1)) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = (n0 * n4)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → ((∃ n5 : Nat, ((n2 + n5) = (n0 * (n1 * n1)))) → ((∃ n5 : Nat, (((Nat.succ ((n1 * n1) * n3)) + n5) = ((n2 * n4) + n1))) → (∃ n5 : Nat, ((n3 + n5) = (n0 * n4))))))))))) :=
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
