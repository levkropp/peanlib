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
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n7
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
s 2
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
v n5
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 32
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 72 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
= 24 75
imp 104 9
all 105
imp 106 9
s 49
v n8
* 108 109
s 108
+ 110 111
* 5 112
s 113
+ 114 3
= 115 55
imp 116 9
all 117
imp 118 9
+ 60 113
= 39 120
imp 121 9
all 122
imp 123 9
imp 124 9
imp 119 125
imp 126 9
imp 48 127
imp 107 128
all 129
all 130
s 39
+ 132 3
* 73 5
s 134
= 133 135
imp 136 9
all 137
imp 138 9
* 3 135
+ 140 39
= 13 141
imp 142 9
all 143
imp 144 9
imp 145 9
imp 139 146
imp 147 9
imp 148 9
imp 131 149
imp 150 9
imp 151 9
imp 22 152
imp 153 9
imp 154 9
all 155
imp 156 9
imp 157 9
all 158
imp 159 9
imp 160 9
imp 103 161
imp 162 9
imp 163 9
all 164
imp 165 9
* 108 32
+ 167 111
+ 168 3
= 169 5
imp 170 9
all 171
imp 172 9
imp 166 173
all 174
all 175
all 176"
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
+ 51 1
= 216 5
imp 217 89
all 218
imp 219 89
= 25 69
imp 221 89
all 222
imp 223 89
imp 220 224
all 225
all 226
= 70 5
imp 228 89
all 229
imp 230 89
imp 192 108
imp 231 232
all 233
all 234
s 51
+ 236 1
* 51 5
s 238
= 237 239
imp 240 89
all 241
imp 242 89
* 1 239
+ 244 51
= 17 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 243 250
imp 251 89
= 169 0
imp 253 89
all 254
imp 255 89
* 168 112
s 257
= 7 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 5
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
v n5
* 5 272
s 273
+ 274 1
s 168
* 276 112
s 277
= 275 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 273
= 127 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 271 291
imp 256 292
all 293
all 294
imp 252 89
imp 295 296
imp 297 89
imp 298 89
imp 252 299
imp 300 89
imp 301 89
all 302
imp 303 89
imp 304 89
all 305
imp 306 89
all 307
= 216 6
imp 309 89
all 310
imp 311 89
all 312
= 216 17
imp 314 89
all 315
imp 316 89
= 216 69
imp 318 89
all 319
imp 320 89
imp 220 321
imp 317 322
all 323
all 324
* 112 1
= 326 17
imp 327 89
all 328
imp 329 89
= 326 69
imp 331 89
all 332
imp 333 89
imp 330 334
all 335
all 336
all 337
imp 173 108
all 339
all 340
= 8 112
imp 342 89
all 343
imp 344 89
= 59 17
imp 346 89
all 347
imp 348 89
imp 345 349
imp 220 350
all 351
imp 121 89
imp 352 353
imp 354 89
imp 355 89
imp 220 356
imp 357 89
imp 358 89
all 359
imp 360 89
all 361
all 362
s 112
= 7 364
imp 365 89
all 366
imp 367 89
* 364 1
+ 369 5
= 370 17
imp 371 89
all 372
imp 373 89
imp 374 89
imp 368 375
imp 376 89
imp 377 89
all 378
imp 379 89
all 380
all 381
* 258 1
+ 383 5
= 384 127
imp 385 89
all 386
imp 387 89
imp 388 89
imp 262 389
imp 390 89
imp 391 271
all 392
all 393
all 394
all 395
imp 271 89
all 397
imp 398 89
all 399
all 400
all 401
imp 220 197
all 403
* 5 5
* 5 405
s 406
= 58 407
imp 408 89
all 409
imp 410 89
imp 220 411
all 412
* 112 17
* 414 59
* 148 70
= 415 416
all 417
all 418
all 419
all 420
= 216 127
imp 422 89
all 423
imp 424 89
= 8 127
imp 426 89
all 427
imp 428 89
= 59 272
imp 430 89
all 431
imp 432 89
imp 429 433
imp 220 434
all 435
= 25 112
imp 437 89
all 438
imp 439 89
= 7 17
imp 441 89
all 442
imp 443 89
* 168 272
s 445
* 446 5
* 364 272
s 448
* 449 1
s 450
= 447 451
imp 452 89
all 453
imp 454 89
imp 455 89
all 456
imp 457 89
imp 444 458
imp 440 459
imp 436 460
imp 425 461
all 462
all 463
all 464
all 465
s 70
* 5 467
+ 468 1
* 17 469
s 470
s 69
* 472 467
= 471 473
all 474
all 475
all 476
= 59 112
imp 478 89
all 479
imp 480 89
imp 204 481
imp 220 482
all 483
= 7 112
imp 485 89
all 486
imp 487 89
* 6 127
s 489
* 490 1
* 364 127
s 492
* 493 17
s 494
= 491 495
imp 496 89
all 497
imp 498 89
imp 488 499
all 500
imp 501 89
all 502
imp 503 89
imp 484 504
imp 317 505
all 506
all 507
s 369
+ 414 5
* 509 510
+ 17 511
* 1 510
+ 513 17
* 514 364
+ 515 5
= 512 516
all 517
all 518
all 519
all 520
= 169 493
imp 522 89
all 523
imp 524 89
* 1 493
+ 526 17
= 272 527
imp 528 89
all 529
imp 530 89
imp 531 89
imp 525 532
imp 533 89
* 493 1
= 535 5
imp 536 89
all 537
imp 538 89
+ 272 5
= 540 527
imp 541 89
all 542
imp 543 89
imp 544 89
imp 525 545
imp 546 89
imp 539 547
imp 534 548
all 549
all 550
all 551
all 552
all 553
= 216 112
imp 555 89
all 556
imp 557 89
= 59 127
imp 559 89
all 560
imp 561 89
imp 345 562
imp 220 563
all 564
= 5 527
imp 566 89
all 567
imp 568 89
imp 569 89
imp 525 570
imp 571 89
= 169 272
imp 573 89
all 574
imp 575 89
v n6
* 168 577
s 578
= 7 579
imp 580 89
all 581
imp 582 89
v n7
* 1 579
+ 585 5
= 584 586
imp 587 89
all 588
imp 589 89
imp 590 89
imp 583 591
imp 592 89
= 112 586
imp 594 89
all 595
imp 596 89
imp 597 89
imp 583 598
imp 599 89
imp 593 600
imp 576 601
all 602
all 603
imp 604 89
imp 572 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 345 610
imp 565 611
imp 558 612
all 613
all 614
all 615
all 616
imp 271 429
all 618
all 619
all 620
all 621
imp 200 444
all 623
all 624
s 127
+ 626 1
s 272
= 627 628
imp 629 89
all 630
imp 631 89
* 626 5
+ 633 112
= 634 272
* 626 1
+ 636 17
= 637 272
imp 638 204
imp 635 639
imp 632 640
all 641
all 642
all 643
all 644
all 645
all 646
= 169 364
imp 648 89
all 649
imp 650 89
+ 369 17
= 652 127
imp 653 89
all 654
imp 655 89
imp 656 89
imp 651 657
imp 658 89
= 370 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 368 664
imp 665 89
imp 666 104
imp 659 667
all 668
all 669
all 670
all 671
imp 271 391
all 673
all 674
all 675
all 676
= 7 493
imp 678 89
all 679
imp 680 89
+ 526 5
= 272 682
imp 683 89
all 684
imp 685 89
imp 686 89
imp 681 687
imp 688 89
imp 689 104
imp 534 690
all 691
all 692
all 693
all 694
all 695
= 128 5
imp 697 89
all 698
imp 699 89
* 168 127
s 701
= 7 702
imp 703 89
all 704
imp 705 89
* 1 702
+ 707 5
= 112 708
imp 709 89
all 710
imp 711 89
imp 712 89
imp 706 713
imp 714 89
imp 593 715
imp 576 716
all 717
all 718
imp 719 89
all 720
imp 721 89
imp 700 722
imp 352 723
imp 220 724
all 725
all 726
all 727
all 728
+ 364 1
s 633
= 730 731
imp 732 89
all 733
imp 734 89
* 1 731
+ 736 112
= 17 737
imp 738 89
all 739
imp 740 89
imp 741 89
imp 735 742
imp 743 89
= 169 577
imp 745 89
all 746
imp 747 89
* 168 584
s 749
= 7 750
imp 751 89
all 752
imp 753 89
v n8
* 1 750
+ 756 5
= 755 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 754 762
imp 763 89
imp 764 271
imp 748 765
all 766
all 767
imp 768 89
imp 744 769
imp 770 89
imp 771 89
all 772
imp 773 89
imp 774 89
all 775
imp 776 89
all 777
all 778
all 779
all 780
* 168 755
s 782
= 7 783
imp 784 89
all 785
imp 786 89
v n9
* 1 783
+ 789 5
= 788 790
imp 791 89
all 792
imp 793 89
imp 794 89
imp 787 795
imp 796 89
imp 797 593
imp 576 798
all 799
all 800
= 169 112
imp 802 89
all 803
imp 804 89
= 272 708
imp 806 89
all 807
imp 808 89
imp 809 89
imp 706 810
imp 811 89
imp 812 593
imp 805 813
imp 801 814
all 815
all 816
all 817
all 818
all 819
all 820
all 821
* 5 584
s 823
+ 824 1
= 825 278
imp 826 89
all 827
imp 828 89
+ 283 823
= 127 830
imp 831 89
all 832
imp 833 89
imp 834 89
imp 829 835
imp 836 89
imp 271 837
imp 748 838
all 839
all 840
imp 744 89
imp 841 842
imp 843 89
imp 844 89
imp 252 845
imp 846 89
imp 847 89
all 848
imp 849 89
imp 850 89
all 851
imp 852 89
s 577
= 169 854
imp 855 89
all 856
imp 857 89
imp 858 838
all 859
all 860
* 112 272
s 862
+ 863 1
s 626
* 865 5
s 866
= 864 867
imp 868 89
all 869
imp 870 89
* 1 867
+ 872 862
= 17 873
imp 874 89
all 875
imp 876 89
imp 877 89
imp 871 878
imp 879 89
imp 880 89
imp 861 881
imp 882 89
imp 883 89
imp 252 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 889 89
all 890
imp 891 89
imp 853 892
all 893
all 894
all 895
imp 853 89
all 897
imp 898 89
all 899
all 900
* 5 577
s 902
+ 903 1
= 904 278
imp 905 89
all 906
imp 907 89
+ 283 902
= 127 909
imp 910 89
all 911
imp 912 89
imp 913 89
imp 908 914
imp 915 89
imp 271 916
imp 256 917
all 918
all 919
= 730 239
imp 921 89
all 922
imp 923 89
+ 244 112
= 17 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 932 89
imp 920 933
imp 934 89
imp 935 89
imp 252 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
= 1 51
imp 944 945
all 946
all 947
= 730 867
imp 949 89
all 950
imp 951 89
+ 872 112
= 17 953
imp 954 89
all 955
imp 956 89
imp 957 89
imp 952 958
imp 959 89
imp 960 89
imp 861 961
imp 962 89
imp 963 89
imp 252 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 969 89
all 970
imp 971 89
= 169 584
imp 973 89
all 974
imp 975 89
* 5 755
s 977
+ 978 1
= 979 278
imp 980 89
all 981
imp 982 89
+ 283 977
= 127 984
imp 985 89
all 986
imp 987 89
imp 988 89
imp 983 989
imp 990 89
imp 271 991
imp 976 992
all 993
all 994
* 628 5
s 996
= 730 997
imp 998 89
all 999
imp 1000 89
* 1 997
+ 1002 112
= 17 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1001 1008
imp 1009 89
imp 1010 89
imp 995 1011
imp 1012 89
imp 1013 89
imp 252 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
* 1 112
= 5 1023
imp 1024 89
imp 1022 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 972 1030
all 1031
all 1032
all 1033
= 627 997
imp 1035 89
all 1036
imp 1037 89
+ 1002 127
= 17 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1038 1044
imp 1045 89
imp 1046 89
imp 995 1047
imp 1048 89
imp 1049 89
imp 252 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 1022 104
imp 1058 1059
all 1060
all 1061
all 1062
all 1063
* 5 788
s 1065
+ 1066 1
= 1067 278
imp 1068 89
all 1069
imp 1070 89
+ 283 1065
= 127 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1071 1077
imp 1078 89
imp 271 1079
imp 748 1080
all 1081
all 1082
imp 1083 842
imp 1084 89
imp 1085 89
imp 252 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
+ 755 577
= 169 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 1080
all 1100
all 1101
* 272 112
s 1103
+ 1104 1
+ 577 127
s 1106
* 1107 5
s 1108
= 1105 1109
imp 1110 89
all 1111
imp 1112 89
* 1 1109
+ 1114 1103
= 17 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1113 1120
imp 1121 89
imp 1122 89
imp 1102 1123
imp 1124 89
imp 1125 89
imp 252 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 1094 1134
all 1135
all 1136
imp 853 1137
all 1138
all 1139
all 1140
= 169 755
imp 1142 89
all 1143
imp 1144 89
imp 1145 1080
all 1146
all 1147
* 854 5
s 1149
= 627 1150
imp 1151 89
all 1152
imp 1153 89
* 1 1150
+ 1155 127
= 17 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1154 1161
imp 1162 89
imp 1163 89
imp 1148 1164
imp 1165 89
imp 1166 89
imp 252 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 976 1080
all 1176
all 1177
imp 1178 1011
imp 1179 89
imp 1180 89
imp 252 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 1189 231
imp 1175 1190
imp 132 1191
all 1192
all 1193
all 1194
all 1195
all 1196
imp 853 220
all 1198
all 1199
imp 220 1200
all 1201
= 216 272
imp 1203 89
all 1204
imp 1205 89
imp 1189 108
imp 1175 1207
imp 132 1208
imp 1206 1209
all 1210
all 1211
all 1212
all 1213
all 1214
= 169 51
imp 1216 89
all 1217
imp 1218 89
imp 1219 292
all 1220
all 1221
* 236 5
s 1223
= 730 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 112
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1222 1238
imp 1239 89
imp 1240 89
imp 252 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
all 1249
s 236
* 5 1251
s 1252
+ 1253 1
= 1254 278
imp 1255 89
all 1256
imp 1257 89
+ 283 1252
= 127 1259
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
imp 1258 1264
imp 1265 89
imp 271 1266
imp 976 1267
all 1268
all 1269
imp 1270 1011
imp 1271 89
imp 1272 89
imp 252 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
s 1251
* 1282 755
s 1282
+ 1283 1284
* 5 1285
s 1286
+ 1287 1
= 1288 278
imp 1289 89
all 1290
imp 1291 89
+ 283 1286
= 127 1293
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
imp 1292 1298
imp 1299 89
imp 271 1300
imp 576 1301
all 1302
all 1303
* 364 5
s 1305
= 627 1306
imp 1307 89
all 1308
imp 1309 89
* 1 1306
+ 1311 127
= 17 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 1310 1317
imp 1318 89
imp 1319 89
imp 1304 1320
imp 1321 89
imp 1322 89
imp 252 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
imp 1281 1332
imp 1333 89
imp 1334 89
all 1335
hyp
* 1282 127
+ 1338 1284
+ 1339 1
= 1340 17
imp 1341 89
all 1342
imp 1343 89
imp 1219 1301
all 1345
all 1346
* 1282 577
+ 1348 1284
s 1349
+ 1350 1
= 1351 1224
imp 1352 89
all 1353
imp 1354 89
+ 1229 1349
= 17 1356
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 1355 1361
imp 1362 89
imp 1363 89
imp 1347 1364
imp 1365 89
imp 1366 89
imp 252 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
= 216 1339
imp 1376 89
all 1377
imp 1378 89
* 1282 272
+ 1380 1284
= 216 1381
imp 1382 89
all 1383
imp 1384 89
* 1282 788
+ 1386 1284
* 5 1387
s 1388
+ 1389 1
= 1390 278
imp 1391 89
all 1392
imp 1393 89
+ 283 1388
= 127 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
imp 1394 1400
imp 1401 89
imp 271 1402
imp 1219 1403
all 1404
all 1405
* 1282 584
+ 1407 1284
s 1408
+ 1409 1
= 1410 1224
imp 1411 89
all 1412
imp 1413 89
+ 1229 1408
= 17 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1414 1420
imp 1421 89
imp 1422 89
imp 1406 1423
imp 1424 89
imp 1425 89
imp 252 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 748 1403
all 1435
all 1436
imp 1437 842
imp 1438 89
imp 1439 89
imp 252 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
+ 1381 1
= 1449 5
imp 1450 89
all 1451
imp 1452 89
imp 1448 1453
imp 1434 1454
imp 317 1455
imp 1385 1456
= 216 1349
imp 1458 89
all 1459
imp 1460 89
v n10
* 1282 1462
+ 1463 1284
* 5 1464
s 1465
+ 1466 1
= 1467 278
imp 1468 89
all 1469
imp 1470 89
+ 283 1465
= 127 1472
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
imp 1471 1477
imp 1478 89
imp 271 1479
imp 1219 1480
all 1481
all 1482
= 627 1224
imp 1484 89
all 1485
imp 1486 89
+ 1229 127
= 17 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
imp 1487 1493
imp 1494 89
imp 1495 89
imp 1483 1496
imp 1497 89
imp 1498 89
imp 252 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 976 1480
all 1508
all 1509
imp 1510 1011
imp 1511 89
imp 1512 89
imp 252 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 1521 108
imp 1507 1522
imp 558 1523
imp 1461 1524
all 1525
* 1282 112
+ 1527 1284
= 216 1408
imp 1529 89
all 1530
imp 1531 89
v n11
* 1282 1533
+ 1534 1284
* 5 1535
s 1536
+ 1537 1
= 1538 278
imp 1539 89
all 1540
imp 1541 89
+ 283 1536
= 127 1543
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
imp 1542 1548
imp 1549 89
imp 271 1550
imp 1219 1551
all 1552
all 1553
imp 1554 1496
imp 1555 89
imp 1556 89
imp 252 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 976 1551
all 1566
all 1567
imp 1568 1011
imp 1569 89
imp 1570 89
imp 252 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1579 108
imp 1565 1580
imp 558 1581
imp 1532 1582
all 1583
all 1584
= 216 1285
imp 1586 89
all 1587
imp 1588 89
v n12
* 1282 1590
+ 1591 1284
* 5 1592
s 1593
+ 1594 1
= 1595 278
imp 1596 89
all 1597
imp 1598 89
+ 283 1593
= 127 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 1599 1605
imp 1606 89
imp 271 1607
imp 1145 1608
all 1609
all 1610
imp 1611 1164
imp 1612 89
imp 1613 89
imp 252 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 976 1608
all 1623
all 1624
imp 1625 1011
imp 1626 89
imp 1627 89
imp 252 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 1636 108
imp 1622 1637
imp 132 1638
imp 1589 1639
all 1640
all 1641
all 1642
spec 1214 1528 1337
spec 1643 51 1644
spec 1585 1 1645
spec 1526 1528 1646
spec 1457 5 1647
= 216 51
imp 1649 89
all 1650
imp 1651 89
imp 220 220
imp 1652 1653
imp 108 220
imp 317 1655
all 1656
spec 125 51 1337
spec 1657 51 1658
spec 1654 1528 1659
= 51 51
= 51 1
imp 1662 220
spec 110 51 1337
spec 1663 51 1664
refl 51
law 1666
mp 1661 1665 1667
mp 1652 1660 1668
+ 1338 1282
+ 51 1670
+ 1671 1
= 1672 1339
imp 1673 89
all 1674
imp 1675 89
= 216 1671
imp 1677 89
all 1678
imp 1679 89
+ 1380 1282
+ 51 1681
= 216 1682
imp 1683 89
all 1684
imp 1685 89
+ 1682 1
= 1687 5
imp 1688 89
all 1689
imp 1690 89
imp 1691 220
imp 1686 1692
+ 1527 1282
+ 51 1694
spec 1657 1695 1658
spec 1693 1528 1696
= 1695 1695
spec 1678 1694 1337
refl 1695
law 1700
mp 1698 1699 1701
intro 1702
mp 1680 1697 1703
= 1695 1528
= 1671 1
imp 1706 1691
spec 110 1695 1337
spec 1707 1528 1708
+ 112 112
+ 112 1710
+ 112 1711
+ 51 1712
+ 51 1713
+ 51 1714
+ 51 1715
+ 51 1716
= 1 1339
= 1339 1
+ 51 51
+ 51 1720
+ 51 1721
+ 51 1722
+ 1712 1723
+ 127 127
+ 127 1725
+ 127 1726
+ 1727 1723
= 1728 1
+ 51 1711
+ 51 1730
+ 51 1731
+ 51 1732
+ 51 1733
+ 112 1734
+ 51 1726
+ 51 1736
+ 51 1737
+ 51 1738
+ 51 1739
+ 127 1740
= 1741 1
+ 112 1733
+ 51 1743
+ 127 1739
+ 51 1745
= 1746 216
= 1745 1
+ 112 1732
+ 51 1749
+ 127 1738
+ 51 1751
= 1752 216
= 1751 1
+ 112 1731
+ 51 1755
+ 127 1737
+ 51 1757
= 1758 216
= 1757 1
+ 112 1730
+ 51 1761
+ 127 1736
+ 51 1763
= 1764 216
+ 127 216
+ 51 128
= 1766 1767
+ 272 8
+ 272 1
+ 5 1770
= 1769 1771
all 1772
spec 34 112 1337
spec 1773 51 1774
spec 1768 1711 1775
refl 1762
law 1777
subst 1765 1761 1713 1776 1778
spec 1768 1730 1775
subst 1760 1762 1714 1779 1780
refl 1756
law 1782
subst 1759 1755 1714 1781 1783
spec 1768 1731 1775
subst 1754 1756 1715 1784 1785
refl 1750
law 1787
subst 1753 1749 1715 1786 1788
spec 1768 1732 1775
subst 1748 1750 1716 1789 1790
refl 1744
law 1792
subst 1747 1743 1716 1791 1793
spec 1768 1733 1775
subst 1742 1744 1717 1794 1795
+ 1711 1723
+ 112 1797
+ 1726 1723
+ 127 1799
= 1800 128
= 1799 1
+ 51 1710
+ 51 1803
+ 51 1804
+ 51 1805
+ 51 1806
+ 112 1807
+ 51 1725
+ 51 1809
+ 51 1810
+ 51 1811
+ 51 1812
+ 127 1813
= 1814 1
+ 112 1806
+ 51 1816
+ 127 1812
+ 51 1818
= 1819 216
= 1818 1
+ 112 1805
+ 51 1822
+ 127 1811
+ 51 1824
= 1825 216
= 1824 1
+ 112 1804
+ 51 1828
+ 127 1810
+ 51 1830
= 1831 216
= 1830 1
+ 112 1803
+ 51 1834
+ 127 1809
+ 51 1836
= 1837 216
spec 1768 1710 1775
refl 1835
law 1840
subst 1838 1834 1730 1839 1841
spec 1768 1803 1775
subst 1833 1835 1731 1842 1843
refl 1829
law 1845
subst 1832 1828 1731 1844 1846
spec 1768 1804 1775
subst 1827 1829 1732 1847 1848
refl 1823
law 1850
subst 1826 1822 1732 1849 1851
spec 1768 1805 1775
subst 1821 1823 1733 1852 1853
refl 1817
law 1855
subst 1820 1816 1733 1854 1856
spec 1768 1806 1775
subst 1815 1817 1734 1857 1858
+ 1710 1723
+ 112 1860
+ 1725 1723
+ 127 1862
= 1863 128
= 1862 1
+ 51 112
+ 51 1866
+ 51 1867
+ 51 1868
+ 51 1869
+ 112 1870
+ 51 127
+ 51 1872
+ 51 1873
+ 51 1874
+ 51 1875
+ 127 1876
= 1877 1
+ 112 1869
+ 51 1879
+ 127 1875
+ 51 1881
= 1882 216
= 1881 1
+ 112 1868
+ 51 1885
+ 127 1874
+ 51 1887
= 1888 216
= 1887 1
+ 112 1867
+ 51 1891
+ 127 1873
+ 51 1893
= 1894 216
= 1893 1
+ 112 1866
+ 51 1897
+ 127 1872
+ 51 1899
= 1900 216
spec 1768 112 1775
refl 1898
law 1903
subst 1901 1897 1803 1902 1904
spec 1768 1866 1775
subst 1896 1898 1804 1905 1906
refl 1892
law 1908
subst 1895 1891 1804 1907 1909
spec 1768 1867 1775
subst 1890 1892 1805 1910 1911
refl 1886
law 1913
subst 1889 1885 1805 1912 1914
spec 1768 1868 1775
subst 1884 1886 1806 1915 1916
refl 1880
law 1918
subst 1883 1879 1806 1917 1919
spec 1768 1869 1775
subst 1878 1880 1807 1920 1921
+ 112 1723
+ 112 1923
+ 127 1723
+ 127 1925
= 1926 128
= 1925 1
+ 112 1722
+ 51 1929
+ 127 1722
+ 51 1931
= 1932 216
= 1931 1
+ 112 1721
+ 51 1935
+ 127 1721
+ 51 1937
= 1938 216
= 1937 1
+ 112 1720
+ 51 1941
+ 127 1720
+ 51 1943
= 1944 216
= 1943 1
+ 112 51
+ 51 1947
+ 127 51
+ 51 1949
= 1950 216
+ 1 127
= 128 1952
spec 15 112 1337
spec 1953 51 1954
refl 1948
law 1956
subst 1951 1947 1866 1955 1957
spec 1768 51 1775
subst 1946 1948 1867 1958 1959
refl 1942
law 1961
subst 1945 1941 1867 1960 1962
spec 1768 1720 1775
subst 1940 1942 1868 1963 1964
refl 1936
law 1966
subst 1939 1935 1868 1965 1967
spec 1768 1721 1775
subst 1934 1936 1869 1968 1969
refl 1930
law 1971
subst 1933 1929 1869 1970 1972
spec 1768 1722 1775
subst 1928 1930 1870 1973 1974
refl 1924
law 1976
subst 1927 1923 1870 1975 1977
+ 1725 1
+ 127 128
= 1979 1980
+ 540 1
= 1982 1769
all 1983
spec 23 112 1337
spec 1984 112 1985
spec 1981 1723 1986
subst 1865 1924 1871 1978 1987
subst 1865 1871 1807 1922 1988
refl 1861
law 1990
subst 1864 1860 1807 1989 1991
+ 1726 1
+ 127 1979
= 1993 1994
spec 1984 1710 1985
spec 1995 1723 1996
subst 1802 1861 1808 1992 1997
subst 1802 1808 1734 1859 1998
refl 1798
law 2000
subst 1801 1797 1734 1999 2001
+ 1727 1
+ 127 1993
= 2003 2004
spec 1984 1711 1985
spec 2005 1723 2006
subst 1729 1798 1735 2002 2007
subst 1729 1735 1717 1796 2008
+ 1712 1284
+ 1727 1284
= 2011 2003
= 1284 1
+ 1722 51
= 2014 1
+ 1721 51
+ 51 2016
= 2017 216
= 2016 1
+ 1720 51
+ 51 2020
= 2021 216
+ 1720 1
+ 51 216
= 2023 2024
+ 51 5
+ 2026 1
+ 51 8
= 2027 2028
all 2029
spec 23 51 1337
spec 2030 51 2031
spec 2025 51 2032
refl 2021
law 2034
subst 2022 2020 1721 2033 2035
+ 1721 1
+ 51 2023
= 2037 2038
spec 2030 1720 2031
spec 2039 51 2040
subst 2019 2021 1722 2036 2041
refl 2017
law 2043
subst 2018 2016 1722 2042 2044
+ 1722 1
+ 51 2037
= 2046 2047
spec 2030 1721 2031
spec 2048 51 2049
subst 2015 2017 1723 2045 2050
s 1722
= 1 2014
+ 1722 0
s 2054
= 2055 193
add0 1722
law 2057
refl 2055
law 2059
subst 2056 2054 1722 2058 2060
addS 1722 0
law 2062
subst 2015 2055 2052 2061 2063
refl 2014
law 2065
subst 2053 2014 2052 2064 2066
= 1284 193
= 1282 1
s 1721
= 1 2016
+ 1721 0
s 2072
= 2073 193
add0 1721
law 2075
refl 2073
law 2077
subst 2074 2072 1721 2076 2078
addS 1721 0
law 2080
subst 2019 2073 2070 2079 2081
refl 2016
law 2083
subst 2071 2016 2070 2082 2084
= 1282 193
= 1251 1
s 1720
= 1 2020
= 2020 1
+ 1720 0
s 2091
= 2092 193
add0 1720
law 2094
refl 2092
law 2096
subst 2093 2091 1720 2095 2097
addS 1720 0
law 2099
subst 2090 2092 2088 2098 2100
refl 2020
law 2102
subst 2089 2020 2088 2101 2103
= 1251 193
= 1 1720
= 1720 1
+ 51 0
s 2108
= 2109 193
add0 51
law 2111
refl 2109
law 2113
subst 2110 2108 51 2112 2114
addS 51 0
law 2116
subst 2107 2109 236 2115 2117
refl 1720
law 2119
subst 2106 1720 236 2118 2120
refl 1251
law 2122
subst 2105 236 1720 2121 2123
subst 2087 2088 2020 2104 2124
subst 2087 2020 1721 2033 2125
refl 1282
law 2127
subst 2086 1251 1721 2126 2128
subst 2069 2070 2016 2085 2129
subst 2069 2016 1722 2042 2130
refl 1284
law 2132
subst 2068 1282 1722 2131 2133
subst 2013 2052 2014 2067 2134
subst 2013 2014 1723 2051 2135
refl 2010
law 2137
subst 2012 1284 1723 2136 2138
+ 1 1284
= 1339 2140
= 1338 1
* 1722 112
* 1722 127
= 2144 1
* 51 112
* 1721 112
+ 2146 2147
* 51 127
* 1721 127
+ 2149 2150
= 2151 1
+ 112 2147
+ 127 2150
= 2154 128
= 2150 1
* 1720 112
+ 2146 2157
* 1720 127
+ 2149 2159
= 2160 1
+ 112 2157
+ 127 2159
= 2163 128
= 2159 1
+ 2146 2146
+ 2149 2149
= 2167 1
+ 112 2146
+ 127 2149
= 2170 128
spec 56 112 1337
refl 2169
law 2173
subst 2171 2146 112 2172 2174
+ 1 2149
= 2167 2176
refl 2166
law 2178
subst 2177 2146 112 2172 2179
subst 2168 2169 1710 2175 2180
* 1720 1
+ 55 55
= 2182 2183
* 2026 1
+ 55 59
= 2185 2186
all 2187
spec 80 51 1337
spec 2188 51 2189
spec 2184 112 2190
subst 2165 2166 1710 2181 2191
refl 2162
law 2193
subst 2164 2157 1710 2192 2194
+ 1 2159
= 2160 2196
refl 2158
law 2198
subst 2197 2146 112 2172 2199
subst 2161 2162 1711 2195 2200
* 1721 1
+ 55 2182
= 2202 2203
spec 2188 1720 2189
spec 2204 112 2205
subst 2156 2158 1711 2201 2206
refl 2153
law 2208
subst 2155 2147 1711 2207 2209
+ 1 2150
= 2151 2211
refl 2148
law 2213
subst 2212 2146 112 2172 2214
subst 2152 2153 1712 2210 2215
* 1722 1
+ 55 2202
= 2217 2218
spec 2188 1721 2189
spec 2219 112 2220
subst 2145 2148 1712 2216 2221
* 1 127
= 1338 2223
refl 1527
law 2225
subst 2224 1282 1722 2131 2226
subst 2142 2143 1712 2222 2227
refl 1528
law 2229
subst 2141 1527 1712 2228 2230
subst 1719 2010 1724 2139 2231
subst 1719 1724 1717 2009 2232
subst 1718 1528 1717 2233 2230
= 1671 216
= 1670 1
+ 1712 1722
+ 1727 1722
= 2238 1
+ 1711 1722
+ 112 2240
+ 1726 1722
+ 127 2242
= 2243 128
= 2242 1
+ 1710 1722
+ 112 2246
+ 1725 1722
+ 127 2248
= 2249 128
= 2248 1
+ 112 1929
+ 127 1931
= 2253 128
refl 2252
law 2255
subst 2254 1929 1869 1970 2256
spec 1981 1722 1986
subst 2251 2252 1879 2257 2258
subst 2251 1879 1806 1917 2259
refl 2247
law 2261
subst 2250 2246 1806 2260 2262
spec 1995 1722 1996
subst 2245 2247 1816 2263 2264
subst 2245 1816 1733 1854 2265
refl 2241
law 2267
subst 2244 2240 1733 2266 2268
spec 2005 1722 2006
subst 2239 2241 1743 2269 2270
subst 2239 1743 1716 1791 2271
+ 1712 1282
+ 1727 1282
= 2274 2003
refl 2273
law 2276
subst 2275 1282 1722 2131 2277
+ 1 1282
= 1670 2279
refl 1694
law 2281
subst 2280 1527 1712 2228 2282
subst 2236 2273 2237 2278 2283
subst 2236 2237 1716 2272 2284
subst 2235 1694 1716 2285 1701
subst 1706 1717 1528 2234 2286
mp 1705 1709 2287
mp 1676 1704 2288
mp 1379 1669 2289
mp 1379 1648 2290
imp 1145 1267
all 2292
all 2293
= 730 1150
imp 2295 89
all 2296
imp 2297 89
+ 1155 112
= 17 2299
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
imp 2298 2304
imp 2305 89
imp 2306 89
imp 2294 2307
imp 2308 89
imp 2309 89
imp 252 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 220
imp 748 1267
all 2320
all 2321
imp 2322 842
imp 2323 89
imp 2324 89
imp 252 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 220
all 2334
= 216 1251
imp 2336 89
all 2337
imp 2338 89
spec 1201 1251 1337
+ 51 236
= 2341 1251
spec 2337 236 1337
= 2341 1
= 1 1251
subst 2345 1251 1721 2126 2123
= 2341 216
refl 2341
law 2348
subst 2347 236 1720 2121 2349
subst 2344 1721 1251 2346 2350
mp 2342 2343 2351
intro 2352
mp 2339 2340 2353
spec 2335 17 2354
spec 2319 1 2355
mp 1281 2356 1337
mp 220 2291 2357
spec 1249 1528 1337
mp 1375 2358 2359
mp 1331 2360 1337
intro 2361
mp 1331 1337 1337
intro 2363
intro 2364
mp 1333 1337 2365
intro 2366
dne 2367
mp 1331 2362 2368
intro 2369
mp 1281 1337 1337
intro 2371
intro 2372
mp 1333 1337 2373
intro 2374
dne 2375
mp 1281 2370 2376
intro 2377
mp 1334 2378 1337
mp 1344 1337 2379
intro 2380
gen 2381
mp 1336 1337 2382
intro 2383
dne 2384
intro 2385
gen 2386
gen 2387
gen 2388
intro 2389
imp 1219 917
all 2391
all 2392
imp 2393 1238
imp 2394 89
imp 2395 89
imp 252 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
spec 56 1 1337
* 112 127
s 2406
+ 2407 1
= 2408 1224
imp 2409 89
all 2410
imp 2411 89
+ 1229 2406
= 17 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 2412 2418
imp 2419 89
imp 2420 89
imp 2393 2421
imp 2422 89
imp 2423 89
imp 252 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 944 2432
spec 895 1 1337
spec 894 0 2434
spec 2433 51 2435
spec 307 1 1337
mp 307 2436 2437
subst 2404 55 1 2405 2438
gen 2439
mp 1250 2390 2440
intro 2441
= 326 5
imp 2443 89
all 2444
imp 2445 89
imp 192 121
imp 2446 2447
spec 234 5 1337
spec 2448 1 2449
= 1770 127
imp 2451 89
all 2452
imp 2453 89
= 169 788
imp 2455 89
all 2456
imp 2457 89
* 5 1462
s 2459
+ 2460 1
= 2461 278
imp 2462 89
all 2463
imp 2464 89
+ 283 2459
= 127 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2465 2471
imp 2472 89
imp 271 2473
imp 2458 2474
all 2475
all 2476
+ 628 1
s 584
* 2479 5
s 2480
= 2478 2481
imp 2482 89
all 2483
imp 2484 89
* 1 2481
+ 2486 272
= 17 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 2485 2492
imp 2493 89
imp 2494 89
imp 2477 2495
imp 2496 89
imp 2497 89
imp 252 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 1145 2474
all 2507
all 2508
imp 2509 2307
imp 2510 89
imp 2511 89
imp 252 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 2446
imp 2506 2521
imp 2454 2522
+ 577 1
= 2524 272
imp 2525 89
all 2526
imp 2527 89
= 169 1462
imp 2529 89
all 2530
imp 2531 89
* 5 1533
s 2533
+ 2534 1
= 2535 278
imp 2536 89
all 2537
imp 2538 89
+ 283 2533
= 127 2540
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
imp 2539 2545
imp 2546 89
imp 271 2547
imp 2532 2548
all 2549
all 2550
s 755
* 2552 5
s 2553
= 627 2554
imp 2555 89
all 2556
imp 2557 89
* 1 2554
+ 2559 127
= 17 2560
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2558 2565
imp 2566 89
imp 2567 89
imp 2551 2568
imp 2569 89
imp 2570 89
imp 252 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 2458 2548
all 2580
all 2581
= 730 2481
imp 2583 89
all 2584
imp 2585 89
+ 2486 112
= 17 2587
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 2586 2592
imp 2593 89
imp 2594 89
imp 2582 2595
imp 2596 89
imp 2597 89
imp 252 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2606 231
imp 2579 2607
imp 2528 2608
all 2609
+ 584 1
= 2611 112
imp 2612 89
all 2613
imp 2614 89
= 169 1533
imp 2616 89
all 2617
imp 2618 89
* 5 1590
s 2620
+ 2621 1
= 2622 278
imp 2623 89
all 2624
imp 2625 89
+ 283 2620
= 127 2627
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 2626 2632
imp 2633 89
imp 271 2634
imp 2619 2635
all 2636
all 2637
s 788
* 2639 5
s 2640
= 627 2641
imp 2642 89
all 2643
imp 2644 89
* 1 2641
+ 2646 127
= 17 2647
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
imp 2645 2652
imp 2653 89
imp 2654 89
imp 2638 2655
imp 2656 89
imp 2657 89
imp 252 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 976 2635
all 2667
all 2668
imp 2669 1011
imp 2670 89
imp 2671 89
imp 252 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 231
imp 2666 2681
imp 2615 2682
all 2683
all 2684
v n13
* 5 2686
s 2687
+ 2688 1
= 2689 278
imp 2690 89
all 2691
imp 2692 89
+ 283 2687
= 127 2694
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
imp 2693 2699
imp 2700 89
imp 271 2701
imp 1145 2702
all 2703
all 2704
imp 2705 1164
imp 2706 89
imp 2707 89
imp 252 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 976 2702
all 2717
all 2718
imp 2719 1011
imp 2720 89
imp 2721 89
imp 252 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2730 231
imp 2716 2731
imp 132 2732
all 2733
all 2734
all 2735
spec 1196 127 1337
spec 2736 112 2737
spec 2685 17 2738
spec 2610 5 2739
spec 2523 1 2740
mp 132 2741 1337
mp 1175 2742 1337
mp 1189 2743 1337
mp 231 2450 2744
= 0 1
imp 2746 89
imp 220 2747
spec 189 0 1337
spec 2748 1 2749
imp 2520 220
imp 748 2548
all 2752
all 2753
imp 2754 842
imp 2755 89
imp 2756 89
imp 252 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 220
all 2766
spec 1201 127 1337
mp 1206 2768 1337
spec 2767 17 2769
spec 2751 1 2770
mp 1189 2771 1337
mp 220 2750 2772
= 1 5
refl 1
law 2775
subst 2774 1 0 1337 2776
mp 2746 2773 2777
intro 2778
mp 192 2745 2779
intro 2780
intro 2781
intro 2782
intro 2783
gen 2784
gen 2785
gen 2786
gen 2787
gen 2788
mp 1215 2442 2789
intro 2790
imp 972 220
all 2792
imp 1199 2793
all 2794
imp 944 220
all 2796
ind 1199
imp 256 838
all 2799
all 2800
imp 2801 933
imp 2802 89
imp 2803 89
imp 252 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 945
spec 947 5 1337
spec 2813 1 2814
mp 944 2815 1337
subst 2774 1 51 2816 2776
spec 92 51 1337
subst 220 51 1 2817 2818
intro 2819
gen 2820
mp 2797 2798 2821
= 169 2479
imp 2823 89
all 2824
imp 2825 89
imp 2826 992
all 2827
all 2828
s 628
* 2830 5
s 2831
= 730 2832
imp 2833 89
all 2834
imp 2835 89
* 1 2832
+ 2837 112
= 17 2838
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
imp 2836 2843
imp 2844 89
imp 2845 89
imp 2829 2846
imp 2847 89
imp 2848 89
imp 252 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 1148 2307
imp 2858 89
imp 2859 89
imp 252 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
= 5 2223
imp 2869 89
imp 2868 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2857 2875
imp 858 1080
all 2877
all 2878
imp 2879 961
imp 2880 89
imp 2881 89
imp 252 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 976 2474
all 2891
all 2892
imp 2893 1011
imp 2894 89
imp 2895 89
imp 252 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
* 1 272
= 5 2905
imp 2906 89
imp 2904 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2890 2912
all 2913
spec 1033 17 1337
spec 2914 5 2915
spec 2876 1 2916
mp 972 2917 1337
= 1 17
mp 1024 1337 1337
intro 2920
intro 2921
mp 1026 1337 2922
intro 2923
dne 2924
refl 5
law 2926
subst 2919 5 1023 2925 2927
spec 324 1 1337
spec 323 112 2929
imp 2868 220
spec 2931 1 1337
mp 1022 1337 1337
intro 2933
intro 2934
mp 1026 1337 2935
intro 2936
dne 2937
mp 1022 2932 2938
mp 220 2930 2939
mp 425 2940 1337
subst 220 1023 5 2928 2941
mp 317 1337 2942
intro 2943
gen 2944
mp 1029 2918 2945
intro 2946
dne 2947
intro 2948
gen 2949
intro 2950
gen 2951
mp 2795 2822 2952
intro 2953
gen 2954
mp 1202 2791 2955
intro 2956
imp 2765 89
all 2958
imp 748 2635
all 2960
all 2961
imp 2962 842
imp 2963 89
imp 2964 89
imp 252 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
spec 900 272 1337
spec 2976 1 2977
* 127 1
= 2979 112
imp 2980 89
all 2981
imp 2982 89
* 272 1
= 2984 5
imp 2985 89
all 2986
imp 2987 89
imp 2582 2495
imp 2989 89
imp 2990 89
imp 252 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
* 577 112
s 3000
+ 3001 1
= 3002 2481
imp 3003 89
all 3004
imp 3005 89
+ 2486 3000
= 17 3007
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
imp 3006 3012
imp 3013 89
imp 3014 89
imp 2582 3015
imp 3016 89
imp 3017 89
imp 252 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 2532 2635
all 3027
all 3028
* 584 127
s 3030
+ 3031 1
= 3032 2554
imp 3033 89
all 3034
imp 3035 89
+ 2559 3030
= 17 3037
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 3036 3042
imp 3043 89
imp 3044 89
imp 3029 3045
imp 3046 89
imp 3047 89
imp 252 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
= 730 2554
imp 3057 89
all 3058
imp 3059 89
+ 2559 112
= 17 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3060 3066
imp 3067 89
imp 3068 89
imp 3029 3069
imp 3070 89
imp 3071 89
imp 252 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
* 127 5
= 3081 1
imp 3080 3082
imp 3056 3083
imp 2619 2702
all 3085
all 3086
imp 3087 2655
imp 3088 89
imp 3089 89
imp 252 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
= 730 2641
imp 3099 89
all 3100
imp 3101 89
+ 2646 112
= 17 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3102 3108
imp 3109 89
imp 3110 89
imp 3087 3111
imp 3112 89
imp 3113 89
imp 252 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 104
imp 3098 3123
all 3124
v n14
* 5 3126
s 3127
+ 3128 1
= 3129 278
imp 3130 89
all 3131
imp 3132 89
+ 283 3127
= 127 3134
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 3133 3139
imp 3140 89
imp 271 3141
imp 976 3142
all 3143
all 3144
imp 3145 1047
imp 3146 89
imp 3147 89
imp 252 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 3145 1011
imp 3157 89
imp 3158 89
imp 252 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 104
imp 3156 3168
all 3169
all 3170
spec 1063 577 1337
spec 3171 127 3172
spec 3125 326 3173
spec 3084 17 3174
imp 576 2635
all 3176
all 3177
= 3032 1306
imp 3179 89
all 3180
imp 3181 89
+ 1311 3030
= 17 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 3182 3188
imp 3189 89
imp 3190 89
imp 3178 3191
imp 3192 89
imp 3193 89
imp 252 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
+ 1533 584
= 169 3203
imp 3204 89
all 3205
imp 3206 89
imp 3207 2635
all 3208
all 3209
* 584 112
s 3211
+ 3212 1
+ 788 272
s 3214
* 3215 5
s 3216
= 3213 3217
imp 3218 89
all 3219
imp 3220 89
* 1 3217
+ 3222 3211
= 17 3223
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
imp 3221 3228
imp 3229 89
imp 3230 89
imp 3210 3231
imp 3232 89
imp 3233 89
imp 252 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 2680 3242
imp 748 2702
all 3244
all 3245
imp 3246 842
imp 3247 89
imp 3248 89
imp 252 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
+ 1590 577
= 169 3258
imp 3259 89
all 3260
imp 3261 89
imp 3262 2702
all 3263
all 3264
* 755 112
s 3266
+ 3267 1
+ 1462 127
s 3269
* 3270 5
s 3271
= 3268 3272
imp 3273 89
all 3274
imp 3275 89
* 1 3272
+ 3277 3266
= 17 3278
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 3276 3283
imp 3284 89
imp 3285 89
imp 3265 3286
imp 3287 89
imp 3288 89
imp 252 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3257 3297
all 3298
+ 854 1
= 3300 2554
imp 3301 89
all 3302
imp 3303 89
+ 2559 577
= 17 3305
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
imp 3304 3310
imp 3311 89
imp 3312 89
imp 2551 3313
imp 3314 89
imp 3315 89
imp 252 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 2638 3111
imp 3325 89
imp 3326 89
imp 252 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 748 3142
all 3336
all 3337
imp 3338 842
imp 3339 89
imp 3340 89
imp 252 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
+ 2686 577
= 169 3350
imp 3351 89
all 3352
imp 3353 89
imp 3354 3142
all 3355
all 3356
+ 1533 127
s 3358
* 3359 5
s 3360
= 1105 3361
imp 3362 89
all 3363
imp 3364 89
* 1 3361
+ 3366 1103
= 17 3367
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
imp 3365 3372
imp 3373 89
imp 3374 89
imp 3357 3375
imp 3376 89
imp 3377 89
imp 252 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3349 3386
all 3387
all 3388
imp 3335 3389
v n15
* 5 3391
s 3392
+ 3393 1
= 3394 278
imp 3395 89
all 3396
imp 3397 89
+ 283 3392
= 127 3399
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 3398 3404
imp 3405 89
imp 271 3406
imp 748 3407
all 3408
all 3409
imp 3410 842
imp 3411 89
imp 3412 89
imp 252 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 1099 3407
all 3422
all 3423
imp 3424 1123
imp 3425 89
imp 3426 89
imp 252 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3421 3435
all 3436
all 3437
imp 3257 3438
all 3439
spec 1140 577 1337
spec 3440 272 3441
spec 3390 112 3442
mp 3324 3443 1337
spec 3299 5 3444
spec 3243 1 3445
mp 2765 3446 1337
subst 3202 540 127 1337 3447
mp 3026 3175 3448
mp 2999 3449 1337
= 326 326
= 2979 3081
imp 3452 89
spec 3453 1 1337
refl 326
law 3455
mp 3451 3454 3456
intro 3457
subst 2988 326 17 3450 3458
mp 2983 1337 3459
intro 3460
gen 3461
mp 2959 2978 3462
intro 3463
dne 3464
mp 330 1337 3465
intro 3466
gen 3467
mp 131 1337 3468
intro 3469
dne 3470
intro 3471
intro 3472
intro 3473
gen 3474
gen 3475
gen 3476
gen 3477
gen 3478
mp 1197 2957 3479
intro 3480
+ 755 854
= 169 3482
imp 3483 89
all 3484
imp 3485 89
imp 3486 1080
all 3487
all 3488
+ 577 626
s 3490
* 3491 5
s 3492
= 1105 3493
imp 3494 89
all 3495
imp 3496 89
* 1 3493
+ 3498 1103
= 17 3499
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 3497 3504
imp 3505 89
imp 3506 89
imp 3489 3507
imp 3508 89
imp 3509 89
imp 252 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 2890 3518
all 3519
imp 1136 3520
all 3521
imp 256 992
all 3523
all 3524
imp 3525 933
imp 3526 89
imp 3527 89
imp 252 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
+ 584 0
= 169 3537
imp 3538 89
all 3539
imp 3540 89
imp 3541 992
all 3542
all 3543
* 127 112
s 3545
+ 3546 1
+ 272 0
s 3548
* 3549 5
s 3550
= 3547 3551
imp 3552 89
all 3553
imp 3554 89
* 1 3551
+ 3556 3545
= 17 3557
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
imp 3555 3562
imp 3563 89
imp 3564 89
imp 3544 3565
imp 3566 89
imp 3567 89
imp 252 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3536 3576
all 3577
ind 1136
+ 755 0
= 169 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 1080
all 3585
all 3586
+ 577 0
s 3588
* 3589 5
s 3590
= 730 3591
imp 3592 89
all 3593
imp 3594 89
* 1 3591
+ 3596 112
= 17 3597
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 3595 3602
imp 3603 89
imp 3604 89
imp 3587 3605
imp 3606 89
imp 3607 89
imp 252 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
= 1 69
= 70 17
imp 256 1080
all 3619
all 3620
imp 3621 933
imp 3622 89
imp 3623 89
imp 252 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 945
spec 947 112 1337
spec 3633 1 3634
mp 3536 3635 1337
subst 2774 1 51 3636 2776
spec 53 5 1337
subst 3618 51 1 3637 3638
refl 59
law 3640
subst 3617 59 5 3639 3641
imp 576 1080
all 3643
all 3644
= 2478 1306
imp 3646 89
all 3647
imp 3648 89
+ 1311 272
= 17 3650
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
imp 3649 3655
imp 3656 89
imp 3657 89
imp 3645 3658
imp 3659 89
imp 3660 89
imp 252 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
+ 17 0
+ 112 0
= 1 3671
add0 17
law 3673
refl 3670
law 3675
subst 3672 3670 17 3674 3676
subst 3669 17 3670 3677 1337
subst 3616 5 59 3642 3678
intro 3679
gen 3680
mp 3578 3579 3681
imp 2826 2474
all 3683
all 3684
imp 3685 2846
imp 3686 89
imp 3687 89
imp 252 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 1145 2548
all 3697
all 3698
imp 3699 2307
imp 3700 89
imp 3701 89
imp 252 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
* 1 577
= 5 3711
imp 3712 89
imp 3710 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3696 3718
imp 858 2548
all 3720
all 3721
imp 3722 961
imp 3723 89
imp 3724 89
imp 252 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
* 1 584
= 5 3734
imp 3735 89
imp 2680 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3733 3741
all 3742
spec 1033 127 1337
spec 3743 5 3744
spec 3719 1 3745
mp 2890 3746 1337
+ 788 2479
= 169 3748
imp 3749 89
all 3750
imp 3751 89
imp 3752 2474
all 3753
all 3754
* 577 127
s 3756
+ 3757 1
+ 584 628
s 3759
* 3760 5
s 3761
= 3758 3762
imp 3763 89
all 3764
imp 3765 89
* 1 3762
+ 3767 3756
= 17 3768
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
imp 3766 3773
imp 3774 89
imp 3775 89
imp 3755 3776
imp 3777 89
imp 3778 89
imp 252 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
+ 1462 2552
= 169 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 2548
all 3793
all 3794
s 3482
* 3796 5
s 3797
= 730 3798
imp 3799 89
all 3800
imp 3801 89
* 1 3798
+ 3803 112
= 17 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 3802 3809
imp 3810 89
imp 3811 89
imp 3795 3812
imp 3813 89
imp 3814 89
imp 252 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
* 326 272
* 3081 577
= 3825 1
* 112 2905
* 127 902
= 3828 2979
subst 2919 5 2905 1337 2927
refl 3827
law 3831
subst 3829 2905 5 3830 3832
* 1 862
= 1 3828
= 3828 1
* 1023 272
* 5 127
* 3838 1
* 5 2979
= 3839 3840
spec 86 1 1337
spec 85 112 3842
spec 3841 272 3843
= 3825 3711
= 2979 2223
spec 66 112 1337
spec 3846 1 3847
refl 3824
law 3849
subst 3845 326 1023 3848 3850
= 1 3825
* 3081 1
* 127 59
= 3853 3854
* 272 5
* 3856 1
* 272 59
= 3857 3858
all 3859
spec 86 112 1337
spec 3860 1 3861
spec 3855 272 3862
subst 3852 3824 3827 3863 3850
subst 3836 3824 3837 3851 3864
subst 3836 3837 3834 3844 3865
subst 3835 3827 3834 3866 3832
subst 3826 3837 3834 3844 3851
subst 3826 3834 3827 3867 3868
subst 3826 3827 148 3833 3869
imp 576 2548
all 3871
all 3872
* 3030 788
s 3874
+ 3875 1
= 3876 1306
imp 3877 89
all 3878
imp 3879 89
+ 1311 3874
= 17 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 3880 3886
imp 3887 89
imp 3888 89
imp 3873 3889
imp 3890 89
imp 3891 89
imp 252 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
s 133
+ 127 168
+ 272 112
s 3903
= 3904 1
+ 17 127
+ 51 3906
+ 272 364
= 1 3908
= 3908 1
+ 51 17
+ 127 3911
+ 272 1866
= 3913 1
+ 51 133
+ 51 3903
= 3916 216
+ 1 272
= 1770 3918
spec 15 127 1337
spec 3919 17 3920
refl 3915
law 3922
subst 3917 133 3906 3921 3923
+ 272 216
+ 51 1770
= 3925 3926
+ 577 8
+ 5 2524
= 3928 3929
all 3930
spec 34 127 1337
spec 3931 51 3932
spec 3927 17 3933
subst 3914 3915 3907 3924 3934
= 3908 1770
= 364 1
+ 17 51
+ 1 112
= 113 3939
spec 15 17 1337
spec 3940 51 3941
= 1 1947
= 1947 1
s 3670
s 3671
= 3946 193
refl 3945
law 3948
subst 3947 3670 17 3674 3949
addS 17 0
law 3951
subst 3944 3945 168 3950 3952
refl 3938
law 3954
subst 3943 3938 168 3953 3955
subst 3937 3938 3911 3942 3956
refl 3902
law 3958
subst 3936 168 3911 3957 3959
subst 3910 3912 3907 3935 3960
subst 3909 3902 3907 3961 3959
+ 3906 51
+ 112 272
+ 3964 51
= 3965 1
+ 17 1872
+ 112 216
+ 51 113
= 3968 3969
+ 127 8
+ 5 128
= 3971 3972
all 3973
spec 34 17 1337
spec 3974 51 3975
spec 3970 127 3976
+ 17 1949
+ 272 51
+ 112 3979
= 3980 113
spec 3919 51 3920
refl 3978
law 3983
subst 3981 1949 1872 3982 3984
+ 3964 1
+ 112 1770
= 3986 3987
+ 127 5
+ 3989 1
= 3990 3971
all 3991
spec 23 17 1337
spec 3992 127 3993
spec 3988 51 3994
subst 3966 3978 3967 3985 3995
subst 3966 3967 3907 3977 3996
s 3906
= 1 3965
+ 3906 0
s 4000
+ 3964 0
s 4002
= 4003 193
add0 3906
law 4005
refl 4001
law 4007
subst 4004 4000 3906 4006 4008
addS 3906 0
law 4010
subst 3966 4001 3998 4009 4011
refl 3963
law 4013
subst 3999 3963 3998 4012 4014
= 3904 193
refl 3901
law 4017
subst 4016 133 3906 3921 4018
subst 3905 3998 3963 4015 4019
subst 3905 3963 3907 3997 4020
subst 3905 3907 3902 3962 4021
+ 788 584
= 169 4023
imp 4024 89
all 4025
imp 4026 89
imp 4027 2474
all 4028
all 4029
+ 584 272
s 4031
* 4032 5
s 4033
= 3002 4034
imp 4035 89
all 4036
imp 4037 89
* 1 4034
+ 4039 3000
= 17 4040
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 4038 4045
imp 4046 89
imp 4047 89
imp 4030 4048
imp 4049 89
imp 4050 89
imp 252 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
+ 1462 755
= 169 4060
imp 4061 89
all 4062
imp 4063 89
imp 4064 2548
all 4065
all 4066
s 1095
* 4068 5
s 4069
= 730 4070
imp 4071 89
all 4072
imp 4073 89
* 1 4070
+ 4075 112
= 17 4076
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 4074 4081
imp 4082 89
imp 4083 89
imp 4067 4084
imp 4085 89
imp 4086 89
imp 252 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
s 4060
= 169 4096
imp 4097 89
all 4098
imp 4099 89
imp 4100 2548
all 4101
all 4102
* 112 788
s 4104
+ 4105 1
s 4068
* 4107 5
s 4108
= 4106 4109
imp 4110 89
all 4111
imp 4112 89
* 1 4109
+ 4114 4104
= 17 4115
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
imp 4113 4120
imp 4121 89
imp 4122 89
imp 4103 4123
imp 4124 89
imp 4125 89
imp 252 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4095 4134
imp 858 2635
all 4136
all 4137
* 112 1462
s 4139
+ 4140 1
= 4141 867
imp 4142 89
all 4143
imp 4144 89
+ 872 4139
= 17 4146
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
imp 4145 4151
imp 4152 89
imp 4153 89
imp 4138 4154
imp 4155 89
imp 4156 89
imp 252 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 2973 4165
all 4166
spec 895 272 1337
spec 4167 133 4168
spec 4135 326 4169
= 3213 4070
imp 4171 89
all 4172
imp 4173 89
+ 4075 3211
= 17 4175
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
imp 4174 4180
imp 4181 89
imp 4182 89
imp 4067 4183
imp 4184 89
imp 4185 89
imp 252 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 3710 4194
spec 4195 1 1337
mp 2904 4196 1337
mp 4059 4170 4197
subst 3900 3901 3902 4022 4198
subst 3823 3824 148 3870 4199
intro 4200
mp 2906 1337 1337
intro 4202
intro 4203
mp 2908 1337 4204
intro 4205
dne 4206
mp 2906 4201 4207
intro 4208
mp 2904 1337 1337
intro 4210
intro 4211
mp 2908 1337 4212
intro 4213
dne 4214
mp 2904 4209 4215
intro 4216
mp 2909 4217 1337
mp 3787 1337 4218
intro 4219
gen 4220
mp 2911 3747 4221
intro 4222
dne 4223
intro 4224
gen 4225
intro 4226
gen 4227
mp 3522 3682 4228
intro 4229
gen 4230
gen 4231
gen 4232
mp 1141 3481 4233
intro 4234
= 627 2832
imp 4236 89
all 4237
imp 4238 89
+ 2837 127
= 17 4240
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
imp 4239 4245
imp 4246 89
imp 4247 89
imp 2829 4248
imp 4249 89
imp 4250 89
imp 252 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 2857 104
imp 4259 4260
all 4261
all 4262
imp 1062 4263
all 4264
= 627 239
imp 4266 89
all 4267
imp 4268 89
+ 244 127
= 17 4270
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
imp 4269 4275
imp 4276 89
imp 4277 89
imp 2801 4278
imp 4279 89
imp 4280 89
imp 252 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 2812 104
imp 4289 4290
all 4291
all 4292
ind 1062
= 17 1
imp 3536 945
spec 947 17 1337
spec 4296 1 4297
mp 2812 4298 1337
subst 2774 1 51 4299 2776
spec 4296 5 4297
mp 4289 4301 1337
subst 4295 51 1 4300 4302
intro 4303
intro 4304
gen 4305
gen 4306
mp 4293 4294 4307
= 17 2223
imp 4309 89
imp 2868 4310
imp 4311 89
imp 4312 89
all 4313
= 169 2552
imp 4315 89
all 4316
imp 4317 89
imp 4318 1080
all 4319
all 4320
s 854
* 4322 5
s 4323
= 730 4324
imp 4325 89
all 4326
imp 4327 89
* 1 4324
+ 4329 112
= 17 4330
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
imp 4328 4335
imp 4336 89
imp 4337 89
imp 4321 4338
imp 4339 89
imp 4340 89
imp 252 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 2477 2595
imp 4350 89
imp 4351 89
imp 252 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 4360 2907
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4349 4365
imp 858 2474
all 4367
all 4368
imp 4369 961
imp 4370 89
imp 4371 89
imp 252 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 976 2548
all 4381
all 4382
imp 4383 1011
imp 4384 89
imp 4385 89
imp 252 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 4394 3713
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4380 4399
all 4400
spec 1033 112 1337
spec 4401 17 4402
spec 4366 5 4403
mp 4259 4404 1337
= 17 2905
imp 4406 89
imp 4360 4407
imp 4408 89
imp 4409 89
all 4410
= 627 4324
imp 4412 89
all 4413
imp 4414 89
+ 4329 127
= 17 4416
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
imp 4415 4421
imp 4422 89
imp 4423 89
imp 4321 4424
imp 4425 89
imp 4426 89
imp 252 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
= 169 2639
imp 4436 89
all 4437
imp 4438 89
imp 4439 2474
all 4440
all 4441
s 2479
* 4443 5
s 4444
= 730 4445
imp 4446 89
all 4447
imp 4448 89
* 1 4445
+ 4450 112
= 17 4451
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
imp 4449 4456
imp 4457 89
imp 4458 89
imp 4442 4459
imp 4460 89
imp 4461 89
imp 252 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 2551 3069
imp 4471 89
imp 4472 89
imp 252 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 3713
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4470 4486
spec 3743 112 3744
spec 4487 5 4488
mp 4435 4489 1337
= 112 17
= 127 1
* 17 577
= 4493 1
= 1 112
mp 4406 1337 1337
intro 4496
intro 4497
mp 4408 1337 4498
intro 4499
dne 4500
refl 17
law 4502
subst 4495 17 2905 4501 4503
= 4493 3711
= 627 2481
imp 4506 89
all 4507
imp 4508 89
+ 2486 127
= 17 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 4509 4515
imp 4516 89
imp 4517 89
imp 2477 4518
imp 4519 89
imp 4520 89
imp 252 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
= 2478 2554
imp 4530 89
all 4531
imp 4532 89
+ 2559 272
= 17 4534
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
imp 4533 4539
imp 4540 89
imp 4541 89
imp 2551 4542
imp 4543 89
imp 4544 89
imp 252 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
imp 4481 4295
imp 4553 4554
imp 3335 104
imp 2666 4556
all 4557
spec 4558 5 1337
spec 4555 1 4559
= 112 273
imp 4561 89
imp 4529 4562
mp 4529 1337 1337
intro 4564
intro 4565
mp 4563 1337 4566
intro 4567
dne 4568
mp 4529 4560 4569
mp 4360 1337 1337
intro 4571
intro 4572
mp 4408 1337 4573
intro 4574
dne 4575
mp 4360 4570 4576
refl 273
law 4578
subst 4505 5 1 4577 4579
subst 4494 2905 17 4504 4580
mp 4561 1337 1337
intro 4582
intro 4583
mp 4563 1337 4584
intro 4585
dne 4586
subst 4492 273 17 4581 4587
mp 4491 1337 4588
intro 4589
gen 4590
mp 4411 4490 4591
intro 4592
dne 4593
mp 37 1337 4594
intro 4595
gen 4596
mp 4314 4405 4597
intro 4598
dne 4599
intro 4600
intro 4601
gen 4602
gen 4603
intro 4604
gen 4605
mp 4265 4308 4606
gen 4607
mp 1064 4235 4608
intro 4609
imp 4314 89
= 112 2905
imp 4612 89
imp 4360 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
* 628 17
s 4619
= 7 4620
imp 4621 89
all 4622
imp 4623 89
* 1 4620
+ 4625 5
= 112 4626
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
imp 4624 4631
imp 4632 89
imp 4633 89
all 4634
= 272 264
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
imp 262 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
all 4645
spec 401 5 1337
spec 4646 1 4647
spec 399 112 4648
= 127 3711
imp 4650 89
imp 4481 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
spec 4654 1 1337
= 127 245
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 243 4662
imp 4663 89
= 577 264
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 262 4669
imp 4670 89
= 577 1072
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 1071 4676
imp 4677 89
imp 4671 4678
imp 1145 4679
all 4680
all 4681
= 169 1150
imp 4683 89
all 4684
imp 4685 89
+ 1155 17
= 127 4687
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 4686 4692
imp 4693 89
imp 4694 89
imp 4682 4695
imp 4696 89
imp 4697 89
imp 4664 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
spec 4358 17 1337
* 51 17
s 4705
= 237 4706
imp 4707 89
all 4708
imp 4709 89
* 1 4706
+ 4711 51
= 112 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 4710 4717
imp 4718 89
* 276 127
s 4720
= 979 4721
imp 4722 89
all 4723
imp 4724 89
* 1 4721
+ 4726 977
= 272 4727
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
imp 4725 4732
imp 4733 89
imp 812 4734
imp 976 4735
all 4736
all 4737
imp 4738 4634
imp 4739 89
imp 4740 89
imp 4719 4741
imp 4742 89
spec 4701 5 1337
mp 4719 1337 1337
= 730 2552
imp 4746 89
all 4747
imp 4748 89
= 7 449
imp 4750 89
all 4751
imp 4752 89
* 1 449
+ 4754 5
= 577 4755
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
imp 4753 4760
imp 4761 89
s 364
* 4763 272
s 4764
= 1067 4765
imp 4766 89
all 4767
imp 4768 89
* 1 4765
+ 4770 1065
= 577 4771
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 4769 4776
imp 4777 89
imp 4762 4778
imp 4749 4779
* 276 577
s 4781
= 2461 4782
imp 4783 89
all 4784
imp 4785 89
* 1 4782
+ 4787 2459
= 584 4788
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
imp 4786 4793
imp 4794 89
imp 593 4795
imp 4439 4796
all 4797
spec 4798 5 1337
spec 4780 1 4799
= 2611 2479
imp 4801 89
all 4802
imp 4803 89
= 730 755
imp 4805 89
all 4806
imp 4807 89
+ 755 1
= 4809 5
imp 4810 89
all 4811
imp 4812 89
= 730 5
imp 4814 89
all 4815
imp 4816 89
imp 4813 4817
imp 4808 4818
= 627 17
imp 4820 89
all 4821
imp 4822 89
= 627 5
imp 4824 89
all 4825
imp 4826 89
imp 108 4827
imp 4823 4828
all 4829
spec 125 6 1337
spec 4830 577 4831
spec 4819 854 4832
mp 976 4833 1337
spec 102 577 1337
mp 4804 4834 4835
mp 2826 4800 4836
mp 812 4837 1337
intro 4838
intro 4839
gen 4840
gen 4841
mp 4738 1337 4842
mp 4633 4843 1337
intro 4844
mp 4740 4745 4845
intro 4846
mp 4743 4744 4847
intro 4848
mp 4703 4704 4849
intro 4850
mp 4360 1337 4851
* 2830 17
s 4853
= 904 4854
imp 4855 89
all 4856
imp 4857 89
* 1 4854
+ 4859 902
= 112 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4858 4865
imp 4866 89
= 627 4854
imp 4868 89
all 4869
imp 4870 89
+ 4859 127
= 112 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 4871 4877
imp 4878 89
* 4322 112
s 4880
= 2478 4881
imp 4882 89
all 4883
imp 4884 89
* 1 4881
+ 4886 272
= 127 4887
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
imp 4885 4892
imp 4893 89
= 7 4881
imp 4895 89
all 4896
imp 4897 89
+ 4886 5
= 127 4899
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
imp 4898 4904
imp 4905 89
imp 4906 4492
imp 4894 4907
* 4443 127
s 4909
= 169 4910
imp 4911 89
all 4912
imp 4913 89
* 1 4910
+ 4915 17
= 272 4916
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
imp 4914 4921
imp 4922 89
= 7 4910
imp 4924 89
all 4925
imp 4926 89
+ 4915 5
= 272 4928
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
imp 4927 4933
imp 4934 89
imp 4935 104
imp 4923 4936
all 4937
= 169 449
imp 4939 89
all 4940
imp 4941 89
+ 4754 17
= 577 4943
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
imp 4942 4948
imp 4949 89
imp 4762 104
imp 4950 4951
all 4952
all 4953
= 584 527
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
imp 525 4959
imp 4960 89
= 584 682
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 681 4966
imp 4967 89
imp 4968 104
imp 4961 4969
all 4970
all 4971
all 4972
spec 695 17 1337
spec 4973 5 4974
spec 4954 626 4975
spec 4938 112 4976
spec 4908 2905 4977
mp 4879 4978 1337
= 2478 628
imp 4980 89
all 4981
imp 4982 89
= 3300 854
imp 4984 89
all 4985
imp 4986 89
* 854 112
s 4988
= 7 4989
imp 4990 89
all 4991
imp 4992 89
* 1 4989
+ 4994 5
= 127 4995
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
imp 4993 5000
imp 5001 89
= 825 4881
imp 5003 89
all 5004
imp 5005 89
+ 4886 823
= 127 5007
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
imp 5006 5012
imp 5013 89
imp 5002 5014
imp 4987 5015
imp 2826 4735
all 5017
spec 5018 127 1337
spec 5016 1 5019
spec 92 626 1337
mp 4983 5020 5021
mp 4633 5022 1337
mp 4867 4979 5023
mp 4612 4852 5024
intro 5025
mp 4615 4657 5026
intro 5027
mp 4656 1337 5028
intro 5029
gen 5030
mp 4635 4649 5031
intro 5032
dne 5033
intro 5034
mp 960 1337 1337
intro 5036
intro 5037
mp 962 1337 5038
intro 5039
dne 5040
mp 960 5035 5041
intro 5042
mp 861 1337 1337
intro 5044
intro 5045
mp 962 1337 5046
intro 5047
dne 5048
mp 861 5043 5049
intro 5050
mp 963 1337 1337
intro 5052
intro 5053
mp 965 1337 5054
intro 5055
dne 5056
mp 963 5051 5057
intro 5058
mp 252 1337 1337
intro 5060
intro 5061
mp 965 1337 5062
intro 5063
dne 5064
mp 252 5059 5065
intro 5066
mp 966 5067 1337
mp 4618 1337 5068
intro 5069
gen 5070
mp 968 1337 5071
intro 5072
dne 5073
mp 4611 1337 5074
intro 5075
gen 5076
mp 971 1337 5077
intro 5078
dne 5079
intro 5080
gen 5081
gen 5082
gen 5083
mp 1034 4610 5084
intro 5085
= 5 51
= 17 51
= 627 4706
imp 5089 89
all 5090
imp 5091 89
+ 4711 127
= 112 5093
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
imp 5092 5098
imp 5099 89
= 7 4706
imp 5101 89
all 5102
imp 5103 89
+ 4711 5
= 112 5105
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
imp 5104 5110
imp 5111 89
= 112 1
imp 5112 5113
imp 5100 5114
s 2146
= 169 5116
imp 5117 89
all 5118
imp 5119 89
* 1 5116
+ 5121 17
= 127 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
imp 5120 5127
imp 5128 89
= 7 5116
imp 5130 89
all 5131
imp 5132 89
+ 5121 5
= 127 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5133 5139
imp 5140 89
imp 5141 104
imp 5129 5142
all 5143
= 577 527
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
imp 525 5149
imp 5150 89
= 577 682
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
imp 681 5156
imp 5157 89
imp 5158 104
imp 5151 5159
all 5160
all 5161
all 5162
spec 695 5 1337
spec 5163 1 5164
spec 693 0 5165
spec 5144 17 5166
spec 5115 51 5167
mp 932 5168 1337
mp 252 5169 1337
intro 5170
mp 932 1337 1337
intro 5172
intro 5173
mp 934 1337 5174
intro 5175
dne 5176
mp 932 5171 5177
intro 5178
mp 920 1337 1337
intro 5180
intro 5181
mp 934 1337 5182
intro 5183
dne 5184
mp 920 5179 5185
intro 5186
mp 935 1337 1337
intro 5188
intro 5189
mp 937 1337 5190
intro 5191
dne 5192
mp 935 5187 5193
intro 5194
mp 937 1337 5062
intro 5196
dne 5197
mp 252 5195 5198
intro 5199
mp 938 5200 1337
mp 5088 1337 5201
intro 5202
gen 5203
mp 940 1337 5204
intro 5205
dne 5206
mp 5087 1337 5207
intro 5208
gen 5209
mp 943 1337 5210
intro 5211
dne 5212
intro 5213
gen 5214
gen 5215
mp 948 5086 5216
intro 5217
imp 972 89
all 5219
imp 5220 89
imp 899 5221
all 5222
imp 944 89
all 5224
imp 5225 89
ind 899
spec 5224 51 1337
mp 307 5228 2437
intro 5229
mp 5226 5227 5230
imp 2857 89
all 5232
imp 5233 89
* 1 17
spec 5232 5235 1337
* 112 577
s 5237
+ 5238 1
= 5239 2832
imp 5240 89
all 5241
imp 5242 89
+ 2837 5237
= 17 5244
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
imp 5243 5249
imp 5250 89
imp 5251 89
imp 2829 5252
imp 5253 89
imp 5254 89
imp 252 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 1022 5263
* 112 584
s 5265
+ 5266 1
= 5267 867
imp 5268 89
all 5269
imp 5270 89
+ 872 5265
= 17 5272
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
imp 5271 5277
imp 5278 89
imp 5279 89
imp 2879 5280
imp 5281 89
imp 5282 89
imp 252 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 1094 5291
all 5292
spec 895 17 1337
spec 5293 5 5294
spec 5264 1 5295
mp 853 5296 1337
mp 892 5236 5297
intro 5298
mp 5234 1337 5299
intro 5300
gen 5301
mp 898 1337 5302
intro 5303
dne 5304
intro 5305
gen 5306
mp 5223 5231 5307
gen 5308
mp 901 5218 5309
intro 5310
* 127 577
s 5312
+ 5313 1
= 5314 2832
imp 5315 89
all 5316
imp 5317 89
+ 2837 5312
= 17 5319
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
imp 5318 5324
imp 5325 89
imp 5326 89
imp 2829 5327
imp 5328 89
imp 5329 89
imp 252 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
* 272 584
s 5339
+ 5340 1
= 5341 4324
imp 5342 89
all 5343
imp 5344 89
+ 4329 5339
= 17 5346
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
imp 5345 5351
imp 5352 89
imp 5353 89
imp 4321 5354
imp 5355 89
imp 5356 89
imp 252 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
= 7 446
imp 5366 89
all 5367
imp 5368 89
* 1 446
+ 5370 5
= 577 5371
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 5369 5376
imp 5377 89
imp 5378 271
imp 4318 5379
all 5380
all 5381
imp 5382 89
imp 5353 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
all 5389
imp 593 271
imp 4439 5391
all 5392
all 5393
imp 5394 89
imp 4458 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
* 17 127
= 788 757
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
imp 754 5409
imp 5410 89
imp 5411 271
imp 748 5412
all 5413
all 5414
imp 5415 89
imp 744 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
all 5424
all 5425
spec 780 5 1337
spec 5426 1 5427
spec 778 364 5428
spec 5403 5404 5429
* 577 755
s 5431
+ 5432 1
= 5433 4445
imp 5434 89
all 5435
imp 5436 89
+ 4450 5431
= 17 5438
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
imp 5437 5443
imp 5444 89
imp 5445 89
imp 4442 5446
imp 5447 89
imp 5448 89
imp 252 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
s 1462
= 169 5458
imp 5459 89
all 5460
imp 5461 89
imp 5462 2548
all 5463
all 5464
* 584 788
s 5466
+ 5467 1
s 2552
* 5469 5
s 5470
= 5468 5471
imp 5472 89
all 5473
imp 5474 89
* 1 5471
+ 5476 5466
= 17 5477
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
imp 5475 5482
imp 5483 89
imp 5484 89
imp 5465 5485
imp 5486 89
imp 5487 89
imp 252 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
= 112 245
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
imp 243 5501
imp 5502 89
= 272 2466
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
imp 2465 5508
imp 5509 89
imp 4642 5510
imp 4439 5511
all 5512
all 5513
= 112 5438
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 5437 5519
imp 5520 89
imp 5521 89
imp 5514 5522
imp 5523 89
imp 5524 89
imp 5503 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
spec 5494 5 1337
spec 5528 1 1337
= 237 5116
imp 5533 89
all 5534
imp 5535 89
+ 5121 51
= 127 5537
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 5536 5542
imp 5543 89
= 216 854
imp 5545 89
all 5546
imp 5547 89
= 216 2479
imp 5549 89
all 5550
imp 5551 89
s 2149
= 7 5553
imp 5554 89
all 5555
imp 5556 89
* 1 5553
+ 5558 5
= 272 5559
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 5557 5564
imp 5565 89
imp 5566 5112
imp 5552 5567
spec 5381 0 1337
spec 5568 51 5569
spec 312 272 1337
mp 5548 5570 5571
mp 5544 5572 1337
mp 252 1337 5573
= 5 584
imp 5575 89
* 276 272
s 5577
= 1067 5578
imp 5579 89
all 5580
imp 5581 89
* 1 5578
+ 5583 1065
= 577 5584
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 5582 5589
imp 5590 89
+ 276 1
= 5592 2552
imp 5593 89
all 5594
imp 5595 89
+ 4763 1
= 5597 2639
imp 5598 89
all 5599
imp 5600 89
* 4763 577
s 5602
= 7 5603
imp 5604 89
all 5605
imp 5606 89
* 1 5603
+ 5608 5
= 584 5609
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 5607 5614
imp 5615 89
* 4763 127
s 5617
= 7 5618
imp 5619 89
all 5620
imp 5621 89
* 1 5618
+ 5623 5
= 272 5624
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
imp 5622 5629
imp 5630 89
imp 5616 5631
imp 5601 5632
* 1 755
imp 764 5378
imp 5462 5635
all 5636
spec 5637 6 1337
spec 5633 5634 5638
= 5597 6
imp 5640 89
all 5641
imp 5642 89
imp 4817 5643
spec 175 6 1337
spec 5644 584 5645
mp 1145 5646 1337
mp 5596 5639 5647
= 730 788
imp 5649 89
all 5650
imp 5651 89
* 364 577
s 5653
= 7 5654
imp 5655 89
all 5656
imp 5657 89
* 1 5654
+ 5659 5
= 584 5660
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
imp 5658 5665
imp 5666 89
= 2461 5603
imp 5668 89
all 5669
imp 5670 89
+ 5608 2459
= 584 5672
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 5671 5677
imp 5678 89
imp 5667 5679
imp 5652 5680
* 276 584
s 5682
= 2535 5683
imp 5684 89
all 5685
imp 5686 89
* 1 5683
+ 5688 2533
= 755 5689
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
imp 5687 5694
imp 5695 89
imp 764 5696
imp 2532 5697
all 5698
spec 5699 5 1337
spec 5681 1 5700
mp 1145 5701 1337
all 5637
s 1533
= 169 5704
imp 5705 89
all 5706
imp 5707 89
imp 5708 798
all 5709
all 5710
= 730 2639
imp 5712 89
all 5713
imp 5714 89
imp 689 5667
imp 5715 5716
imp 5711 5717
s 1590
= 169 5719
imp 5720 89
all 5721
imp 5722 89
* 168 788
s 5724
= 7 5725
imp 5726 89
all 5727
imp 5728 89
* 1 5725
+ 5730 5
= 1462 5731
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
imp 5729 5736
imp 5737 89
imp 5738 764
imp 5723 5739
all 5740
all 5741
imp 5378 764
imp 5462 5743
imp 5742 5744
all 5745
* 168 1462
s 5747
= 7 5748
imp 5749 89
all 5750
imp 5751 89
* 1 5748
+ 5753 5
= 1533 5754
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
imp 5752 5759
imp 5760 89
imp 5761 797
imp 576 5762
all 5763
all 5764
imp 593 797
imp 805 5766
imp 5765 5767
all 5768
all 5769
* 168 1533
s 5771
= 7 5772
imp 5773 89
all 5774
imp 5775 89
* 1 5772
+ 5777 5
= 1590 5778
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
imp 5776 5783
imp 5784 89
= 1462 586
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
imp 583 5790
imp 5791 89
imp 5785 5792
imp 576 5793
all 5794
all 5795
= 755 708
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
imp 706 5801
imp 5802 89
imp 5803 5738
imp 805 5804
imp 5796 5805
all 5806
all 5807
all 5808
* 168 1590
s 5810
= 7 5811
imp 5812 89
all 5813
imp 5814 89
* 1 5811
+ 5816 5
= 2686 5817
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
imp 5815 5822
imp 5823 89
imp 5824 593
imp 576 5825
all 5826
all 5827
imp 812 5761
imp 805 5829
imp 5828 5830
all 5831
all 5832
all 5833
all 5834
= 3126 790
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
imp 787 5840
imp 5841 89
imp 5842 593
imp 576 5843
all 5844
all 5845
= 1590 586
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
imp 583 5851
imp 5852 89
imp 812 5853
imp 805 5854
imp 5846 5855
all 5856
all 5857
all 5858
all 5859
all 5860
spec 821 272 1337
spec 5861 127 5862
spec 5835 112 5863
spec 5809 17 5864
spec 5770 2479 5865
spec 5746 5 5866
spec 5718 1 5867
mp 5703 5868 1337
mp 4318 5869 1337
mp 271 5870 1337
mp 5378 5702 5871
mp 5591 5648 5872
intro 5873
= 25 755
imp 5875 89
all 5876
imp 5877 89
imp 4295 89
imp 5879 4817
imp 121 5880
spec 210 5 1337
spec 5881 584 5882
= 730 6
imp 5884 89
all 5885
imp 5886 89
imp 5887 121
spec 340 5 1337
spec 5888 584 5889
mp 4318 5890 1337
mp 5878 5883 5891
mp 5576 5892 1337
mp 1145 5874 5893
mp 1079 1337 5894
intro 5895
* 17 1462
s 5897
+ 5898 1
s 6
* 5900 127
s 5901
= 5899 5902
imp 5903 89
all 5904
imp 5905 89
* 1 5902
+ 5907 5897
= 272 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 5906 5913
imp 5914 89
subst 2919 5 584 1337 2927
s 2639
* 5917 127
s 5918
= 2461 5919
imp 5920 89
all 5921
imp 5922 89
* 1 5919
+ 5924 2459
= 272 5925
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 5923 5930
imp 5931 89
* 2552 112
s 5933
= 7 5934
imp 5935 89
all 5936
imp 5937 89
* 1 5934
+ 5939 5
= 127 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 5938 5945
imp 5946 89
+ 2479 1
= 5948 5934
imp 5949 89
all 5950
imp 5951 89
+ 5939 584
= 127 5953
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
imp 5952 5958
imp 5959 89
+ 2552 1
* 2639 127
s 5962
= 5961 5963
imp 5964 89
all 5965
imp 5966 89
* 1 5963
+ 5968 755
= 272 5969
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
imp 5967 5974
imp 5975 89
= 7 5963
imp 5977 89
all 5978
imp 5979 89
+ 5968 5
= 272 5981
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
imp 5980 5986
imp 5987 89
= 584 1
imp 5988 5989
imp 5976 5990
* 5458 272
s 5992
= 169 5993
imp 5994 89
all 5995
imp 5996 89
* 1 5993
+ 5998 17
= 577 5999
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 5997 6004
imp 6005 89
= 7 5993
imp 6007 89
all 6008
imp 6009 89
+ 5998 5
= 577 6011
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
imp 6010 6016
imp 6017 89
imp 6018 104
imp 6006 6019
all 6020
= 169 5654
imp 6022 89
all 6023
imp 6024 89
+ 5659 17
= 584 6026
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
imp 6025 6031
imp 6032 89
imp 5667 104
imp 6033 6034
all 6035
all 6036
= 755 527
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
imp 525 6042
imp 6043 89
= 755 682
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 681 6049
imp 6050 89
imp 6051 104
imp 6044 6052
all 6053
all 6054
all 6055
spec 695 112 1337
spec 6056 17 6057
spec 6037 584 6058
spec 6021 577 6059
spec 5991 1 6060
* 2552 272
s 6062
= 5948 6063
imp 6064 89
all 6065
imp 6066 89
* 1 6063
+ 6068 584
= 577 6069
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
imp 6067 6074
imp 6075 89
= 5961 2552
imp 6077 89
all 6078
imp 6079 89
+ 2639 1
= 6081 2639
imp 6082 89
all 6083
imp 6084 89
* 2639 577
s 6086
= 7 6087
imp 6088 89
all 6089
imp 6090 89
* 1 6087
+ 6092 5
= 584 6093
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
imp 6091 6098
imp 6099 89
imp 6100 5988
imp 6085 6101
spec 5637 584 1337
spec 6102 577 6103
spec 92 2479 1337
mp 6080 6104 6105
mp 6076 6106 1337
mp 5960 6061 6107
= 169 490
imp 6109 89
all 6110
imp 6111 89
* 1 490
+ 6113 17
= 272 6114
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 6112 6119
imp 6120 89
subst 6121 5 584 1337 1337
mp 5947 6108 6122
subst 5932 577 1 6123 1337
subst 5915 584 5 5916 6124
mp 1079 1337 6125
intro 6126
mp 5576 5896 6127
intro 6128
dne 6129
intro 6130
intro 6131
gen 6132
gen 6133
mp 4321 1337 6134
mp 5353 6135 1337
intro 6136
mp 5356 5574 6137
intro 6138
mp 5359 5532 6139
intro 6140
mp 5530 5531 6141
intro 6142
intro 6143
mp 5382 1337 1337
intro 6145
intro 6146
mp 5384 1337 6147
intro 6148
dne 6149
mp 5382 6144 6150
intro 6151
mp 5353 1337 1337
intro 6153
intro 6154
mp 5384 1337 6155
intro 6156
dne 6157
mp 5353 6152 6158
intro 6159
mp 5385 6160 1337
mp 5496 1337 6161
intro 6162
gen 6163
mp 5387 1337 6164
intro 6165
dne 6166
mp 5457 1337 6167
intro 6168
gen 6169
mp 5390 5430 6170
intro 6171
dne 6172
intro 6173
mp 744 1337 1337
intro 6175
intro 6176
mp 843 1337 6177
intro 6178
dne 6179
mp 744 6174 6180
intro 6181
mp 841 1337 1337
intro 6183
intro 6184
mp 843 1337 6185
intro 6186
dne 6187
mp 841 6182 6188
intro 6189
mp 844 1337 1337
intro 6191
intro 6192
mp 846 1337 6193
intro 6194
dne 6195
mp 844 6190 6196
intro 6197
mp 846 1337 5062
intro 6199
dne 6200
mp 252 6198 6201
intro 6202
mp 847 6203 1337
mp 5365 1337 6204
intro 6205
gen 6206
mp 849 1337 6207
intro 6208
dne 6209
mp 5338 1337 6210
intro 6211
gen 6212
mp 852 1337 6213
intro 6214
dne 6215
intro 6216
gen 6217
gen 6218
gen 6219
mp 896 5311 6220
intro 6221
* 364 584
s 6223
= 7 6224
imp 6225 89
all 6226
imp 6227 89
* 1 6224
+ 6229 5
= 755 6230
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
imp 6228 6235
imp 6236 89
imp 6237 89
all 6238
imp 797 89
all 6240
imp 6241 89
= 1462 264
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 262 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
all 6252
spec 401 577 1337
spec 6253 272 6254
spec 6242 5 6255
= 169 6224
imp 6257 89
all 6258
imp 6259 89
+ 6229 17
= 755 6261
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
imp 6260 6266
imp 6267 89
* 626 755
s 6269
= 7 6270
imp 6271 89
all 6272
imp 6273 89
* 1 6270
+ 6275 5
= 788 6276
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
imp 6274 6281
imp 6282 89
* 626 577
s 6284
= 169 6285
imp 6286 89
all 6287
imp 6288 89
* 1 6285
+ 6290 17
= 584 6291
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 6289 6296
imp 6297 89
= 7 6285
imp 6299 89
all 6300
imp 6301 89
+ 6290 5
= 584 6303
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
imp 6302 6308
imp 6309 89
imp 6310 104
imp 6298 6311
* 628 584
s 6313
= 169 6314
imp 6315 89
all 6316
imp 6317 89
* 1 6314
+ 6319 17
= 755 6320
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
imp 6318 6325
imp 6326 89
= 7 6314
imp 6328 89
all 6329
imp 6330 89
+ 6319 5
= 755 6332
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
imp 6331 6337
imp 6338 89
imp 6339 104
imp 6327 6340
all 6341
* 364 755
s 6343
= 169 6344
imp 6345 89
all 6346
imp 6347 89
* 1 6344
+ 6349 17
= 788 6350
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 6348 6355
imp 6356 89
= 7 6344
imp 6358 89
all 6359
imp 6360 89
+ 6349 5
= 788 6362
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
imp 6361 6367
imp 6368 89
imp 6369 104
imp 6357 6370
all 6371
all 6372
= 1462 527
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
imp 525 6378
imp 6379 89
= 1462 682
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
imp 681 6385
imp 6386 89
imp 6387 104
imp 6380 6388
all 6389
all 6390
all 6391
spec 695 272 1337
spec 6392 127 6393
spec 6373 17 6394
spec 6342 1 6395
spec 6312 5 6396
= 730 127
imp 6398 89
all 6399
imp 6400 89
= 627 272
imp 6402 89
all 6403
imp 6404 89
imp 6283 6310
imp 6405 6406
imp 748 5739
all 6408
spec 6409 17 1337
spec 6407 1 6410
mp 6401 6411 1337
mp 6237 6412 1337
mp 4762 6397 6413
mp 4950 6414 1337
subst 6283 1 5 6415 1337
mp 6268 1337 6416
intro 6417
gen 6418
mp 6239 6256 6419
intro 6420
dne 6421
intro 6422
intro 6423
intro 6424
gen 6425
gen 6426
gen 6427
gen 6428
gen 6429
gen 6430
gen 6431
mp 822 6222 6432
intro 6433
imp 429 349
imp 220 6435
all 6436
+ 272 17
+ 6438 1
= 6439 5
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
imp 6437 6444
imp 6445 89
imp 6446 89
imp 220 6447
imp 6448 89
imp 6449 89
all 6450
+ 577 112
+ 6452 1
= 6453 5
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
imp 352 6458
imp 6459 89
imp 6460 89
imp 220 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
spec 362 113 1337
spec 6466 5 6467
imp 797 271
imp 976 6469
all 6470
all 6471
imp 6472 89
imp 1046 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 764 715
imp 748 6482
all 6483
all 6484
imp 6485 89
all 6486
= 1770 5
imp 6488 89
all 6489
imp 6490 89
= 8 272
imp 6492 89
all 6493
imp 6494 89
imp 6495 349
imp 220 6496
all 6497
= 2524 5
imp 6499 89
all 6500
imp 6501 89
imp 797 715
imp 976 6503
all 6504
all 6505
imp 6506 89
all 6507
imp 6508 89
imp 6502 6509
imp 6498 6510
imp 220 6511
= 2611 5
imp 6513 89
all 6514
imp 6515 89
imp 5738 715
imp 576 6517
all 6518
all 6519
imp 6520 89
all 6521
imp 6522 89
imp 6516 6523
imp 352 6524
imp 220 6525
all 6526
= 1533 586
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
imp 583 6532
imp 6533 89
imp 6534 715
imp 576 6535
all 6536
all 6537
imp 6538 89
all 6539
imp 6540 89
imp 4813 6541
imp 352 6542
imp 220 6543
all 6544
all 6545
spec 728 127 1337
spec 6546 112 6547
spec 6527 17 6548
spec 6512 1 6549
mp 220 6550 1337
mp 6437 6551 1337
= 1770 6438
imp 6553 89
all 6554
imp 6555 89
= 2524 6452
imp 6557 89
all 6558
imp 6559 89
imp 6457 6502
imp 6560 6561
= 2611 17
imp 6563 89
all 6564
imp 6565 89
imp 108 6516
imp 6566 6567
all 6568
spec 125 127 1337
spec 6569 3989 6570
spec 6562 1 6571
= 3989 3989
spec 6554 5 1337
refl 3989
law 6575
mp 6573 6574 6576
intro 6577
mp 6556 6572 6578
mp 6443 6579 1337
mp 6491 6552 6580
= 2478 1150
imp 6582 89
all 6583
imp 6584 89
+ 1155 272
= 17 6586
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
imp 6585 6591
imp 6592 89
imp 5738 271
imp 1145 6594
all 6595
all 6596
imp 6597 89
imp 6593 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
* 628 112
s 6607
= 627 6608
imp 6609 89
all 6610
imp 6611 89
* 1 6608
+ 6613 127
= 5 6614
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
imp 6612 6619
imp 6620 89
= 127 5371
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
imp 5369 6626
imp 6627 89
= 112 5371
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 5369 6633
imp 6634 89
imp 6628 6635
imp 976 6636
all 6637
all 6638
imp 6639 89
imp 6621 6640
imp 6641 89
imp 6642 89
all 6643
imp 6495 481
imp 220 6645
all 6646
= 8 577
imp 6648 89
all 6649
imp 6650 89
imp 6651 562
imp 220 6652
all 6653
* 854 127
s 6655
= 169 6656
imp 6657 89
all 6658
imp 6659 89
* 1 6656
+ 6661 17
= 5 6662
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
imp 6660 6667
imp 6668 89
= 272 586
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
imp 583 6674
imp 6675 89
imp 6676 600
imp 1145 6677
all 6678
all 6679
imp 6680 89
imp 6669 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 345 6686
imp 6654 6687
imp 558 6688
imp 345 433
imp 220 6690
all 6691
= 5 4943
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
imp 4942 6697
imp 6698 89
= 577 757
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
imp 754 6704
imp 6705 89
= 112 757
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
imp 754 6711
imp 6712 89
imp 6706 6713
imp 576 6714
all 6715
all 6716
imp 6717 89
imp 6699 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 429 6723
imp 6692 6724
imp 425 6725
all 6726
spec 616 1 1337
spec 615 5 6728
spec 6727 112 6729
spec 6689 17 6730
mp 317 6731 1337
mp 6647 6732 1337
= 6453 17
imp 6734 89
all 6735
imp 6736 89
= 113 6452
imp 6738 89
all 6739
imp 6740 89
+ 584 127
= 128 6742
imp 6743 89
all 6744
imp 6745 89
+ 6742 1
= 6747 5
imp 6748 89
all 6749
imp 6750 89
imp 6751 700
imp 6746 6752
= 1770 17
imp 6754 89
all 6755
imp 6756 89
imp 108 6491
imp 6757 6758
all 6759
spec 125 17 1337
spec 6760 6438 6761
spec 6753 5 6762
+ 17 272
= 6764 6438
spec 6739 272 1337
spec 3940 272 3941
mp 6765 6766 6767
intro 6768
mp 6741 6763 6769
mp 6737 6770 1337
mp 117 6733 6771
= 3300 2481
imp 6773 89
all 6774
imp 6775 89
+ 2486 577
= 17 6777
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
imp 6776 6782
imp 6783 89
imp 5761 271
imp 2458 6785
all 6786
all 6787
imp 6788 89
imp 6784 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
spec 6795 1 1337
imp 797 6635
imp 976 6799
all 6800
all 6801
imp 6802 89
imp 6621 6803
imp 6804 89
spec 6601 17 1337
mp 6621 1337 1337
= 272 5660
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
imp 5658 6812
imp 6813 89
= 127 5660
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
imp 5658 6819
imp 6820 89
imp 6814 6821
imp 4808 6822
= 272 757
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 754 6828
imp 6829 89
imp 6706 6830
imp 2458 6831
all 6832
spec 6833 5 1337
spec 6823 1 6834
mp 976 6835 1337
* 364 788
s 6837
= 7 6838
imp 6839 89
all 6840
imp 6841 89
* 1 6838
+ 6843 5
= 1462 6844
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
imp 6842 6849
imp 6850 89
imp 6851 6814
imp 4808 6852
imp 5761 6706
imp 2458 6854
all 6855
spec 6856 5 1337
spec 6853 1 6857
mp 976 6858 1337
mp 797 6859 1337
mp 6628 6836 6860
intro 6861
intro 6862
gen 6863
gen 6864
mp 6802 6807 6865
intro 6866
mp 6805 6806 6867
intro 6868
mp 6603 6798 6869
intro 6870
intro 6871
mp 6639 1337 1337
intro 6873
intro 6874
mp 6641 1337 6875
intro 6876
dne 6877
mp 6639 6872 6878
intro 6879
intro 6807
intro 6881
mp 6641 1337 6882
intro 6883
dne 6884
mp 6621 6880 6885
intro 6886
mp 6642 6887 1337
mp 6797 1337 6888
intro 6889
gen 6890
mp 6644 6772 6891
intro 6892
dne 6893
mp 6606 1337 6894
intro 6895
gen 6896
mp 6487 6581 6897
intro 6898
dne 6899
intro 6900
mp 6443 1337 1337
intro 6902
intro 6903
mp 6445 1337 6904
intro 6905
dne 6906
mp 6443 6901 6907
intro 6908
mp 6437 1337 1337
intro 6910
intro 6911
mp 6445 1337 6912
intro 6913
dne 6914
mp 6437 6909 6915
intro 6916
mp 6446 1337 1337
intro 6918
intro 6919
mp 6448 1337 6920
intro 6921
dne 6922
mp 6446 6917 6923
intro 6924
mp 220 1337 1337
intro 6926
intro 6927
mp 6448 1337 6928
intro 6929
dne 6930
mp 220 6925 6931
intro 6932
mp 6449 6933 1337
mp 6481 1337 6934
intro 6935
gen 6936
mp 6451 6468 6937
intro 6938
dne 6939
gen 6940
gen 6941
gen 6942
gen 6943
mp 781 6434 6944
intro 6945
= 169 127
imp 6947 89
all 6948
imp 6949 89
imp 764 6635
imp 6950 6951
all 6952
all 6953
imp 6954 89
all 6955
imp 6956 89
imp 345 6957
all 6958
= 25 17
imp 6960 89
all 6961
imp 6962 89
spec 6958 5 1337
spec 92 5 1337
mp 6963 6964 6965
intro 6966
= 169 626
imp 6968 89
all 6969
imp 6970 89
imp 6971 6951
all 6972
all 6973
imp 6974 89
all 6975
imp 6976 89
imp 488 6977
imp 6958 6978
all 6979
= 2 17
imp 6981 89
all 6982
imp 6983 89
imp 256 716
all 6985
all 6986
imp 6987 89
all 6988
imp 6989 89
imp 6984 6990
ind 6958
= 0 264
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 262 6997
imp 6998 89
imp 5378 6999
imp 256 7000
all 7001
all 7002
spec 6988 0 1337
= 169 17
imp 7005 89
all 7006
imp 7007 89
spec 181 5 1337
= 730 0
imp 7010 89
all 7011
imp 7012 89
imp 97 4817
imp 7013 7014
spec 4830 0 4831
spec 7015 5 7016
mp 256 7017 1337
spec 97 5 1337
mp 6984 7018 7019
mp 7008 7009 7020
intro 7021
dne 7022
intro 7023
intro 7024
gen 7025
gen 7026
mp 7003 7004 7027
intro 7028
intro 7029
mp 6991 6992 7030
mp 345 1337 1337
= 169 628
imp 7033 89
all 7034
imp 7035 89
imp 797 600
imp 7036 7037
all 7038
all 7039
imp 7040 89
all 7041
imp 7042 89
imp 5667 89
all 7044
imp 764 89
all 7046
imp 7047 89
= 788 264
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
imp 262 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
all 7058
spec 401 272 1337
spec 7059 127 7060
spec 7048 5 7061
imp 5738 6713
imp 858 7063
all 7064
all 7065
imp 7066 89
all 7067
imp 7068 89
* 626 272
s 7070
= 169 7071
imp 7072 89
all 7073
imp 7074 89
* 1 7071
+ 7076 17
= 5 7077
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
imp 7075 7082
imp 7083 89
imp 6830 6713
imp 748 7085
all 7086
all 7087
imp 7088 89
imp 7084 7089
imp 7090 89
imp 7091 89
all 7092
= 59 577
imp 7094 89
all 7095
imp 7096 89
imp 6495 7097
imp 220 7098
all 7099
* 628 577
s 7101
= 169 7102
imp 7103 89
all 7104
imp 7105 89
* 1 7102
+ 7107 17
= 5 7108
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 7106 7113
imp 7114 89
= 577 790
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
imp 787 7120
imp 7121 89
= 112 790
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
imp 787 7127
imp 7128 89
imp 7122 7129
imp 976 7130
all 7131
all 7132
imp 7133 89
imp 7115 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
imp 6495 7139
imp 7100 7140
imp 1206 7141
= 216 577
imp 7143 89
all 7144
imp 7145 89
= 59 584
imp 7147 89
all 7148
imp 7149 89
imp 345 7150
imp 220 7151
all 7152
= 5 6261
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
imp 6260 7158
imp 7159 89
= 584 5731
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 5729 7165
imp 7166 89
= 112 5731
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
imp 5729 7172
imp 7173 89
imp 7167 7174
imp 576 7175
all 7176
all 7177
imp 7178 89
imp 7160 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
imp 6651 7184
imp 7153 7185
imp 7146 7186
all 7187
= 755 586
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
imp 583 7193
imp 7194 89
imp 7195 600
imp 576 7196
all 7197
all 7198
imp 7199 89
imp 572 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 345 7205
imp 565 7206
imp 558 7207
all 7208
all 7209
spec 616 5 1337
spec 7210 112 7211
spec 7188 17 7212
spec 7142 1 7213
mp 425 7214 1337
= 8 584
imp 7216 89
all 7217
imp 7218 89
imp 7219 7097
imp 220 7220
spec 7221 1 1337
mp 220 7222 1337
= 128 577
imp 7224 89
all 7225
imp 7226 89
= 25 272
imp 7228 89
all 7229
imp 7230 89
imp 6491 108
imp 7231 7232
spec 125 1 1337
spec 124 112 7234
spec 7233 272 7235
mp 429 7236 1337
mp 7227 7237 1337
mp 6651 7223 7238
intro 7239
intro 7240
gen 7241
mp 436 7215 7242
= 2611 127
imp 7244 89
all 7245
imp 7246 89
imp 4813 108
imp 5878 7248
spec 124 577 7234
spec 7249 112 7250
* 626 584
s 7252
= 7 7253
imp 7254 89
all 7255
imp 7256 89
* 1 7253
+ 7258 5
= 755 7259
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 7257 7264
imp 7265 89
= 8 755
imp 7267 89
all 7268
imp 7269 89
imp 7266 7270
= 8 788
imp 7272 89
all 7273
imp 7274 89
imp 797 7275
all 7276
= 8 1462
imp 7278 89
all 7279
imp 7280 89
imp 6249 7281
all 7282
all 7283
spec 621 577 1337
spec 7284 272 7285
spec 7277 17 7286
spec 7271 1 7287
mp 5667 7288 1337
mp 7219 7251 7289
mp 7247 7290 1337
mp 429 7243 7291
imp 5761 7129
imp 2826 7293
all 7294
all 7295
imp 7296 89
all 7297
imp 7298 89
spec 7297 1 1337
= 5 272
imp 7301 89
= 730 584
imp 7303 89
all 7304
imp 7305 89
= 577 6362
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 6361 7311
imp 7312 89
= 127 6362
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 6361 7318
imp 7319 89
imp 7313 7320
imp 7306 7321
= 272 5731
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
imp 5729 7327
imp 7328 89
imp 7167 7329
imp 1145 7330
all 7331
spec 7332 5 1337
spec 7322 1 7333
mp 748 7334 1337
* 364 1462
s 7336
= 7 7337
imp 7338 89
all 7339
imp 7340 89
* 1 7337
+ 7342 5
= 1533 7343
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
imp 7341 7348
imp 7349 89
imp 7350 7313
imp 7306 7351
imp 5785 7167
imp 1145 7353
all 7354
spec 7355 5 1337
spec 7352 1 7356
mp 748 7357 1337
mp 5738 7358 1337
mp 6830 7335 7359
intro 7360
= 25 577
imp 7362 89
all 7363
imp 7364 89
spec 5881 272 5882
spec 5888 272 5889
mp 858 7367 1337
mp 7365 7366 7368
mp 7302 7369 1337
mp 748 7361 7370
mp 6713 1337 7371
intro 7372
* 6 755
s 7374
= 169 7375
imp 7376 89
all 7377
imp 7378 89
* 1 7375
+ 7380 17
= 127 7381
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 7379 7386
imp 7387 89
subst 2919 5 272 1337 2927
* 854 788
s 7390
= 7 7391
imp 7392 89
all 7393
imp 7394 89
* 1 7391
+ 7396 5
= 1462 7397
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
imp 7395 7402
imp 7403 89
* 2479 755
s 7405
= 7 7406
imp 7407 89
all 7408
imp 7409 89
* 1 7406
+ 7411 5
= 127 7412
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
imp 7410 7417
imp 7418 89
= 627 7391
imp 7420 89
all 7421
imp 7422 89
+ 7396 127
= 1462 7424
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
imp 7423 7429
imp 7430 89
* 2479 1462
s 7432
= 2478 7433
imp 7434 89
all 7435
imp 7436 89
* 1 7433
+ 7438 272
= 1533 7439
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
imp 7437 7444
imp 7445 89
= 7 7433
imp 7447 89
all 7448
imp 7449 89
+ 7438 5
= 1533 7451
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
imp 7450 7456
imp 7457 89
imp 7458 4492
imp 7446 7459
* 2552 1533
s 7461
= 169 7462
imp 7463 89
all 7464
imp 7465 89
* 1 7462
+ 7467 17
= 1590 7468
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
imp 7466 7473
imp 7474 89
= 7 7462
imp 7476 89
all 7477
imp 7478 89
+ 7467 5
= 1590 7480
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
imp 7479 7485
imp 7486 89
imp 7487 104
imp 7475 7488
all 7489
* 364 1590
s 7491
= 169 7492
imp 7493 89
all 7494
imp 7495 89
* 1 7492
+ 7497 17
= 2686 7498
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
imp 7496 7503
imp 7504 89
= 7 7492
imp 7506 89
all 7507
imp 7508 89
+ 7497 5
= 2686 7510
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
imp 7509 7515
imp 7516 89
imp 7517 104
imp 7505 7518
all 7519
all 7520
= 3126 527
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
imp 525 7526
imp 7527 89
= 3126 682
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
imp 681 7533
imp 7534 89
imp 7535 104
imp 7528 7536
all 7537
all 7538
all 7539
spec 695 788 1337
spec 7540 755 7541
spec 7521 272 7542
spec 7490 112 7543
spec 7460 1 7544
mp 7431 7545 1337
mp 7404 7546 1337
subst 7419 112 1 7547 1337
intro 7548
* 6 1462
s 7550
= 169 7551
imp 7552 89
all 7553
imp 7554 89
* 1 7551
+ 7556 17
= 1533 7557
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
imp 7555 7562
imp 7563 89
= 1 577
refl 272
law 7566
subst 7565 272 5 7389 7567
subst 7564 5 272 7568 1337
mp 7404 7549 7569
subst 7388 272 5 7389 7570
mp 6713 1337 7571
intro 7572
mp 7302 7373 7573
intro 7574
dne 7575
intro 7576
intro 7577
gen 7578
gen 7579
mp 7066 7300 7580
intro 7581
intro 7582
mp 7088 1337 1337
intro 7584
intro 7585
mp 7090 1337 7586
intro 7587
dne 7588
mp 7088 7583 7589
intro 7590
mp 7084 1337 1337
intro 7592
intro 7593
mp 7090 1337 7594
intro 7595
dne 7596
mp 7084 7591 7597
intro 7598
mp 7091 7599 1337
mp 7299 1337 7600
intro 7601
gen 7602
mp 7093 7292 7603
intro 7604
dne 7605
mp 7069 1337 7606
intro 7607
gen 7608
mp 7045 7062 7609
intro 7610
dne 7611
mp 7043 1337 7612
intro 7613
gen 7614
mp 6956 7032 7615
intro 7616
dne 7617
intro 7618
= 25 168
imp 7620 89
all 7621
imp 7622 89
imp 186 108
imp 7623 7624
spec 124 193 7234
spec 7625 17 7626
spec 102 1 1337
mp 102 7627 7628
mp 488 7629 1337
mp 345 7619 7630
intro 7631
intro 7632
gen 7633
mp 6980 7031 7634
mp 6959 6967 7635
intro 7636
intro 7637
intro 7638
gen 7639
gen 7640
gen 7641
gen 7642
mp 729 6946 7643
intro 7644
+ 535 5
= 7646 272
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
imp 681 7651
imp 7652 89
+ 535 17
= 7654 272
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
imp 525 7659
imp 7660 89
= 730 7071
imp 7662 89
all 7663
imp 7664 89
* 7071 1
+ 7666 112
= 7667 577
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
imp 7665 7672
imp 7673 89
= 7 7071
imp 7675 89
all 7676
imp 7677 89
+ 7666 5
= 7679 577
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
imp 7678 7684
imp 7685 89
imp 7686 4295
imp 7674 7687
* 7102 1
+ 7689 17
= 7690 584
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
imp 7106 7695
imp 7696 89
= 7 7102
imp 7698 89
all 7699
imp 7700 89
+ 7689 5
= 7702 584
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
imp 7701 7707
imp 7708 89
imp 7709 104
imp 7697 7710
all 7711
= 652 755
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
imp 651 7717
imp 7718 89
= 370 755
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
imp 368 7724
imp 7725 89
imp 7726 104
imp 7719 7727
all 7728
all 7729
spec 671 127 1337
spec 7730 257 7731
spec 7712 5 7732
spec 7688 1 7733
+ 7076 5
= 577 7735
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
imp 7678 7740
imp 7741 89
imp 7742 7686
* 579 1
+ 7744 5
= 7745 584
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
imp 583 7750
imp 7751 89
imp 593 7752
all 7753
= 755 264
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
imp 262 7759
imp 7760 89
= 384 755
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
imp 262 7766
imp 7767 89
imp 7761 7768
all 7769
all 7770
spec 676 127 1337
spec 7771 112 7772
spec 7754 17 7773
spec 7743 5 7774
mp 534 7775 1337
mp 7661 7734 7776
spec 7743 1 7774
mp 689 7778 1337
mp 7653 7777 7779
intro 7780
intro 7781
gen 7782
gen 7783
gen 7784
gen 7785
gen 7786
mp 696 7645 7787
intro 7788
mp 262 1337 1337
intro 7790
intro 7791
mp 270 1337 7792
intro 7793
dne 7794
mp 262 1337 7795
mp 268 1337 1337
intro 7797
intro 7798
mp 270 1337 7799
intro 7800
dne 7801
spec 7656 1 1337
* 493 5
+ 7804 17
= 7805 1
= 1 272
refl 127
law 7808
subst 7807 127 264 1337 7809
= 7805 42
= 535 526
spec 66 258 1337
spec 7812 1 7813
refl 384
law 7815
subst 7811 383 263 7814 7816
subst 7806 264 127 7810 7817
mp 385 7803 7818
intro 7819
mp 7658 1337 7820
intro 7821
gen 7822
mp 267 7802 7823
intro 7824
dne 7825
mp 388 7796 7826
intro 7827
intro 7828
gen 7829
gen 7830
gen 7831
gen 7832
mp 677 7789 7833
intro 7834
imp 638 89
all 7836
+ 633 17
= 634 7838
= 1952 3939
= 127 112
imp 7840 7841
= 3918 13
= 272 5
imp 7843 7844
all 7845
spec 46 112 1337
spec 7846 17 7847
spec 7842 633 7848
+ 4619 127
= 7850 1
= 577 1
* 628 1
+ 7853 112
+ 4619 112
= 7854 7855
imp 345 4295
imp 121 7857
spec 214 5 1337
spec 7858 1 7859
= 730 628
imp 7861 89
all 7862
imp 7863 89
= 627 854
imp 7865 89
all 7866
imp 7867 89
+ 996 112
= 7869 577
+ 7853 127
= 7871 577
imp 7872 204
imp 7870 7873
imp 7868 7874
= 2478 2479
imp 7876 89
all 7877
imp 7878 89
+ 1149 127
= 7880 584
* 854 1
+ 7882 272
= 7883 584
imp 7884 204
imp 7881 7885
imp 7879 7886
all 7887
= 3300 2552
imp 7889 89
all 7890
imp 7891 89
+ 2480 272
= 7893 755
* 2479 1
+ 7895 17
= 7896 755
imp 7897 204
imp 7894 7898
imp 7892 7899
all 7900
all 7901
= 627 2639
imp 7903 89
all 7904
imp 7905 89
+ 2553 112
= 7907 788
* 2552 1
+ 7909 17
= 7910 788
imp 7911 204
imp 7908 7912
imp 7906 7913
all 7914
all 7915
all 7916
= 634 1462
= 637 1462
imp 7919 204
imp 7918 7920
imp 632 7921
all 7922
all 7923
all 7924
all 7925
spec 646 272 1337
spec 7926 127 7927
spec 7917 17 7928
spec 7902 112 7929
spec 7888 1 7930
spec 7875 5 7931
mp 7864 7932 1337
mp 638 7933 1337
mp 635 7934 1337
mp 108 7860 7935
= 2478 854
imp 7937 89
all 7938
imp 7939 89
= 7850 577
= 7854 577
imp 7942 345
imp 7941 7943
imp 7940 7944
= 3300 2479
imp 7946 89
all 7947
imp 7948 89
+ 1149 272
= 7950 584
+ 7882 127
= 7952 584
imp 7953 204
imp 7951 7954
imp 7949 7955
all 7956
= 5948 2552
imp 7958 89
all 7959
imp 7960 89
+ 2480 577
= 7962 755
imp 7963 7898
imp 7961 7964
all 7965
all 7966
spec 7917 112 7928
spec 7967 17 7968
spec 7957 5 7969
spec 7945 1 7970
mp 632 7971 1337
mp 635 7972 1337
mp 638 7973 1337
mp 204 7936 7974
subst 2919 5 1 7975 2927
subst 2774 1 5 7976 2776
refl 7838
law 7978
subst 7856 5 1 7977 7979
= 1 7869
refl 637
law 7982
subst 7981 637 272 1337 7983
subst 7852 637 7838 7980 7984
subst 7851 272 7838 7985 1337
mp 7839 7849 7986
mp 4491 1337 7987
intro 7988
gen 7989
mp 7837 1337 7990
intro 7991
dne 7992
mp 37 1337 7993
intro 7994
gen 7995
mp 655 1337 7996
intro 7997
dne 7998
intro 7999
mp 663 1337 1337
intro 8001
intro 8002
mp 665 1337 8003
intro 8004
dne 8005
mp 663 8000 8006
intro 8007
mp 368 1337 1337
intro 8009
intro 8010
mp 665 1337 8011
intro 8012
dne 8013
mp 368 8008 8014
intro 8015
mp 666 8016 1337
intro 8017
mp 656 1337 1337
intro 8019
intro 8020
mp 658 1337 8021
intro 8022
dne 8023
mp 656 8018 8024
intro 8025
mp 651 1337 1337
intro 8027
intro 8028
mp 658 1337 8029
intro 8030
dne 8031
mp 651 8026 8032
intro 8033
mp 659 8034 1337
intro 8035
intro 8036
gen 8037
gen 8038
gen 8039
gen 8040
mp 672 7835 8041
intro 8042
s 7850
+ 8044 1
= 8045 7850
imp 8046 89
all 8047
imp 8048 89
spec 181 634 1337
+ 7869 1
= 8051 7850
imp 8052 89
all 8053
imp 8054 89
= 8045 7869
imp 8056 89
all 8057
imp 8058 89
+ 4988 272
s 8060
+ 8061 1
* 854 17
+ 8063 127
= 8062 8064
imp 8065 89
all 8066
imp 8067 89
+ 8064 1
= 8069 5
imp 8070 89
all 8071
imp 8072 89
= 8062 5
imp 8074 89
all 8075
imp 8076 89
imp 8073 8077
imp 8068 8078
* 2479 127
+ 8080 577
s 8081
+ 8082 1
= 8083 17
imp 8084 89
all 8085
imp 8086 89
= 8083 5
imp 8088 89
all 8089
imp 8090 89
imp 108 8091
imp 8087 8092
all 8093
s 634
spec 125 8095 1337
spec 8094 637 8096
spec 8079 634 8097
+ 4619 628
+ 8099 1
= 8100 7869
imp 8101 89
all 8102
imp 8103 89
= 8045 8099
imp 8105 89
all 8106
imp 8107 89
+ 4988 854
= 8062 8109
imp 8110 89
all 8111
imp 8112 89
+ 8109 1
= 8114 5
imp 8115 89
all 8116
imp 8117 89
imp 8118 8077
imp 8113 8119
+ 633 626
spec 8094 8121 8096
spec 8120 637 8122
+ 4619 626
+ 8124 1
= 8125 8099
imp 8126 89
all 8127
imp 8128 89
= 8045 8124
imp 8130 89
all 8131
imp 8132 89
+ 4988 628
= 8062 8134
imp 8135 89
all 8136
imp 8137 89
+ 8134 1
= 8139 5
imp 8140 89
all 8141
imp 8142 89
imp 8143 8077
imp 8138 8144
+ 633 364
spec 8094 8146 8096
spec 8145 8121 8147
= 8095 8146
= 8044 1
imp 8150 8077
spec 110 8095 1337
spec 8151 8146 8152
= 1 8124
addS 633 112
law 8155
refl 8146
law 8157
subst 8154 8146 8095 8156 8158
mp 8149 8153 8159
mp 8133 8148 8160
+ 4619 1
= 8162 4619
imp 8163 89
all 8164
imp 8165 89
+ 4988 1
= 8167 4988
imp 8168 89
all 8169
imp 8170 89
= 2478 5
imp 8172 89
all 8173
imp 8174 89
+ 4988 5
= 8139 8176
imp 8177 89
all 8178
imp 8179 89
imp 8175 8180
imp 8171 8181
+ 8080 1
= 8183 8080
imp 8184 89
all 8185
imp 8186 89
+ 8080 17
+ 8188 1
+ 8080 5
= 8189 8190
imp 8191 89
all 8192
imp 8193 89
imp 108 8194
imp 8187 8195
all 8196
+ 6062 1
= 8198 112
imp 8199 89
all 8200
imp 8201 89
+ 6062 17
+ 8203 1
= 8204 135
imp 8205 89
all 8206
imp 8207 89
imp 108 8208
imp 8202 8209
all 8210
all 8211
spec 144 633 1337
spec 8212 633 8213
spec 8197 364 8214
spec 8182 626 8215
spec 92 633 1337
mp 8166 8216 8217
mp 632 8218 1337
mp 8129 8161 8219
mp 8108 8123 8220
+ 996 1
= 8222 7869
imp 8223 89
all 8224
imp 8225 89
= 8100 996
imp 8227 89
all 8228
imp 8229 89
= 8114 8063
imp 8231 89
all 8232
imp 8233 89
+ 8063 1
= 8235 5
imp 8236 89
all 8237
imp 8238 89
imp 8239 8118
imp 8234 8240
+ 8080 2479
+ 8242 1
= 8243 17
imp 8244 89
all 8245
imp 8246 89
= 8243 5
imp 8248 89
all 8249
imp 8250 89
imp 108 8251
imp 8247 8252
all 8253
spec 125 8121 1337
spec 8254 636 8255
spec 8241 637 8256
* 628 168
+ 8258 1
= 8259 996
imp 8260 89
all 8261
imp 8262 89
= 8100 8258
imp 8264 89
all 8265
imp 8266 89
* 854 364
= 8114 8268
imp 8269 89
all 8270
imp 8271 89
+ 8268 1
= 8273 5
imp 8274 89
all 8275
imp 8276 89
imp 8277 8118
imp 8272 8278
* 626 6
spec 8254 8280 8255
spec 8279 636 8281
= 8121 8280
= 8099 1
imp 8284 8118
spec 110 8121 1337
spec 8285 8280 8286
= 1 8258
mulS 626 5
law 8289
refl 8280
law 8291
subst 8288 8280 8121 8290 8292
mp 8283 8287 8293
mp 8267 8282 8294
= 8273 1149
imp 8296 89
all 8297
imp 8298 89
imp 4817 8299
imp 4987 8300
= 5948 2479
imp 8302 89
all 8303
imp 8304 89
* 2479 17
+ 8306 1
= 8307 2480
imp 8308 89
all 8309
imp 8310 89
imp 108 8311
imp 8305 8312
all 8313
= 5961 112
imp 8315 89
all 8316
imp 8317 89
* 2552 17
+ 8319 1
= 8320 148
imp 8321 89
all 8322
imp 8323 89
imp 108 8324
imp 8318 8325
all 8326
all 8327
spec 157 626 1337
spec 8328 626 8329
spec 8314 6 8330
spec 8301 1 8331
mp 4983 8332 5021
mp 186 8333 1337
mp 8263 8295 8334
mp 8230 8257 8335
= 637 637
spec 8224 17 1337
mp 8337 8338 7983
intro 8339
mp 8226 8336 8340
mp 8104 8221 8341
mp 8059 8098 8342
= 637 634
= 7869 1
imp 8345 8073
spec 110 637 1337
spec 8346 634 8347
= 1 7850
refl 634
law 8350
subst 8349 634 272 1337 8351
subst 8345 272 634 8352 1337
mp 8344 8348 8353
mp 8055 8343 8354
mp 8049 8050 8355
intro 8356
imp 204 89
spec 624 1 1337
spec 623 5 8359
mp 8358 8360 1337
mp 186 8357 8361
intro 8362
dne 8363
intro 8364
intro 8365
intro 8366
gen 8367
gen 8368
gen 8369
gen 8370
gen 8371
gen 8372
mp 647 8043 8373
intro 8374
imp 2774 89
spec 210 1 1337
spec 209 5 8377
imp 353 345
spec 206 5 1337
spec 8379 1 8380
mp 200 8381 1337
mp 204 8378 8382
imp 4295 121
spec 110 5 1337
spec 8384 1 8385
subst 2774 1 5 1337 2776
mp 104 8386 8387
mp 108 1337 8388
intro 8389
mp 8376 8383 8390
intro 8391
gen 8392
gen 8393
mp 625 8375 8394
intro 8395
+ 5 263
= 8397 127
spec 7229 263 1337
* 5 493
+ 17 8400
= 8401 1
= 25 42
spec 15 5 1337
spec 8403 263 8404
subst 8402 264 127 7810 8405
mp 8398 8399 8406
intro 8407
mp 7231 1337 8408
intro 8409
gen 8410
mp 267 7802 8411
intro 8412
dne 8413
intro 8414
gen 8415
gen 8416
gen 8417
gen 8418
mp 622 8396 8419
intro 8420
= 7 127
imp 8422 89
all 8423
imp 8424 89
* 6 272
s 8426
* 8427 1
* 7071 17
s 8429
= 8428 8430
imp 8431 89
all 8432
imp 8433 89
imp 8425 8434
all 8435
imp 8436 89
all 8437
imp 204 433
imp 220 8439
all 8440
* 6 577
s 8442
* 8443 1
* 5654 17
s 8445
= 8444 8446
imp 8447 89
all 8448
imp 8449 89
imp 488 8450
all 8451
imp 8452 89
all 8453
imp 8454 89
imp 8441 8455
imp 425 8456
spec 507 17 1337
spec 8457 5 8458
mp 558 8459 1337
mp 565 8460 1337
+ 7076 112
= 5 8462
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
imp 7665 8467
imp 8468 89
imp 764 6713
imp 748 8470
all 8471
all 8472
imp 8473 89
imp 8469 8474
imp 8475 89
imp 8476 89
all 8477
imp 8478 89
s 7804
* 492 272
+ 8481 17
* 8480 8482
+ 272 8483
= 8484 527
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
imp 525 8489
imp 8490 89
* 7102 112
s 8492
* 7101 584
+ 8494 127
* 8493 8495
+ 584 8496
= 8497 586
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
imp 583 8502
imp 8503 89
imp 593 8504
imp 576 8505
all 8506
all 8507
imp 8508 89
imp 8491 8509
imp 8510 89
s 383
* 257 127
+ 8513 5
* 8512 8514
+ 127 8515
spec 8477 8516 1337
= 25 492
imp 8518 89
all 8519
imp 8520 89
imp 121 5887
spec 175 5 1337
spec 8522 257 8523
= 128 492
imp 8525 89
all 8526
imp 8527 89
= 25 127
imp 8529 89
all 8530
imp 8531 89
= 113 272
imp 8533 89
all 8534
imp 8535 89
imp 6491 121
imp 8536 8537
= 128 17
imp 8539 89
all 8540
imp 8541 89
imp 108 700
imp 8542 8543
all 8544
spec 125 5 1337
spec 8545 112 8546
spec 8538 257 8547
mp 8532 8548 1337
+ 2149 1
= 8550 492
imp 8551 89
all 8552
imp 8553 89
= 128 2149
imp 8555 89
all 8556
imp 8557 89
* 51 272
= 1770 8559
imp 8560 89
all 8561
imp 8562 89
+ 8559 1
= 8564 5
imp 8565 89
all 8566
imp 8567 89
imp 8568 6491
imp 8563 8569
= 2524 17
imp 8571 89
all 8572
imp 8573 89
imp 108 6502
imp 8574 8575
all 8576
spec 125 112 1337
spec 8577 2146 8578
spec 8570 257 8579
= 112 2146
imp 4492 6491
spec 110 112 1337
spec 8582 2146 8583
= 1 2149
refl 2146
law 8586
subst 8585 2146 112 2172 8587
mp 8581 8584 8588
mp 8558 8580 8589
= 128 127
imp 8591 89
all 8592
imp 8593 89
= 216 364
imp 8595 89
all 8596
imp 8597 89
= 216 626
imp 8599 89
all 8600
imp 8601 89
= 8564 633
imp 8603 89
all 8604
imp 8605 89
imp 6491 8606
imp 8602 8607
= 216 628
imp 8609 89
all 8610
imp 8611 89
+ 4705 1
= 8613 996
imp 8614 89
all 8615
imp 8616 89
imp 108 8617
imp 8612 8618
all 8619
= 8613 148
imp 8621 89
all 8622
imp 8623 89
imp 108 8624
imp 558 8625
all 8626
all 8627
spec 157 51 1337
spec 8628 168 8629
spec 8620 112 8630
spec 8608 112 8631
spec 312 17 1337
mp 8598 8632 8633
spec 92 112 1337
mp 8594 8634 8635
mp 8554 8590 8636
mp 8528 8549 8637
mp 8521 8524 8638
mp 525 1337 8639
* 1 8514
+ 8641 127
* 8642 258
+ 8643 5
= 8516 8644
spec 8486 8642 1337
s 535
* 8647 8482
+ 272 8648
* 1 8482
+ 8650 272
* 8651 493
+ 8652 17
= 8649 8653
s 7666
* 7070 577
+ 8656 5
* 8655 8657
+ 577 8658
* 1 8657
+ 8660 577
* 8661 7071
+ 8662 5
= 8659 8663
all 8664
s 7689
* 7101 17
+ 8667 5
* 8666 8668
+ 17 8669
* 1 8668
+ 8671 17
* 8672 7102
+ 8673 5
= 8670 8674
all 8675
all 8676
spec 520 257 1337
spec 8677 127 8678
spec 8665 5 8679
spec 8654 1 8680
mp 8645 8646 8681
intro 8682
mp 8488 8640 8683
intro 8684
mp 8491 1337 8685
= 7744 8496
imp 8687 89
all 8688
imp 8689 89
* 6224 1
= 8691 5
imp 8692 89
all 8693
imp 8694 89
+ 755 5
= 8696 6261
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
imp 6260 8701
imp 8702 89
imp 8695 8703
imp 6268 8704
+ 8656 112
* 8430 8706
= 169 6270
imp 8708 89
all 8709
imp 8710 89
+ 6275 17
= 788 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 8711 8717
imp 8718 89
* 6270 1
= 8720 5
imp 8721 89
all 8722
imp 8723 89
+ 788 5
= 8725 8712
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
imp 8711 8730
imp 8731 89
imp 8724 8732
imp 8719 8733
all 8734
= 169 6838
imp 8736 89
all 8737
imp 8738 89
+ 6843 17
= 1462 8740
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
imp 8739 8745
imp 8746 89
* 6838 1
= 8748 5
imp 8749 89
all 8750
imp 8751 89
+ 1462 5
= 8753 8740
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
imp 8739 8758
imp 8759 89
imp 8752 8760
imp 8747 8761
all 8762
all 8763
= 1533 527
imp 8765 89
all 8766
imp 8767 89
imp 8768 89
imp 525 8769
imp 8770 89
+ 1533 5
= 8772 527
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
imp 525 8777
imp 8778 89
imp 539 8779
imp 8771 8780
all 8781
all 8782
all 8783
spec 553 577 1337
spec 8784 272 8785
spec 8764 5 8786
spec 8735 1 8787
spec 8705 8707 8788
mp 593 8789 1337
= 7744 8493
imp 8791 89
all 8792
imp 8793 89
* 854 584
s 8795
* 8796 127
s 8797
= 8691 8798
imp 8799 89
all 8800
imp 8801 89
* 8798 5
= 8691 8803
imp 8804 89
all 8805
imp 8806 89
imp 8802 8807
= 8720 17
imp 8809 89
all 8810
imp 8811 89
= 8720 69
imp 8813 89
all 8814
imp 8815 89
imp 8812 8816
all 8817
spec 337 8427 1337
spec 8818 8430 8819
spec 8808 8706 8820
= 7 577
imp 8822 89
all 8823
imp 8824 89
* 6 584
s 8826
* 8827 1
= 8828 8798
imp 8829 89
all 8830
imp 8831 89
imp 8825 8832
spec 8833 5 1337
mp 576 8834 1337
mp 8794 8821 8835
mp 8690 8790 8836
intro 8837
intro 8838
gen 8839
gen 8840
mp 8508 8686 8841
intro 8842
mp 8511 8517 8843
intro 8844
mp 8479 1337 8845
intro 8846
gen 8847
mp 8438 8461 8848
intro 8849
dne 8850
intro 8851
intro 8852
intro 8853
gen 8854
gen 8855
gen 8856
gen 8857
mp 617 8421 8858
intro 8859
mp 525 1337 1337
intro 8861
intro 8862
mp 533 1337 8863
intro 8864
dne 8865
mp 525 1337 8866
mp 531 1337 1337
intro 8868
intro 8869
mp 533 1337 8870
intro 8871
dne 8872
+ 577 17
= 8874 8462
imp 8875 89
all 8876
imp 8877 89
= 7666 17
imp 8879 89
all 8880
+ 584 112
+ 7107 127
= 8882 8883
imp 8884 89
all 8885
imp 8886 89
* 8 7071
+ 8888 112
= 8874 8889
spec 8885 8 1337
* 18 7102
+ 8892 127
= 3939 8893
* 5 7071
+ 8895 112
= 1 584
refl 577
law 8898
subst 8897 577 8896 1337 8899
* 17 7102
+ 8901 127
+ 8902 1
= 8903 8893
* 7102 5
= 1 8905
refl 7666
law 8907
subst 8906 7666 17 1337 8908
subst 4495 17 7666 8909 4503
+ 8902 8905
= 8911 1
* 127 272
* 1 8913
* 5 8913
+ 273 112
+ 8915 8916
+ 5 8917
+ 2905 8918
+ 8914 8919
+ 1 8920
= 1 8893
= 8893 1
+ 8915 273
+ 5 8924
+ 2905 8925
+ 8914 8926
+ 1 8927
+ 8928 112
* 272 577
* 5 8930
* 17 8930
+ 8932 4493
+ 17 8933
+ 902 8934
+ 8931 8935
+ 5 8936
+ 8937 127
= 8938 1
+ 8927 112
+ 1 8940
+ 8936 127
+ 5 8942
= 8943 8
= 8942 1
+ 8926 112
+ 8914 8946
+ 8935 127
+ 8931 8948
+ 8931 1
= 8949 8950
= 8948 1
+ 8925 112
+ 2905 8953
+ 8934 127
+ 902 8955
+ 902 1
= 8956 8957
= 8955 1
+ 8924 112
+ 5 8960
+ 8933 127
+ 17 8962
= 8963 25
+ 8933 1
+ 4493 1
+ 8932 8966
= 8965 8967
* 577 584
* 112 8969
+ 8970 5
+ 8971 1
+ 8970 8
= 8972 8973
all 8974
spec 23 8915 1337
spec 8975 273 8976
spec 8968 112 8977
refl 8961
law 8979
subst 8964 8960 8917 8978 8980
+ 8934 1
+ 17 8965
= 8982 8983
+ 112 8
= 159 8985
all 8986
spec 23 5 1337
spec 8987 8924 8988
spec 8984 112 8989
subst 8959 8961 8918 8981 8990
refl 8954
law 8992
subst 8958 8953 8918 8991 8993
+ 8935 1
+ 902 8982
= 8995 8996
* 17 584
+ 8998 5
+ 8999 1
+ 8998 8
= 9000 9001
all 9002
spec 23 2905 1337
spec 9003 8925 9004
spec 8997 112 9005
subst 8952 8954 8919 8994 9006
refl 8947
law 9008
subst 8951 8946 8919 9007 9009
+ 8936 1
+ 8931 8995
= 9011 9012
* 17 8969
+ 9014 5
+ 9015 1
+ 9014 8
= 9016 9017
all 9018
spec 23 8914 1337
spec 9019 8926 9020
spec 9013 112 9021
subst 8945 8947 8920 9010 9022
refl 8941
law 9024
subst 8944 8940 8920 9023 9025
+ 8937 1
+ 5 9011
= 9027 9028
spec 23 1 1337
spec 22 8927 9030
spec 9029 112 9031
subst 8939 8941 8921 9026 9032
= 8893 1952
= 8892 1
+ 8913 272
+ 51 9036
* 13 9037
+ 5 17
+ 8930 577
+ 51 9040
* 9039 9041
= 9042 1
+ 8914 2905
+ 1 9044
+ 9045 8925
+ 8931 902
+ 5 9047
+ 9048 8934
= 9049 1
+ 9044 8925
+ 1 9051
+ 9047 8934
+ 5 9053
= 9054 8
+ 9047 1
+ 8931 8957
= 9056 9057
spec 9019 2905 9020
spec 9058 8925 9059
refl 9052
law 9061
subst 9055 9051 8927 9060 9062
+ 9048 1
+ 5 9056
= 9064 9065
spec 22 9044 9030
spec 9066 8925 9067
subst 9050 9052 8928 9063 9068
* 1 9037
* 5 9037
+ 9070 9071
* 5 9041
* 17 9041
+ 9073 9074
= 9075 1
+ 9045 9071
+ 9048 9074
= 9078 9064
= 9074 1
* 5 51
* 5 9036
+ 9081 9082
* 17 51
* 17 9040
+ 9084 9085
= 9086 1
+ 5 9082
+ 17 9085
= 9089 25
+ 8930 1
* 17 9091
+ 8932 70
= 9092 9093
* 112 8
+ 148 326
= 9095 9096
all 9097
spec 74 5 1337
spec 9098 8913 9099
spec 9094 272 9100
refl 9088
law 9102
subst 9090 9082 8924 9101 9103
+ 1 9085
= 9086 9105
refl 9083
law 9107
subst 9106 9081 5 3638 9108
subst 9087 9088 8925 9104 9109
* 17 216
+ 9084 70
= 9111 9112
spec 9098 51 9099
spec 9113 9036 9114
subst 9080 9083 8925 9110 9115
refl 9077
law 9117
subst 9079 9071 8925 9116 9118
+ 1 9074
= 9075 9120
= 9073 1
* 1 9036
+ 52 9123
* 5 9040
+ 9081 9125
= 9126 1
+ 1 9123
+ 5 9125
= 9129 8
* 5 9091
+ 8931 59
= 9131 9132
spec 74 1 1337
spec 73 8913 9134
spec 9133 272 9135
refl 9128
law 9137
subst 9130 9123 9044 9136 9138
+ 1 9125
= 9126 9140
spec 53 1 1337
refl 9124
law 9143
subst 9141 52 1 9142 9144
subst 9127 9128 9045 9139 9145
* 5 216
+ 9081 59
= 9147 9148
spec 73 51 9134
spec 9149 9036 9150
subst 9122 9124 9045 9146 9151
refl 9072
law 9153
subst 9121 9070 9045 9152 9154
subst 9076 9077 9046 9119 9155
* 9039 1
+ 59 70
= 9157 9158
spec 80 1 1337
spec 79 5 9160
spec 9159 9037 9161
subst 9043 9072 9046 9156 9162
subst 9043 9046 8928 9069 9163
* 13 7071
* 9039 7102
= 9166 9157
= 7102 1
+ 9036 51
+ 9040 51
= 9170 1
+ 51 272
+ 8913 9172
+ 8930 216
+ 51 9091
= 9174 9175
+ 8969 8
+ 8969 1
+ 5 9178
= 9177 9179
all 9180
spec 34 8913 1337
spec 9181 51 9182
spec 9176 272 9183
+ 8913 3979
+ 577 51
+ 8930 9186
= 9187 9091
+ 1 577
= 2524 9189
spec 15 272 1337
spec 9190 51 9191
refl 9185
law 9193
subst 9188 3979 9172 9192 9194
+ 9040 1
+ 8930 2524
= 9196 9197
+ 8969 5
+ 9199 1
= 9200 9177
all 9201
spec 23 8913 1337
spec 9202 272 9203
spec 9198 51 9204
subst 9171 9185 9173 9195 9205
subst 9171 9173 9037 9184 9206
s 9036
= 1 9170
+ 9036 0
s 9210
+ 9040 0
s 9212
= 9213 193
add0 9036
law 9215
refl 9211
law 9217
subst 9214 9210 9036 9216 9218
addS 9036 0
law 9220
subst 9171 9211 9208 9219 9221
refl 9169
law 9223
subst 9209 9169 9208 9222 9224
= 7102 193
= 7101 1
* 1872 272
* 9172 577
= 9229 1
+ 272 8913
spec 9190 8913 9191
+ 8559 8913
* 51 577
+ 9234 8930
+ 1 8930
= 9235 9236
spec 56 272 1337
refl 9233
law 9239
subst 9237 8559 272 9238 9240
* 9172 1
+ 55 2984
= 9242 9243
spec 2188 127 2189
spec 9244 272 9245
subst 9230 9233 9231 9241 9246
subst 9230 9231 9036 9232 9247
= 7101 3711
= 628 1
= 1 3979
= 3979 1
+ 127 0
s 9253
= 3549 193
add0 127
law 9256
refl 9254
law 9258
subst 9255 9253 127 9257 9259
addS 127 0
law 9261
subst 9252 9254 626 9260 9262
refl 1949
law 9264
subst 9251 1949 626 9263 9265
subst 9250 1949 1872 3982 9266
refl 7070
law 9268
subst 9249 626 1872 9267 9269
subst 9227 9228 9036 9248 9270
refl 7071
law 9272
subst 9226 7070 9036 9271 9273
subst 9168 9208 9169 9225 9274
subst 9168 9169 9037 9207 9275
refl 9165
law 9277
subst 9167 7071 9037 9276 9278
= 8892 7107
spec 8403 1 8404
refl 8888
law 9282
subst 9280 8 13 9281 9283
subst 9035 9165 9038 9279 9284
subst 9035 9038 8928 9164 9285
refl 8889
law 9287
subst 9034 8888 8928 9286 9288
subst 8923 8929 8921 9033 9289
subst 8922 8889 8921 9290 9288
+ 8918 9045
+ 4493 127
+ 8932 9293
+ 17 9294
+ 9295 9048
= 9296 1
+ 2905 8917
+ 8914 9298
+ 1 9299
+ 5 9300
+ 902 9294
+ 8931 9302
+ 5 9303
+ 17 9304
= 9305 1
+ 5 9299
+ 1 9307
+ 17 9303
+ 5 9309
= 9310 8
= 9309 1
+ 5 9298
+ 8914 9313
+ 17 9302
+ 8931 9315
= 9316 8950
+ 17 8957
+ 902 25
= 9318 9319
+ 5 113
= 8985 9321
all 9322
spec 34 5 1337
spec 9323 2905 9324
spec 9320 8917 9325
refl 9314
law 9327
subst 9317 9313 8919 9326 9328
+ 17 8950
+ 8931 25
= 9330 9331
spec 9323 8914 9324
spec 9332 9298 9333
subst 9312 9314 8920 9329 9334
refl 9308
law 9336
subst 9311 9307 8920 9335 9337
spec 9323 1 9324
spec 32 9299 9339
subst 9306 9308 8921 9338 9340
+ 8917 9045
+ 5 9342
+ 9294 9048
+ 17 9344
= 9345 25
= 9344 1
+ 2905 8916
+ 8914 9348
+ 1 9349
+ 8915 9350
+ 902 9293
+ 8931 9352
+ 5 9353
+ 8932 9354
= 9355 1
+ 8915 9349
+ 1 9357
+ 8932 9353
+ 5 9359
= 9360 8
= 9359 1
+ 8915 9348
+ 8914 9363
+ 8932 9352
+ 8931 9365
= 9366 8950
+ 8932 8957
+ 8932 1
+ 902 9369
= 9368 9370
+ 8970 1
+ 5 9372
= 8973 9373
all 9374
spec 34 8915 1337
spec 9375 2905 9376
spec 9371 8916 9377
refl 9364
law 9379
subst 9367 9363 9298 9378 9380
+ 8932 8950
+ 8931 9369
= 9382 9383
spec 9375 8914 9376
spec 9384 9348 9385
subst 9362 9364 9299 9381 9386
refl 9358
law 9388
subst 9361 9357 9299 9387 9389
+ 8932 8
+ 5 9369
= 9391 9392
spec 9375 1 9376
spec 9393 9349 9394
subst 9356 9358 9300 9390 9395
+ 8916 9045
+ 8915 9397
+ 9293 9048
+ 8932 9399
= 9400 9369
= 9399 1
+ 2905 112
+ 8914 9403
+ 1 9404
+ 273 9405
+ 902 127
+ 8931 9407
+ 5 9408
+ 4493 9409
= 9410 1
+ 273 9404
+ 1 9412
+ 4493 9408
+ 5 9414
= 9415 8
= 9414 1
+ 273 9403
+ 8914 9418
+ 4493 9407
+ 8931 9420
= 9421 8950
+ 4493 8957
+ 902 8966
= 9423 9424
+ 5265 8
+ 5265 1
+ 5 9427
= 9426 9428
all 9429
spec 34 273 1337
spec 9430 2905 9431
spec 9425 112 9432
refl 9419
law 9434
subst 9422 9418 9348 9433 9435
+ 4493 8950
+ 8931 8966
= 9437 9438
spec 9430 8914 9431
spec 9439 9403 9440
subst 9417 9419 9349 9436 9441
refl 9413
law 9443
subst 9416 9412 9349 9442 9444
+ 4493 8
+ 5 8966
= 9446 9447
spec 9430 1 9431
spec 9448 9404 9449
subst 9411 9413 9350 9445 9450
+ 112 9045
+ 273 9452
+ 127 9048
+ 4493 9454
= 9455 8966
= 9454 1
+ 112 9044
+ 1 9458
+ 127 9047
+ 5 9460
= 9461 8
= 9460 1
+ 112 2905
+ 8914 9464
+ 127 902
+ 8931 9466
= 9467 8950
spec 1953 2905 1954
refl 9465
law 9470
subst 9468 9464 9403 9469 9471
+ 127 8950
+ 8931 128
= 9473 9474
spec 1773 8914 1774
spec 9475 2905 9476
subst 9463 9465 9404 9472 9477
refl 9459
law 9479
subst 9462 9458 9404 9478 9480
spec 1773 1 1774
spec 3973 9044 9482
subst 9457 9459 9405 9481 9483
refl 9453
law 9485
subst 9456 9452 9405 9484 9486
+ 9293 1
+ 4493 128
= 9488 9489
+ 5265 5
+ 9491 1
= 9492 9426
all 9493
spec 23 273 1337
spec 9494 112 9495
spec 9490 9045 9496
subst 9402 9453 9406 9487 9497
subst 9402 9406 9350 9451 9498
refl 9398
law 9500
subst 9401 9397 9350 9499 9501
+ 9294 1
+ 8932 9488
= 9503 9504
spec 8975 8916 8976
spec 9505 9045 9506
subst 9347 9398 9351 9502 9507
subst 9347 9351 9300 9396 9508
refl 9343
law 9510
subst 9346 9342 9300 9509 9511
+ 9295 1
+ 17 9503
= 9513 9514
spec 8987 8917 8988
spec 9515 9045 9516
subst 9297 9343 9301 9512 9517
subst 9297 9301 8921 9341 9518
+ 8918 7666
+ 9295 8905
= 9521 9513
= 8905 1
* 9037 1
* 9041 5
= 9525 1
* 9036 1
+ 55 9527
* 9040 5
+ 238 9529
= 9530 1
+ 1 9527
+ 5 9529
= 9533 8
= 9529 1
* 8913 1
+ 9536 2984
* 8930 5
* 577 5
+ 9538 9539
= 9540 1
+ 8914 2984
+ 8931 9539
= 9543 8950
* 577 1
= 9545 3711
spec 66 272 1337
spec 9546 1 9547
refl 9542
law 9549
subst 9544 2984 2905 9548 9550
+ 1 9539
= 9540 9552
= 9538 1
* 127 2905
* 272 902
= 9556 1
* 2223 272
* 273 1
* 5 2984
= 9559 9560
spec 85 127 3842
spec 9561 272 9562
* 2979 272
* 3856 577
= 9565 3711
= 2984 2905
spec 66 127 1337
spec 9567 1 9568
refl 9564
law 9570
subst 9566 2979 2223 9569 9571
= 1 9565
* 9539 1
* 577 59
= 9574 9575
all 9576
spec 86 127 1337
spec 9577 1 9578
spec 3859 272 9579
subst 9573 9564 9555 9580 9571
subst 9557 9564 9558 9572 9581
subst 9557 9558 8914 9563 9582
* 127 2984
* 272 9539
= 9585 2984
refl 9584
law 9587
subst 9586 2984 2905 9548 9588
* 8930 1
* 272 9545
= 9590 9591
spec 9577 272 9578
spec 9592 1 9593
subst 9554 9584 9555 9589 9594
subst 9554 9555 8914 9583 9595
refl 9537
law 9597
subst 9553 9536 8914 9596 9598
subst 9541 9542 9044 9551 9599
* 9040 1
+ 9590 9545
= 9601 9602
* 9199 1
* 8969 1
+ 9605 59
= 9604 9606
all 9607
spec 80 8913 1337
spec 9608 272 9609
spec 9603 1 9610
subst 9535 9537 9044 9600 9611
refl 9532
law 9613
subst 9534 9527 9044 9612 9614
+ 1 9529
= 9530 9616
refl 9528
law 9618
subst 9617 55 1 2405 9619
subst 9531 9532 9045 9615 9620
* 9041 1
+ 55 9601
= 9622 9623
spec 2188 9036 2189
spec 9624 1 9625
subst 9526 9528 9045 9621 9626
= 8905 64
subst 9628 7071 9037 9276 8908
subst 9523 9524 9045 9627 9629
refl 9520
law 9631
subst 9522 7666 9045 9630 9632
+ 1 8905
= 8911 9634
= 8902 1
= 8902 1952
= 8901 1
= 8901 70
refl 8895
law 9640
subst 9639 7071 9037 9276 9641
subst 9638 9071 8925 9116 9642
refl 8896
law 9644
subst 9637 8895 8925 9643 9645
subst 9636 8953 8918 8991 9646
+ 8896 7666
refl 9648
law 9649
subst 9635 8896 8918 9647 9650
subst 8912 9520 9292 9633 9651
subst 8912 9292 8921 9519 9652
subst 8912 8921 8889 9291 9653
subst 8904 7666 17 8910 9654
subst 8894 8896 577 8900 9655
mp 8890 8891 9656
intro 9657
mp 8887 1337 9658
intro 9659
gen 9660
mp 8881 1337 9661
intro 9662
dne 9663
mp 8878 1337 9664
intro 9665
gen 9666
mp 530 8873 9667
intro 9668
dne 9669
mp 544 8867 9670
intro 9671
intro 9672
intro 9673
gen 9674
gen 9675
gen 9676
gen 9677
gen 9678
mp 554 8860 9679
intro 9680
+ 3545 17
* 731 9682
+ 112 9683
= 9684 1
* 5 112
* 1 9686
* 17 112
* 1 9688
* 112 112
* 17 9690
* 1 9691
+ 17 9688
+ 5 9693
+ 9692 9694
+ 9689 9695
+ 9687 9696
+ 64 9697
* 5 9682
+ 9699 112
* 9700 626
+ 9701 17
= 1 9702
= 9702 1
+ 9692 9693
+ 9689 9705
+ 9687 9706
+ 64 9707
+ 9708 5
* 5 17
* 5 5404
* 5 2406
* 127 127
* 112 9713
* 5 9714
+ 112 2406
+ 9715 9716
+ 9712 9717
+ 9711 9718
+ 9710 9719
+ 9720 17
= 9721 1
+ 9707 5
+ 64 9723
+ 9719 17
+ 9710 9725
+ 9710 1
= 9726 9727
= 9725 1
+ 9706 5
+ 9687 9730
+ 9718 17
+ 9711 9732
+ 9711 1
= 9733 9734
= 9732 1
+ 9705 5
+ 9689 9737
+ 9717 17
+ 9712 9739
+ 9712 1
= 9740 9741
= 9739 1
+ 9693 5
+ 9692 9744
+ 9716 17
+ 9715 9746
+ 9715 1
= 9747 9748
= 9746 1
+ 5 9688
+ 17 9751
+ 112 25
+ 17 113
= 9753 9754
spec 3974 5 3975
spec 9755 9688 9756
+ 9688 5
+ 17 9758
+ 2406 17
+ 112 9760
= 9761 113
+ 2406 1
+ 1 2406
= 9763 9764
spec 15 9688 1337
spec 9765 5 9766
refl 9759
law 9768
subst 9762 9758 9751 9767 9769
+ 9716 1
+ 112 9763
= 9771 9772
spec 3992 9688 3993
spec 9773 5 9774
subst 9750 9759 9752 9770 9775
subst 9750 9752 9694 9757 9776
refl 9745
law 9778
subst 9749 9744 9694 9777 9779
+ 9717 1
+ 9715 9771
= 9781 9782
* 272 272
* 127 9784
* 17 9785
+ 9786 5
+ 9787 1
+ 9786 8
= 9788 9789
all 9790
spec 23 9692 1337
spec 9791 9693 9792
spec 9783 5 9793
subst 9743 9745 9695 9780 9794
refl 9738
law 9796
subst 9742 9737 9695 9795 9797
+ 9718 1
+ 9712 9781
= 9799 9800
* 17 8913
+ 9802 5
+ 9803 1
+ 9802 8
= 9804 9805
all 9806
spec 23 9689 1337
spec 9807 9705 9808
spec 9801 5 9809
subst 9736 9738 9696 9798 9810
refl 9731
law 9812
subst 9735 9730 9696 9811 9813
+ 9719 1
+ 9711 9799
= 9815 9816
* 17 862
+ 9818 5
+ 9819 1
+ 9818 8
= 9820 9821
all 9822
spec 23 9687 1337
spec 9823 9706 9824
spec 9817 5 9825
subst 9729 9731 9697 9814 9826
refl 9724
law 9828
subst 9728 9723 9697 9827 9829
+ 9720 1
+ 9710 9815
= 9831 9832
+ 9758 1
+ 9688 8
= 9834 9835
all 9836
spec 23 64 1337
spec 9837 9707 9838
spec 9833 5 9839
subst 9722 9724 9698 9830 9840
= 9702 42
= 9701 1
+ 9689 17
+ 64 9844
* 9845 1866
+ 9712 112
+ 9710 9847
* 9848 1872
= 9849 1
+ 64 9687
+ 9851 9706
+ 9710 9711
+ 9853 1
+ 9710 9734
= 9854 9855
spec 9837 9687 9838
spec 9856 9706 9857
* 64 1866
* 9844 1866
+ 9859 9860
* 9710 1872
* 9847 1872
+ 9862 9863
= 9864 1
+ 9851 9860
+ 9853 9863
= 9867 9854
= 9863 1
+ 9689 9692
+ 9870 9693
+ 9712 9715
+ 9872 1
+ 9712 9748
= 9873 9874
spec 9807 9692 9808
spec 9875 9693 9876
* 9689 1866
* 17 1866
+ 9878 9879
* 9712 1872
* 112 1872
+ 9881 9882
= 9883 1
+ 9870 9879
+ 9872 9882
= 9886 9873
= 9882 1
+ 9084 9688
* 112 51
+ 9890 2406
= 9891 9764
spec 53 17 1337
refl 9889
law 9894
subst 9892 9084 17 9893 9895
* 112 216
+ 9890 326
= 9897 9898
* 127 8
+ 3081 2979
= 9900 9901
all 9902
spec 74 17 1337
spec 9903 51 9904
spec 9899 112 9905
subst 9888 9889 9693 9896 9906
refl 9885
law 9908
subst 9887 9879 9693 9907 9909
+ 1 9882
= 9883 9911
= 9881 1
* 9689 51
* 9689 112
+ 9914 9915
* 9712 51
* 9712 127
+ 9917 9918
= 9919 1
+ 9689 9915
+ 9712 9918
= 9922 9741
= 9918 1
* 9688 112
* 1 9925
* 2406 127
* 5 9927
= 9928 59
* 2406 1
* 112 2979
= 9930 9931
all 3855
spec 86 17 1337
spec 9933 112 9934
spec 9932 112 9935
refl 9926
law 9937
subst 9929 9925 9691 9936 9938
* 9712 1
* 5 9930
= 9940 9941
spec 85 9688 3842
spec 9942 112 9943
subst 9924 9926 9692 9939 9944
refl 9921
law 9946
subst 9923 9915 9692 9945 9947
+ 1 9918
= 9919 9949
spec 53 9689 1337
refl 9916
law 9952
subst 9950 9914 9689 9951 9953
subst 9920 9921 9870 9948 9954
* 9712 216
+ 9917 9940
= 9956 9957
* 9802 8
* 9802 5
* 9802 1
+ 9960 9961
= 9959 9962
all 9963
spec 74 9689 1337
spec 9964 51 9965
spec 9958 112 9966
subst 9913 9916 9870 9955 9967
refl 9880
law 9969
subst 9912 9878 9870 9968 9970
subst 9884 9885 9871 9910 9971
* 9847 1
+ 9940 326
= 9973 9974
* 9803 1
+ 9961 59
= 9976 9977
all 9978
spec 80 9689 1337
spec 9979 17 9980
spec 9975 1866 9981
subst 9869 9880 9871 9972 9982
subst 9869 9871 9706 9877 9983
refl 9866
law 9985
subst 9868 9860 9706 9984 9986
+ 1 9863
= 9864 9988
= 9862 1
* 64 51
* 64 112
+ 9991 9992
* 9710 51
* 9710 127
+ 9994 9995
= 9996 1
+ 64 9992
+ 9710 9995
= 9999 9727
* 9710 1
* 5 70
= 10001 10002
spec 85 5 3842
spec 10003 112 10004
refl 9998
law 10006
subst 10000 9992 9687 10005 10007
+ 1 9995
= 9996 10009
spec 53 64 1337
refl 9993
law 10012
subst 10010 9991 64 10011 10013
subst 9997 9998 9851 10008 10014
* 9710 216
+ 9994 10001
= 10016 10017
* 9688 8
* 9688 5
* 9688 1
+ 10020 10021
= 10019 10022
all 10023
spec 74 64 1337
spec 10024 51 10025
spec 10018 112 10026
subst 9990 9993 9851 10015 10027
refl 9861
law 10029
subst 9989 9859 9851 10028 10030
subst 9865 9866 9852 9987 10031
* 9848 1
+ 10001 9973
= 10033 10034
* 9758 1
+ 10021 59
= 10036 10037
all 10038
spec 80 64 1337
spec 10039 9844 10040
spec 10035 1866 10041
subst 9850 9861 9852 10032 10042
subst 9850 9852 9708 9858 10043
* 9845 364
* 9848 626
= 10046 10033
= 626 1
= 1 1949
= 1949 1
= 9254 193
add0 112
law 10052
refl 3946
law 10054
subst 10051 3671 112 10053 10055
addS 112 0
law 10057
subst 10050 3946 364 10056 10058
refl 1947
law 10060
subst 10049 1947 364 10059 10061
subst 10048 1947 1866 1955 10062
refl 10045
law 10064
subst 10047 364 1866 10063 10065
* 1 626
= 9701 10067
= 9700 1
+ 64 9689
+ 10070 17
+ 9710 9712
+ 10072 1
+ 9710 9741
= 10073 10074
spec 9837 9689 9838
spec 10075 17 10076
= 9700 3939
= 9699 1
* 1 9751
* 5 25
+ 9710 59
= 10081 10082
spec 73 5 9134
spec 10083 9688 10084
= 9699 59
= 9682 1
= 9682 42
spec 3846 17 3847
refl 510
law 10090
subst 10088 414 9688 10089 10091
subst 10087 9758 9751 9767 10092
refl 513
law 10094
subst 10086 510 9751 10093 10095
subst 10079 10080 10070 10085 10096
refl 514
law 10098
subst 10078 513 10070 10097 10099
subst 10069 10071 9845 10077 10100
refl 515
law 10102
subst 10068 514 9845 10101 10103
subst 9843 10045 9846 10066 10104
subst 9843 9846 9708 10044 10105
refl 516
law 10107
subst 9842 515 9708 10106 10108
subst 9704 9709 9698 9841 10109
subst 9703 516 9698 10110 10108
+ 9692 9751
+ 9689 10112
+ 9687 10113
+ 64 10114
+ 17 10115
+ 17 2406
+ 9715 10117
+ 9712 10118
+ 9711 10119
+ 9710 10120
+ 112 10121
= 10122 1
+ 17 10114
+ 64 10124
+ 112 10120
+ 9710 10126
= 10127 9727
= 10126 1
+ 17 10113
+ 9687 10130
+ 112 10119
+ 9711 10132
= 10133 9734
= 10132 1
+ 17 10112
+ 9689 10136
+ 112 10118
+ 9712 10138
= 10139 9741
= 10138 1
+ 9692 9752
+ 112 10117
+ 9715 10143
= 10144 9748
refl 10142
law 10146
subst 10145 9752 9694 9757 10147
+ 112 9748
+ 9715 113
= 10149 10150
spec 3974 9692 3975
spec 10151 9751 10152
subst 10141 10142 9695 10148 10153
refl 10137
law 10155
subst 10140 10136 9695 10154 10156
+ 112 9741
+ 9712 113
= 10158 10159
spec 3974 9689 3975
spec 10160 10112 10161
subst 10135 10137 9696 10157 10162
refl 10131
law 10164
subst 10134 10130 9696 10163 10165
+ 112 9734
+ 9711 113
= 10167 10168
spec 3974 9687 3975
spec 10169 10113 10170
subst 10129 10131 9697 10166 10171
refl 10125
law 10173
subst 10128 10124 9697 10172 10174
+ 112 9727
+ 9710 113
= 10176 10177
spec 3974 64 3975
spec 10178 10114 10179
subst 10123 10125 9698 10175 10180
= 9684 113
= 9683 1
+ 1 1023
+ 51 10184
* 10185 9751
+ 5 3838
+ 51 10187
* 10188 10117
= 10189 1
+ 9687 9870
+ 64 10191
+ 9751 10192
+ 9711 9872
+ 9710 10194
+ 10117 10195
= 10196 1
+ 9692 9688
+ 9689 10198
+ 9687 10199
+ 64 10200
+ 5 10201
+ 9715 2406
+ 9712 10203
+ 9711 10204
+ 9710 10205
+ 17 10206
= 10207 1
+ 5 10200
+ 64 10209
+ 17 10205
+ 9710 10211
= 10212 9727
= 10211 1
+ 5 10199
+ 9687 10215
+ 17 10204
+ 9711 10217
= 10218 9734
= 10217 1
+ 5 10198
+ 9689 10221
+ 17 10203
+ 9712 10223
= 10224 9741
+ 17 9748
+ 9715 25
= 10226 10227
spec 9323 9692 9324
spec 10228 9688 10229
refl 10222
law 10231
subst 10225 10221 10112 10230 10232
+ 17 9741
+ 9712 25
= 10234 10235
spec 9323 9689 9324
spec 10236 10198 10237
subst 10220 10222 10113 10233 10238
refl 10216
law 10240
subst 10219 10215 10113 10239 10241
+ 17 9734
+ 9711 25
= 10243 10244
spec 9323 9687 9324
spec 10245 10199 10246
subst 10214 10216 10114 10242 10247
refl 10210
law 10249
subst 10213 10209 10114 10248 10250
+ 17 9727
+ 9710 25
= 10252 10253
spec 9323 64 9324
spec 10254 10200 10255
subst 10208 10210 10115 10251 10256
+ 9688 10192
+ 5 10258
+ 2406 10195
+ 17 10260
= 10261 25
= 10260 1
+ 9688 10191
+ 64 10264
+ 2406 10194
+ 9710 10266
= 10267 9727
= 10266 1
+ 9688 9870
+ 9687 10270
+ 2406 9872
+ 9711 10272
= 10273 9734
= 10272 1
+ 9688 9692
+ 9689 10276
+ 2406 9715
+ 9712 10278
= 10279 9741
spec 9765 9692 9766
refl 10277
law 10282
subst 10280 10276 10198 10281 10283
+ 2406 9741
+ 9712 9763
= 10285 10286
+ 8913 8
+ 8913 1
+ 5 10289
= 10288 10290
all 10291
spec 34 9688 1337
spec 10292 9689 10293
spec 10287 9692 10294
subst 10275 10277 10199 10284 10295
refl 10271
law 10297
subst 10274 10270 10199 10296 10298
+ 2406 9734
+ 9711 9763
= 10300 10301
spec 10292 9687 10293
spec 10302 9870 10303
subst 10269 10271 10200 10299 10304
refl 10265
law 10306
subst 10268 10264 10200 10305 10307
+ 2406 9727
+ 9710 9763
= 10309 10310
spec 10292 64 10293
spec 10311 10191 10312
subst 10263 10265 10201 10308 10313
refl 10259
law 10315
subst 10262 10258 10201 10314 10316
+ 10117 1
+ 17 9763
= 10318 10319
spec 8987 9688 8988
spec 10320 10192 10321
subst 10197 10259 10202 10317 10322
subst 10197 10202 10115 10257 10323
* 51 9751
* 10184 9751
+ 10325 10326
* 51 10117
* 10187 10117
+ 10328 10329
= 10330 1
+ 9751 10326
+ 10117 10329
= 10333 10318
= 10329 1
+ 9687 9692
+ 10070 10336
+ 9711 9715
+ 10072 10338
= 10339 1
+ 9689 10336
+ 64 10341
+ 9712 10338
+ 9710 10343
= 10344 9727
+ 9712 9734
+ 9711 9741
= 10346 10347
+ 9802 1
+ 5 10349
= 9805 10350
all 10351
spec 34 9689 1337
spec 10352 9687 10353
spec 10348 9692 10354
refl 10342
law 10356
subst 10345 10341 10191 10355 10357
spec 10075 10336 10076
subst 10340 10342 10192 10358 10359
* 1023 9751
+ 10080 10361
* 5 10117
* 3838 10117
+ 10363 10364
= 10365 1
+ 10070 10361
+ 10072 10364
= 10368 10073
= 10364 1
* 1023 5
* 1023 9688
+ 10371 10372
* 3838 17
* 3838 2406
+ 10374 10375
= 10376 1
+ 9687 10372
+ 9711 10375
= 10379 9734
= 10375 1
* 112 9688
* 1 10382
* 127 2406
* 5 10384
= 10385 59
= 10384 1
* 414 112
* 3545 127
= 10389 2223
refl 10388
law 10391
subst 10390 414 9688 10089 10392
= 1 10389
* 3545 1
* 127 326
= 10395 10396
spec 3860 17 3861
spec 10397 112 10398
subst 10394 10388 10382 10399 10392
subst 10387 10388 9925 10393 10400
subst 10387 9925 9691 9936 10401
refl 10383
law 10403
subst 10386 10382 9691 10402 10404
spec 3841 9688 3843
subst 10381 10383 9692 10405 10406
refl 10378
law 10408
subst 10380 10372 9692 10407 10409
+ 1 10375
= 10376 10411
= 10374 1
* 1 148
* 5 146
= 10415 59
spec 3846 5 3847
refl 10414
law 10418
subst 10416 148 9686 10417 10419
spec 3841 5 3843
subst 10413 10414 9687 10420 10421
refl 10373
law 10423
subst 10412 10371 9687 10422 10424
subst 10377 10378 10336 10410 10425
* 3838 25
+ 10374 3839
= 10427 10428
* 17 272
* 10430 8
* 10430 5
* 10430 1
+ 10432 10433
= 10431 10434
all 10435
spec 74 1023 1337
spec 10436 5 10437
spec 10429 9688 10438
subst 10370 10373 10336 10426 10439
refl 10367
law 10441
subst 10369 10361 10336 10440 10442
+ 1 10364
= 10365 10444
refl 10362
law 10446
subst 10445 10080 10070 10085 10447
subst 10366 10367 10337 10443 10448
* 10187 1
+ 59 3839
= 10450 10451
spec 79 1023 9160
spec 10452 9751 10453
subst 10335 10362 10337 10449 10454
subst 10335 10337 10192 10360 10455
refl 10332
law 10457
subst 10334 10326 10192 10456 10458
+ 1 10329
= 10330 10460
= 10328 1
* 51 9688
+ 238 10463
* 51 2406
+ 4705 10465
= 10466 1
+ 5 10463
+ 17 10465
= 10469 25
spec 56 9688 1337
refl 10468
law 10472
subst 10470 10463 9688 10471 10473
+ 1 10465
= 10466 10475
spec 56 5 1337
refl 10464
law 10478
subst 10476 238 5 10477 10479
subst 10467 10468 9751 10474 10480
* 51 25
+ 4705 55
= 10482 10483
* 51 8
+ 238 55
= 10485 10486
all 10487
spec 74 51 1337
spec 10488 5 10489
spec 10484 9688 10490
subst 10462 10464 9751 10481 10491
refl 10327
law 10493
subst 10461 10325 9751 10492 10494
subst 10331 10332 10193 10459 10495
* 10188 1
+ 55 10450
= 10497 10498
spec 2188 10184 2189
spec 10499 9751 10500
subst 10190 10327 10193 10496 10501
subst 10190 10193 10115 10324 10502
* 10185 510
* 10188 9682
= 10505 10497
refl 10504
law 10507
subst 10506 510 9751 10093 10508
* 1 9682
= 9683 10510
= 731 1
+ 10184 51
+ 10187 51
= 10514 1
+ 51 1023
+ 1 10516
+ 5 216
= 10518 2028
spec 34 1 1337
spec 33 51 10520
spec 10519 1023 10521
+ 1023 51
+ 1 10523
+ 3838 51
+ 5 10525
= 10526 8
+ 3838 1
+ 1 3838
= 10528 10529
spec 15 1023 1337
spec 10530 51 10531
refl 10524
law 10533
subst 10527 10523 10516 10532 10534
+ 10187 1
+ 5 10528
= 10536 10537
spec 22 1023 9030
spec 10538 51 10539
subst 10515 10524 10517 10535 10540
subst 10515 10517 10185 10522 10541
s 10184
= 1 10514
+ 10184 0
s 10545
+ 10187 0
s 10547
= 10548 193
add0 10184
law 10550
refl 10546
law 10552
subst 10549 10545 10184 10551 10553
addS 10184 0
law 10555
subst 10515 10546 10543 10554 10556
refl 10513
law 10558
subst 10544 10513 10543 10557 10559
= 731 193
= 633 1
* 1866 1
* 1872 5
= 10564 1
+ 55 326
+ 238 3081
= 10567 1
+ 1 326
+ 5 3081
= 10570 8
refl 10569
law 10572
subst 10571 326 1023 3848 10573
+ 1 3081
= 10567 10575
refl 10566
law 10577
subst 10576 55 1 2405 10578
subst 10568 10569 10184 10574 10579
* 1872 1
+ 55 2979
= 10581 10582
spec 2188 112 2189
spec 10583 1 10584
subst 10565 10566 10184 10580 10585
= 633 64
refl 369
law 10588
subst 10587 364 1866 10063 10589
subst 10562 10563 10184 10586 10590
refl 509
law 10592
subst 10561 369 10184 10591 10593
subst 10512 10543 10513 10560 10594
subst 10512 10513 10185 10542 10595
refl 511
law 10597
subst 10511 509 10185 10596 10598
subst 10183 10504 10186 10509 10599
subst 10183 10186 10115 10503 10600
refl 512
law 10602
subst 10182 511 10115 10601 10603
subst 9685 10116 9698 10181 10604
subst 9685 9698 516 10111 10605
gen 10606
gen 10607
gen 10608
gen 10609
mp 521 9681 10610
intro 10611
imp 488 8434
all 10613
imp 10614 89
all 10615
imp 10616 89
imp 204 10617
all 10618
spec 10618 1 1337
spec 92 1 1337
mp 92 10620 10621
intro 10622
imp 368 8434
all 10624
imp 10625 89
all 10626
imp 10627 89
imp 444 10628
imp 10618 10629
all 10630
= 7 0
imp 10632 89
all 10633
imp 10634 89
imp 10635 499
all 10636
imp 10637 89
all 10638
imp 10639 89
imp 97 10640
ind 10618
* 6 112
s 10643
* 10644 1
* 258 0
s 10646
= 10645 10647
imp 10648 89
all 10649
imp 10650 89
imp 10635 10651
all 10652
spec 10638 0 1337
spec 181 1 1337
imp 97 186
imp 256 10656
= 730 17
imp 10658 89
all 10659
imp 10660 89
imp 108 4817
imp 10661 10662
all 10663
spec 125 193 1337
spec 10664 0 10665
spec 10657 1 10666
mp 10635 10667 1337
spec 97 1 1337
mp 97 10668 10669
mp 180 10655 10670
intro 10671
dne 10672
intro 10673
gen 10674
mp 10653 10654 10675
intro 10676
intro 10677
mp 10641 10642 10678
spec 7625 5 7626
mp 102 10680 7628
mp 444 10681 1337
mp 204 1337 10682
= 7 626
imp 10684 89
all 10685
imp 10686 89
* 7102 17
s 10688
= 8444 10689
imp 10690 89
all 10691
imp 10692 89
imp 10687 10693
all 10694
imp 10695 89
all 10696
imp 10697 89
* 449 5
= 10699 8655
imp 10700 89
all 10701
imp 10702 89
imp 10703 89
all 10704
= 113 112
imp 10706 89
all 10707
imp 10708 89
* 579 5
= 10710 8666
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
all 10715
imp 10716 89
imp 8425 10717
imp 8594 10718
imp 7100 10719
imp 1206 10720
imp 6651 7150
imp 220 10722
all 10723
* 750 5
s 8691
= 10725 10726
imp 10727 89
all 10728
imp 10729 89
imp 10730 89
all 10731
imp 10732 89
imp 444 10733
imp 7231 10734
imp 10724 10735
imp 7146 10736
all 10737
= 216 584
imp 10739 89
all 10740
imp 10741 89
= 59 755
imp 10743 89
all 10744
imp 10745 89
imp 429 10746
imp 220 10747
all 10748
* 783 5
* 6344 1
s 10751
= 10750 10752
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
imp 444 10759
imp 440 10760
imp 10749 10761
imp 10742 10762
all 10763
all 10764
spec 465 112 1337
spec 10765 17 10766
spec 10738 17 10767
spec 10721 5 10768
mp 425 10769 1337
mp 436 10770 1337
spec 92 17 1337
mp 10709 10771 10772
mp 805 10773 1337
= 7 628
imp 10775 89
all 10776
imp 10777 89
* 8796 17
s 10779
= 8828 10780
imp 10781 89
all 10782
imp 10783 89
imp 10778 10784
all 10785
imp 10786 89
all 10787
imp 10788 89
= 7 854
imp 10790 89
all 10791
imp 10792 89
* 7375 1
* 7406 17
s 10795
= 10794 10796
imp 10797 89
all 10798
imp 10799 89
imp 10793 10800
all 10801
imp 10802 89
all 10803
imp 10804 89
* 127 10780
+ 10806 17
* 8796 10807
s 10808
= 8828 10809
imp 10810 89
all 10811
imp 10812 89
imp 10778 10813
all 10814
* 17 8655
+ 10816 1
spec 10803 10817 1337
* 783 1
= 10819 5
imp 10820 89
all 10821
imp 10822 89
s 8905
* 8493 10824
* 112 10824
+ 10826 5
* 7102 10827
s 10828
= 1 10809
* 8796 1
s 10831
* 127 10832
+ 10833 1
* 8796 10834
s 10835
* 8798 10832
= 10836 10837
* 7406 1
s 10839
* 5 10840
+ 10841 1
* 7406 10842
s 10843
* 7406 5
s 10845
* 10846 10840
= 10844 10847
all 10848
spec 476 7102 1337
spec 10849 112 10850
spec 10838 5 10851
refl 10829
law 10853
subst 10830 10829 10825 10852 10854
= 1 127
imp 10856 89
* 8798 10780
= 8828 10858
imp 10859 89
all 10860
imp 10861 89
* 7406 272
s 10863
= 10819 10864
imp 10865 89
all 10866
imp 10867 89
* 10864 5
= 10819 10869
imp 10870 89
all 10871
imp 10872 89
imp 10868 10873
= 8748 17
imp 10875 89
all 10876
imp 10877 89
= 8748 69
imp 10879 89
all 10880
imp 10881 89
imp 10878 10882
all 10883
* 193 577
s 10885
spec 337 10886 1337
spec 10884 8493 10887
spec 10874 10824 10888
= 7 272
imp 10890 89
all 10891
imp 10892 89
= 10794 10864
imp 10894 89
all 10895
imp 10896 89
imp 8825 10897
spec 10898 1 1337
spec 209 127 8377
spec 340 1 1337
spec 339 127 10901
mp 10778 10902 1337
mp 6495 10900 10903
mp 10857 10904 1337
mp 10893 10899 10905
mp 8832 10889 10906
mp 10862 1337 10907
intro 10908
* 7406 112
s 10910
* 10864 10911
= 10794 10912
imp 10913 89
all 10914
imp 10915 89
subst 2774 1 127 1337 2776
* 854 755
s 10918
* 10919 1
= 10920 5
imp 10921 89
all 10922
imp 10923 89
* 10824 8493
= 1 10858
* 8798 1
* 1 8798
= 10927 10928
spec 66 8493 1337
spec 10929 10824 10930
refl 10825
law 10932
subst 10926 10825 10925 10931 10933
* 6314 1
= 10935 10780
imp 10936 89
all 10937
imp 10938 89
= 10920 10911
imp 10940 89
all 10941
imp 10942 89
* 10911 5
= 10920 10944
imp 10945 89
all 10946
imp 10947 89
imp 10943 10948
* 2479 788
s 10950
* 10951 1
= 10952 17
imp 10953 89
all 10954
imp 10955 89
= 10952 69
imp 10957 89
all 10958
imp 10959 89
imp 10956 10960
all 10961
spec 337 6285 1337
spec 10962 10824 10963
spec 10949 8493 10964
* 6285 17
= 10966 10824
spec 10937 17 1337
mp 10967 10968 1337
intro 10969
mp 10939 10965 10970
subst 10924 10925 10825 10934 10971
subst 10916 127 1 10917 10972
mp 10862 1337 10973
intro 10974
mp 10857 10909 10975
intro 10976
dne 10977
subst 10823 10825 10829 10855 10978
intro 10979
gen 10980
mp 10815 10818 10981
intro 10982
mp 10805 1337 10983
intro 10984
gen 10985
mp 10702 1337 10986
intro 10987
dne 10988
mp 10789 1337 10989
intro 10990
gen 10991
mp 10705 10774 10992
intro 10993
dne 10994
mp 10698 1337 10995
intro 10996
gen 10997
mp 10616 10683 10998
intro 10999
dne 11000
intro 11001
intro 11002
gen 11003
mp 10631 10679 11004
mp 10619 10623 11005
intro 11006
intro 11007
gen 11008
gen 11009
mp 508 10612 11010
intro 11011
s 148
* 17 11013
+ 11014 5
* 112 11015
s 11016
= 11017 1
* 17 17
* 5 11019
* 1 11020
+ 5235 9710
+ 11021 11022
+ 51 11023
s 414
* 11025 11013
= 1 11026
= 11026 1
+ 51 9710
+ 51 5235
* 11029 11030
+ 51 9688
+ 51 9686
* 11032 11033
= 11034 1
+ 11021 9710
+ 11030 11036
* 5 9691
+ 11038 9688
+ 11033 11039
= 11040 1
+ 5235 11036
+ 51 11042
+ 9686 11039
+ 51 11044
= 11045 216
+ 11038 1
+ 9686 11047
+ 9686 1
+ 11038 11049
= 11048 11050
+ 5404 8
+ 5404 1
+ 5 11053
= 11052 11054
all 11055
spec 34 5235 1337
spec 11056 11021 11057
spec 11051 9710 11058
refl 11043
law 11060
subst 11046 11042 11023 11059 11061
+ 11033 1
+ 51 11049
= 11063 11064
spec 2030 5235 2031
spec 11065 11036 11066
subst 11041 11043 11024 11062 11067
* 51 11030
* 9710 11030
+ 11069 11070
* 51 11033
* 9688 11033
+ 11072 11073
= 11074 1
+ 11030 11070
+ 11033 11073
= 11077 11063
= 11073 1
+ 9710 11021
+ 9688 1
+ 1 9688
= 11081 11082
spec 15 9710 1337
spec 11083 11021 11084
* 9710 5235
+ 9994 11086
* 9688 51
* 9688 9686
+ 11088 11089
= 11090 1
+ 9710 11086
+ 9688 11089
= 11093 11081
= 11089 1
* 1 11019
* 5 11096
* 5 9690
* 17 11098
= 11099 1
* 64 11019
spec 10003 11019 10004
* 59 11019
* 69 9690
* 1 9690
= 11104 11105
= 70 5235
spec 66 5 1337
spec 11107 1 11108
refl 11103
law 11110
subst 11106 59 64 11109 11111
= 1 11104
* 148 1
* 112 59
= 11114 11115
all 11116
spec 86 5 1337
spec 11117 1 11118
spec 84 11019 11119
subst 11113 11103 11097 11120 11111
subst 11100 11103 11101 11112 11121
subst 11100 11101 11021 11102 11122
* 17 5235
* 5 11124
* 112 9686
* 17 11126
= 11127 70
= 11126 1
* 5235 17
* 9686 1
* 5 326
= 11131 11132
spec 85 17 3842
spec 11133 17 11134
* 70 17
* 148 112
= 11137 1023
= 326 1023
spec 66 17 1337
spec 11139 1 11140
refl 11136
law 11142
subst 11138 70 5235 11141 11143
= 1 11137
spec 9933 1 9934
spec 11116 17 11146
subst 11145 11136 11124 11147 11143
subst 11129 11136 11130 11144 11148
subst 11129 11130 11096 11135 11149
refl 11125
law 11151
subst 11128 11124 11096 11150 11152
* 17 326
= 10021 11154
spec 11117 17 11118
spec 11155 5235 11156
subst 11095 11125 11097 11153 11157
subst 11095 11097 11021 11123 11158
refl 11092
law 11160
subst 11094 11086 11021 11159 11161
+ 1 11089
= 11090 11163
spec 53 9710 1337
refl 11087
law 11166
subst 11164 9994 9710 11165 11167
subst 11091 11092 11080 11162 11168
* 9688 216
+ 11088 10021
= 11170 11171
* 2406 8
* 2406 5
+ 11174 9930
= 11173 11175
all 11176
spec 74 9710 1337
spec 11177 51 11178
spec 11172 5235 11179
subst 11079 11087 11080 11169 11180
subst 11079 11080 11036 11085 11181
refl 11076
law 11183
subst 11078 11070 11036 11182 11184
+ 1 11073
= 11074 11186
= 11072 1
* 51 51
* 51 5235
+ 11189 11190
* 51 9686
+ 11189 11192
= 11193 1
+ 51 11190
+ 51 11192
= 11196 216
spec 56 5235 1337
refl 11195
law 11199
subst 11197 11190 5235 11198 11200
+ 1 11192
= 11193 11202
spec 56 51 1337
refl 11191
law 11205
subst 11203 11189 51 11204 11206
subst 11194 11195 11030 11201 11207
* 51 216
+ 11189 55
= 11209 11210
spec 10488 51 10489
spec 11211 5235 11212
subst 11188 11191 11030 11208 11213
refl 11071
law 11215
subst 11187 11069 11030 11214 11216
subst 11075 11076 11037 11185 11217
* 11032 1
+ 55 10021
= 11219 11220
spec 2188 9710 2189
spec 11221 11030 11222
subst 11035 11071 11037 11218 11223
subst 11035 11037 11024 11068 11224
* 11029 467
* 11032 11013
= 11227 11219
= 11013 1
+ 5235 51
+ 1 9686
= 11049 11231
spec 15 5235 1337
spec 11232 51 11233
s 5235
+ 9686 51
= 1 11236
= 11236 1
+ 5235 0
s 11239
+ 9686 0
s 11241
= 11242 193
add0 5235
law 11244
refl 11240
law 11246
subst 11243 11239 5235 11245 11247
addS 5235 0
law 11249
subst 11238 11240 11235 11248 11250
refl 11230
law 11252
subst 11237 11230 11235 11251 11253
= 11013 193
refl 467
law 11256
subst 11255 70 5235 11141 11257
subst 11229 11235 11230 11254 11258
subst 11229 11230 11030 11234 11259
refl 11226
law 11261
subst 11228 467 11030 11260 11262
* 1 11013
= 11026 11264
= 11025 1
+ 9710 51
spec 11083 51 11084
s 9710
+ 9688 51
= 1 11270
= 11270 1
+ 9710 0
s 11273
+ 9688 0
s 11275
= 11276 193
add0 9710
law 11278
refl 11274
law 11280
subst 11277 11273 9710 11279 11281
addS 9710 0
law 11283
subst 11272 11274 11269 11282 11284
refl 11267
law 11286
subst 11271 11267 11269 11285 11287
= 11025 193
spec 11139 5 11140
refl 472
law 11291
subst 11289 69 9710 11290 11292
subst 11266 11269 11267 11288 11293
subst 11266 11267 11029 11268 11294
refl 473
law 11296
subst 11265 472 11029 11295 11297
subst 11028 11226 11031 11263 11298
subst 11028 11031 11024 11225 11299
subst 11027 473 11024 11300 11297
+ 11023 51
+ 9686 9688
+ 11038 11303
+ 11304 51
= 11305 1
+ 51 11022
+ 11021 11307
+ 11038 216
+ 51 11047
= 11309 11310
* 17 9714
+ 11312 8
+ 11312 1
+ 5 11314
= 11313 11315
all 11316
spec 34 11021 1337
spec 11317 51 11318
spec 11311 11022 11319
+ 11022 51
+ 11021 11321
+ 11303 51
+ 11038 11323
= 11324 11047
= 11323 1
+ 5235 11029
+ 9686 216
= 11328 11064
spec 11056 51 11057
spec 11329 9710 11330
+ 5235 11267
+ 9686 11270
= 11333 11049
refl 11332
law 11335
subst 11334 11267 11029 11268 11336
+ 11303 1
+ 9686 11081
= 11338 11339
+ 5404 5
+ 11341 1
= 11342 11052
all 11343
spec 23 5235 1337
spec 11344 9710 11345
spec 11340 51 11346
subst 11326 11332 11327 11337 11347
subst 11326 11327 11307 11331 11348
refl 11322
law 11350
subst 11325 11321 11307 11349 11351
+ 11304 1
+ 11038 11338
= 11353 11354
+ 11312 5
+ 11356 1
= 11357 11313
all 11358
spec 23 11021 1337
spec 11359 11022 11360
spec 11355 51 11361
subst 11306 11322 11308 11352 11362
subst 11306 11308 11024 11320 11363
s 11023
= 1 11305
+ 11023 0
s 11367
+ 11304 0
s 11369
= 11370 193
add0 11023
law 11372
refl 11368
law 11374
subst 11371 11367 11023 11373 11375
addS 11023 0
law 11377
subst 11306 11368 11365 11376 11378
refl 11302
law 11380
subst 11366 11302 11365 11379 11381
= 11017 193
= 11016 1
* 1 9710
+ 11385 5
+ 1 11386
* 17 11387
* 5 9688
+ 11389 17
+ 5 11390
* 112 11391
= 11392 1
* 17 11386
+ 70 11394
* 112 11390
+ 148 11396
= 11397 1
+ 5235 11394
+ 9686 11396
= 11400 11049
= 11396 1
* 17 11385
+ 11403 69
* 112 11389
+ 11405 414
= 11406 1
+ 11021 69
+ 11038 414
= 11409 11047
refl 11408
law 11411
subst 11410 69 9710 11290 11412
+ 1 414
= 11406 11414
= 11405 1
* 17 9710
* 1 11417
* 5 10382
= 11419 59
= 10382 1
* 9710 17
spec 11155 17 11156
* 69 17
= 10388 1023
refl 11424
law 11426
subst 11425 69 9710 11290 11427
= 1 10388
* 414 1
* 112 70
= 11430 11431
spec 9933 5 9934
spec 11432 17 11433
subst 11429 11424 11417 11434 11427
subst 11421 11424 11422 11428 11435
subst 11421 11422 11020 11423 11436
refl 11418
law 11438
subst 11420 11417 11020 11437 11439
* 5235 9710
spec 11133 9710 11134
* 70 9710
* 148 9688
= 11444 9689
refl 11443
law 11446
subst 11445 70 5235 11141 11447
= 1 11444
spec 11116 9710 11146
subst 11449 11443 11403 11450 11447
subst 11416 11443 11441 11448 11451
subst 11416 11441 11418 11442 11452
subst 11416 11418 11021 11440 11453
refl 11404
law 11455
subst 11415 11403 11021 11454 11456
subst 11407 11408 11036 11413 11457
+ 11389 1
* 112 11459
+ 11405 326
= 11460 11461
spec 9903 11385 9904
spec 11462 5 11463
subst 11402 11404 11036 11458 11464
refl 11399
law 11466
subst 11401 11394 11036 11465 11467
+ 1 11396
= 11397 11469
refl 11395
law 11471
subst 11470 70 5235 11141 11472
subst 11398 11399 11042 11468 11473
spec 9903 1 9904
spec 9097 11386 11475
subst 11393 11395 11042 11474 11476
subst 11393 11042 11023 11059 11477
= 11016 326
= 11015 1
+ 11386 1
+ 11390 5
= 11482 1
+ 11385 13
+ 11389 8
+ 5 11459
= 11485 11486
* 17 2406
+ 11488 8
+ 11488 1
+ 5 11490
= 11489 11491
all 11492
spec 34 11385 1337
spec 11493 1 11494
spec 11487 5 11495
+ 11385 8
+ 11389 18
= 11498 11459
refl 11497
law 11500
subst 11499 8 13 9281 11501
+ 11390 1
+ 11389 25
= 11503 11504
+ 11488 5
+ 11506 1
= 11507 11489
all 11508
spec 23 11385 1337
spec 11509 5 11510
spec 11505 1 11511
subst 11483 11497 11484 11502 11512
subst 11483 11484 11387 11496 11513
= 11015 13
= 11014 1
* 5 11030
* 17 11033
= 11518 1
+ 5 11385
spec 8403 11385 8404
* 5 5235
+ 9081 11522
* 17 9686
+ 9084 11524
= 11525 1
+ 5 11522
+ 17 11524
= 11528 25
= 11524 1
* 64 17
spec 10003 17 10004
* 59 17
* 69 112
= 11534 1023
refl 11533
law 11536
subst 11535 59 64 11109 11537
= 1 11534
spec 84 17 11119
subst 11539 11533 11522 11540 11537
subst 11530 11533 11531 11538 11541
subst 11530 11531 11385 11532 11542
refl 11527
law 11544
subst 11529 11522 11385 11543 11545
+ 1 11524
= 11525 11547
refl 11523
law 11549
subst 11548 9081 5 3638 11550
subst 11526 11527 11520 11546 11551
spec 9113 5235 9114
subst 11519 11523 11520 11552 11553
subst 11519 11520 11386 11521 11554
= 11014 70
refl 468
law 11557
subst 11556 467 11030 11260 11558
subst 11516 11517 11386 11555 11559
refl 469
law 11561
subst 11515 468 11386 11560 11562
subst 11480 11481 11387 11514 11563
refl 470
law 11565
subst 11479 469 11387 11564 11566
subst 11384 11388 11023 11478 11567
refl 471
law 11569
subst 11383 470 11023 11568 11570
subst 11018 11365 11302 11382 11571
subst 11018 11302 11024 11364 11572
subst 11018 11024 473 11301 11573
gen 11574
gen 11575
gen 11576
mp 477 11012 11577
intro 11578
* 5654 5
* 6285 1
s 11581
= 11580 11582
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
all 11587
imp 11588 89
= 58 272
imp 11590 89
all 11591
spec 7099 193 1337
spec 312 1 1337
mp 312 11593 11594
= 113 127
imp 11596 89
all 11597
imp 11598 89
imp 700 186
imp 6950 11600
spec 10664 17 10665
spec 11601 112 11602
+ 193 5
= 11604 17
spec 486 5 1337
+ 6 17
= 11607 1
+ 51 13
+ 168 5
= 1 11610
= 11610 1
+ 3911 5
= 11613 1
+ 51 18
= 11615 216
refl 2028
law 11617
subst 11616 8 13 9281 11618
+ 3911 1
+ 51 25
= 11620 11621
spec 2030 5 2031
spec 11622 1 11623
subst 11614 2028 11609 11619 11624
= 11610 13
= 168 1
+ 5 51
spec 8403 51 8404
= 1 3938
= 3938 1
+ 5 0
s 11632
= 3945 193
add0 5
law 11635
refl 11633
law 11637
subst 11634 11632 5 11636 11638
addS 5 0
law 11640
subst 11631 11633 6 11639 11641
refl 11628
law 11643
subst 11630 11628 6 11642 11644
subst 11627 11628 2026 11629 11645
refl 7
law 11647
subst 11626 6 2026 11646 11648
subst 11612 2027 11609 11625 11649
subst 11611 7 11609 11650 11648
+ 216 5
spec 2030 1 2031
spec 2029 5 11653
= 11607 42
= 6 1
+ 1 51
spec 15 1 1337
spec 14 51 11658
= 1 11628
= 11628 1
+ 1 0
s 11662
= 11633 193
add0 1
law 11665
refl 11663
law 11667
subst 11664 11662 1 11666 11668
addS 1 0
law 11670
subst 11661 11663 193 11669 11671
refl 11657
law 11673
subst 11660 11657 193 11672 11674
subst 11656 11657 216 11659 11675
refl 11604
law 11677
subst 11655 193 216 11676 11678
subst 11608 11652 11609 11654 11679
subst 11608 11609 7 11651 11680
subst 11608 7 17 1337 11681
mp 11605 11606 11682
intro 11683
mp 488 11603 11684
mp 11599 11685 1337
mp 8425 11595 11686
* 7253 5
s 10935
= 11688 11689
imp 11690 89
all 11691
imp 11692 89
imp 11693 89
all 11694
imp 11695 89
* 5654 1
* 5653 5653
* 5653 11698
s 11699
= 11697 11700
imp 11701 89
all 11702
= 216 5653
imp 11704 89
all 11705
imp 11706 89
spec 412 445 1337
= 216 633
imp 11709 89
all 11710
imp 11711 89
imp 220 11712
imp 8602 11713
spec 324 168 1337
spec 11714 272 11715
mp 8598 11716 8633
mp 7146 11717 1337
mp 11707 11708 11718
* 628 755
s 11720
* 11721 5
s 10920
= 11722 11723
imp 11724 89
all 11725
imp 11726 89
imp 11727 89
all 11728
imp 11729 89
* 626 17
* 626 7252
* 11731 11732
+ 11733 5
* 7253 11734
= 11735 11689
imp 11736 89
all 11737
imp 11738 89
* 364 5653
* 1305 11740
+ 11741 1
spec 11728 11742 1337
* 5654 11742
* 6285 11741
s 11745
= 11744 11746
spec 11737 11741 1337
= 11735 1
* 5654 11741
+ 11750 11697
* 7253 11733
+ 11752 11688
= 11753 1
+ 11750 11700
* 7252 7252
* 7252 11756
s 11757
+ 11752 11758
= 11759 1
* 578 11741
s 11761
+ 11750 11762
* 6223 11733
s 11764
+ 11752 11765
= 11766 1
+ 5654 578
* 11768 11741
s 11769
+ 7253 6223
* 11771 11733
s 11772
* 1 11733
s 11774
= 11773 11775
= 1 6314
= 6314 1
+ 364 168
* 11779 577
s 11780
+ 626 364
* 11782 584
s 11783
= 11784 1
+ 5653 578
s 11786
= 1 11771
+ 7253 1
+ 7252 1
s 11790
= 11789 11791
spec 11 5653 1337
spec 11792 578 11793
refl 11768
law 11795
subst 11788 11768 11787 11794 11796
= 11784 193
* 11782 1
+ 636 369
= 11799 11800
+ 628 5
* 11802 1
+ 7853 59
= 11803 11804
all 11805
spec 80 364 1337
spec 11806 168 11807
spec 11801 577 11808
refl 11781
law 11810
subst 11798 11780 11786 11809 11811
subst 11785 11787 11768 11797 11812
s 3734
= 6314 11814
+ 364 17
s 11816
= 1 11782
addS 364 17
law 11819
refl 11779
law 11821
subst 11818 11779 11817 11820 11822
= 628 193
+ 626 112
= 1 11825
refl 11816
law 11827
subst 11826 11816 127 1337 11828
refl 626
law 11830
subst 11824 127 11816 11829 11831
subst 9250 11817 11779 11823 11832
refl 6285
law 11834
subst 11815 626 11779 11833 11835
subst 11778 11781 11768 11813 11836
subst 11777 6285 11768 11837 11835
refl 11770
law 11839
subst 11776 11768 6285 11838 11840
+ 11750 11761
s 11842
+ 11752 11764
s 11844
= 11845 193
= 1 11772
* 11771 1
* 7253 1
* 6223 1
+ 11849 11850
= 11848 11851
+ 11721 5
* 11853 1
* 11721 1
+ 11855 59
= 11854 11856
all 11857
spec 80 5654 1337
spec 11858 578 11859
spec 11852 11741 11860
refl 11769
law 11862
subst 11847 11769 11842 11861 11863
refl 11843
law 11865
subst 11846 11842 11769 11864 11866
addS 11750 11761
law 11868
subst 11767 11843 11770 11867 11869
subst 11767 11770 11746 11841 11870
+ 11752 193
= 11759 11872
= 1 11764
= 11764 1
* 168 1305
* 577 11740
* 11876 11877
* 584 11732
* 1 11879
= 11880 11757
* 364 11731
= 1 11882
= 11882 1
* 168 5
* 364 11885
* 364 17
* 626 11887
= 11888 636
refl 11886
law 11890
subst 11889 11885 577 1337 11891
+ 11389 9686
+ 9710 11893
+ 5 11894
= 1 11888
= 11888 1
+ 5 9710
* 1866 11898
* 1872 9693
= 11900 1
+ 11898 11893
+ 9693 1
+ 17 11081
= 11903 11904
spec 8987 9710 8988
spec 11905 11893 11906
* 51 11898
* 112 11898
+ 11908 11909
* 51 9693
* 127 9693
+ 11911 11912
= 11913 1
+ 11898 11909
+ 9693 11912
= 11916 11903
= 11912 1
+ 9686 11389
+ 1 5404
= 11053 11920
spec 15 9686 1337
spec 11921 11389 11922
* 112 9710
+ 148 11924
* 127 9688
+ 146 11926
= 11927 1
+ 9686 11924
+ 5404 11926
= 11930 11053
= 11926 1
* 5 414
* 17 3545
= 11934 70
refl 11933
law 11936
subst 11935 414 9688 10089 11937
* 9686 17
* 5404 1
* 17 2979
= 11940 11941
spec 11117 112 11118
spec 11942 17 11943
* 148 17
* 146 112
= 11946 1023
refl 11945
law 11948
subst 11947 148 9686 10417 11949
= 1 11946
* 146 1
* 127 70
= 11952 11953
spec 3860 5 3861
spec 11954 17 11955
subst 11951 11945 11924 11956 11949
subst 11932 11945 11939 11950 11957
subst 11932 11939 11933 11944 11958
subst 11932 11933 11389 11938 11959
refl 11929
law 11961
subst 11931 11924 11389 11960 11962
+ 1 11926
= 11927 11964
refl 11925
law 11966
subst 11965 148 9686 10417 11967
subst 11928 11929 11919 11963 11968
* 127 25
+ 146 2979
= 11970 11971
* 272 8
+ 3856 2984
= 11973 11974
all 11975
spec 74 112 1337
spec 11976 5 11977
spec 11972 9710 11978
subst 11918 11925 11919 11969 11979
subst 11918 11919 11893 11923 11980
refl 11915
law 11982
subst 11917 11909 11893 11981 11983
+ 1 11912
= 11913 11985
= 11911 1
* 51 9710
+ 238 11988
+ 4705 10463
= 11990 1
+ 5 11988
+ 17 10463
= 11993 25
spec 56 9710 1337
refl 11992
law 11996
subst 11994 11988 9710 11995 11997
+ 1 10463
= 11990 11999
refl 11989
law 12001
subst 12000 238 5 10477 12002
subst 11991 11992 11898 11998 12003
spec 10484 9710 10490
subst 11987 11989 11898 12004 12005
refl 11910
law 12007
subst 11986 11908 11898 12006 12008
subst 11914 11915 11902 11984 12009
spec 10583 11898 10584
subst 11901 11910 11902 12010 12011
subst 11901 11902 11895 11907 12012
* 1866 11885
* 1872 11887
= 12015 10581
= 11887 1
* 3911 5
* 1866 17
= 12019 1
+ 238 69
+ 4705 414
= 12022 1
+ 5 69
+ 17 414
= 12025 25
refl 12024
law 12027
subst 12026 69 9710 11290 12028
= 12022 11414
refl 12021
law 12031
subst 12030 238 5 10477 12032
subst 12023 12024 11898 12029 12033
= 10563 10566
spec 2188 17 2189
spec 12035 5 12036
subst 12020 12021 11898 12034 12037
= 11887 5235
refl 11885
law 12040
subst 12039 168 3911 3957 12041
subst 12017 12018 11898 12038 12042
refl 12014
law 12044
subst 12016 11885 11898 12043 12045
* 1 11887
= 11888 12047
subst 12048 364 1866 10063 11891
subst 11897 12014 11899 12046 12049
subst 11897 11899 11895 12013 12050
subst 11896 11886 11895 12051 11891
+ 5 9686
* 3911 12053
+ 17 5404
* 1866 12055
= 12056 1
+ 9710 11389
+ 12053 12058
+ 9688 11488
+ 12055 12060
= 12061 1
+ 9686 12058
+ 5 12063
+ 5404 12060
+ 17 12065
= 12066 25
= 12065 1
+ 9710 11919
+ 5404 11488
+ 9688 12070
= 12071 11081
refl 12069
law 12073
subst 12072 11919 11893 11923 12074
+ 5404 11081
+ 9688 11053
= 12076 12077
+ 862 8
+ 862 1
+ 5 12080
= 12079 12081
all 12082
spec 34 9686 1337
spec 12083 9710 12084
spec 12078 11389 12085
subst 12068 12069 11894 12075 12086
refl 12064
law 12088
subst 12067 12063 11894 12087 12089
+ 12055 1
+ 17 11053
= 12091 12092
spec 8987 9686 8988
spec 12093 12058 12094
subst 12062 12064 11895 12090 12095
* 51 12053
* 17 12053
+ 12097 12098
* 51 12055
* 112 12055
+ 12100 12101
= 12102 1
+ 12053 12098
+ 12055 12101
= 12105 12091
= 12101 1
+ 69 11524
* 112 5404
+ 414 12109
= 12110 1
+ 9710 11524
+ 9688 12109
= 12113 11081
= 12109 1
* 9710 112
spec 11155 112 11156
* 414 127
= 12118 2223
refl 11534
law 12120
subst 12119 69 9710 11290 12121
= 1 12118
spec 11432 112 11433
subst 12123 11534 11524 12124 12121
subst 12115 11534 12116 12122 12125
subst 12115 12116 11389 12117 12126
refl 12112
law 12128
subst 12114 11524 11389 12127 12129
+ 1 12109
= 12110 12131
refl 12108
law 12133
subst 12132 69 9710 11290 12134
subst 12111 12112 12058 12130 12135
* 112 25
+ 414 326
= 12137 12138
spec 9903 5 9904
spec 12139 9686 12140
subst 12107 12108 12058 12136 12141
refl 12104
law 12143
subst 12106 12098 12058 12142 12144
+ 1 12101
= 12102 12146
= 12100 1
+ 238 11192
* 51 5404
+ 4705 12150
= 12151 1
+ 5 11192
+ 17 12150
= 12154 25
spec 56 9686 1337
refl 12153
law 12157
subst 12155 11192 9686 12156 12158
+ 1 12150
= 12151 12160
refl 12149
law 12162
subst 12161 238 5 10477 12163
subst 12152 12153 12053 12159 12164
spec 10484 9686 10490
subst 12148 12149 12053 12165 12166
refl 12099
law 12168
subst 12147 12097 12053 12167 12169
subst 12103 12104 12059 12145 12170
spec 12035 12053 12036
subst 12057 12099 12059 12171 12172
subst 12057 12059 11895 12096 12173
* 3911 1305
* 1866 11731
= 12176 10563
= 11731 1
* 1866 5
* 1872 17
= 12180 1
+ 238 148
+ 4705 146
= 12183 1
+ 5 148
+ 17 146
= 12186 25
refl 12185
law 12188
subst 12187 148 9686 10417 12189
+ 1 146
= 12183 12191
refl 12182
law 12193
subst 12192 238 5 10477 12194
subst 12184 12185 12053 12190 12195
spec 10583 5 10584
subst 12181 12182 12053 12196 12197
= 11731 5235
refl 1305
law 12200
subst 12199 364 1866 10063 12201
subst 12178 12179 12053 12198 12202
refl 12175
law 12204
subst 12177 1305 12053 12203 12205
* 1 11731
= 11882 12207
refl 11876
law 12209
subst 12208 168 3911 3957 12210
subst 11884 12175 12054 12206 12211
subst 11884 12054 11895 12174 12212
subst 11884 11895 11886 12052 12213
subst 11884 11886 5653 11892 12214
subst 11883 11876 5653 12215 12210
* 7252 1
= 12217 11757
= 1 11879
= 11879 1
* 577 364
* 12221 5653
* 584 626
* 12223 7252
* 1 7252
= 12224 12225
* 584 1
= 12227 3734
spec 66 577 1337
spec 12228 364 12229
refl 12222
law 12231
subst 12226 12221 5653 12230 12232
= 1 12224
* 12223 1
* 584 636
= 12235 12236
* 755 5
* 12238 1
* 755 59
= 12239 12240
all 12241
spec 86 577 1337
spec 12242 364 12243
spec 12237 5653 12244
subst 12234 12222 11877 12245 12232
subst 12220 12222 11698 12233 12246
refl 11877
law 12248
subst 12219 11877 11698 12247 12249
refl 11699
law 12251
subst 12218 11698 11877 12250 12252
subst 11881 5653 11876 12216 12253
* 11731 1
* 6223 12255
* 11882 12227
= 12256 12257
* 6269 59
* 755 1
* 633 12260
= 12259 12261
all 12262
* 4619 59
* 996 70
= 12264 12265
all 12266
all 12267
spec 420 168 1337
spec 12268 577 12269
spec 12263 1305 12270
spec 12258 11740 12271
subst 11875 11878 11699 12254 12272
refl 11761
law 12274
subst 11874 11761 11699 12273 12275
refl 11755
law 12277
subst 11873 11699 11761 12276 12278
subst 11760 11763 11746 11871 12279
+ 11752 1
= 11753 12281
refl 11751
law 12283
subst 12282 11697 11700 1337 12284
subst 11754 11755 11746 12280 12285
+ 11733 1
* 7253 12287
+ 11752 11849
= 12288 12289
* 11721 8
+ 11722 11855
= 12291 12292
all 12293
spec 74 5654 1337
spec 12294 11741 12295
spec 12290 1 12296
subst 11749 11751 11746 12286 12297
mp 11747 11748 12298
intro 12299
mp 11739 11743 12300
intro 12301
mp 11730 1337 12302
intro 12303
gen 12304
mp 11703 11719 12305
intro 12306
dne 12307
mp 11696 1337 12308
intro 12309
gen 12310
mp 11592 11687 12311
intro 12312
dne 12313
mp 11589 1337 12314
intro 12315
gen 12316
mp 443 1337 12317
intro 12318
dne 12319
intro 12320
intro 12321
intro 12322
intro 12323
gen 12324
gen 12325
gen 12326
gen 12327
mp 466 11579 12328
intro 12329
* 3545 69
= 12331 1
* 112 83
* 112 69
* 127 12334
= 12335 1
* 112 10002
* 146 148
= 1 12338
spec 11954 70 11955
refl 416
law 12341
subst 12339 416 12337 12340 12342
= 12335 2979
= 12334 1
* 17 148
= 1 12346
= 12346 1
= 12346 70
refl 10002
law 12350
subst 12349 70 5235 11141 12351
subst 12348 11522 11385 11543 12352
subst 12347 10002 11385 12353 12351
* 17 64
= 11924 1
* 1 69
= 11933 59
refl 12357
law 12359
subst 12358 69 9710 11290 12360
* 5235 5
spec 11133 5 11134
* 70 5
= 11945 5235
refl 12364
law 12366
subst 12365 70 5235 11141 12367
= 1 11945
spec 11116 5 11146
subst 12369 12364 12355 12370 12367
subst 12356 12364 12362 12368 12371
subst 12356 12362 12357 12363 12372
subst 12356 12357 11385 12361 12373
= 12334 326
refl 83
law 12376
subst 12375 59 64 11109 12377
subst 12345 12355 11385 12374 12378
subst 12345 11385 10002 12354 12379
refl 12333
law 12381
subst 12344 83 10002 12380 12382
subst 12336 12337 416 12343 12383
spec 10397 59 10398
subst 12332 12333 416 12384 12385
gen 12386
gen 12387
gen 12388
gen 12389
mp 421 12330 12390
intro 12391
spec 403 1 1337
mp 220 12393 1337
* 168 1
* 17 11019
s 12396
= 12395 12397
imp 12398 89
all 12399
imp 12400 89
s 59
* 6 12402
= 12403 407
spec 12399 12402 1337
s 64
* 193 12406
* 1 1
* 1 12408
s 12409
= 12407 12410
subst 2919 5 193 1337 2927
* 6 5
s 12413
* 5900 12414
= 12415 1
+ 12408 12409
+ 12408 12417
+ 12408 12418
+ 1 12419
+ 1 12420
+ 1 12421
+ 51 12422
+ 51 12423
* 193 193
* 193 12425
s 12426
* 6 6
* 6 12428
s 12429
= 1 12430
= 12430 1
+ 12423 51
+ 405 406
+ 405 12434
+ 405 12435
+ 5 12436
+ 5 12437
+ 5 12438
+ 51 12439
+ 12440 51
= 12441 1
+ 12422 51
+ 51 12443
+ 12439 51
+ 51 12445
= 12446 216
= 12445 1
+ 51 12421
+ 1 12449
spec 10519 12421 10521
+ 12421 51
+ 1 12452
+ 12438 51
+ 5 12454
= 12455 8
= 12454 1
+ 51 12420
+ 1 12458
spec 10519 12420 10521
+ 12420 51
+ 1 12461
+ 12437 51
+ 5 12463
= 12464 8
= 12463 1
+ 51 12419
+ 1 12467
spec 10519 12419 10521
+ 12419 51
+ 1 12470
+ 12436 51
+ 5 12472
= 12473 8
= 12472 1
+ 51 12418
+ 12408 12476
+ 405 216
+ 405 1
+ 51 12479
= 12478 12480
+ 11019 8
+ 11019 1
+ 5 12483
= 12482 12484
all 12485
spec 34 12408 1337
spec 12486 51 12487
spec 12481 12418 12488
+ 12418 51
+ 12408 12490
+ 12435 51
+ 405 12492
= 12493 12479
= 12492 1
+ 51 12417
+ 12408 12496
spec 12481 12417 12488
+ 12417 51
+ 12408 12499
+ 12434 51
+ 405 12501
= 12502 12479
= 12501 1
+ 51 12409
+ 12408 12505
spec 12481 12409 12488
+ 12409 51
+ 12408 12508
+ 406 51
+ 405 12510
= 12511 12479
+ 406 1
+ 1 406
= 12513 12514
spec 15 12409 1337
spec 12515 51 12516
refl 12509
law 12518
subst 12512 12508 12505 12517 12519
+ 12434 1
+ 405 12513
= 12521 12522
+ 11019 5
+ 12524 1
= 12525 12482
all 12526
spec 23 12408 1337
spec 12527 12409 12528
spec 12523 51 12529
subst 12504 12509 12506 12520 12530
subst 12504 12506 12496 12507 12531
refl 12500
law 12533
subst 12503 12499 12496 12532 12534
+ 12435 1
+ 405 12521
= 12536 12537
spec 12527 12417 12528
spec 12538 51 12539
subst 12495 12500 12497 12535 12540
subst 12495 12497 12476 12498 12541
refl 12491
law 12543
subst 12494 12490 12476 12542 12544
+ 12436 1
+ 405 12536
= 12546 12547
spec 12527 12418 12528
spec 12548 51 12549
subst 12475 12491 12477 12545 12550
subst 12475 12477 12467 12489 12551
refl 12471
law 12553
subst 12474 12470 12467 12552 12554
+ 12437 1
+ 5 12546
= 12556 12557
spec 22 12419 9030
spec 12558 51 12559
subst 12466 12471 12468 12555 12560
subst 12466 12468 12458 12469 12561
refl 12462
law 12563
subst 12465 12461 12458 12562 12564
+ 12438 1
+ 5 12556
= 12566 12567
spec 22 12420 9030
spec 12568 51 12569
subst 12457 12462 12459 12565 12570
subst 12457 12459 12449 12460 12571
refl 12453
law 12573
subst 12456 12452 12449 12572 12574
+ 12439 1
+ 5 12566
= 12576 12577
spec 22 12421 9030
spec 12578 51 12579
subst 12448 12453 12450 12575 12580
subst 12448 12450 12423 12451 12581
refl 12444
law 12583
subst 12447 12443 12423 12582 12584
+ 12440 1
+ 51 12576
= 12586 12587
spec 2030 12422 2031
spec 12588 51 12589
subst 12442 12444 12424 12585 12590
s 12423
= 1 12441
+ 12423 0
s 12594
+ 12440 0
s 12596
= 12597 193
add0 12423
law 12599
refl 12595
law 12601
subst 12598 12594 12423 12600 12602
addS 12423 0
law 12604
subst 12442 12595 12592 12603 12605
refl 12433
law 12607
subst 12593 12433 12592 12606 12608
= 12430 193
= 12429 1
+ 1 12408
+ 1 12612
+ 51 12613
* 216 12614
+ 5 405
+ 5 12616
+ 51 12617
* 2026 12618
= 12619 1
+ 1 12418
+ 12614 12621
+ 5 12435
+ 12618 12623
= 12624 1
+ 12613 12621
+ 51 12626
+ 12617 12623
+ 51 12628
= 12629 216
= 12628 1
+ 12612 12621
+ 1 12632
+ 12616 12623
+ 5 12634
= 12635 8
= 12634 1
+ 12408 12621
+ 1 12638
+ 405 12623
+ 5 12640
= 12641 8
+ 405 8
+ 5 12479
= 12643 12644
spec 12486 1 12487
spec 12645 12418 12646
refl 12639
law 12648
subst 12642 12638 12420 12647 12649
+ 12616 1
= 12651 12644
spec 22 12408 9030
spec 12652 12621 12653
subst 12637 12639 12421 12650 12654
refl 12633
law 12656
subst 12636 12632 12421 12655 12657
+ 12617 1
+ 5 12651
= 12659 12660
spec 22 12612 9030
spec 12661 12621 12662
subst 12631 12633 12422 12658 12663
refl 12627
law 12665
subst 12630 12626 12422 12664 12666
+ 12618 1
+ 51 12659
= 12668 12669
spec 2030 12613 2031
spec 12670 12621 12671
subst 12625 12627 12423 12667 12672
* 51 12614
* 1 12614
+ 12674 12675
* 51 12618
* 5 12618
+ 12677 12678
= 12679 1
+ 12614 12675
+ 12618 12678
= 12682 12668
= 12678 1
* 1 12613
+ 52 12685
* 5 12617
+ 9081 12687
= 12688 1
+ 1 12685
+ 5 12687
= 12691 8
= 12687 1
* 1 12612
+ 12408 12694
* 5 12616
+ 405 12696
= 12697 12479
* 5 8
+ 405 59
= 12699 12700
spec 73 1 9134
spec 12701 12408 12702
refl 12695
law 12704
subst 12698 12694 12417 12703 12705
spec 12701 12612 12702
subst 12693 12695 12418 12706 12707
refl 12690
law 12709
subst 12692 12685 12418 12708 12710
+ 1 12687
= 12688 12712
refl 12686
law 12714
subst 12713 52 1 9142 12715
subst 12689 12690 12621 12711 12716
spec 9149 12613 9150
subst 12684 12686 12621 12717 12718
refl 12681
law 12720
subst 12683 12675 12621 12719 12721
+ 1 12678
= 12679 12723
= 12677 1
* 51 12613
+ 11189 12726
* 51 12617
+ 11189 12728
= 12729 1
+ 51 12726
+ 51 12728
= 12732 216
= 12728 1
* 51 12612
+ 55 12735
* 51 12616
+ 238 12737
= 12738 1
+ 1 12735
+ 5 12737
= 12741 8
= 12737 1
* 51 12408
+ 55 12744
* 51 405
+ 238 12746
= 12747 1
+ 1 12744
+ 5 12746
= 12750 8
spec 56 12408 1337
refl 12749
law 12753
subst 12751 12744 12408 12752 12754
+ 1 12746
= 12747 12756
refl 12745
law 12758
subst 12757 55 1 2405 12759
subst 12748 12749 12612 12755 12760
spec 10488 1 10489
spec 10487 12408 12762
subst 12743 12745 12612 12761 12763
refl 12740
law 12765
subst 12742 12735 12612 12764 12766
+ 1 12737
= 12738 12768
refl 12736
law 12770
subst 12769 55 1 2405 12771
subst 12739 12740 12613 12767 12772
spec 10487 12612 12762
subst 12734 12736 12613 12773 12774
refl 12731
law 12776
subst 12733 12726 12613 12775 12777
+ 1 12728
= 12729 12779
refl 12727
law 12781
subst 12780 11189 51 11204 12782
subst 12730 12731 12614 12778 12783
spec 11211 12613 11212
subst 12725 12727 12614 12784 12785
refl 12676
law 12787
subst 12724 12674 12614 12786 12788
subst 12680 12681 12622 12722 12789
spec 2188 1 2189
spec 2187 12614 12791
subst 12620 12676 12622 12790 12792
subst 12620 12622 12423 12673 12793
* 216 12425
* 2026 12428
= 12796 2185
= 12428 1
* 216 216
* 2026 2026
= 12800 1
+ 216 12612
spec 2029 12612 11653
* 1 216
+ 11209 12804
* 51 2026
* 5 2026
+ 12806 12807
= 12808 1
+ 216 12804
+ 2026 12807
= 12811 2027
= 12807 1
+ 52 12408
+ 9081 405
+ 1 405
= 12815 12816
refl 12814
law 12818
subst 12817 52 1 9142 12819
spec 9149 1 9150
subst 12813 12814 12612 12820 12821
refl 12810
law 12823
subst 12812 12804 12612 12822 12824
+ 1 12807
= 12808 12826
= 12806 1
+ 11189 238
= 12829 1
+ 51 55
+ 51 238
= 12832 216
refl 12831
law 12834
subst 12833 55 1 2405 12835
+ 1 238
= 12829 12837
refl 11210
law 12839
subst 12838 11189 51 11204 12840
subst 12830 12831 216 12836 12841
spec 11211 1 11212
subst 12828 11210 216 12842 12843
refl 12805
law 12845
subst 12827 11209 216 12844 12846
subst 12809 12810 12802 12825 12847
spec 2187 216 12791
subst 12801 12805 12802 12848 12849
subst 12801 12802 12614 12803 12850
* 216 193
* 2026 6
= 12853 2185
refl 12852
law 12855
subst 12854 193 216 11676 12856
* 1 6
= 12428 12858
refl 12425
law 12860
subst 12859 193 216 11676 12861
subst 12798 12852 12799 12857 12862
subst 12798 12799 12614 12851 12863
refl 12795
law 12865
subst 12797 12425 12614 12864 12866
* 1 12428
= 12429 12868
refl 12426
law 12870
subst 12869 193 216 11676 12871
subst 12611 12795 12615 12867 12872
subst 12611 12615 12423 12794 12873
refl 12427
law 12875
subst 12610 12426 12423 12874 12876
subst 12432 12592 12433 12609 12877
subst 12432 12433 12424 12591 12878
subst 12431 12427 12424 12879 12876
+ 51 12612
* 2024 12881
+ 51 2026
+ 51 12616
* 12883 12884
= 12885 1
+ 1 12621
+ 51 12887
+ 12881 12888
+ 5 12623
+ 51 12890
+ 12884 12891
= 12892 1
+ 12612 12888
+ 51 12894
+ 12616 12891
+ 51 12896
= 12897 216
= 12896 1
+ 12408 12888
+ 1 12900
+ 405 12891
+ 5 12902
= 12903 8
= 12902 1
+ 12408 12887
+ 51 12906
+ 405 12890
+ 51 12908
= 12909 216
= 12908 1
spec 12645 12621 12646
subst 12911 12639 12421 12650 12912
refl 12907
law 12914
subst 12910 12906 12421 12913 12915
spec 12481 12887 12488
subst 12905 12907 12449 12916 12917
refl 12901
law 12919
subst 12904 12900 12449 12918 12920
spec 12652 12888 12653
subst 12899 12901 12450 12921 12922
subst 12899 12450 12423 12451 12923
refl 12895
law 12925
subst 12898 12894 12423 12924 12926
+ 12884 1
+ 51 12651
= 12928 12929
spec 2030 12612 2031
spec 12930 12888 12931
subst 12893 12895 12424 12927 12932
* 51 12881
* 216 12881
+ 12934 12935
* 51 12884
* 2026 12884
+ 12937 12938
= 12939 1
+ 12881 12935
+ 12884 12938
= 12942 12928
= 12938 1
+ 1 12417
+ 12881 12945
+ 5 12434
+ 12884 12947
= 12948 1
+ 12612 12945
+ 51 12950
+ 12616 12947
+ 51 12952
= 12953 216
= 12952 1
+ 12408 12945
+ 1 12956
+ 405 12947
+ 5 12958
= 12959 8
spec 12645 12417 12646
refl 12957
law 12962
subst 12960 12956 12621 12961 12963
spec 12652 12945 12653
subst 12955 12957 12887 12964 12965
refl 12951
law 12967
subst 12954 12950 12887 12966 12968
spec 12930 12945 12931
subst 12949 12951 12888 12969 12970
* 1 12881
+ 12934 12972
* 5 12884
+ 12937 12974
= 12975 1
+ 12881 12972
+ 12884 12974
= 12978 12928
= 12974 1
+ 52 12694
+ 9081 12696
= 12982 1
+ 1 12694
+ 5 12696
= 12985 8
refl 12984
law 12987
subst 12986 12694 12417 12703 12988
+ 1 12696
= 12982 12990
refl 12981
law 12992
subst 12991 52 1 9142 12993
subst 12983 12984 12945 12989 12994
spec 9149 12612 9150
subst 12980 12981 12945 12995 12996
refl 12977
law 12998
subst 12979 12972 12945 12997 12999
+ 1 12974
= 12975 13001
= 12937 1
+ 11189 12735
+ 11189 12737
= 13005 1
+ 51 12735
+ 51 12737
= 13008 216
refl 13007
law 13010
subst 13009 12735 12612 12764 13011
= 13005 12768
refl 13004
law 13014
subst 13013 11189 51 11204 13015
subst 13006 13007 12881 13012 13016
spec 11211 12612 11212
subst 13003 13004 12881 13017 13018
refl 12973
law 13020
subst 13002 12934 12881 13019 13021
subst 12976 12977 12946 13000 13022
spec 2187 12881 12791
subst 12944 12973 12946 13023 13024
subst 12944 12946 12888 12971 13025
refl 12941
law 13027
subst 12943 12935 12888 13026 13028
+ 1 12938
= 12939 13030
refl 12936
law 13032
subst 13031 12934 12881 13019 13033
subst 12940 12941 12889 13029 13034
* 12883 1
+ 55 2185
= 13036 13037
spec 2188 216 2189
spec 13038 12881 13039
subst 12886 12936 12889 13035 13040
subst 12886 12889 12424 12933 13041
* 193 1
s 13043
* 2024 13044
* 12883 12414
= 13046 13036
= 12414 1
+ 12612 51
+ 12616 51
= 13050 1
+ 51 12408
+ 1 13052
spec 10519 12408 10521
+ 12408 51
+ 1 13055
+ 405 51
+ 5 13057
= 13058 8
= 12479 12816
spec 15 12408 1337
spec 13060 51 13061
refl 13056
law 13063
subst 13059 13055 13052 13062 13064
spec 12652 51 12653
subst 13051 13056 13053 13065 13066
subst 13051 13053 12881 13054 13067
s 12612
= 1 13050
+ 12612 0
s 13071
+ 12616 0
s 13073
= 13074 193
add0 12612
law 13076
refl 13072
law 13078
subst 13075 13071 12612 13077 13079
addS 12612 0
law 13081
subst 13051 13072 13069 13080 13082
refl 13049
law 13084
subst 13070 13049 13069 13083 13085
= 12414 193
= 12413 1
* 216 1
* 2026 5
= 13090 1
+ 55 12408
+ 238 405
= 13093 12816
refl 13092
law 13095
subst 13094 55 1 2405 13096
spec 2187 1 12791
subst 13091 13092 12612 13097 13098
= 12413 64
refl 13043
law 13101
subst 13100 193 216 11676 13102
subst 13088 13089 12612 13099 13103
refl 13044
law 13105
subst 13087 13043 12612 13104 13106
subst 13048 13069 13049 13086 13107
subst 13048 13049 12881 13068 13108
refl 13045
law 13110
subst 13047 13044 12881 13109 13111
* 1 12414
= 12415 13113
s 193
= 5900 1
+ 216 51
+ 2026 51
= 13118 1
+ 51 11657
+ 51 11628
= 13121 216
refl 13120
law 13123
subst 13122 11657 216 11659 13124
spec 2029 51 11653
subst 13119 13120 2024 13125 13126
s 216
= 1 13118
+ 216 0
s 13130
+ 2026 0
s 13132
= 13133 193
add0 216
law 13135
refl 13131
law 13137
subst 13134 13130 216 13136 13138
addS 216 0
law 13140
subst 13119 13131 13128 13139 13141
refl 13117
law 13143
subst 13129 13117 13128 13142 13144
= 5900 193
refl 13115
law 13147
subst 13146 193 216 11676 13148
subst 13116 13128 13117 13145 13149
subst 13116 13117 2024 13127 13150
* 13115 13044
refl 13152
law 13153
subst 13114 13115 2024 13151 13154
subst 12416 13045 12882 13112 13155
subst 12416 12882 12424 13042 13156
subst 12416 12424 12427 12880 13157
subst 12411 193 5 12412 13158
mp 12404 12405 13159
intro 13160
mp 12401 1337 13161
intro 13162
gen 13163
mp 196 12394 13164
intro 13165
dne 13166
intro 13167
gen 13168
mp 413 12392 13169
intro 13170
spec 198 1 1337
mp 220 2750 1337
mp 2746 13173 2777
intro 13174
mp 192 13172 13175
intro 13176
gen 13177
mp 404 13171 13178
intro 13179
imp 391 89
all 13181
= 7646 17
imp 13183 89
all 13184
imp 13185 89
imp 13186 89
imp 681 13187
imp 13188 89
imp 13189 89
all 13190
imp 13191 89
* 193 5
spec 381 13193 1337
spec 13192 17 13194
imp 689 89
all 13196
imp 13197 89
spec 13196 1 1337
imp 7653 689
* 446 1
+ 13201 5
= 13202 577
imp 13203 89
all 13204
imp 13205 89
imp 13206 89
imp 5369 13207
imp 13208 89
imp 13209 5378
all 13210
= 384 584
imp 13212 89
all 13213
imp 13214 89
imp 13215 89
imp 262 13216
imp 13217 89
= 584 264
imp 13219 89
all 13220
imp 13221 89
imp 13222 89
imp 262 13223
imp 13224 89
imp 13218 13225
all 13226
all 13227
spec 395 112 1337
spec 13228 17 13229
spec 13211 5 13230
spec 13200 1 13231
mp 391 13232 1337
mp 271 13199 13233
intro 13234
mp 13198 1337 13235
intro 13236
gen 13237
mp 13182 13195 13238
intro 13239
dne 13240
gen 13241
gen 13242
gen 13243
mp 402 13180 13244
intro 13245
mp 390 1337 7792
intro 13247
dne 13248
mp 262 1337 13249
mp 388 1337 1337
intro 13251
intro 13252
mp 390 1337 13253
intro 13254
dne 13255
spec 529 1 1337
= 272 1
= 1 7805
subst 13259 384 127 1337 7816
subst 13258 384 264 7817 13260
mp 265 13257 13261
intro 13262
mp 531 1337 13263
intro 13264
gen 13265
mp 387 13256 13266
intro 13267
dne 13268
mp 268 13250 13269
intro 13270
intro 13271
gen 13272
gen 13273
gen 13274
gen 13275
mp 396 13246 13276
intro 13277
= 370 168
imp 13279 89
all 13280
imp 13281 89
imp 13282 89
imp 368 13283
imp 13284 89
imp 13285 89
all 13286
imp 13287 89
imp 380 13288
all 13289
= 7 168
imp 13291 89
all 13292
imp 13293 89
+ 12395 5
= 13295 0
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
imp 13294 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
ind 380
+ 58 0
= 13307 0
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
imp 312 13312
imp 13313 89
spec 13303 0 1337
mp 312 1337 11594
* 193 0
+ 13317 0
= 13318 0
spec 13309 0 1337
* 6 0
+ 13321 0
= 13322 1
mul0 193
law 13324
add0 13317
law 13326
subst 13323 13317 0 13325 13327
mp 13319 13320 13328
intro 13329
mp 13311 13316 13330
intro 13331
mp 13314 13315 13332
intro 13333
mp 13305 13306 13334
+ 636 5
= 13336 364
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
imp 10687 13341
imp 13342 89
imp 13343 89
all 13344
imp 13345 89
mp 374 1337 1337
intro 13347
intro 13348
mp 376 1337 13349
intro 13350
dne 13351
+ 7853 5
= 13353 626
imp 13354 89
all 13355
imp 13356 89
imp 13357 89
imp 10778 13358
imp 13359 89
imp 13360 89
all 13361
imp 13362 89
= 6 364
imp 13364 89
= 5592 626
imp 13366 89
all 13367
imp 13368 89
+ 636 168
= 13370 364
imp 13371 89
all 13372
imp 13373 89
imp 13374 89
imp 13369 13375
imp 13376 89
spec 13361 6 1337
imp 11627 89
= 5597 5
imp 13380 89
all 13381
imp 13382 89
imp 13379 13383
imp 4817 13384
spec 210 6 1337
spec 13385 364 13386
mp 6971 13387 1337
mp 13365 13388 1337
mp 13369 1337 13389
+ 369 6
= 13391 168
spec 13372 1 1337
+ 633 168
= 13394 1
s 370
s 7838
= 13397 193
refl 13396
law 13399
subst 13398 370 17 1337 13400
addS 369 5
law 13402
subst 13395 13396 168 13401 13403
mp 13392 13393 13404
intro 13405
mp 13374 13390 13406
intro 13407
mp 13377 13378 13408
intro 13409
mp 13363 1337 13410
intro 13411
+ 636 0
= 13413 364
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
imp 8602 13418
imp 13419 89
spec 13361 0 1337
spec 312 112 1337
mp 8602 1337 13422
* 364 193
+ 13424 0
= 13425 168
spec 13415 193 1337
+ 8280 0
= 13428 1
+ 369 364
= 8121 1
+ 64 1
+ 64 168
= 13432 13433
= 1 626
= 1 168
refl 6
law 13437
subst 13436 6 364 1337 13438
refl 364
law 13440
subst 13435 364 6 13439 13441
+ 58 6
refl 13443
law 13444
subst 13434 6 364 13442 13445
subst 13431 13391 168 13404 13446
mulS 364 1
law 13448
add0 13424
law 13450
subst 13429 13424 13430 13449 13451
subst 13429 13430 168 13447 13452
mp 13426 13427 13453
intro 13454
mp 13417 13423 13455
intro 13456
mp 13420 13421 13457
intro 13458
mp 13363 1337 13459
intro 13460
mp 13365 13412 13461
intro 13462
dne 13463
mp 13363 1337 13464
intro 13465
gen 13466
mp 373 13352 13467
intro 13468
dne 13469
intro 13470
mp 376 1337 8011
intro 13472
dne 13473
mp 368 13471 13474
mp 13346 1337 13475
intro 13476
gen 13477
mp 379 1337 13478
intro 13479
dne 13480
intro 13481
gen 13482
mp 13290 13335 13483
gen 13484
mp 382 13278 13485
intro 13486
= 8 364
imp 13488 89
all 13489
imp 13490 89
imp 13491 349
imp 220 13492
all 13493
imp 13494 353
imp 13495 89
imp 13496 89
imp 220 13497
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
imp 361 13502
all 13503
= 8 0
imp 13505 89
all 13506
imp 13507 89
imp 13508 349
imp 220 13509
all 13510
imp 13511 200
imp 13512 89
imp 13513 89
imp 220 13514
imp 13515 89
imp 13516 89
all 13517
imp 13518 89
ind 361
= 59 168
imp 13521 89
all 13522
imp 13523 89
imp 13508 13524
imp 220 13525
all 13526
imp 102 89
imp 13527 13528
imp 13529 89
imp 13530 89
imp 312 13531
imp 13532 89
spec 13517 193 1337
= 216 0
imp 13535 89
all 13536
imp 13537 89
spec 181 0 1337
spec 1657 1 1658
spec 1656 0 13540
mp 220 13541 1337
mp 13508 13542 1337
mp 13538 13539 13543
intro 13544
dne 13545
intro 13546
intro 13547
gen 13548
mp 13527 1337 13549
mp 102 13550 7628
intro 13551
mp 13530 13316 13552
intro 13553
mp 13533 13534 13554
intro 13555
mp 13519 13520 13556
= 8 626
imp 13558 89
all 13559
imp 13560 89
imp 13561 349
imp 220 13562
all 13563
imp 700 89
imp 13564 13565
imp 13566 89
imp 13567 89
imp 220 13568
imp 13569 89
imp 13570 89
all 13571
imp 13572 89
* 5 168
= 216 13574
imp 13575 89
all 13576
imp 13577 89
* 17 364
= 59 13579
imp 13580 89
all 13581
imp 13582 89
imp 13491 13583
imp 220 13584
all 13585
= 113 13574
imp 13587 89
all 13588
imp 13589 89
imp 13590 89
imp 13586 13591
imp 13592 89
imp 13593 89
imp 13578 13594
imp 13595 89
spec 13571 12858 1337
= 216 168
imp 13598 89
all 13599
imp 13600 89
spec 323 6 2929
mp 220 13602 1337
spec 312 5 1337
mp 13601 13603 13604
mp 13578 1337 13605
imp 13436 89
= 70 112
imp 13608 89
all 13609
imp 13610 89
= 70 148
imp 13612 89
all 13613
imp 13614 89
imp 13611 13615
spec 337 1 1337
spec 336 5 13617
spec 13616 168 13618
imp 429 481
imp 220 13620
spec 13621 1 1337
mp 220 13622 1337
spec 339 17 10901
spec 209 168 8377
mp 13491 13625 1337
mp 13607 13626 1337
mp 368 13624 13627
mp 345 13623 13628
mp 349 13619 13629
mp 13583 1337 13630
intro 13631
= 64 13574
spec 13581 5 1337
= 5235 13579
subst 2774 1 168 1337 2776
* 1 364
= 369 13637
spec 66 168 1337
spec 13638 5 13639
subst 13635 168 1 13636 13640
mp 13633 13634 13641
intro 13642
mp 13583 1337 13643
intro 13644
mp 13607 13632 13645
intro 13646
dne 13647
intro 13648
intro 13649
gen 13650
mp 13586 1337 13651
= 8 13574
imp 13653 89
all 13654
imp 13655 89
spec 6760 1 6761
spec 8544 12858 13657
mp 121 13658 1337
spec 226 1 1337
spec 225 6 13660
mp 13601 13661 13604
mp 13656 13659 13662
mp 13590 13652 13663
intro 13664
mp 13593 13606 13665
intro 13666
mp 13596 13597 13667
intro 13668
intro 13669
mp 121 1337 1337
intro 13671
intro 13672
mp 354 1337 13673
intro 13674
dne 13675
mp 121 13670 13676
intro 13677
mp 352 1337 1337
intro 13679
intro 13680
mp 354 1337 13681
intro 13682
dne 13683
mp 352 13678 13684
intro 13685
mp 355 1337 1337
intro 13687
intro 13688
mp 357 1337 13689
intro 13690
dne 13691
mp 355 13686 13692
intro 13693
mp 357 1337 6928
intro 13695
dne 13696
mp 220 13694 13697
intro 13698
mp 358 13699 1337
mp 13573 1337 13700
intro 13701
gen 13702
mp 360 1337 13703
intro 13704
dne 13705
intro 13706
gen 13707
mp 13504 13557 13708
gen 13709
mp 363 13487 13710
intro 13711
+ 3938 1
= 13713 11628
imp 13714 89
all 13715
imp 13716 89
= 3990 18
imp 13718 89
all 13719
imp 13720 89
imp 13721 8542
all 13722
spec 166 5 1337
spec 13723 1 13724
spec 164 51 13725
= 169 11628
imp 13727 89
all 13728
imp 13729 89
= 13713 168
imp 13731 89
all 13732
imp 13733 89
+ 1947 1
= 13735 364
imp 13736 89
all 13737
imp 13738 89
= 13735 5
imp 13740 89
all 13741
imp 13742 89
imp 4817 13743
imp 13739 13744
+ 1949 1
= 13746 17
imp 13747 89
all 13748
imp 13749 89
= 13746 5
imp 13751 89
all 13752
imp 13753 89
imp 108 13754
imp 13750 13755
all 13756
spec 125 11628 1337
spec 13757 6 13758
spec 13745 11657 13759
= 11628 6
imp 11631 13743
spec 110 11628 1337
spec 13762 6 13763
subst 13436 6 2026 11646 13438
subst 11631 2026 6 13765 11629
mp 13761 13764 13766
mp 13734 13760 13767
= 7 11628
imp 13769 89
all 13770
imp 13771 89
= 730 168
imp 13773 89
all 13774
imp 13775 89
imp 186 4817
imp 13776 13777
spec 4830 193 4831
spec 13778 11657 13779
mp 173 13780 1337
= 193 11657
imp 11656 186
spec 110 193 1337
spec 13783 11657 13784
subst 11660 11657 216 11659 11674
subst 11656 216 11657 13786 11676
mp 13782 13785 13787
mp 13772 13781 13788
mp 13730 13768 13789
mp 13717 13726 13790
intro 13791
gen 13792
gen 13793
mp 341 13712 13794
intro 13795
= 2979 414
imp 13797 89
all 13798
imp 13799 89
* 112 64
= 13801 69
spec 13798 64 1337
* 127 9710
= 13804 1
* 326 5
* 3081 17
= 13807 5235
refl 13806
law 13809
subst 13808 326 17 1337 13810
= 1 13807
spec 3855 5 3862
subst 13812 13806 13801 13813 13810
subst 13805 13806 69 13811 13814
mp 13802 13803 13815
intro 13816
mp 13800 1337 13817
intro 13818
gen 13819
mp 329 1337 13820
intro 13821
dne 13822
intro 13823
gen 13824
gen 13825
gen 13826
mp 338 13796 13827
intro 13828
+ 11189 1
= 13830 69
imp 13831 89
all 13832
imp 13833 89
= 216 11189
imp 13835 89
all 13836
imp 13837 89
= 13830 5
imp 13839 89
all 13840
imp 13841 89
imp 13842 220
imp 13838 13843
spec 1657 11189 1658
spec 13844 59 13845
= 51 11189
spec 1663 11189 1664
= 1 11189
refl 11189
law 13850
subst 13849 11189 51 11204 13851
mp 13847 13848 13852
mp 13838 13846 13853
= 13830 148
imp 13855 89
all 13856
imp 13857 89
imp 220 13858
imp 558 13859
= 8613 3081
imp 13861 89
all 13862
imp 13863 89
imp 108 13864
imp 425 13865
all 13866
spec 8628 5 8629
spec 13867 51 13868
spec 13860 1 13869
mp 317 13870 1337
mp 220 13871 1337
mp 13834 13854 13872
intro 13873
intro 13874
gen 13875
gen 13876
mp 325 13829 13877
intro 13878
imp 97 312
spec 175 0 1337
spec 13880 1 13881
mp 97 13882 10669
gen 13883
mp 313 13879 13884
intro 13885
= 51 245
imp 13887 89
all 13888
imp 13889 89
imp 13890 89
imp 243 13891
imp 13892 89
= 51 264
imp 13894 89
all 13895
imp 13896 89
imp 13897 89
imp 262 13898
imp 13899 89
s 3838
+ 13901 1
= 13902 278
imp 13903 89
all 13904
imp 13905 89
+ 283 3838
= 51 13907
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
imp 13906 13912
imp 13913 89
imp 13900 13914
imp 256 13915
all 13916
all 13917
imp 13893 89
imp 13918 13919
imp 13920 89
imp 13921 89
imp 13893 13922
imp 13923 89
imp 13924 89
all 13925
imp 13926 89
spec 305 51 1337
s 11189
= 237 13929
imp 13930 89
all 13931
imp 13932 89
* 1 13929
+ 13934 51
= 51 13935
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
imp 13933 13940
imp 13941 89
* 168 51
s 13943
= 7 13944
imp 13945 89
all 13946
imp 13947 89
* 1 13944
+ 13949 5
= 51 13950
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
imp 13948 13955
imp 13956 89
s 9686
+ 13958 1
* 276 51
s 13960
= 13959 13961
imp 13962 89
all 13963
imp 13964 89
* 1 13961
+ 13966 9686
= 51 13967
imp 13968 89
all 13969
imp 13970 89
imp 13971 89
imp 13965 13972
imp 13973 89
imp 13957 13974
imp 256 13975
all 13976
all 13977
imp 13942 89
imp 13978 13979
imp 13980 89
imp 13981 89
imp 13942 13982
imp 13983 89
spec 13925 51 1337
+ 236 0
= 13986 13929
spec 13931 0 1337
= 13986 1
= 1 13929
= 13929 1
= 13929 193
refl 13929
law 13993
subst 13992 11189 51 11204 13994
subst 13991 236 1720 2121 13995
subst 13990 13929 1720 13996 13994
= 13986 11662
refl 13986
law 13999
subst 13998 236 1720 2121 14000
subst 13989 2091 1720 2095 14001
subst 13989 1720 13929 13997 14002
mp 13987 13988 14003
intro 14004
mp 13933 1337 14005
* 0 13929
+ 14007 51
= 51 14008
spec 13937 0 1337
= 1 14008
= 14008 1
+ 0 51
spec 3 51 1337
= 14008 11657
= 14007 1
* 0 1720
spec 49 1720 1337
= 14007 48
refl 14007
law 14020
subst 14019 13929 1720 13996 14021
subst 14016 14017 0 14018 14022
refl 14008
law 14024
subst 14015 14007 0 14023 14025
subst 14012 14013 51 14014 14026
subst 14011 14008 51 14027 14025
mp 14009 14010 14028
intro 14029
mp 13939 14006 14030
intro 14031
mp 13942 1337 14032
mp 13978 1337 7027
mp 13942 14034 14032
intro 14035
mp 13981 14033 14036
intro 14037
mp 13984 13985 14038
intro 14039
mp 13927 13928 14040
intro 14041
gen 14042
mp 308 13886 14043
intro 14044
+ 148 1
= 14046 17
imp 14047 89
all 14048
imp 14049 89
= 113 148
imp 14051 89
all 14052
imp 14053 89
= 128 146
imp 14055 89
all 14056
imp 14057 89
= 147 5
imp 14059 89
all 14060
imp 14061 89
imp 14062 700
imp 14058 14063
spec 6760 70 6761
spec 14064 5 14065
= 128 3081
imp 14067 89
all 14068
imp 14069 89
imp 220 14070
spec 226 17 1337
spec 14071 1 14072
imp 2747 220
imp 97 14074
spec 210 0 1337
spec 14075 1 14076
mp 97 14077 10669
refl 0
law 14079
subst 191 0 1 1337 14080
mp 191 1337 14081
intro 14082
mp 2747 14078 14083
mp 220 14073 14084
mp 14054 14066 14085
= 148 1
imp 14087 14062
spec 110 70 1337
spec 14088 5 14089
mp 228 14090 1337
mp 14050 14086 14091
intro 14092
= 5 0
* 17 0
mul0 17
law 14096
= 148 326
refl 70
law 14099
subst 14098 1 0 1337 14100
subst 14087 14095 0 14097 14101
= 1 148
subst 14103 70 5 1337 14100
subst 4295 70 0 14102 14104
mp 14094 1337 14105
intro 14106
mp 192 14093 14107
mp 117 1337 14108
intro 14109
gen 14110
mp 230 1337 14111
intro 14112
dne 14113
intro 14114
intro 14115
gen 14116
gen 14117
mp 235 14045 14118
intro 14119
+ 9084 1
= 14121 69
imp 14122 89
all 14123
imp 14124 89
= 25 9084
imp 14126 89
all 14127
imp 14128 89
= 113 9890
imp 14130 89
all 14131
imp 14132 89
+ 9890 1
= 14134 5
imp 14135 89
all 14136
imp 14137 89
imp 14138 121
imp 14133 14139
spec 8545 9081 8546
spec 14140 59 14141
= 5 9081
spec 8384 9081 8385
= 1 9084
refl 9081
law 14146
subst 14145 9081 5 3638 14147
mp 14143 14144 14148
mp 14129 14142 14149
= 14134 148
imp 14151 89
all 14152
imp 14153 89
imp 220 14154
imp 10709 14155
= 147 3081
imp 14157 89
all 14158
imp 14159 89
imp 108 14160
imp 8594 14161
all 14162
= 1770 112
imp 14164 89
all 14165
imp 14166 89
* 272 17
+ 14168 1
= 14169 148
imp 14170 89
all 14171
imp 14172 89
imp 108 14173
imp 14167 14174
all 14175
all 14176
spec 157 5 1337
spec 14177 5 14178
spec 14163 51 14179
spec 14156 1 14180
mp 6963 14181 6965
mp 220 14182 1337
mp 14125 14150 14183
intro 14184
gen 14185
gen 14186
mp 227 14120 14187
intro 14188
spec 4830 1 4831
spec 10663 5 14190
spec 5881 1 5882
mp 108 14192 1337
mp 187 14193 1337
mp 186 14191 14194
mp 204 14195 1337
mp 7008 7009 14196
intro 14197
dne 14198
intro 14199
intro 14200
gen 14201
gen 14202
mp 215 14189 14203
intro 14204
mp 192 13172 1337
= 627 112
imp 14207 89
all 14208
imp 14209 89
spec 14208 1 1337
+ 626 5
= 14212 1
= 1 133
refl 135
law 14215
subst 14214 135 17 1337 14216
subst 4495 17 135 14217 4503
= 14212 128
+ 51 3939
+ 112 193
+ 127 6
= 1 14222
= 14222 1
+ 127 2026
= 14225 1
+ 51 3989
= 14227 216
spec 1953 1 1954
refl 3969
law 14230
subst 14228 113 3939 14229 14231
spec 1768 1 1775
subst 14226 3969 14220 14232 14233
= 14222 128
refl 14221
law 14236
subst 14235 193 216 11676 14237
subst 14224 3968 14220 14234 14238
subst 14223 14221 14220 14239 14237
+ 1866 1
+ 1872 5
= 14242 1
+ 1872 1
= 14244 1767
spec 2030 112 2031
spec 14245 1 14246
subst 14243 3969 14220 14232 14247
= 14212 13
refl 730
law 14250
subst 14249 364 1866 10063 14251
subst 14213 14241 14220 14248 14252
subst 14213 14220 14221 14240 14253
subst 14219 193 5 12412 14254
subst 14213 135 17 14218 14255
mp 10658 14211 14256
intro 14257
mp 14210 1337 14258
intro 14259
gen 14260
mp 196 14206 14261
intro 14262
dne 14263
mp 10661 1337 14264
intro 14265
= 112 113
subst 14267 0 1 2777 3677
subst 5113 25 5 1337 14268
mp 37 1337 14269
intro 14270
dne 14271
mp 10661 1337 14272
intro 14273
mp 192 14266 14274
intro 14275
dne 14276
mp 10661 1337 14277
intro 14278
gen 14279
mp 107 1337 14280
intro 14281
dne 14282
intro 14283
intro 14284
gen 14285
gen 14286
mp 211 14205 14287
intro 14288
imp 186 89
= 8 168
imp 14291 89
all 14292
imp 14293 89
imp 14290 14294
all 14295
imp 206 14296
all 14297
imp 97 89
imp 14299 13508
all 14300
ind 206
mp 97 1337 10669
intro 14303
dne 14304
intro 14305
gen 14306
mp 14301 14302 14307
= 25 364
imp 14309 89
all 14310
imp 14311 89
spec 175 1 1337
spec 174 17 14313
imp 13565 429
spec 14315 1 1337
= 627 6
imp 14317 89
all 14318
imp 14319 89
imp 700 14320
spec 175 17 1337
spec 14321 1 14322
mp 121 14323 1337
subst 4827 193 5 12412 14324
mp 10661 1337 14325
intro 14326
mp 353 14316 14327
mp 345 14314 14328
subst 13561 193 5 12412 14329
mp 14312 1337 14330
intro 14331
gen 14332
mp 196 14206 14333
intro 14334
dne 14335
mp 14294 1337 14336
intro 14337
spec 97 6 1337
subst 13491 0 1 2777 14339
mp 14294 1337 14340
intro 14341
mp 192 14338 14342
intro 14343
dne 14344
intro 14345
gen 14346
intro 14347
gen 14348
mp 14298 14308 14349
mp 207 14289 14350
intro 14351
= 193 0
imp 14353 89
= 6 193
imp 14355 89
all 14356
imp 14357 89
imp 14354 14358
imp 198 14359
all 14360
= 0 0
imp 14362 89
= 0 193
imp 14364 89
all 14365
imp 14366 89
imp 14363 14367
ind 198
mp 14362 1337 14080
intro 14370
dne 14371
intro 14372
mp 14368 14369 14373
= 193 193
spec 14356 1 1337
refl 193
law 14377
mp 14375 14376 14378
intro 14379
intro 14380
intro 14381
gen 14382
mp 14361 14374 14383
mp 199 14352 14384
intro 14385
mp 186 14191 1337
spec 110 1 1337
spec 109 5 14388
subst 2919 5 1 1337 2927
mp 2774 14389 14390
mp 204 14387 14391
mp 7008 7009 14392
intro 14393
intro 14394
gen 14395
gen 14396
mp 190 14386 14397
intro 14398
nz 1
law 14400
+ 5 193
= 14402 11632
+ 1 6
= 14404 11662
= 6 0
imp 14405 14406
+ 1 168
= 14408 13
= 168 5
imp 14409 14410
all 14411
spec 46 193 1337
spec 14412 0 14413
spec 14407 5 14414
+ 17 6
= 14416 1
= 1 3670
refl 11632
law 14419
subst 14418 11632 5 11636 14420
subst 11612 5 11632 14421 1337
+ 17 2026
= 14423 1
+ 17 216
= 14425 11621
spec 9323 51 9324
spec 14426 1 14427
subst 14424 2028 11609 11619 14428
= 14416 25
refl 14402
law 14431
subst 14430 193 216 11676 14432
subst 14417 10518 11609 14429 14433
subst 14417 11609 7 11651 14434
subst 14417 7 11632 14422 14435
mp 14403 14415 14436
mp 14353 14401 14437
mp 89 1337 14438
intro 14439
gen 14440
mp 179 1337 14441
intro 14442
dne 14443
intro 14444
gen 14445
mp 182 14399 14446
intro 14447
spec 13774 1 1337
+ 364 5
= 14450 193
= 1 135
refl 25
law 14453
subst 14452 25 5 1337 14454
subst 2919 5 25 14455 2927
= 14450 1
+ 51 42
s 25
s 135
= 1 14460
= 14460 1
+ 42 51
+ 5 112
+ 14464 51
= 14465 1
+ 1 3911
spec 10519 17 10521
+ 1 3938
+ 5 1947
= 14470 8
refl 14469
law 14472
subst 14471 3938 3911 3942 14473
+ 14464 1
= 14475 9321
spec 22 17 9030
spec 14476 51 14477
subst 14466 14469 14467 14474 14478
subst 14466 14467 14458 14468 14479
s 42
= 1 14465
+ 42 0
s 14483
+ 14464 0
s 14485
= 14486 193
add0 42
law 14488
refl 14484
law 14490
subst 14487 14483 42 14489 14491
addS 42 0
law 14493
subst 14466 14484 14481 14492 14494
refl 14463
law 14496
subst 14482 14463 14481 14495 14497
= 14460 193
spec 3940 1 3941
refl 14459
law 14501
subst 14499 25 42 14500 14502
subst 14462 14481 14463 14498 14503
subst 14462 14463 14458 14480 14504
subst 14461 14459 14458 14505 14502
+ 1866 5
= 14507 1
+ 51 135
= 14509 216
refl 11621
law 14511
subst 14510 25 42 14500 14512
= 14241 3969
spec 2030 17 2031
spec 14514 1 14515
subst 14508 11621 14458 14513 14516
= 14450 13
refl 169
law 14519
subst 14518 168 3911 3957 14520
subst 14457 11620 14458 14517 14521
subst 14457 14458 14459 14506 14522
subst 14451 25 5 14456 14523
mp 170 14449 14524
intro 14525
mp 13776 1337 14526
intro 14527
gen 14528
mp 107 1337 14529
intro 14530
dne 14531
intro 14532
gen 14533
gen 14534
mp 176 14448 14535
intro 14536
spec 130 1 1337
+ 113 5
= 14539 18
= 3990 113
= 3989 112
imp 14541 14542
= 6439 8
= 6438 5
imp 14544 14545
all 14546
spec 40 113 1337
spec 14547 17 14548
spec 14543 5 14549
+ 3989 17
= 14551 1
+ 1 14464
+ 133 5
= 1 14554
= 14554 1
+ 3906 5
= 14557 1
+ 5 3939
spec 32 112 9339
+ 17 3989
= 14561 25
refl 9321
law 14563
subst 14562 113 3939 14229 14564
+ 3906 1
+ 17 128
= 14566 14567
spec 8987 112 8988
spec 14568 1 14569
subst 14558 9321 14559 14565 14570
subst 14558 14559 14553 14560 14571
= 14554 13
spec 1953 5 1954
refl 159
law 14575
subst 14573 135 14464 14574 14576
subst 14556 14475 14553 14572 14577
subst 14555 159 14553 14578 14576
+ 3939 5
+ 5 127
+ 14581 17
= 14582 1
+ 1 135
+ 5 133
= 14585 8
refl 14584
law 14587
subst 14586 135 14464 14574 14588
+ 14581 1
= 14590 3972
spec 22 112 9030
spec 14591 5 14592
subst 14583 14584 14553 14589 14593
= 14551 42
refl 14539
law 14596
subst 14595 113 3939 14229 14597
subst 14552 14580 14553 14594 14598
subst 14552 14553 159 14579 14599
subst 14552 159 18 1337 14600
mp 14540 14550 14601
mp 114 14538 14602
intro 14603
mp 132 1337 14604
intro 14605
gen 14606
mp 162 1337 14607
intro 14608
dne 14609
intro 14610
gen 14611
gen 14612
gen 14613
mp 167 14537 14614
intro 14615
+ 1103 1
= 14617 146
imp 14618 89
all 14619
imp 14620 89
+ 3756 1
= 14622 1103
imp 14623 89
all 14624
imp 14625 89
+ 9686 2979
+ 1103 14627
= 14628 146
spec 14624 14627 1337
+ 5404 64
+ 3756 14631
= 14632 1023
= 1 8874
refl 540
law 14635
subst 14634 540 127 1337 14636
subst 7807 127 540 14637 7809
* 8874 5
+ 5404 14639
+ 3756 14640
* 8874 1
= 14641 14642
= 1 3989
refl 113
law 14645
subst 14644 113 17 1337 14646
subst 4495 17 113 14647 4503
= 14641 1
+ 9686 862
+ 2905 14650
+ 64 14651
* 540 113
* 8874 3989
= 1 14654
= 14654 1
+ 5 272
* 14657 3939
+ 17 577
* 14659 14581
= 14660 1
+ 64 9686
+ 2905 862
+ 14662 14663
+ 9710 5404
+ 902 5312
+ 14665 14666
= 14667 1
+ 9686 14663
+ 64 14669
+ 5404 14666
+ 9710 14671
= 14672 9727
+ 5404 8957
+ 902 11053
= 14674 14675
spec 12083 2905 12084
spec 14676 862 14677
refl 14670
law 14679
subst 14673 14669 14651 14678 14680
+ 14665 1
+ 9710 11053
= 14682 14683
spec 9837 9686 9838
spec 14684 14663 14685
subst 14668 14670 14652 14681 14686
* 5 3939
* 272 3939
+ 14688 14689
* 17 14581
* 577 14581
+ 14691 14692
= 14693 1
+ 14662 14689
+ 14665 14692
= 14696 14682
= 14692 1
+ 2984 1103
+ 9539 3756
= 14700 1
+ 2905 1103
+ 902 3756
= 14703 8957
spec 9546 112 9547
refl 14702
law 14706
subst 14704 1103 862 14705 14707
+ 1 3756
= 14700 14709
refl 14699
law 14711
subst 14710 2984 2905 9548 14712
subst 14701 14702 14663 14708 14713
* 577 8
+ 9539 9545
= 14715 14716
* 584 8
* 584 5
+ 14719 12227
= 14718 14720
all 14721
spec 74 272 1337
spec 14722 1 14723
spec 14717 112 14724
subst 14698 14699 14663 14714 14725
refl 14695
law 14727
subst 14697 14689 14663 14726 14728
+ 1 14692
= 14693 14730
= 14691 1
+ 59 9686
+ 69 5404
= 14734 11920
refl 14733
law 14736
subst 14735 59 64 11109 14737
spec 9098 1 9099
spec 72 112 14739
subst 14732 14733 14662 14738 14740
refl 14690
law 14742
subst 14731 14688 14662 14741 14743
subst 14694 14695 14664 14729 14744
* 14659 1
+ 70 9545
= 14746 14747
* 135 1
+ 326 59
= 14749 14750
all 14751
spec 80 5 1337
spec 14752 272 14753
spec 14748 3939 14754
subst 14661 14690 14664 14745 14755
subst 14661 14664 14652 14687 14756
* 14657 113
* 14659 3989
= 14759 14746
refl 14758
law 14761
subst 14760 113 3939 14229 14762
* 1 3989
= 14654 14764
spec 9190 5 9191
refl 14653
law 14767
subst 14765 540 14657 14766 14768
subst 14656 14758 14658 14763 14769
subst 14656 14658 14652 14757 14770
subst 14655 14653 14652 14771 14768
+ 2905 9686
+ 64 14773
+ 862 14774
+ 902 5404
+ 9710 14776
+ 5312 14777
= 14778 1
+ 862 14773
+ 64 14780
+ 5312 14776
+ 9710 14782
= 14783 9727
= 14782 1
+ 862 9686
+ 2905 14786
+ 5312 5404
+ 902 14788
= 14789 8957
+ 5312 1
+ 1 5312
= 14791 14792
spec 15 862 1337
spec 14793 9686 14794
refl 14787
law 14796
subst 14790 14786 14650 14795 14797
+ 5312 8957
+ 902 14791
= 14799 14800
+ 5339 8
+ 5339 1
+ 5 14803
= 14802 14804
all 14805
spec 34 862 1337
spec 14806 2905 14807
spec 14801 9686 14808
subst 14785 14787 14651 14798 14809
refl 14781
law 14811
subst 14784 14780 14651 14810 14812
+ 5312 9727
+ 9710 14791
= 14814 14815
spec 14806 64 14807
spec 14816 14773 14817
subst 14779 14781 14652 14813 14818
* 540 1
+ 9686 14820
+ 862 14821
+ 5312 14640
= 14823 14791
= 14640 1
+ 64 2905
+ 9686 14826
+ 9710 902
+ 5404 14828
= 14829 1
+ 9686 2905
+ 64 14831
+ 5404 902
+ 9710 14833
= 14834 9727
spec 11921 2905 11922
refl 14832
law 14837
subst 14835 14831 14773 14836 14838
+ 5404 9727
= 14840 14683
spec 12083 64 12084
spec 14841 2905 14842
subst 14830 14832 14774 14839 14843
= 14640 11053
= 14639 1
* 14657 1
* 14659 5
= 14848 1
+ 59 2984
+ 69 9539
= 14851 1
+ 64 2984
+ 9710 9539
= 14854 9727
refl 14853
law 14856
subst 14855 2984 2905 9548 14857
= 14851 9552
refl 14850
law 14860
subst 14859 59 64 11109 14861
subst 14852 14853 14826 14858 14862
spec 14748 1 14754
subst 14849 14850 14826 14863 14864
= 14639 64
refl 14820
law 14867
subst 14866 540 14657 14766 14868
subst 14846 14847 14826 14865 14869
refl 14821
law 14871
subst 14845 14820 14826 14870 14872
subst 14825 14827 14774 14844 14873
refl 14822
law 14875
subst 14824 14821 14774 14874 14876
+ 1 14640
= 14641 14878
+ 1103 14821
refl 14880
law 14881
subst 14879 1103 862 14705 14882
subst 14649 14822 14775 14877 14883
subst 14649 14775 14652 14819 14884
subst 14649 14652 14653 14772 14885
subst 14643 113 17 14648 14886
subst 14633 540 127 14638 14887
mp 14629 14630 14888
intro 14889
mp 14626 1337 14890
intro 14891
gen 14892
mp 116 1337 14893
intro 14894
dne 14895
mp 14621 1337 14896
intro 14897
gen 14898
mp 131 1337 14899
intro 14900
dne 14901
intro 14902
intro 14903
gen 14904
gen 14905
gen 14906
gen 14907
mp 158 14616 14908
intro 14909
+ 3903 1
= 14911 133
imp 14912 89
all 14913
imp 14914 89
+ 1106 1
= 14916 3903
imp 14917 89
all 14918
imp 14919 89
+ 3903 8
= 14921 133
spec 14918 8 1337
+ 1106 18
= 14924 3939
+ 8874 1
= 14924 14926
= 14924 1
+ 5 3964
+ 1 14929
+ 540 113
+ 8874 3989
= 1 14932
= 14932 1
+ 14657 3939
+ 14659 14581
= 14936 1
+ 1 3964
+ 5 14938
spec 32 3964 9339
+ 272 3939
+ 5 14941
+ 577 14581
+ 17 14943
= 14944 25
= 14943 1
+ 1 3903
+ 5 1106
= 14948 8
spec 9190 112 9191
refl 14947
law 14951
subst 14949 3903 3964 14950 14952
+ 584 8
+ 5 2611
= 14954 14955
all 14956
spec 34 272 1337
spec 14957 1 14958
spec 3930 112 14959
subst 14946 14947 14938 14953 14960
refl 14942
law 14962
subst 14945 14941 14938 14961 14963
+ 14659 1
+ 17 2524
= 14965 14966
spec 8987 272 8988
spec 14967 3939 14968
subst 14937 14942 14939 14964 14969
subst 14937 14939 14930 14940 14970
+ 14657 113
+ 14659 3989
= 14973 14965
refl 14972
law 14975
subst 14974 113 3939 14229 14976
+ 1 3989
= 14932 14978
refl 14931
law 14980
subst 14979 540 14657 14766 14981
subst 14934 14972 14935 14977 14982
subst 14934 14935 14930 14971 14983
subst 14933 14931 14930 14984 14981
+ 3964 13
+ 127 577
+ 14987 9039
= 14988 1
+ 1 14657
+ 112 14990
+ 5 14659
+ 127 14992
= 14993 1
+ 112 14657
+ 1 14995
+ 127 14659
+ 5 14997
= 14998 8
+ 127 25
= 15000 14567
spec 1773 5 1774
spec 15001 272 15002
refl 14996
law 15004
subst 14999 14995 14929 15003 15005
spec 3973 14657 9482
subst 14994 14996 14930 15006 15007
+ 272 13
+ 112 15009
+ 577 9039
+ 127 15011
= 15012 128
= 15011 1
+ 1 540
+ 5 8874
= 15016 8
refl 15015
law 15018
subst 15017 540 14657 14766 15019
spec 3930 5 14959
subst 15014 15015 14990 15020 15021
refl 15010
law 15023
subst 15013 15009 14990 15022 15024
+ 14987 1
+ 127 2524
= 15026 15027
spec 1984 272 1985
spec 15028 13 15029
subst 14989 15010 14991 15025 15030
subst 14989 14991 14930 15008 15031
+ 3964 8
+ 14987 18
= 15034 15026
refl 15033
law 15036
subst 15035 8 13 9281 15037
+ 1 18
= 14924 15039
refl 14921
law 15041
subst 15040 3903 3964 14950 15042
subst 14928 15033 14986 15038 15043
subst 14928 14986 14930 15032 15044
subst 14928 14930 14931 14985 15045
subst 14927 113 17 14648 15046
subst 14925 540 127 14638 15047
mp 14922 14923 15048
intro 15049
mp 14920 1337 15050
intro 15051
gen 15052
mp 116 1337 15053
intro 15054
dne 15055
mp 14915 1337 15056
intro 15057
gen 15058
mp 131 1337 15059
intro 15060
dne 15061
intro 15062
intro 15063
gen 15064
gen 15065
gen 15066
gen 15067
mp 145 14910 15068
intro 15069
= 3971 17
spec 14165 8 1337
+ 272 18
= 15073 1
= 15073 13
= 1 6438
subst 15076 3989 112 1337 6576
refl 112
law 15078
subst 10856 112 3989 15077 15079
+ 1 14581
+ 6438 5
= 1 15082
= 15082 1
+ 6764 5
= 15085 1
+ 5 1952
spec 32 127 9339
+ 17 540
= 15089 25
spec 3919 1 3920
refl 3972
law 15092
subst 15090 128 1952 15091 15093
+ 6764 1
+ 17 1770
= 15095 15096
spec 8987 127 8988
spec 15097 1 15098
subst 15086 3972 15087 15094 15099
subst 15086 15087 15081 15088 15100
= 15082 13
spec 3919 5 3920
refl 3990
law 15104
subst 15102 3989 14581 15103 15105
subst 15084 14590 15081 15101 15106
subst 15083 3990 15081 15107 15105
+ 127 13
+ 272 9039
= 15110 1
+ 5 6438
= 15112 8
refl 14978
law 15114
subst 15113 3989 14581 15103 15115
spec 3931 1 3932
spec 1772 5 15117
subst 15111 14978 15081 15116 15118
= 15073 1770
refl 3971
law 15121
subst 15120 8 13 9281 15122
subst 15074 15109 15081 15119 15123
subst 15074 15081 3990 15108 15124
subst 15075 3989 112 15080 15125
subst 15074 113 17 14648 15126
mp 15071 15072 15127
intro 15128
mp 14167 1337 15129
intro 15130
gen 15131
mp 116 1337 15132
intro 15133
dne 15134
mp 8542 1337 15135
intro 15136
gen 15137
mp 116 1337 15138
intro 15139
dne 15140
intro 15141
intro 15142
gen 15143
gen 15144
gen 15145
mp 126 15070 15146
intro 15147
= 11632 1
spec 106 0 1337
= 3670 1
subst 15151 5 1 1337 11636
mp 15149 15150 15152
intro 15153
intro 15154
gen 15155
gen 15156
mp 111 15148 15157
intro 15158
= 11657 193
spec 100 51 1337
= 1 6
subst 15162 193 216 11676 14378
subst 11661 216 193 15163 11659
mp 15160 15161 15164
intro 15165
gen 15166
mp 103 15159 15167
intro 15168
spec 95 1 1337
spec 3 1 1337
mp 3 15170 15171
intro 15172
gen 15173
mp 98 15169 15174
intro 15175
= 11662 1
spec 90 0 1337
mp 15177 15178 11666
intro 15179
gen 15180
mp 93 15176 15181
intro 15182
* 69 193
* 5 193
* 17 15185
= 15184 15186
imp 84 15187
all 15188
* 59 0
* 1 0
* 5 15191
= 15190 15192
ind 84
* 69 0
= 15195 1
* 5 0
= 14095 70
= 1 15197
mul0 1
law 15200
refl 15191
law 15202
subst 15199 15191 0 15201 15203
refl 15197
law 15205
subst 15198 0 15191 15204 15206
= 1 14095
mul0 5
law 15209
subst 15208 15197 0 15210 15206
subst 2746 15197 15192 15207 15211
mul0 59
law 15213
subst 15196 0 15192 15212 15214
mp 15193 15194 15215
* 414 6
= 15217 1
+ 82 69
* 414 5
+ 15220 414
= 15221 1
+ 83 69
+ 12334 414
= 15224 1
+ 59 5
* 17 15226
+ 69 17
* 112 15228
= 15229 326
* 17 6
= 1 15231
mulS 5 1
law 15233
refl 15185
law 15235
subst 15232 15185 15226 15234 15236
refl 15227
law 15238
subst 15230 15226 15185 15237 15239
= 1 15229
+ 69 1
* 112 15242
+ 12334 326
= 15243 15244
spec 9903 59 9904
spec 15245 5 15246
subst 15241 15227 15223 15247 15239
subst 15225 15227 15186 15240 15248
= 15221 11414
refl 15219
law 15251
subst 15250 82 83 1337 15252
subst 15222 15223 15186 15249 15253
mulS 69 1
law 15255
subst 15218 15219 15186 15254 15256
intro 15257
gen 15258
mp 15189 15216 15259
gen 15260
gen 15261
mp 87 15183 15262
intro 15263
+ 112 17
* 15265 5
= 15266 1
* 1 18
* 5 15265
= 15269 1
+ 5235 64
+ 9686 9710
= 15272 1
+ 70 64
+ 148 9710
= 15275 14046
spec 66 1 1337
spec 65 5 15277
refl 15274
law 15279
subst 15276 64 59 15278 15280
+ 1 9710
= 15272 15282
spec 65 17 15277
refl 15271
law 15285
subst 15283 5235 70 15284 15286
subst 15273 15274 77 15281 15287
* 5 113
+ 9686 59
= 15289 15290
spec 73 17 9134
spec 15291 5 15292
subst 15270 15271 77 15288 15293
* 15265 1
* 1 15265
= 15295 15296
spec 66 18 1337
spec 15297 1 15298
subst 15267 15268 77 15294 15299
gen 15300
gen 15301
gen 15302
mp 81 15264 15303
intro 15304
* 17 14402
* 17 193
+ 69 15307
= 15306 15308
imp 72 15309
all 15310
* 5 11662
+ 59 15197
= 15312 15313
ind 72
* 17 11632
= 15316 1
= 69 1
+ 59 0
+ 69 0
= 15320 15242
refl 15319
law 15322
subst 15321 0 15197 15211 15323
= 1 15320
add0 59
law 15326
subst 15325 15319 59 15327 15323
subst 15318 15319 15313 15324 15328
= 15316 70
refl 15312
law 15331
subst 15330 11662 1 11666 15332
subst 15317 59 15313 15329 15333
mp 15314 15315 15334
* 112 14416
= 15336 1
* 17 9
s 18
* 112 15339
= 15340 1
+ 68 17
* 112 18
+ 15343 112
= 15344 1
+ 71 17
+ 414 148
+ 15347 112
= 15348 1
+ 70 17
+ 69 15350
+ 148 112
+ 414 15352
+ 414 1
= 15353 15354
* 112 6
= 1 15356
mulS 17 1
law 15358
refl 15307
law 15360
subst 15357 15307 15350 15359 15361
refl 15351
law 15363
subst 15355 15350 15307 15362 15364
+ 15347 1
+ 414 14046
= 15366 15367
+ 3545 5
+ 15369 1
+ 3545 8
= 15370 15371
all 15372
spec 23 69 1337
spec 15373 70 15374
spec 15368 17 15375
subst 15349 15351 15308 15365 15376
= 15344 3939
refl 15342
law 15379
subst 15378 68 71 1337 15380
subst 15345 15346 15308 15377 15381
mulS 17 8
law 15383
subst 15341 15342 15308 15382 15384
= 15336 326
addS 5 1
law 15387
refl 15306
law 15389
subst 15386 14402 9 15388 15390
subst 15337 15338 15308 15385 15391
intro 15392
gen 15393
mp 15311 15335 15394
gen 15395
gen 15396
mp 75 15305 15397
intro 15398
= 15185 13193
imp 65 15400
all 15401
= 15191 48
ind 65
= 15197 1
* 0 5
= 1 15406
spec 49 1 1337
refl 48
law 15409
subst 15407 48 0 15408 15410
subst 15405 0 48 15411 15201
mp 15403 15404 15412
= 15231 1
= 15228 1
+ 64 5
* 6 17
= 1 15417
spec 62 1 1337
spec 61 5 15419
refl 13193
law 15421
subst 15418 13193 15416 15420 15422
= 15228 42
refl 15226
law 15425
subst 15424 59 64 1337 15426
subst 15415 15416 13193 15423 15427
subst 15414 15226 13193 15428 15234
intro 15429
gen 15430
mp 15402 15413 15431
gen 15432
mp 67 15399 15433
intro 15434
* 6 193
+ 15185 193
= 15436 15437
imp 61 15438
all 15439
+ 15191 0
= 13317 15441
ind 61
= 13321 1
+ 15197 0
= 1 15445
add0 15191
law 15447
refl 15441
law 15449
subst 15446 15441 15191 15448 15450
subst 2746 15191 15441 15451 15204
subst 15444 0 15441 15452 13325
mp 15442 15443 15453
* 168 6
= 15455 1
+ 11885 168
= 15457 1
+ 60 6
+ 69 5
+ 15460 168
= 15461 1
+ 60 5
s 15463
+ 15460 17
s 15465
= 15466 1
+ 15226 1
s 15468
+ 15228 5
s 15470
= 15471 1
+ 15226 193
+ 15228 6
= 15474 14404
refl 15473
law 15476
subst 15475 15226 15185 15237 15477
= 1 15474
addS 15226 1
law 15480
subst 15479 15473 15469 15481 15477
subst 15472 15473 15437 15478 15482
= 15466 193
+ 15460 1
+ 15242 5
= 15485 15486
+ 510 1
+ 15354 5
= 15488 15489
all 15490
spec 29 59 1337
spec 15491 1 15492
spec 15487 5 15493
refl 15464
law 15495
subst 15484 15463 15468 15494 15496
subst 15467 15469 15437 15483 15497
addS 60 5
law 15499
subst 15462 15464 15437 15498 15500
= 15457 14408
subst 15502 58 60 1337 13445
subst 15458 15459 15437 15501 15503
mulS 6 1
law 15505
subst 15456 13443 15437 15504 15506
intro 15507
gen 15508
mp 15440 15454 15509
gen 15510
mp 63 15435 15511
intro 15512
* 51 193
= 15514 193
imp 56 15515
all 15516
* 51 0
= 15518 0
ind 56
mul0 51
law 15521
mp 15519 15520 15522
* 51 6
= 15524 1
+ 55 51
+ 238 51
= 15527 1
+ 55 0
s 15529
+ 238 0
s 15531
= 15532 1
s 55
= 239 193
refl 15534
law 15536
subst 15535 55 1 1337 15537
= 15532 193
add0 55
law 15540
refl 15530
law 15542
subst 15539 15529 55 15541 15543
subst 15533 15534 193 15538 15544
addS 55 0
law 15546
subst 15528 15530 193 15545 15547
mulS 51 1
law 15549
subst 15525 15526 193 15548 15550
intro 15551
gen 15552
mp 15517 15523 15553
mp 57 15513 15554
intro 15555
= 9081 1
+ 15191 1
+ 15197 5
= 15559 1
= 15559 13
refl 15558
law 15562
subst 15561 15191 0 15201 15563
subst 15560 2 1 15171 15564
mulS 1 0
law 15566
subst 15557 15558 1 15565 15567
gen 15568
mp 54 15556 15569
intro 15570
* 0 193
= 15572 0
imp 49 15573
all 15574
* 0 0
= 15576 0
ind 49
mul0 0
law 15579
mp 15577 15578 15580
* 0 6
= 15582 1
+ 48 0
+ 15406 0
= 15585 1
add0 48
law 15587
subst 15586 48 0 1337 15588
mulS 0 1
law 15590
subst 15583 15584 0 15589 15591
intro 15592
gen 15593
mp 15575 15581 15594
mp 50 15571 15595
intro 15596
= 113 25
imp 15598 4491
= 128 8
= 127 5
imp 15600 15601
all 15602
spec 40 17 1337
spec 15603 5 15604
spec 15599 1 15605
= 135 1
= 14464 1
spec 14 5 11658
subst 15608 13 8 15609 1337
subst 15607 42 8 15610 14500
mp 36 15606 15611
intro 15612
gen 15613
gen 15614
gen 15615
mp 47 15597 15616
intro 15617
+ 17 193
= 15619 14402
imp 15620 37
imp 38 15621
all 15622
= 11632 11662
imp 15624 104
ind 38
subst 15151 11662 1 11666 1337
subst 4295 11632 1 15627 14421
intro 15628
mp 15625 15626 15629
= 14459 9
inj 25 8
law 15632
+ 112 6
= 15634 1
subst 15635 14402 9 15388 1337
= 1 15634
addS 17 1
law 15638
refl 15619
law 15640
subst 15637 15619 14459 15639 15641
subst 14462 15619 9 15636 15642
mp 15631 15633 15643
mp 36 1337 15644
intro 15645
intro 15646
gen 15647
mp 15623 15630 15648
gen 15649
gen 15650
mp 41 15618 15651
intro 15652
+ 112 18
= 15654 1
+ 15265 5
= 15656 1
+ 9039 1
+ 17 112
+ 15659 1
= 15660 9754
spec 8987 17 8988
spec 15661 1 15662
= 15656 13
spec 3940 5 3941
refl 19
law 15666
subst 15664 18 9039 15665 15667
subst 15657 15658 31 15663 15668
= 1 15656
+ 15265 1
= 15671 9753
spec 3992 5 3993
spec 15672 1 15673
subst 15670 19 20 15674 15667
subst 15655 19 31 15669 15675
gen 15676
gen 15677
gen 15678
mp 35 15653 15679
intro 15680
+ 17 13
+ 135 17
= 1 15683
spec 3992 1 3993
spec 8986 5 15685
refl 26
law 15687
subst 15684 26 15682 15686 15688
= 15654 113
refl 20
law 15691
subst 15690 8 13 9281 15692
subst 15655 15682 26 15689 15693
subst 15657 20 26 15694 15674
gen 15695
gen 15696
gen 15697
mp 30 15681 15698
intro 15699
+ 18 193
+ 17 14402
= 15701 15702
imp 21 15703
all 15704
+ 8 0
+ 5 11662
= 15706 15707
ind 21
+ 18 0
= 15710 1
= 18 25
= 1 11632
refl 11662
law 15714
subst 15713 11662 1 11666 15715
refl 8
law 15717
subst 15712 1 11662 15716 15718
add0 8
law 15720
subst 15711 8 15707 15719 15721
mp 15708 15709 15722
+ 15265 6
= 15724 1
s 19
s 15656
= 15727 1
s 20
s 15654
= 15730 1
+ 17 9
+ 112 15339
= 15733 113
= 1 14416
subst 15735 14402 9 15388 14432
refl 15732
law 15737
subst 15734 9 14402 15736 15738
= 1 15733
addS 17 8
law 15741
subst 15740 15732 15729 15742 15738
subst 15731 15732 15702 15739 15743
= 15727 193
refl 15726
law 15746
subst 15745 19 20 1337 15747
subst 15728 15729 15702 15744 15748
addS 18 1
law 15750
subst 15725 15726 15702 15749 15751
intro 15752
gen 15753
mp 15705 15723 15754
gen 15755
gen 15756
mp 24 15700 15757
intro 15758
= 14402 11604
imp 14 15760
all 15761
= 11662 2
ind 14
+ 0 5
= 1 15765
refl 2
law 15767
subst 15766 2 1 15171 15768
subst 15149 1 2 15769 11666
mp 15763 15764 15770
= 15339 1
s 13
= 1 11607
spec 11 1 1337
spec 10 5 15775
subst 15774 11604 15773 15776 11678
= 15339 193
refl 9
law 15779
subst 15778 8 13 1337 15780
subst 15772 15773 11604 15777 15781
subst 14417 9 11604 15782 15388
intro 15783
gen 15784
mp 15762 15771 15785
gen 15786
mp 16 15759 15787
intro 15788
+ 6 193
s 14402
= 15790 15791
imp 10 15792
all 15793
+ 193 0
= 15795 11663
ind 10
+ 6 0
= 15798 1
subst 14355 1 11662 15716 14378
add0 193
law 15801
subst 15799 193 11663 15800 15802
mp 15796 15797 15803
+ 168 6
= 15805 1
s 7
s 11610
= 15808 1
s 9
s 15339
= 15811 193
refl 15810
law 15813
subst 15812 9 14402 15736 15814
= 15808 193
refl 15807
law 15817
subst 15816 7 9 1337 15818
subst 15809 15810 15791 15815 15819
addS 6 1
law 15821
subst 15806 15807 15791 15820 15822
intro 15823
gen 15824
mp 15794 15804 15825
gen 15826
mp 12 15789 15827
intro 15828
+ 0 193
= 15830 193
imp 3 15831
all 15832
+ 0 0
= 15834 0
ind 3
add0 0
law 15837
mp 15835 15836 15838
+ 0 6
= 15840 1
s 2
s 15765
= 15843 193
refl 15842
law 15845
subst 15844 2 1 1337 15846
addS 0 1
law 15848
subst 15841 15842 193 15847 15849
intro 15850
gen 15851
mp 15833 15839 15852
mp 4 15829 15853"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n3) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n3) = n2) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n3)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n2)))))))))) → (∃ n3 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n3) = n2)))))) :=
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
