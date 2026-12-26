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
s 2
s 3
v n2
* 4 5
s 4
+ 6 7
v n0
+ 8 9
v n1
= 10 11
bot
imp 12 13
all 14
imp 15 13
* 2 5
* 17 11
+ 17 1
* 11 11
* 19 20
+ 1 21
+ 18 22
s 23
+ 24 9
* 20 11
= 25 26
imp 27 13
all 28
imp 29 13
imp 16 30
all 31
all 32"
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
* 39 1
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
* 18 1
+ 55 44
= 61 62
all 63
all 64
all 65
* 54 1
* 17 44
= 67 68
all 69
all 70
all 71
= 8 5
bot
imp 73 74
all 75
imp 76 74
all 77
= 5 1
= 25 5
imp 80 74
all 81
imp 82 74
imp 79 83
all 84
all 85
v n3
+ 87 1
= 88 17
imp 89 74
all 90
imp 91 74
= 88 5
imp 93 74
all 94
imp 95 74
imp 83 96
imp 92 97
all 98
all 99
all 100
v n4
+ 102 1
= 103 87
imp 104 74
all 105
imp 106 74
+ 102 17
+ 108 1
+ 87 5
= 109 110
imp 111 74
all 112
imp 113 74
imp 83 114
imp 107 115
all 116
all 117
all 118
all 119
* 102 17
+ 121 1
* 87 5
= 122 123
imp 124 74
all 125
imp 126 74
imp 83 127
imp 107 128
all 129
all 130
all 131
all 132
+ 39 1
= 134 17
imp 135 74
all 136
imp 137 74
= 134 5
imp 139 74
all 140
imp 141 74
= 134 54
imp 143 74
all 144
imp 145 74
imp 142 146
imp 138 147
all 148
all 149
s 39
s 151
s 152
* 153 17
s 153
+ 154 155
* 5 5
* 156 157
+ 158 1
* 157 5
= 159 160
imp 161 74
all 162
imp 163 74
* 151 17
* 165 5
+ 165 39
* 167 157
+ 39 168
+ 166 169
s 170
+ 171 1
= 172 158
imp 173 74
all 174
imp 175 74
* 151 87
* 177 17
+ 177 39
* 17 17
* 179 180
+ 39 181
+ 178 182
s 183
+ 184 1
* 153 87
+ 186 155
* 187 180
= 185 188
imp 189 74
all 190
imp 191 74
+ 188 1
= 193 5
imp 194 74
all 195
imp 196 74
= 185 5
imp 198 74
all 199
imp 200 74
imp 197 201
imp 192 202
* 1 1
* 204 1
* 151 102
* 206 87
+ 206 39
* 87 87
* 208 209
+ 39 210
+ 207 211
s 212
+ 213 1
= 214 17
imp 215 74
all 216
imp 217 74
= 214 5
imp 219 74
all 220
imp 221 74
imp 83 222
imp 218 223
all 224
* 153 5
+ 226 155
* 227 204
* 151 5
* 229 1
+ 229 39
* 231 204
+ 39 232
+ 230 233
s 234
hyp
spec 100 235 236
spec 225 228 237
spec 203 205 238
+ 166 168
+ 240 151
+ 241 1
= 242 158
imp 243 74
all 244
imp 245 74
= 172 241
imp 247 74
all 248
imp 249 74
+ 178 181
+ 251 151
= 185 252
imp 253 74
all 254
imp 255 74
+ 252 1
= 257 5
imp 258 74
all 259
imp 260 74
imp 261 201
imp 256 262
+ 230 232
+ 264 151
spec 225 265 237
spec 263 228 266
= 235 265
= 171 1
imp 269 201
spec 85 235 236
spec 270 265 271
* 1 49
+ 49 49
+ 273 274
+ 273 275
+ 204 276
+ 39 277
+ 39 278
= 1 241
= 241 1
+ 39 39
+ 277 282
* 5 17
* 5 284
+ 284 284
+ 285 286
+ 285 287
+ 157 288
+ 289 282
= 290 1
+ 39 276
+ 39 292
+ 204 293
+ 39 288
+ 39 295
+ 157 296
= 297 1
+ 204 292
+ 39 299
+ 157 295
+ 39 301
= 302 134
+ 157 134
+ 157 1
+ 39 305
= 304 306
+ 180 8
+ 180 1
+ 5 309
= 308 310
all 311
spec 34 204 236
spec 312 39 313
spec 307 276 314
refl 300
law 316
subst 303 299 278 315 317
spec 307 292 314
subst 298 300 279 318 319
+ 276 282
+ 204 321
+ 288 282
+ 157 323
= 324 305
= 323 1
+ 39 275
+ 39 327
+ 273 328
+ 39 287
+ 39 330
+ 285 331
= 332 1
+ 273 327
+ 39 334
+ 285 330
+ 39 336
= 337 134
+ 285 134
+ 285 1
+ 39 340
= 339 341
* 17 87
* 17 343
+ 344 8
+ 344 1
+ 5 346
= 345 347
all 348
spec 34 273 236
spec 349 39 350
spec 342 275 351
refl 335
law 353
subst 338 334 292 352 354
spec 342 327 351
subst 333 335 293 355 356
+ 275 282
+ 273 358
+ 287 282
+ 285 360
= 361 340
= 360 1
+ 39 274
+ 39 364
+ 273 365
+ 39 286
+ 39 367
+ 285 368
= 369 1
+ 273 364
+ 39 371
+ 285 367
+ 39 373
= 374 134
spec 342 274 351
refl 372
law 377
subst 375 371 327 376 378
spec 342 364 351
subst 370 372 328 379 380
+ 274 282
+ 273 382
+ 286 282
+ 285 384
= 385 340
= 384 1
+ 39 49
+ 39 388
+ 49 389
+ 39 284
+ 39 391
+ 284 392
= 393 1
+ 49 388
+ 39 395
+ 284 391
+ 39 397
= 398 134
+ 284 134
+ 284 1
+ 39 401
= 400 402
+ 343 8
+ 343 1
+ 5 405
= 404 406
all 407
spec 34 49 236
spec 408 39 409
spec 403 49 410
refl 396
law 412
subst 399 395 364 411 413
spec 403 388 410
subst 394 396 365 414 415
+ 49 282
+ 49 417
+ 284 282
+ 284 419
= 420 401
= 419 1
+ 49 39
+ 39 423
+ 284 39
+ 39 425
= 426 134
+ 1 284
= 401 428
spec 15 49 236
spec 429 39 430
refl 424
law 432
subst 427 423 388 431 433
spec 403 39 410
subst 422 424 389 434 435
refl 418
law 437
subst 421 417 389 436 438
+ 286 1
+ 284 401
= 440 441
+ 343 5
+ 443 1
= 444 404
all 445
spec 23 49 236
spec 446 49 447
spec 442 282 448
subst 387 418 390 439 449
subst 387 390 365 416 450
refl 383
law 452
subst 386 382 365 451 453
+ 287 1
+ 285 440
= 455 456
+ 344 5
+ 458 1
= 459 345
all 460
spec 23 273 236
spec 461 274 462
spec 457 282 463
subst 363 383 366 454 464
subst 363 366 328 381 465
refl 359
law 467
subst 362 358 328 466 468
+ 288 1
+ 285 455
= 470 471
spec 461 275 462
spec 472 282 473
subst 326 359 329 469 474
subst 326 329 293 357 475
refl 322
law 477
subst 325 321 293 476 478
+ 289 1
+ 157 470
= 480 481
+ 180 5
+ 483 1
= 484 308
all 485
spec 23 204 236
spec 486 276 487
spec 482 282 488
subst 291 322 294 479 489
subst 291 294 279 320 490
+ 277 151
+ 289 151
= 493 480
= 1 282
= 282 1
+ 39 0
s 497
s 1
= 498 499
add0 39
law 501
refl 498
law 503
subst 500 497 39 502 504
addS 39 0
law 506
subst 496 498 151 505 507
refl 282
law 509
subst 495 282 151 508 510
refl 492
law 512
subst 494 151 282 511 513
+ 1 151
= 241 515
= 240 1
+ 273 273
+ 204 518
+ 274 519
+ 285 285
+ 157 521
+ 286 522
= 523 1
+ 273 49
+ 273 525
+ 204 526
+ 49 527
+ 285 284
+ 285 529
+ 157 530
+ 284 531
= 532 1
+ 49 526
+ 204 534
+ 284 530
+ 157 536
= 537 305
= 536 1
+ 49 525
+ 273 540
+ 284 529
+ 285 542
= 543 340
+ 284 340
+ 285 401
= 545 546
spec 408 273 409
spec 547 49 548
refl 541
law 550
subst 544 540 275 549 551
spec 547 525 548
subst 539 541 276 552 553
refl 535
law 555
subst 538 534 276 554 556
+ 284 305
+ 157 401
= 558 559
spec 408 204 409
spec 560 526 561
subst 533 535 277 557 562
+ 49 519
+ 49 564
+ 284 522
+ 284 566
= 567 401
= 566 1
+ 49 518
+ 204 570
+ 284 521
+ 157 572
= 573 305
= 572 1
+ 49 273
+ 273 576
+ 284 285
+ 285 578
= 579 340
spec 429 273 430
refl 577
law 582
subst 580 576 525 581 583
spec 547 273 548
subst 575 577 526 584 585
refl 571
law 587
subst 574 570 526 586 588
spec 560 518 561
subst 569 571 527 589 590
refl 565
law 592
subst 568 564 527 591 593
spec 442 519 448
subst 524 565 528 594 595
subst 524 528 277 563 596
+ 274 232
+ 286 168
= 599 440
= 168 1
+ 5 5
+ 39 602
* 603 204
+ 17 17
+ 39 605
* 606 157
= 607 1
* 39 204
* 602 204
+ 609 610
* 39 157
* 605 157
+ 612 613
= 614 1
+ 204 610
+ 157 613
= 617 305
= 613 1
* 5 204
+ 620 620
* 17 157
+ 622 622
= 623 1
+ 273 620
+ 285 622
= 626 340
= 622 1
* 1 44
* 5 54
= 630 44
* 1 17
= 55 632
spec 51 5 236
spec 633 1 634
refl 629
law 636
subst 631 44 49 635 637
* 49 1
* 284 1
* 5 55
= 640 641
spec 71 1 236
spec 70 5 643
spec 642 1 644
* 44 1
* 54 5
= 647 49
refl 646
law 649
subst 648 44 49 635 650
= 1 647
* 123 1
* 87 44
= 653 654
all 655
spec 71 5 236
spec 656 1 657
spec 69 1 658
subst 652 646 620 659 650
subst 628 646 639 651 660
subst 628 639 629 645 661
subst 628 629 273 638 662
refl 625
law 664
subst 627 620 273 663 665
+ 1 622
= 623 667
refl 621
law 669
subst 668 620 273 663 670
subst 624 625 518 666 671
* 605 1
+ 55 55
= 673 674
* 110 1
* 87 1
+ 677 44
= 676 678
all 679
spec 65 5 236
spec 680 5 681
spec 675 204 682
subst 619 621 518 672 683
refl 616
law 685
subst 618 610 518 684 686
+ 1 613
= 614 688
spec 41 204 236
refl 611
law 691
subst 689 609 204 690 692
subst 615 616 519 687 693
* 606 1
+ 40 673
= 695 696
+ 39 5
* 698 1
+ 40 44
= 699 700
all 701
spec 65 39 236
spec 702 602 703
spec 697 204 704
subst 608 611 519 694 705
* 1 157
= 168 707
= 167 1
+ 602 39
+ 605 39
= 711 1
+ 5 698
+ 17 134
+ 39 25
= 714 715
+ 87 8
+ 5 88
= 717 718
all 719
spec 34 5 236
spec 720 39 721
spec 716 5 722
+ 5 39
+ 5 724
+ 17 39
+ 17 726
= 727 25
+ 1 17
= 25 729
spec 15 5 236
spec 730 39 731
refl 725
law 733
subst 728 724 698 732 734
+ 605 1
+ 17 25
= 736 737
+ 110 1
= 739 717
all 740
spec 23 5 236
spec 741 5 742
spec 738 39 743
subst 712 725 713 735 744
subst 712 713 603 723 745
+ 1 39
= 167 747
= 165 1
* 282 5
* 282 17
= 751 1
* 39 5
+ 753 753
* 39 17
+ 755 755
= 756 1
+ 5 753
+ 17 755
= 759 25
spec 41 5 236
refl 758
law 762
subst 760 753 5 761 763
+ 1 755
= 756 765
refl 754
law 767
subst 766 753 5 761 768
subst 757 758 602 764 769
* 282 1
+ 40 40
= 771 772
spec 702 39 703
spec 773 5 774
subst 752 754 602 770 775
= 165 632
refl 229
law 778
subst 777 151 282 511 779
subst 749 750 602 776 780
refl 231
law 782
subst 748 229 602 781 783
subst 709 710 603 746 784
refl 232
law 786
subst 708 231 603 785 787
subst 601 604 519 706 788
refl 598
law 790
subst 600 232 519 789 791
+ 1 168
= 240 793
= 166 1
* 602 1
* 605 5
= 797 1
+ 44 44
+ 54 54
= 800 1
+ 49 44
+ 284 54
= 803 401
refl 802
law 805
subst 804 44 49 635 806
+ 1 54
= 800 808
refl 799
law 810
subst 809 44 49 635 811
subst 801 802 274 807 812
spec 675 1 682
subst 798 799 274 813 814
= 166 49
refl 230
law 817
subst 816 229 602 781 818
subst 795 796 274 815 819
refl 264
law 821
subst 794 230 274 820 822
subst 517 598 520 792 823
subst 517 520 277 597 824
refl 265
law 826
subst 516 264 277 825 827
subst 281 492 283 514 828
subst 281 283 279 491 829
subst 280 265 279 830 827
+ 278 39
+ 39 289
+ 833 39
= 834 1
+ 277 39
+ 39 836
+ 289 39
+ 39 838
= 839 134
= 838 1
+ 276 39
+ 204 842
+ 288 39
+ 157 844
= 845 305
= 844 1
+ 275 39
+ 273 848
+ 287 39
+ 285 850
= 851 340
= 850 1
+ 274 39
+ 273 854
+ 286 39
+ 285 856
= 857 340
= 856 1
+ 49 423
+ 284 425
= 861 401
refl 860
law 863
subst 862 423 388 431 864
spec 442 39 448
subst 859 860 395 865 866
subst 859 395 364 411 867
refl 855
law 869
subst 858 854 364 868 870
spec 457 39 463
subst 853 855 371 871 872
subst 853 371 327 376 873
refl 849
law 875
subst 852 848 327 874 876
spec 472 39 473
subst 847 849 334 877 878
subst 847 334 292 352 879
refl 843
law 881
subst 846 842 292 880 882
spec 482 39 488
subst 841 843 299 883 884
subst 841 299 278 315 885
refl 837
law 887
subst 840 836 278 886 888
+ 833 1
+ 39 480
= 890 891
+ 698 1
+ 39 8
= 893 894
all 895
spec 23 39 236
spec 896 277 897
spec 892 39 898
subst 835 837 279 889 899
s 278
= 1 834
+ 278 0
s 903
+ 833 0
s 905
= 906 499
add0 278
law 908
refl 904
law 910
subst 907 903 278 909 911
addS 278 0
law 913
subst 835 904 901 912 914
refl 832
law 916
subst 902 832 901 915 917
= 171 499
= 170 1
+ 39 519
+ 274 921
+ 39 522
+ 286 923
= 924 1
+ 39 527
+ 49 926
+ 39 531
+ 284 928
= 929 1
+ 39 528
+ 39 532
= 932 134
refl 931
law 934
subst 933 528 277 563 935
spec 403 527 410
subst 930 931 278 936 937
+ 49 921
+ 49 939
+ 284 923
+ 284 941
= 942 401
= 941 1
+ 39 564
+ 39 566
= 946 134
refl 945
law 948
subst 947 564 527 591 949
spec 403 519 410
subst 944 945 926 950 951
refl 940
law 953
subst 943 939 926 952 954
spec 442 921 448
subst 925 940 927 955 956
subst 925 927 278 938 957
+ 274 233
+ 286 169
= 960 440
= 169 134
refl 233
law 963
subst 962 232 519 789 964
refl 959
law 966
subst 961 233 921 965 967
+ 1 169
= 170 969
refl 234
law 971
subst 970 230 274 820 972
subst 920 959 922 968 973
subst 920 922 278 958 974
refl 235
law 976
subst 919 234 278 975 977
subst 269 901 832 918 978
subst 269 832 279 900 979
subst 269 279 265 831 980
mp 268 272 981
mp 250 267 982
* 165 157
+ 984 168
* 153 157
+ 985 986
+ 987 1
= 988 158
imp 989 74
all 990
imp 991 74
= 242 987
imp 993 74
all 994
imp 995 74
* 177 180
+ 997 181
* 153 180
+ 998 999
= 257 1000
imp 1001 74
all 1002
imp 1003 74
+ 1000 1
= 1005 5
imp 1006 74
all 1007
imp 1008 74
imp 1009 261
imp 1004 1010
+ 207 210
+ 1012 151
+ 1013 1
= 1014 17
imp 1015 74
all 1016
imp 1017 74
= 1014 5
imp 1019 74
all 1020
imp 1021 74
imp 83 1022
imp 1018 1023
all 1024
* 229 204
+ 1026 232
* 153 204
+ 1027 1028
spec 100 265 236
spec 1025 1029 1030
spec 1011 228 1031
+ 151 1
= 1033 986
imp 1034 74
all 1035
imp 1036 74
+ 240 1
= 1038 985
imp 1039 74
all 1040
imp 1041 74
+ 251 1
= 1043 998
imp 1044 74
all 1045
imp 1046 74
= 1033 5
imp 1048 74
all 1049
imp 1050 74
+ 998 5
= 257 1052
imp 1053 74
all 1054
imp 1055 74
imp 1051 1056
imp 1047 1057
+ 1012 1
* 206 209
+ 1060 210
= 1059 1061
imp 1062 74
all 1063
imp 1064 74
+ 1012 17
+ 1066 1
+ 1061 5
= 1067 1068
imp 1069 74
all 1070
imp 1071 74
imp 83 1072
imp 1065 1073
all 1074
v n5
* 151 1076
* 1077 102
+ 1077 39
* 102 102
* 1079 1080
+ 1078 1081
+ 1082 1
= 1083 87
imp 1084 74
all 1085
imp 1086 74
+ 1082 17
+ 1088 1
= 1089 110
imp 1090 74
all 1091
imp 1092 74
imp 83 1093
imp 1087 1094
all 1095
all 1096
spec 119 264 236
spec 1097 1027 1098
spec 1075 151 1099
spec 1058 1028 1100
+ 168 1
= 1102 168
imp 1103 74
all 1104
imp 1105 74
+ 166 1
= 1107 984
imp 1108 74
all 1109
imp 1110 74
+ 178 1
= 1112 997
imp 1113 74
all 1114
imp 1115 74
+ 181 1
= 1117 5
imp 1118 74
all 1119
imp 1120 74
+ 997 5
= 1043 1122
imp 1123 74
all 1124
imp 1125 74
imp 1121 1126
imp 1116 1127
+ 207 1
= 1129 1060
imp 1130 74
all 1131
imp 1132 74
+ 207 17
+ 1134 1
+ 1060 5
= 1135 1136
imp 1137 74
all 1138
imp 1139 74
imp 83 1140
imp 1133 1141
all 1142
+ 1078 1
= 1144 87
imp 1145 74
all 1146
imp 1147 74
+ 1078 17
+ 1149 1
= 1150 110
imp 1151 74
all 1152
imp 1153 74
imp 83 1154
imp 1148 1155
all 1156
all 1157
spec 119 230 236
spec 1158 1026 1159
spec 1143 232 1160
spec 1128 232 1161
= 8 157
imp 1163 74
all 1164
imp 1165 74
+ 165 1
= 1167 165
imp 1168 74
all 1169
imp 1170 74
+ 177 1
= 1172 177
imp 1173 74
all 1174
imp 1175 74
* 177 5
= 1112 1177
imp 1178 74
all 1179
imp 1180 74
imp 83 1181
imp 1176 1182
+ 206 1
= 1184 206
imp 1185 74
all 1186
imp 1187 74
* 206 17
+ 1189 1
* 206 5
= 1190 1191
imp 1192 74
all 1193
imp 1194 74
imp 83 1195
imp 1188 1196
all 1197
+ 1077 1
= 1199 87
imp 1200 74
all 1201
imp 1202 74
* 1077 17
+ 1204 1
= 1205 123
imp 1206 74
all 1207
imp 1208 74
imp 83 1209
imp 1203 1210
all 1211
all 1212
spec 132 229 236
spec 1213 229 1214
spec 1198 1 1215
spec 1183 204 1216
spec 77 229 236
mp 1171 1217 1218
+ 753 1
= 1220 157
imp 1221 74
all 1222
imp 1223 74
= 8 753
imp 1225 74
all 1226
imp 1227 74
= 25 755
imp 1229 74
all 1230
imp 1231 74
+ 755 1
= 1233 5
imp 1234 74
all 1235
imp 1236 74
imp 1237 83
imp 1232 1238
spec 100 1 236
spec 99 40 1240
spec 1239 204 1241
= 1 40
spec 85 1 236
spec 84 40 1244
= 1 753
spec 41 1 236
refl 40
law 1248
subst 1246 40 1 1247 1249
mp 1243 1245 1250
mp 1228 1242 1251
= 305 157
imp 1253 74
all 1254
imp 1255 74
= 1233 180
imp 1257 74
all 1258
imp 1259 74
= 309 5
imp 1261 74
all 1262
imp 1263 74
imp 1264 1237
imp 1260 1265
* 39 87
+ 1267 1
= 1268 17
imp 1269 74
all 1270
imp 1271 74
= 1268 5
imp 1273 74
all 1274
imp 1275 74
imp 83 1276
imp 1272 1277
all 1278
spec 100 40 236
spec 1279 204 1280
spec 1266 204 1281
= 1233 54
imp 1283 74
all 1284
imp 1285 74
imp 83 1286
imp 138 1287
= 134 87
imp 1289 74
all 1290
imp 1291 74
= 1233 123
imp 1293 74
all 1294
imp 1295 74
imp 83 1296
imp 1292 1297
all 1298
all 1299
spec 132 39 236
spec 1300 1 1301
spec 1299 1 1302
spec 1288 1 1303
+ 156 1
= 1305 5
imp 1306 74
all 1307
imp 1308 74
= 134 156
imp 1310 74
all 1311
imp 1312 74
= 134 187
imp 1314 74
all 1315
imp 1316 74
+ 187 1
= 1318 5
imp 1319 74
all 1320
imp 1321 74
imp 1322 142
imp 1317 1323
imp 83 142
imp 138 1325
all 1326
spec 100 39 236
spec 1327 227 1328
spec 1324 1 1329
= 134 39
imp 1331 74
all 1332
imp 1333 74
imp 142 142
imp 1334 1335
spec 1327 39 1328
spec 1336 227 1337
= 39 39
= 39 1
imp 1340 142
spec 85 39 236
spec 1341 39 1342
refl 39
law 1344
mp 1339 1343 1345
mp 1334 1338 1346
+ 154 153
+ 39 1348
+ 1349 1
= 1350 156
imp 1351 74
all 1352
imp 1353 74
= 134 1349
imp 1355 74
all 1356
imp 1357 74
+ 186 153
+ 39 1359
= 134 1360
imp 1361 74
all 1362
imp 1363 74
+ 1360 1
= 1365 5
imp 1366 74
all 1367
imp 1368 74
imp 1369 142
imp 1364 1370
+ 226 153
+ 39 1372
spec 1327 1373 1328
spec 1371 227 1374
= 1373 1373
spec 1356 1372 236
refl 1373
law 1378
mp 1376 1377 1379
intro 1380
mp 1358 1375 1381
= 1373 227
= 1349 1
imp 1384 1369
spec 85 1373 236
spec 1385 227 1386
+ 5 602
+ 5 1388
+ 39 1389
+ 39 1390
+ 39 1391
+ 39 1392
+ 39 1393
= 1 156
= 156 1
+ 39 282
+ 39 1397
+ 39 1398
+ 1389 1399
+ 17 605
+ 17 1401
+ 1402 1399
= 1403 1
+ 39 1388
+ 39 1405
+ 39 1406
+ 39 1407
+ 39 1408
+ 5 1409
+ 39 1401
+ 39 1411
+ 39 1412
+ 39 1413
+ 39 1414
+ 17 1415
= 1416 1
+ 5 1408
+ 39 1418
+ 17 1414
+ 39 1420
= 1421 134
= 1420 1
+ 5 1407
+ 39 1424
+ 17 1413
+ 39 1426
= 1427 134
= 1426 1
+ 5 1406
+ 39 1430
+ 17 1412
+ 39 1432
= 1433 134
= 1432 1
+ 5 1405
+ 39 1436
+ 17 1411
+ 39 1438
= 1439 134
spec 716 1388 722
refl 1437
law 1442
subst 1440 1436 1390 1441 1443
spec 716 1405 722
subst 1435 1437 1391 1444 1445
refl 1431
law 1447
subst 1434 1430 1391 1446 1448
spec 716 1406 722
subst 1429 1431 1392 1449 1450
refl 1425
law 1452
subst 1428 1424 1392 1451 1453
spec 716 1407 722
subst 1423 1425 1393 1454 1455
refl 1419
law 1457
subst 1422 1418 1393 1456 1458
spec 716 1408 722
subst 1417 1419 1394 1459 1460
+ 1388 1399
+ 5 1462
+ 1401 1399
+ 17 1464
= 1465 25
= 1464 1
+ 39 603
+ 39 1468
+ 39 1469
+ 39 1470
+ 5 1471
+ 39 606
+ 39 1473
+ 39 1474
+ 39 1475
+ 17 1476
= 1477 1
+ 5 1470
+ 39 1479
+ 17 1475
+ 39 1481
= 1482 134
= 1481 1
+ 5 1469
+ 39 1485
+ 17 1474
+ 39 1487
= 1488 134
= 1487 1
+ 5 1468
+ 39 1491
+ 17 1473
+ 39 1493
= 1494 134
= 1493 1
+ 5 603
+ 39 1497
+ 17 606
+ 39 1499
= 1500 134
spec 716 602 722
refl 1498
law 1503
subst 1501 1497 1405 1502 1504
spec 716 603 722
subst 1496 1498 1406 1505 1506
refl 1492
law 1508
subst 1495 1491 1406 1507 1509
spec 716 1468 722
subst 1490 1492 1407 1510 1511
refl 1486
law 1513
subst 1489 1485 1407 1512 1514
spec 716 1469 722
subst 1484 1486 1408 1515 1516
refl 1480
law 1518
subst 1483 1479 1408 1517 1519
spec 716 1470 722
subst 1478 1480 1409 1520 1521
+ 602 1399
+ 5 1523
+ 605 1399
+ 17 1525
= 1526 25
= 1525 1
+ 39 698
+ 39 1529
+ 39 1530
+ 39 1531
+ 5 1532
+ 39 17
+ 39 1534
+ 39 1535
+ 39 1536
+ 39 1537
+ 17 1538
= 1539 1
+ 5 1531
+ 39 1541
+ 17 1537
+ 39 1543
= 1544 134
= 1543 1
+ 5 1530
+ 39 1547
+ 17 1536
+ 39 1549
= 1550 134
= 1549 1
+ 5 1529
+ 39 1553
+ 17 1535
+ 39 1555
= 1556 134
= 1555 1
+ 39 713
+ 17 1534
+ 39 1560
= 1561 134
refl 1559
law 1563
subst 1562 713 603 723 1564
spec 716 698 722
subst 1558 1559 1468 1565 1566
refl 1554
law 1568
subst 1557 1553 1468 1567 1569
spec 716 1529 722
subst 1552 1554 1469 1570 1571
refl 1548
law 1573
subst 1551 1547 1469 1572 1574
spec 716 1530 722
subst 1546 1548 1470 1575 1576
refl 1542
law 1578
subst 1545 1541 1470 1577 1579
spec 716 1531 722
subst 1540 1542 1471 1580 1581
+ 5 1399
+ 5 1583
+ 17 1399
+ 17 1585
= 1586 25
= 1585 1
+ 5 1398
+ 39 1589
+ 17 1398
+ 39 1591
= 1592 134
= 1591 1
+ 5 1397
+ 39 1595
+ 17 1397
+ 39 1597
= 1598 134
= 1597 1
+ 5 282
+ 39 1601
+ 17 282
+ 39 1603
= 1604 134
= 1603 1
+ 39 724
+ 39 726
= 1608 134
refl 1607
law 1610
subst 1609 724 698 732 1611
spec 716 39 722
subst 1606 1607 1529 1612 1613
refl 1602
law 1615
subst 1605 1601 1529 1614 1616
spec 716 282 722
subst 1600 1602 1530 1617 1618
refl 1596
law 1620
subst 1599 1595 1530 1619 1621
spec 716 1397 722
subst 1594 1596 1531 1622 1623
refl 1590
law 1625
subst 1593 1589 1531 1624 1626
spec 716 1398 722
subst 1588 1590 1532 1627 1628
refl 1584
law 1630
subst 1587 1583 1532 1629 1631
spec 738 1399 743
subst 1528 1584 1533 1632 1633
subst 1528 1533 1471 1582 1634
refl 1524
law 1636
subst 1527 1523 1471 1635 1637
+ 1401 1
+ 17 736
= 1639 1640
spec 741 602 742
spec 1641 1399 1642
subst 1467 1524 1472 1638 1643
subst 1467 1472 1409 1522 1644
refl 1463
law 1646
subst 1466 1462 1409 1645 1647
+ 1402 1
+ 17 1639
= 1649 1650
spec 741 1388 742
spec 1651 1399 1652
subst 1404 1463 1410 1648 1653
subst 1404 1410 1394 1461 1654
+ 1389 155
+ 1402 155
= 1657 1649
= 155 1
+ 1398 39
= 1660 1
+ 1397 39
+ 39 1662
= 1663 134
= 1662 1
+ 282 39
+ 39 1666
= 1667 134
+ 282 1
+ 39 134
= 1669 1670
spec 896 39 897
spec 1671 39 1672
refl 1667
law 1674
subst 1668 1666 1397 1673 1675
+ 1397 1
+ 39 1669
= 1677 1678
spec 896 282 897
spec 1679 39 1680
subst 1665 1667 1398 1676 1681
refl 1663
law 1683
subst 1664 1662 1398 1682 1684
+ 1398 1
+ 39 1677
= 1686 1687
spec 896 1397 897
spec 1688 39 1689
subst 1661 1663 1399 1685 1690
s 1398
= 1 1660
+ 1398 0
s 1694
= 1695 499
add0 1398
law 1697
refl 1695
law 1699
subst 1696 1694 1398 1698 1700
addS 1398 0
law 1702
subst 1661 1695 1692 1701 1703
refl 1660
law 1705
subst 1693 1660 1692 1704 1706
= 155 499
= 153 1
s 1397
= 1 1662
+ 1397 0
s 1712
= 1713 499
add0 1397
law 1715
refl 1713
law 1717
subst 1714 1712 1397 1716 1718
addS 1397 0
law 1720
subst 1665 1713 1710 1719 1721
refl 1662
law 1723
subst 1711 1662 1710 1722 1724
= 153 499
= 152 1
s 282
= 1 1666
= 1666 1
+ 282 0
s 1731
= 1732 499
add0 282
law 1734
refl 1732
law 1736
subst 1733 1731 282 1735 1737
addS 282 0
law 1739
subst 1730 1732 1728 1738 1740
refl 1666
law 1742
subst 1729 1666 1728 1741 1743
= 152 499
refl 152
law 1746
subst 1745 151 282 511 1747
subst 1727 1728 1666 1744 1748
subst 1727 1666 1397 1673 1749
refl 153
law 1751
subst 1726 152 1397 1750 1752
subst 1709 1710 1662 1725 1753
subst 1709 1662 1398 1682 1754
refl 155
law 1756
subst 1708 153 1398 1755 1757
subst 1659 1692 1660 1707 1758
subst 1659 1660 1399 1691 1759
refl 1656
law 1761
subst 1658 155 1399 1760 1762
+ 1 155
= 156 1764
= 154 1
* 1398 5
* 1398 17
= 1768 1
* 1397 5
+ 753 1770
* 1397 17
+ 755 1772
= 1773 1
+ 5 1770
+ 17 1772
= 1776 25
= 1772 1
+ 753 750
+ 755 751
= 1780 1
+ 5 750
+ 17 751
= 1783 25
refl 1782
law 1785
subst 1784 750 602 776 1786
+ 1 751
= 1780 1788
refl 1779
law 1790
subst 1789 753 5 761 1791
subst 1781 1782 1388 1787 1792
* 1397 1
+ 40 771
= 1794 1795
spec 702 282 703
spec 1796 5 1797
subst 1778 1779 1388 1793 1798
refl 1775
law 1800
subst 1777 1770 1388 1799 1801
+ 1 1772
= 1773 1803
refl 1771
law 1805
subst 1804 753 5 761 1806
subst 1774 1775 1389 1802 1807
* 1398 1
+ 40 1794
= 1809 1810
spec 702 1397 703
spec 1811 5 1812
subst 1769 1771 1389 1808 1813
= 154 632
refl 226
law 1816
subst 1815 153 1398 1755 1817
subst 1766 1767 1389 1814 1818
refl 227
law 1820
subst 1765 226 1389 1819 1821
subst 1396 1656 1400 1763 1822
subst 1396 1400 1394 1655 1823
subst 1395 227 1394 1824 1821
= 1349 134
= 1348 1
+ 1389 1398
+ 1402 1398
= 1829 1
+ 1388 1398
+ 5 1831
+ 1401 1398
+ 17 1833
= 1834 25
= 1833 1
+ 602 1398
+ 5 1837
+ 605 1398
+ 17 1839
= 1840 25
= 1839 1
+ 5 1589
+ 17 1591
= 1844 25
refl 1843
law 1846
subst 1845 1589 1531 1624 1847
spec 738 1398 743
subst 1842 1843 1541 1848 1849
subst 1842 1541 1470 1577 1850
refl 1838
law 1852
subst 1841 1837 1470 1851 1853
spec 1641 1398 1642
subst 1836 1838 1479 1854 1855
subst 1836 1479 1408 1517 1856
refl 1832
law 1858
subst 1835 1831 1408 1857 1859
spec 1651 1398 1652
subst 1830 1832 1418 1860 1861
subst 1830 1418 1393 1456 1862
+ 1389 153
+ 1402 153
= 1865 1649
refl 1864
law 1867
subst 1866 153 1398 1755 1868
+ 1 153
= 1348 1870
refl 1372
law 1872
subst 1871 226 1389 1819 1873
subst 1827 1864 1828 1869 1874
subst 1827 1828 1393 1863 1875
subst 1826 1372 1393 1876 1379
subst 1384 1394 227 1825 1877
mp 1383 1387 1878
mp 1354 1382 1879
mp 1313 1347 1880
mp 1313 1330 1881
mp 1309 1882 236
mp 142 1304 1883
spec 77 1 236
mp 77 1884 1885
mp 1224 1282 1886
= 204 204
= 157 1
imp 1889 1264
spec 85 204 236
spec 1890 204 1891
refl 204
law 1893
mp 1888 1892 1894
mp 1256 1887 1895
mp 1224 1252 1896
mp 1166 1219 1897
mp 1111 1162 1898
spec 77 232 236
mp 1106 1899 1900
mp 1042 1101 1901
* 151 157
+ 1903 1
= 1904 986
imp 1905 74
all 1906
imp 1907 74
= 1033 1903
imp 1909 74
all 1910
imp 1911 74
* 151 180
= 1033 1913
imp 1914 74
all 1915
imp 1916 74
+ 1913 1
= 1918 5
imp 1919 74
all 1920
imp 1921 74
imp 1922 1051
imp 1917 1923
= 1033 17
imp 1925 74
all 1926
imp 1927 74
imp 83 1051
imp 1928 1929
all 1930
* 151 204
spec 100 151 236
spec 1931 1932 1933
spec 1924 1028 1934
* 151 39
+ 1936 1
= 1937 1903
imp 1938 74
all 1939
imp 1940 74
= 1033 1936
imp 1942 74
all 1943
imp 1944 74
= 1937 5
imp 1946 74
all 1947
imp 1948 74
imp 1949 1051
imp 1945 1950
spec 1931 1936 1933
spec 1951 1932 1952
= 151 1936
= 151 1
imp 1955 1051
spec 85 151 236
spec 1956 1936 1957
= 1 1936
= 1936 1
* 282 39
= 1961 1
* 39 39
+ 1963 1963
= 1964 1
+ 39 1963
= 1966 134
spec 41 39 236
refl 1966
law 1969
subst 1967 1963 39 1968 1970
+ 1 1963
= 1964 1972
refl 1964
law 1974
subst 1973 1963 39 1968 1975
subst 1965 1966 282 1971 1976
spec 773 39 774
subst 1962 1964 282 1977 1978
* 1 39
= 1936 1980
refl 1936
law 1982
subst 1981 151 282 511 1983
subst 1960 1961 282 1979 1984
subst 1959 1936 282 1985 1983
subst 1955 282 1936 1986 511
mp 1954 1958 1987
mp 1945 1953 1988
= 1904 1903
imp 1990 74
all 1991
imp 1992 74
= 1937 1913
imp 1994 74
all 1995
imp 1996 74
imp 1922 1949
imp 1997 1998
= 1937 17
imp 2000 74
all 2001
imp 2002 74
imp 83 1949
imp 2003 2004
all 2005
spec 100 1936 236
spec 2006 1932 2007
spec 1999 1932 2008
= 134 157
imp 2010 74
all 2011
imp 2012 74
= 1033 151
imp 2014 74
all 2015
imp 2016 74
= 1937 229
imp 2018 74
all 2019
imp 2020 74
imp 142 2021
imp 2017 2022
= 1167 229
imp 2024 74
all 2025
imp 2026 74
imp 83 2027
imp 2017 2028
all 2029
= 1033 87
imp 2031 74
all 2032
imp 2033 74
= 1167 123
imp 2035 74
all 2036
imp 2037 74
imp 83 2038
imp 2034 2039
all 2040
all 2041
spec 132 151 236
spec 2042 151 2043
spec 2030 39 2044
spec 2023 204 2045
spec 77 151 236
mp 2017 2046 2047
spec 149 1 236
spec 148 1 2049
mp 142 2050 1883
mp 142 2051 1883
mp 2013 2048 2052
mp 1941 2009 2053
= 1932 1932
= 1903 1
imp 2056 1922
spec 85 1932 236
spec 2057 1932 2058
refl 1932
law 2060
mp 2055 2059 2061
mp 1993 2054 2062
mp 1941 1989 2063
mp 1912 1935 2064
= 1033 153
imp 2066 74
all 2067
imp 2068 74
= 1918 226
imp 2070 74
all 2071
imp 2072 74
imp 1264 2073
imp 2069 2074
= 1167 226
imp 2076 74
all 2077
imp 2078 74
imp 83 2079
imp 2069 2080
all 2081
spec 2042 153 2043
spec 2082 204 2083
spec 2075 204 2084
+ 151 151
= 2086 153
spec 2067 151 236
= 2086 1
= 1 153
subst 2090 153 1398 1755 1752
+ 282 282
spec 1671 282 1672
+ 282 151
= 2094 1669
refl 2094
law 2096
subst 2095 151 282 511 2097
= 2086 515
refl 2086
law 2100
subst 2099 151 282 511 2101
subst 2089 2094 2092 2098 2102
subst 2089 2092 1398 2093 2103
subst 2089 1398 153 2091 2104
mp 2087 2088 2105
intro 2106
mp 2069 2085 2107
spec 77 204 236
mp 1256 2108 2109
mp 1908 2065 2110
mp 1037 1902 2111
mp 996 1032 2112
= 1029 228
= 987 1
imp 2115 1009
spec 85 1029 236
spec 2116 228 2117
+ 273 518
+ 273 2119
+ 204 2120
+ 204 2121
+ 204 2122
+ 204 2123
+ 204 2124
= 1 158
= 158 1
* 1394 204
+ 39 1402
+ 39 2129
+ 39 2130
+ 39 2131
+ 39 2132
* 2133 157
= 2134 1
* 1393 204
+ 609 2136
* 2132 157
+ 612 2138
= 2139 1
+ 204 2136
+ 157 2138
= 2142 305
= 2138 1
* 1392 204
+ 609 2145
* 2131 157
+ 612 2147
= 2148 1
+ 204 2145
+ 157 2147
= 2151 305
= 2147 1
* 1391 204
+ 609 2154
* 2130 157
+ 612 2156
= 2157 1
+ 204 2154
+ 157 2156
= 2160 305
= 2156 1
* 1390 204
+ 609 2163
* 2129 157
+ 612 2165
= 2166 1
+ 204 2163
+ 157 2165
= 2169 305
= 2165 1
* 1389 204
+ 609 2172
* 1402 157
+ 612 2174
= 2175 1
+ 204 2172
+ 157 2174
= 2178 305
= 2174 1
* 1388 204
+ 620 2181
* 1401 157
+ 622 2183
= 2184 1
+ 273 2181
+ 285 2183
= 2187 340
= 2183 1
+ 620 610
+ 622 613
= 2191 1
+ 273 610
+ 285 613
= 2194 340
refl 2193
law 2196
subst 2195 610 518 684 2197
= 2191 688
refl 2190
law 2200
subst 2199 620 273 663 2201
subst 2192 2193 2119 2198 2202
* 1401 1
+ 55 673
= 2204 2205
spec 680 602 681
spec 2206 204 2207
subst 2189 2190 2119 2203 2208
refl 2186
law 2210
subst 2188 2181 2119 2209 2211
+ 1 2183
= 2184 2213
refl 2182
law 2215
subst 2214 620 273 663 2216
subst 2185 2186 2120 2212 2217
* 1402 1
+ 55 2204
= 2219 2220
spec 680 1388 681
spec 2221 204 2222
subst 2180 2182 2120 2218 2223
refl 2177
law 2225
subst 2179 2172 2120 2224 2226
+ 1 2174
= 2175 2228
refl 2173
law 2230
subst 2229 609 204 690 2231
subst 2176 2177 2121 2227 2232
* 2129 1
+ 40 2219
= 2234 2235
spec 702 1389 703
spec 2236 204 2237
subst 2171 2173 2121 2233 2238
refl 2168
law 2240
subst 2170 2163 2121 2239 2241
+ 1 2165
= 2166 2243
refl 2164
law 2245
subst 2244 609 204 690 2246
subst 2167 2168 2122 2242 2247
* 2130 1
+ 40 2234
= 2249 2250
spec 702 1390 703
spec 2251 204 2252
subst 2162 2164 2122 2248 2253
refl 2159
law 2255
subst 2161 2154 2122 2254 2256
+ 1 2156
= 2157 2258
refl 2155
law 2260
subst 2259 609 204 690 2261
subst 2158 2159 2123 2257 2262
* 2131 1
+ 40 2249
= 2264 2265
spec 702 1391 703
spec 2266 204 2267
subst 2153 2155 2123 2263 2268
refl 2150
law 2270
subst 2152 2145 2123 2269 2271
+ 1 2147
= 2148 2273
refl 2146
law 2275
subst 2274 609 204 690 2276
subst 2149 2150 2124 2272 2277
* 2132 1
+ 40 2264
= 2279 2280
spec 702 1392 703
spec 2281 204 2282
subst 2144 2146 2124 2278 2283
refl 2141
law 2285
subst 2143 2136 2124 2284 2286
+ 1 2138
= 2139 2288
refl 2137
law 2290
subst 2289 609 204 690 2291
subst 2140 2141 2125 2287 2292
* 2133 1
+ 40 2279
= 2294 2295
spec 702 1393 703
spec 2296 204 2297
subst 2135 2137 2125 2293 2298
= 158 707
refl 228
law 2301
subst 2300 227 1394 1824 2302
subst 2127 2128 2125 2299 2303
subst 2126 228 2125 2304 2302
+ 204 204
+ 204 2306
+ 204 2307
+ 2121 2308
+ 285 521
+ 285 2310
+ 157 2311
+ 157 157
+ 157 2313
+ 157 2314
+ 2312 2315
= 2316 1
+ 2120 2308
+ 204 2318
+ 2311 2315
+ 157 2320
= 2321 305
= 2320 1
+ 204 2119
+ 204 2324
+ 204 2325
+ 204 2326
+ 273 2327
+ 157 2310
+ 157 2329
+ 157 2330
+ 157 2331
+ 285 2332
= 2333 1
+ 273 2326
+ 204 2335
+ 285 2331
+ 157 2337
= 2338 305
= 2337 1
+ 273 2325
+ 204 2341
+ 285 2330
+ 157 2343
= 2344 305
= 2343 1
+ 273 2324
+ 204 2347
+ 285 2329
+ 157 2349
= 2350 305
+ 285 305
+ 157 340
= 2352 2353
spec 349 204 350
spec 2354 2119 2355
refl 2348
law 2357
subst 2351 2347 2121 2356 2358
spec 2354 2324 2355
subst 2346 2348 2122 2359 2360
refl 2342
law 2362
subst 2345 2341 2122 2361 2363
spec 2354 2325 2355
subst 2340 2342 2123 2364 2365
refl 2336
law 2367
subst 2339 2335 2123 2366 2368
spec 2354 2326 2355
subst 2334 2336 2124 2369 2370
+ 2119 2308
+ 273 2372
+ 2310 2315
+ 285 2374
= 2375 340
= 2374 1
+ 204 519
+ 204 2378
+ 204 2379
+ 273 2380
+ 157 522
+ 157 2382
+ 157 2383
+ 285 2384
= 2385 1
+ 273 2379
+ 204 2387
+ 285 2383
+ 157 2389
= 2390 305
= 2389 1
+ 273 2378
+ 204 2393
+ 285 2382
+ 157 2395
= 2396 305
= 2395 1
+ 273 519
+ 204 2399
+ 285 522
+ 157 2401
= 2402 305
spec 2354 518 2355
refl 2400
law 2405
subst 2403 2399 2324 2404 2406
spec 2354 519 2355
subst 2398 2400 2325 2407 2408
refl 2394
law 2410
subst 2397 2393 2325 2409 2411
spec 2354 2378 2355
subst 2392 2394 2326 2412 2413
refl 2388
law 2415
subst 2391 2387 2326 2414 2416
spec 2354 2379 2355
subst 2386 2388 2327 2417 2418
+ 518 2308
+ 273 2420
+ 521 2315
+ 285 2422
= 2423 340
= 2422 1
+ 204 273
+ 204 2426
+ 204 2427
+ 204 2428
+ 273 2429
+ 157 285
+ 157 2431
+ 157 2432
+ 157 2433
+ 285 2434
= 2435 1
+ 273 2428
+ 204 2437
+ 285 2433
+ 157 2439
= 2440 305
= 2439 1
+ 273 2427
+ 204 2443
+ 285 2432
+ 157 2445
= 2446 305
= 2445 1
+ 273 2426
+ 204 2449
+ 285 2431
+ 157 2451
= 2452 305
spec 2354 273 2355
refl 2450
law 2455
subst 2453 2449 519 2454 2456
spec 2354 2426 2355
subst 2448 2450 2378 2457 2458
refl 2444
law 2460
subst 2447 2443 2378 2459 2461
spec 2354 2427 2355
subst 2442 2444 2379 2462 2463
refl 2438
law 2465
subst 2441 2437 2379 2464 2466
spec 2354 2428 2355
subst 2436 2438 2380 2467 2468
+ 273 2308
+ 273 2470
+ 285 2315
+ 285 2472
= 2473 340
= 2472 1
+ 273 2307
+ 204 2476
+ 285 2314
+ 157 2478
= 2479 305
= 2478 1
+ 273 2306
+ 204 2482
+ 285 2313
+ 157 2484
= 2485 305
= 2484 1
+ 273 204
+ 204 2488
+ 285 157
+ 157 2490
= 2491 305
+ 1 285
= 340 2493
spec 15 273 236
spec 2494 204 2495
refl 2489
law 2497
subst 2492 2488 2426 2496 2498
spec 2354 204 2355
subst 2487 2489 2427 2499 2500
refl 2483
law 2502
subst 2486 2482 2427 2501 2503
spec 2354 2306 2355
subst 2481 2483 2428 2504 2505
refl 2477
law 2507
subst 2480 2476 2428 2506 2508
spec 2354 2307 2355
subst 2475 2477 2429 2509 2510
refl 2471
law 2512
subst 2474 2470 2429 2511 2513
+ 521 1
+ 285 340
= 2515 2516
spec 461 273 462
spec 2517 2308 2518
subst 2425 2471 2430 2514 2519
subst 2425 2430 2380 2469 2520
refl 2421
law 2522
subst 2424 2420 2380 2521 2523
+ 2310 1
+ 285 2515
= 2525 2526
spec 461 518 462
spec 2527 2308 2528
subst 2377 2421 2381 2524 2529
subst 2377 2381 2327 2419 2530
refl 2373
law 2532
subst 2376 2372 2327 2531 2533
+ 2311 1
+ 285 2525
= 2535 2536
spec 461 2119 462
spec 2537 2308 2538
subst 2323 2373 2328 2534 2539
subst 2323 2328 2124 2371 2540
refl 2319
law 2542
subst 2322 2318 2124 2541 2543
+ 2312 1
+ 157 2535
= 2545 2546
spec 486 2120 487
spec 2547 2308 2548
subst 2317 2319 2125 2544 2549
+ 2121 1028
+ 2312 986
= 2552 2545
= 986 1
* 1398 204
* 1398 157
= 2556 1
* 1397 204
+ 609 2558
* 1397 157
+ 612 2560
= 2561 1
+ 204 2558
+ 157 2560
= 2564 305
= 2560 1
* 282 204
+ 609 2567
* 282 157
+ 612 2569
= 2570 1
+ 204 2567
+ 157 2569
= 2573 305
= 2569 1
+ 609 609
+ 612 612
= 2577 1
+ 204 609
+ 157 612
= 2580 305
refl 2579
law 2582
subst 2581 609 204 690 2583
+ 1 612
= 2577 2585
refl 2576
law 2587
subst 2586 609 204 690 2588
subst 2578 2579 2306 2584 2589
spec 773 204 774
subst 2575 2576 2306 2590 2591
refl 2572
law 2593
subst 2574 2567 2306 2592 2594
+ 1 2569
= 2570 2596
refl 2568
law 2598
subst 2597 609 204 690 2599
subst 2571 2572 2307 2595 2600
spec 1796 204 1797
subst 2566 2568 2307 2601 2602
refl 2563
law 2604
subst 2565 2558 2307 2603 2605
+ 1 2560
= 2561 2607
refl 2559
law 2609
subst 2608 609 204 690 2610
subst 2562 2563 2308 2606 2611
spec 1811 204 1812
subst 2557 2559 2308 2612 2613
= 986 707
refl 1028
law 2616
subst 2615 153 1398 1755 2617
subst 2554 2555 2308 2614 2618
refl 2551
law 2620
subst 2553 1028 2308 2619 2621
+ 1 986
= 987 2623
= 985 1
+ 518 519
+ 521 522
= 2627 1
+ 273 2399
+ 285 2401
= 2630 340
refl 2629
law 2632
subst 2631 2399 2324 2404 2633
spec 2517 519 2518
subst 2628 2629 2347 2634 2635
subst 2628 2347 2121 2356 2636
+ 518 232
+ 521 168
= 2639 2515
refl 2638
law 2641
subst 2640 232 519 789 2642
= 985 793
= 984 1
= 984 707
refl 1026
law 2647
subst 2646 229 602 781 2648
subst 2645 610 518 684 2649
refl 1027
law 2651
subst 2644 1026 518 2650 2652
subst 2625 2638 2626 2643 2653
subst 2625 2626 2121 2637 2654
refl 1029
law 2656
subst 2624 1027 2121 2655 2657
subst 2115 2551 2309 2622 2658
subst 2115 2309 2125 2550 2659
subst 2115 2125 228 2305 2660
mp 2114 2118 2661
mp 992 2113 2662
mp 246 983 2663
mp 176 239 2664
= 159 158
imp 2666 74
all 2667
imp 2668 74
= 193 188
imp 2670 74
all 2671
imp 2672 74
imp 197 197
imp 2673 2674
* 153 102
+ 2676 155
* 2677 209
+ 2678 1
= 2679 17
imp 2680 74
all 2681
imp 2682 74
= 2679 5
imp 2684 74
all 2685
imp 2686 74
imp 83 2687
imp 2683 2688
all 2689
spec 100 228 236
spec 2690 228 2691
spec 2675 205 2692
= 228 228
imp 2127 197
spec 85 228 236
spec 2695 228 2696
mp 2694 2697 2302
mp 2669 2693 2698
* 5 157
+ 2700 1
= 2701 160
imp 2702 74
all 2703
imp 2704 74
= 159 2700
imp 2706 74
all 2707
imp 2708 74
* 17 180
= 193 2710
imp 2711 74
all 2712
imp 2713 74
+ 2710 1
= 2715 5
imp 2716 74
all 2717
imp 2718 74
imp 2719 197
imp 2714 2720
* 1 204
spec 2690 2722 2691
spec 2721 205 2723
= 1318 17
imp 2725 74
all 2726
imp 2727 74
= 193 54
imp 2729 74
all 2730
imp 2731 74
imp 1264 2732
imp 2728 2733
+ 2677 1
= 2735 87
imp 2736 74
all 2737
imp 2738 74
* 2677 17
+ 2740 1
= 2741 123
imp 2742 74
all 2743
imp 2744 74
imp 83 2745
imp 2739 2746
all 2747
* 153 1076
+ 2749 155
+ 2750 1
= 2751 87
imp 2752 74
all 2753
imp 2754 74
* 2750 17
+ 2756 1
= 2757 123
imp 2758 74
all 2759
imp 2760 74
imp 83 2761
imp 2755 2762
all 2763
all 2764
spec 132 227 236
spec 2765 1 2766
spec 2748 204 2767
spec 2734 204 2768
mp 1309 2769 236
mp 1256 2770 2109
mp 2709 2724 2771
= 2722 205
= 2700 1
imp 2774 2719
spec 85 2722 236
spec 2775 205 2776
= 1 160
* 157 1
* 5 44
= 2779 2780
spec 70 1 643
spec 2781 1 2782
refl 205
law 2784
subst 2778 205 2722 2783 2785
mp 2773 2777 2786
mp 2705 2772 2787
mp 164 2699 2788
mp 164 2665 2789
intro 2790
gen 2791
gen 2792
intro 2793
+ 1963 1
= 2795 54
imp 2796 74
all 2797
imp 2798 74
= 134 1963
imp 2800 74
all 2801
imp 2802 74
= 2795 5
imp 2804 74
all 2805
imp 2806 74
imp 2807 142
imp 2803 2808
spec 1327 1963 1328
spec 2809 44 2810
= 39 1963
spec 1341 1963 1342
= 1 1963
refl 1963
law 2815
subst 2814 1963 39 1968 2816
mp 2812 2813 2817
mp 2803 2811 2818
= 2795 123
imp 2820 74
all 2821
imp 2822 74
imp 142 2823
imp 1292 2824
= 134 102
imp 2826 74
all 2827
imp 2828 74
* 102 5
= 1233 2830
imp 2831 74
all 2832
imp 2833 74
imp 83 2834
imp 2829 2835
all 2836
spec 1300 5 1301
spec 2837 39 2838
spec 2825 1 2839
mp 138 2840 236
mp 142 2841 236
mp 2799 2819 2842
intro 2843
intro 2844
gen 2845
gen 2846
mp 150 2794 2847
intro 2848
* 1076 87
+ 2850 1
= 2851 121
imp 2852 74
all 2853
imp 2854 74
v n6
* 2856 102
+ 2857 1
= 2858 2850
imp 2859 74
all 2860
imp 2861 74
* 5 87
* 102 1
+ 2863 2864
+ 2850 2865
= 2866 121
spec 2860 2865 236
* 17 102
+ 2869 49
+ 2857 2870
* 1 87
= 2871 2872
+ 1076 5
= 1 1076
+ 2856 17
= 1 2876
refl 2874
law 2878
subst 2877 2874 102 236 2879
refl 102
law 2881
subst 2875 102 2874 2880 2882
* 2876 5
+ 2869 2884
+ 2857 2885
* 2876 1
= 2886 2887
= 1 87
+ 102 5
= 1 2890
refl 88
law 2892
subst 2891 88 17 236 2893
refl 17
law 2895
subst 2889 17 88 2894 2896
= 2886 1
* 1 1076
* 87 1076
+ 2863 2900
+ 2899 2901
+ 49 2902
* 2874 88
* 2876 2890
= 1 2905
= 2905 1
+ 5 1076
+ 1 87
* 2908 2909
+ 17 2856
+ 5 102
* 2911 2912
= 2913 1
+ 49 2863
+ 2899 2900
+ 2915 2916
+ 284 2869
* 5 2856
* 102 2856
+ 2919 2920
+ 2918 2921
= 2922 1
+ 2863 2916
+ 49 2924
+ 2869 2921
+ 284 2926
= 2927 401
+ 2919 1
+ 2869 2929
+ 2869 1
+ 2919 2931
= 2930 2932
+ 2900 8
+ 2900 1
+ 5 2935
= 2934 2936
all 2937
spec 34 2863 236
spec 2938 2899 2939
spec 2933 2900 2940
refl 2925
law 2942
subst 2928 2924 2902 2941 2943
+ 2918 1
+ 284 2931
= 2945 2946
spec 446 2863 447
spec 2947 2916 2948
subst 2923 2925 2903 2944 2949
* 5 2909
* 1076 2909
+ 2951 2952
* 17 2912
* 2856 2912
+ 2954 2955
= 2956 1
+ 2915 2952
+ 2918 2955
= 2959 2945
= 2955 1
* 1076 1
+ 2962 2850
* 2856 5
+ 2964 2857
= 2965 1
+ 2899 2850
+ 2919 2857
= 2968 2929
* 2856 1
* 1 2856
= 2970 2971
spec 51 1076 236
spec 2972 87 2973
refl 2967
law 2975
subst 2969 2850 2900 2974 2976
+ 1 2857
= 2965 2978
spec 2972 1 2973
refl 2963
law 2981
subst 2979 2962 2899 2980 2982
subst 2966 2967 2916 2977 2983
* 2856 8
+ 2964 2970
= 2985 2986
v n7
* 2988 8
* 2988 5
* 2988 1
+ 2990 2991
= 2989 2992
all 2993
spec 59 1076 236
spec 2994 1 2995
spec 2987 87 2996
subst 2961 2963 2916 2984 2997
refl 2958
law 2999
subst 2960 2952 2916 2998 3000
+ 1 2955
= 2956 3002
= 2954 1
+ 44 2863
+ 54 2869
+ 1 2869
= 3006 3007
refl 3005
law 3009
subst 3008 44 49 635 3010
* 87 8
+ 123 677
= 3012 3013
all 3014
spec 59 5 236
spec 3015 1 3016
spec 57 87 3017
subst 3004 3005 2915 3011 3018
refl 2953
law 3020
subst 3003 2951 2915 3019 3021
subst 2957 2958 2917 3001 3022
* 2911 1
+ 55 2970
= 3024 3025
spec 680 1076 681
spec 3026 2909 3027
subst 2914 2953 2917 3023 3028
subst 2914 2917 2903 2950 3029
* 2908 88
* 2911 2890
= 3032 3024
+ 1 102
= 103 3034
spec 15 87 236
spec 3035 1 3036
refl 3031
law 3038
subst 3033 88 2909 3037 3039
* 1 2890
= 2905 3041
+ 2856 1
+ 1 2856
= 3043 3044
spec 15 1076 236
spec 3045 5 3046
refl 2904
law 3048
subst 3042 2874 2908 3047 3049
subst 2907 3031 2910 3040 3050
subst 2907 2910 2903 3030 3051
subst 2906 2904 2903 3052 3049
+ 2899 2863
+ 49 3054
+ 2900 3055
+ 2919 2869
+ 284 3057
+ 2920 3058
= 3059 1
+ 2900 3054
+ 49 3061
+ 2920 3057
+ 284 3063
= 3064 401
= 3063 1
+ 2900 2863
+ 2899 3067
+ 2920 2869
+ 2919 3069
= 3070 2929
+ 2920 1
+ 1 2920
= 3072 3073
spec 15 2900 236
spec 3074 2863 3075
refl 3068
law 3077
subst 3071 3067 2901 3076 3078
+ 2920 2929
+ 2919 3072
= 3080 3081
* 1076 2988
+ 3083 8
+ 3083 1
+ 5 3085
= 3084 3086
all 3087
spec 34 2900 236
spec 3088 2899 3089
spec 3082 2863 3090
subst 3066 3068 2902 3079 3091
refl 3062
law 3093
subst 3065 3061 2902 3092 3094
+ 2920 401
+ 284 3072
= 3096 3097
spec 3088 49 3089
spec 3098 3054 3099
subst 3060 3062 2903 3095 3100
* 2874 1
+ 2863 3102
+ 2900 3103
+ 2920 2885
= 3105 3072
= 2885 1
+ 49 2899
+ 2863 3108
+ 284 2919
+ 2869 3110
= 3111 1
+ 2863 2899
+ 49 3113
+ 2869 2919
+ 284 3115
= 3116 401
= 2931 3007
spec 15 2863 236
spec 3118 2899 3119
refl 3114
law 3121
subst 3117 3113 3054 3120 3122
+ 2869 401
= 3124 2946
spec 2938 49 2939
spec 3125 2899 3126
subst 3112 3114 3055 3123 3127
= 2885 2931
= 2884 1
* 2908 1
* 2911 5
= 3132 1
+ 44 2962
+ 54 2964
= 3135 1
+ 49 2962
+ 284 2964
= 3138 401
refl 3137
law 3140
subst 3139 2962 2899 2980 3141
+ 1 2964
= 3135 3143
refl 3134
law 3145
subst 3144 44 49 635 3146
subst 3136 3137 3108 3142 3147
spec 3026 1 3027
subst 3133 3134 3108 3148 3149
= 2884 49
refl 3102
law 3152
subst 3151 2874 2908 3047 3153
subst 3130 3131 3108 3150 3154
refl 3103
law 3156
subst 3129 3102 3108 3155 3157
subst 3107 3109 3055 3128 3158
refl 3104
law 3160
subst 3106 3103 3055 3159 3161
+ 1 2885
= 2886 3163
+ 2850 3103
refl 3165
law 3166
subst 3164 2850 2900 2974 3167
subst 2898 3104 3056 3162 3168
subst 2898 3056 2903 3101 3169
subst 2898 2903 2904 3053 3170
subst 2888 88 17 2897 3171
subst 2873 2874 102 2883 3172
mp 2867 2868 3173
intro 3174
mp 2862 236 3175
intro 3176
gen 3177
mp 91 236 3178
intro 3179
dne 3180
mp 2855 236 3181
intro 3182
gen 3183
mp 106 236 3184
intro 3185
dne 3186
intro 3187
intro 3188
gen 3189
gen 3190
gen 3191
gen 3192
mp 133 2849 3193
intro 3194
+ 1076 87
+ 3196 1
= 3197 108
imp 3198 74
all 3199
imp 3200 74
+ 2856 102
+ 3202 1
= 3203 3196
imp 3204 74
all 3205
imp 3206 74
+ 3196 8
= 3208 108
spec 3205 8 236
+ 3202 18
= 3211 2909
+ 2876 1
= 3211 3213
= 3211 1
+ 87 1076
+ 5 3216
+ 1 3217
+ 2874 88
+ 2876 2890
= 1 3220
= 3220 1
+ 2908 2909
+ 2911 2912
= 3224 1
+ 1 3216
+ 5 3226
spec 720 1 721
spec 32 3216 3228
+ 1076 2909
+ 5 3230
+ 2856 2912
+ 17 3232
= 3233 25
= 3232 1
+ 1 3196
+ 5 3202
= 3237 8
spec 3045 87 3046
refl 3236
law 3240
subst 3238 3196 3216 3239 3241
+ 2856 8
+ 5 3043
= 3243 3244
+ 2988 8
+ 2988 1
+ 5 3247
= 3246 3248
all 3249
spec 34 1076 236
spec 3250 1 3251
spec 3245 87 3252
subst 3235 3236 3226 3242 3253
refl 3231
law 3255
subst 3234 3230 3226 3254 3256
+ 2911 1
+ 17 3043
= 3258 3259
spec 741 1076 742
spec 3260 2909 3261
subst 3225 3231 3227 3257 3262
subst 3225 3227 3218 3229 3263
+ 2908 88
+ 2911 2890
= 3266 3258
refl 3265
law 3268
subst 3267 88 2909 3037 3269
+ 1 2890
= 3220 3271
refl 3219
law 3273
subst 3272 2874 2908 3047 3274
subst 3222 3265 3223 3270 3275
subst 3222 3223 3218 3264 3276
subst 3221 3219 3218 3277 3274
+ 3216 13
+ 102 2856
+ 5 17
+ 3280 3281
= 3282 1
+ 1 2908
+ 87 3284
+ 5 2911
+ 102 3286
= 3287 1
+ 87 2908
+ 1 3289
+ 102 2911
+ 5 3291
= 3292 8
+ 102 25
+ 17 103
= 3294 3295
+ 1076 8
+ 1076 1
+ 5 3298
= 3297 3299
all 3300
spec 34 87 236
spec 3301 5 3302
spec 3296 1076 3303
refl 3290
law 3305
subst 3293 3289 3217 3304 3306
+ 102 8
+ 5 103
= 3308 3309
spec 3301 1 3302
spec 3310 2908 3311
subst 3288 3290 3218 3307 3312
+ 1076 13
+ 87 3314
+ 2856 3281
+ 102 3316
= 3317 103
= 3316 1
+ 1 2874
+ 5 2876
= 3321 8
refl 3320
law 3323
subst 3322 2874 2908 3047 3324
spec 3245 5 3252
subst 3319 3320 3284 3325 3326
refl 3315
law 3328
subst 3318 3314 3284 3327 3329
+ 3280 1
+ 102 3043
= 3331 3332
+ 2874 1
= 3334 3297
all 3335
spec 23 87 236
spec 3336 1076 3337
spec 3333 13 3338
subst 3283 3315 3285 3330 3339
subst 3283 3285 3218 3313 3340
+ 3216 8
+ 3280 18
= 3343 3331
spec 730 1 731
refl 3342
law 3346
subst 3344 8 13 3345 3347
+ 1 18
= 3211 3349
refl 3208
law 3351
subst 3350 3196 3216 3239 3352
subst 3215 3342 3279 3348 3353
subst 3215 3279 3218 3341 3354
subst 3215 3218 3219 3278 3355
subst 3214 88 17 2897 3356
subst 3212 2874 102 2883 3357
mp 3209 3210 3358
intro 3359
mp 3207 236 3360
intro 3361
gen 3362
mp 91 236 3363
intro 3364
dne 3365
mp 3201 236 3366
intro 3367
gen 3368
mp 106 236 3369
intro 3370
dne 3371
intro 3372
intro 3373
gen 3374
gen 3375
gen 3376
gen 3377
mp 120 3195 3378
intro 3379
= 103 17
imp 3381 74
all 3382
imp 3383 74
= 3298 87
imp 3385 74
all 3386
imp 3387 74
= 3308 17
spec 3386 8 236
+ 1076 18
= 3391 1
= 3391 13
= 1 102
+ 1076 17
= 1 3395
refl 2890
law 3397
subst 3396 2890 87 236 3398
refl 87
law 3400
subst 3394 87 2890 3399 3401
+ 1 2912
+ 2890 1
+ 3395 5
= 1 3405
= 3405 1
+ 2912 1
+ 17 1076
+ 3409 5
= 3410 1
+ 5 3034
spec 32 102 3228
+ 17 2874
= 3414 25
+ 1 1076
= 3298 3416
spec 15 102 236
spec 3417 1 3418
refl 3309
law 3420
subst 3415 103 3034 3419 3421
+ 3409 1
+ 17 3298
= 3423 3424
spec 741 102 742
spec 3425 1 3426
subst 3411 3309 3412 3422 3427
subst 3411 3412 3403 3413 3428
= 3405 13
spec 3417 5 3418
refl 3404
law 3432
subst 3430 2890 2912 3431 3433
subst 3407 3408 3403 3429 3434
subst 3406 3404 3403 3435 3433
+ 102 13
+ 1076 3281
= 3438 1
+ 5 3395
= 3440 8
refl 3271
law 3442
subst 3441 2890 2912 3431 3443
all 3245
spec 34 102 236
spec 3445 1 3446
spec 3300 5 3447
subst 3439 3271 3403 3444 3448
= 3391 3298
refl 3308
law 3451
subst 3450 8 13 3345 3452
subst 3392 3437 3403 3449 3453
subst 3392 3403 3404 3436 3454
subst 3393 2890 87 3402 3455
subst 3392 88 17 2897 3456
mp 3389 3390 3457
intro 3458
mp 3388 236 3459
intro 3460
gen 3461
mp 91 236 3462
intro 3463
dne 3464
mp 3384 236 3465
intro 3466
gen 3467
mp 91 236 3468
intro 3469
dne 3470
intro 3471
intro 3472
gen 3473
gen 3474
gen 3475
mp 101 3380 3476
intro 3477
+ 5 0
= 3479 1
spec 81 0 236
+ 17 0
= 3482 1
add0 5
law 3484
subst 3483 5 1 236 3485
mp 3480 3481 3486
intro 3487
intro 3488
gen 3489
gen 3490
mp 86 3478 3491
intro 3492
+ 1 0
= 3494 1
spec 75 0 236
add0 1
law 3497
mp 3495 3496 3498
intro 3499
gen 3500
mp 78 3493 3501
intro 3502
* 54 499
* 5 499
* 17 3505
= 3504 3506
imp 69 3507
all 3508
* 44 0
* 1 0
* 5 3511
= 3510 3512
ind 69
* 54 0
= 3515 1
= 0 1
* 5 0
* 17 0
= 3519 55
= 1 3518
mul0 1
law 3522
refl 3511
law 3524
subst 3521 3511 0 3523 3525
refl 3518
law 3527
subst 3520 0 3511 3526 3528
= 1 3519
mul0 5
law 3531
subst 3530 3518 0 3532 3528
subst 3517 3518 3512 3529 3533
mul0 44
law 3535
subst 3516 0 3512 3534 3536
mp 3513 3514 3537
* 87 17
* 3539 6
= 3540 1
+ 67 54
* 3539 5
+ 3543 3539
= 3544 1
+ 68 54
* 87 54
+ 3547 3539
= 3548 1
+ 44 5
* 17 3550
+ 54 17
* 87 3552
= 3553 677
* 17 6
= 1 3555
mulS 5 1
law 3557
refl 3505
law 3559
subst 3556 3505 3550 3558 3560
refl 3551
law 3562
subst 3554 3550 3505 3561 3563
= 1 3553
+ 54 1
* 87 3566
+ 3547 677
= 3567 3568
* 102 8
+ 2830 2864
= 3570 3571
all 3572
spec 59 17 236
spec 3573 44 3574
spec 3569 5 3575
subst 3565 3551 3546 3576 3563
subst 3549 3551 3506 3564 3577
+ 1 3539
= 3544 3579
refl 3542
law 3581
subst 3580 67 68 236 3582
subst 3545 3546 3506 3578 3583
mulS 54 1
law 3585
subst 3541 3542 3506 3584 3586
intro 3587
gen 3588
mp 3509 3538 3589
gen 3590
gen 3591
mp 72 3503 3592
intro 3593
+ 87 17
* 3595 5
= 3596 1
* 1 18
* 5 3595
= 3599 1
+ 632 49
+ 2863 284
= 3602 1
+ 55 49
+ 123 284
+ 123 1
= 3605 3606
spec 51 1 236
spec 50 5 3608
refl 3604
law 3610
subst 3607 49 44 3609 3611
= 3602 428
spec 50 17 3608
refl 3601
law 3615
subst 3613 632 55 3614 3616
subst 3603 3604 62 3612 3617
* 5 88
+ 2863 44
= 3619 3620
spec 59 1 236
spec 58 17 3622
spec 3621 5 3623
subst 3600 3601 62 3618 3624
* 3595 1
* 1 3595
= 3626 3627
spec 51 18 236
spec 3628 1 3629
subst 3597 3598 62 3625 3630
gen 3631
gen 3632
gen 3633
mp 66 3594 3634
intro 3635
+ 5 499
* 17 3637
* 17 499
+ 54 3639
= 3638 3640
imp 57 3641
all 3642
* 5 3494
+ 44 3518
= 3644 3645
ind 57
* 17 3479
= 3648 1
= 54 1
+ 44 0
+ 54 0
= 3652 3566
refl 3651
law 3654
subst 3653 0 3518 3533 3655
= 1 3652
add0 44
law 3658
subst 3657 3651 44 3659 3655
subst 3650 3651 3645 3656 3660
= 3648 55
refl 3644
law 3663
subst 3662 3494 1 3498 3664
subst 3649 44 3645 3661 3665
mp 3646 3647 3666
+ 17 6
* 87 3668
= 3669 1
* 17 9
s 18
* 87 3672
= 3673 1
+ 53 17
* 87 18
+ 3676 87
= 3677 1
+ 56 17
+ 3539 123
+ 3680 87
= 3681 1
+ 55 17
+ 54 3683
+ 123 87
+ 3539 3685
+ 3539 1
= 3686 3687
* 87 6
= 1 3689
mulS 17 1
law 3691
refl 3639
law 3693
subst 3690 3639 3683 3692 3694
refl 3684
law 3696
subst 3688 3683 3639 3695 3697
+ 3680 1
+ 3539 3606
= 3699 3700
* 102 87
+ 3702 5
+ 3703 1
+ 3702 8
= 3704 3705
all 3706
spec 23 54 236
spec 3707 55 3708
spec 3701 17 3709
subst 3682 3684 3640 3698 3710
= 3677 2909
refl 3675
law 3713
subst 3712 53 56 236 3714
subst 3678 3679 3640 3711 3715
mulS 17 8
law 3717
subst 3674 3675 3640 3716 3718
= 3669 677
addS 5 1
law 3721
refl 3638
law 3723
subst 3720 3637 9 3722 3724
subst 3670 3671 3640 3719 3725
intro 3726
gen 3727
mp 3643 3667 3728
gen 3729
gen 3730
mp 60 3636 3731
intro 3732
* 499 5
= 3505 3734
imp 50 3735
all 3736
= 3511 36
ind 50
= 3518 1
* 0 5
= 1 3741
spec 37 1 236
refl 36
law 3744
subst 3742 36 0 3743 3745
subst 3740 0 36 3746 3523
mp 3738 3739 3747
= 3555 1
= 3552 1
+ 49 5
* 6 17
= 1 3752
spec 47 1 236
spec 46 5 3754
refl 3734
law 3756
subst 3753 3734 3751 3755 3757
= 3552 729
refl 3550
law 3760
subst 3759 44 49 236 3761
subst 3750 3751 3734 3758 3762
subst 3749 3550 3734 3763 3558
intro 3764
gen 3765
mp 3737 3748 3766
gen 3767
mp 52 3733 3768
intro 3769
* 6 499
+ 3505 499
= 3771 3772
imp 46 3773
all 3774
* 499 0
+ 3511 0
= 3776 3777
ind 46
* 6 0
= 3780 1
+ 3518 0
= 1 3782
add0 3511
law 3784
refl 3777
law 3786
subst 3783 3777 3511 3785 3787
subst 3517 3511 3777 3788 3526
mul0 499
law 3790
subst 3781 0 3777 3789 3791
mp 3778 3779 3792
s 17
* 3794 6
= 3795 1
+ 43 6
* 3794 5
+ 3798 3794
= 3799 1
+ 45 6
+ 54 5
+ 3802 3794
= 3803 1
+ 45 5
s 3805
+ 3802 17
s 3807
= 3808 1
+ 3550 1
s 3810
+ 3552 5
s 3812
= 3813 1
+ 3550 499
+ 3552 6
+ 1 6
= 3816 3817
refl 3815
law 3819
subst 3818 3550 3505 3561 3820
= 1 3816
addS 3550 1
law 3823
subst 3822 3815 3811 3824 3820
subst 3814 3815 3772 3821 3825
= 3808 499
+ 3802 1
+ 3566 5
= 3828 3829
+ 3539 5
+ 3831 1
+ 3687 5
= 3832 3833
all 3834
spec 29 44 236
spec 3835 1 3836
spec 3830 5 3837
refl 3806
law 3839
subst 3827 3805 3810 3838 3840
subst 3809 3811 3772 3826 3841
addS 45 5
law 3843
subst 3804 3806 3772 3842 3844
+ 1 3794
= 3799 3846
refl 3797
law 3848
subst 3847 43 45 236 3849
subst 3800 3801 3772 3845 3850
mulS 6 1
law 3852
subst 3796 3797 3772 3851 3853
intro 3854
gen 3855
mp 3775 3793 3856
gen 3857
mp 48 3770 3858
intro 3859
* 39 499
= 3861 499
imp 41 3862
all 3863
* 39 0
= 3865 0
ind 41
mul0 39
law 3868
mp 3866 3867 3869
* 39 6
= 3871 1
+ 40 39
+ 753 39
= 3874 1
+ 40 0
s 3876
+ 753 0
s 3878
= 3879 1
s 40
s 753
= 3882 499
refl 3881
law 3884
subst 3883 40 1 236 3885
= 3879 499
add0 40
law 3888
refl 3877
law 3890
subst 3887 3876 40 3889 3891
subst 3880 3881 499 3886 3892
addS 40 0
law 3894
subst 3875 3877 499 3893 3895
mulS 39 1
law 3897
subst 3872 3873 499 3896 3898
intro 3899
gen 3900
mp 3864 3870 3901
mp 42 3860 3902
intro 3903
* 0 499
= 3905 0
imp 37 3906
all 3907
* 0 0
= 3909 0
ind 37
mul0 0
law 3912
mp 3910 3911 3913
* 0 6
= 3915 1
+ 36 0
+ 3741 0
= 3918 1
add0 36
law 3920
subst 3919 36 0 236 3921
mulS 0 1
law 3923
subst 3916 3917 0 3922 3924
intro 3925
gen 3926
mp 3908 3914 3927
mp 38 3904 3928
intro 3929
+ 87 18
= 3931 1
+ 3595 5
= 3933 1
+ 3281 1
+ 17 87
+ 3936 1
+ 17 88
= 3937 3938
spec 741 17 742
spec 3939 1 3940
= 3933 13
= 88 2909
spec 15 17 236
spec 3943 5 3944
refl 19
law 3946
subst 3942 18 3281 3945 3947
subst 3934 3935 31 3941 3948
= 1 3933
+ 3595 1
+ 87 25
= 3951 3952
= 3404 3308
all 3954
spec 23 17 236
spec 3955 5 3956
spec 3953 1 3957
subst 3950 19 20 3958 3947
subst 3932 19 31 3949 3959
gen 3960
gen 3961
gen 3962
mp 35 3930 3963
intro 3964
+ 17 13
+ 110 17
= 1 3967
spec 3955 1 3956
spec 740 5 3969
refl 26
law 3971
subst 3968 26 3966 3970 3972
= 3931 88
refl 20
law 3975
subst 3974 8 13 3345 3976
subst 3932 3966 26 3973 3977
subst 3934 20 26 3978 3958
gen 3979
gen 3980
gen 3981
mp 30 3965 3982
intro 3983
+ 18 499
+ 17 3637
= 3985 3986
imp 21 3987
all 3988
+ 8 0
+ 5 3494
= 3990 3991
ind 21
+ 18 0
= 3994 1
= 18 25
= 1 3479
refl 3494
law 3998
subst 3997 3494 1 3498 3999
refl 8
law 4001
subst 3996 1 3494 4000 4002
add0 8
law 4004
subst 3995 8 3991 4003 4005
mp 3992 3993 4006
+ 3595 6
= 4008 1
s 19
s 3933
= 4011 1
s 20
s 3931
= 4014 1
+ 17 9
+ 87 3672
= 4017 88
= 1 3668
refl 3637
law 4020
subst 4019 3637 9 3722 4021
refl 4016
law 4023
subst 4018 9 3637 4022 4024
= 1 4017
addS 17 8
law 4027
subst 4026 4016 4013 4028 4024
subst 4015 4016 3986 4025 4029
= 4011 499
refl 4010
law 4032
subst 4031 19 20 236 4033
subst 4012 4013 3986 4030 4034
addS 18 1
law 4036
subst 4009 4010 3986 4035 4037
intro 4038
gen 4039
mp 3989 4007 4040
gen 4041
gen 4042
mp 24 3984 4043
intro 4044
+ 499 5
= 3637 4046
imp 14 4047
all 4048
= 3494 2
ind 14
+ 0 5
= 1 4052
spec 3 1 236
refl 2
law 4055
subst 4053 2 1 4054 4056
subst 3480 1 2 4057 3498
mp 4050 4051 4058
= 3668 1
= 3672 1
s 13
+ 6 17
= 1 4063
spec 11 1 236
spec 10 5 4065
refl 4046
law 4067
subst 4064 4046 4062 4066 4068
= 3672 499
refl 9
law 4071
subst 4070 8 13 236 4072
subst 4061 4062 4046 4069 4073
subst 4060 9 4046 4074 3722
intro 4075
gen 4076
mp 4049 4059 4077
gen 4078
mp 16 4045 4079
intro 4080
+ 6 499
s 3637
= 4082 4083
imp 10 4084
all 4085
+ 499 0
s 3494
= 4087 4088
ind 10
+ 6 0
= 4091 1
= 6 499
refl 499
law 4094
subst 4093 1 3494 4000 4095
add0 499
law 4097
subst 4092 499 4088 4096 4098
mp 4089 4090 4099
+ 3794 6
= 4101 1
s 7
+ 3794 5
s 4104
= 4105 1
s 9
s 3672
= 4108 499
refl 4107
law 4110
subst 4109 9 3637 4022 4111
= 4105 499
refl 4103
law 4114
subst 4113 7 9 236 4115
subst 4106 4107 4083 4112 4116
addS 6 1
law 4118
subst 4102 4103 4083 4117 4119
intro 4120
gen 4121
mp 4086 4100 4122
gen 4123
mp 12 4081 4124
intro 4125
+ 0 499
= 4127 499
imp 3 4128
all 4129
+ 0 0
= 4131 0
ind 3
add0 0
law 4134
mp 4132 4133 4135
+ 0 6
= 4137 1
s 2
s 4052
= 4140 499
refl 4139
law 4142
subst 4141 2 1 236 4143
addS 0 1
law 4145
subst 4138 4139 499 4144 4146
intro 4147
gen 4148
mp 4130 4136 4149
mp 4 4126 4150"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ ((((Nat.succ (Nat.succ 0)) * n0) * n1) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n1 * n1))))) + n2) = ((n1 * n1) * n1)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ ((((Nat.succ (Nat.succ 0)) * n0) * n1) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n1 * n1))))) + n2) = ((n1 * n1) * n1)))))) :=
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
