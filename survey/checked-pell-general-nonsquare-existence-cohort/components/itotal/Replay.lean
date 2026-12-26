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
imp 166 9
all 167
imp 168 9
all 169
all 170"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
s 216
* 5 894
s 895
+ 896 1
= 897 258
imp 898 89
all 899
imp 900 89
+ 263 895
= 127 902
imp 903 89
all 904
imp 905 89
imp 906 89
imp 901 907
imp 908 89
imp 251 909
imp 740 910
all 911
all 912
imp 913 834
imp 914 89
imp 915 89
imp 232 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 924 89
all 925
imp 926 89
hyp
spec 892 894 928
spec 927 1 929
= 169 747
imp 931 89
all 932
imp 933 89
imp 934 910
all 935
all 936
* 846 5
s 938
= 722 939
imp 940 89
all 941
imp 942 89
* 1 939
+ 944 112
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 943 950
imp 951 89
imp 952 89
imp 937 953
imp 954 89
imp 955 89
imp 232 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
s 894
* 965 780
s 965
+ 966 967
* 5 968
s 969
+ 970 1
= 971 258
imp 972 89
all 973
imp 974 89
+ 263 969
= 127 976
imp 977 89
all 978
imp 979 89
imp 980 89
imp 975 981
imp 982 89
imp 251 983
imp 568 984
all 985
all 986
* 356 5
s 988
= 619 989
imp 990 89
all 991
imp 992 89
* 1 989
+ 994 127
= 17 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 993 1000
imp 1001 89
imp 1002 89
imp 987 1003
imp 1004 89
imp 1005 89
imp 232 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 964 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
* 965 747
+ 1024 967
* 5 1025
s 1026
+ 1027 1
= 1028 258
imp 1029 89
all 1030
imp 1031 89
+ 263 1026
= 127 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 1032 1038
imp 1039 89
imp 251 1040
imp 740 1041
all 1042
all 1043
imp 1044 834
imp 1045 89
imp 1046 89
imp 232 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 740 984
all 1058
all 1059
imp 1060 834
imp 1061 89
imp 1062 89
imp 232 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
* 965 17
+ 1075 967
spec 892 1076 928
spec 1074 1 1077
= 169 780
imp 1079 89
all 1080
imp 1081 89
imp 1082 910
all 1083
all 1084
s 576
* 1086 5
s 1087
= 722 1088
imp 1089 89
all 1090
imp 1091 89
* 1 1088
+ 1093 112
= 17 1094
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1092 1099
imp 1100 89
imp 1101 89
imp 1085 1102
imp 1103 89
imp 1104 89
imp 232 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
v n10
* 965 1114
+ 1115 967
* 5 1116
s 1117
+ 1118 1
= 1119 258
imp 1120 89
all 1121
imp 1122 89
+ 263 1117
= 127 1124
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 1123 1129
imp 1130 89
imp 251 1131
imp 568 1132
all 1133
all 1134
imp 1135 1003
imp 1136 89
imp 1137 89
imp 232 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
imp 1113 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
spec 1153 1 928
= 169 576
imp 1157 89
all 1158
imp 1159 89
imp 1160 910
all 1161
all 1162
* 620 5
s 1164
= 619 1165
imp 1166 89
all 1167
imp 1168 89
* 1 1165
+ 1170 127
= 17 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 1169 1176
imp 1177 89
imp 1178 89
imp 1163 1179
imp 1180 89
imp 1181 89
imp 232 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 1190 1056
imp 1191 89
spec 1018 5 928
mp 1190 928 928
mp 1055 1194 928
intro 1195
mp 1192 1193 1196
intro 1197
mp 1020 1156 1198
intro 1199
mp 1155 928 1200
intro 1201
gen 1202
mp 1057 1078 1203
intro 1204
dne 1205
mp 1023 928 1206
intro 1207
gen 1208
mp 926 930 1209
intro 1210
dne 1211
gen 1212
gen 1213
intro 1214
= 722 859
imp 1216 89
all 1217
imp 1218 89
+ 864 112
= 17 1220
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
imp 1219 1225
imp 1226 89
imp 1227 89
imp 853 1228
imp 1229 89
imp 1230 89
imp 232 1231
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 891 1242
all 1243
* 5 569
s 1245
+ 1246 1
= 1247 258
imp 1248 89
all 1249
imp 1250 89
+ 263 1245
= 127 1252
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
imp 1251 1257
imp 1258 89
imp 251 1259
imp 236 1260
all 1261
all 1262
= 722 219
imp 1264 89
all 1265
imp 1266 89
+ 224 112
= 17 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1267 1273
imp 1274 89
imp 1275 89
imp 1263 1276
imp 1277 89
imp 1278 89
imp 232 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
ind 891
spec 1288 51 928
spec 287 1 928
mp 287 1292 1293
intro 1294
mp 1290 1291 1295
= 169 1086
imp 1297 89
all 1298
imp 1299 89
* 5 747
s 1301
+ 1302 1
= 1303 258
imp 1304 89
all 1305
imp 1306 89
+ 263 1301
= 127 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1307 1313
imp 1314 89
imp 251 1315
imp 1300 1316
all 1317
all 1318
s 620
* 1320 5
s 1321
= 722 1322
imp 1323 89
all 1324
imp 1325 89
* 1 1322
+ 1327 112
= 17 1328
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 1326 1333
imp 1334 89
imp 1335 89
imp 1319 1336
imp 1337 89
imp 1338 89
imp 232 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
* 1 17
spec 1348 1351 928
imp 1160 1316
all 1353
all 1354
= 722 1165
imp 1356 89
all 1357
imp 1358 89
+ 1170 112
= 17 1360
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
imp 1359 1365
imp 1366 89
imp 1367 89
imp 1355 1368
imp 1369 89
imp 1370 89
imp 232 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
* 112 569
s 1380
+ 1381 1
= 1382 1322
imp 1383 89
all 1384
imp 1385 89
+ 1327 1380
= 17 1387
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1386 1392
imp 1393 89
imp 1394 89
imp 1319 1395
imp 1396 89
imp 1397 89
imp 232 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
imp 1379 1406
* 5 780
s 1408
+ 1409 1
= 1410 258
imp 1411 89
all 1412
imp 1413 89
+ 263 1408
= 127 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1414 1420
imp 1421 89
imp 251 1422
imp 740 1423
all 1424
all 1425
imp 1426 834
imp 1427 89
imp 1428 89
imp 232 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 850 1423
all 1438
all 1439
* 112 576
s 1441
+ 1442 1
= 1443 859
imp 1444 89
all 1445
imp 1446 89
+ 864 1441
= 17 1448
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
imp 1447 1453
imp 1454 89
imp 1455 89
imp 1440 1456
imp 1457 89
imp 1458 89
imp 232 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1437 1467
all 1468
spec 887 17 928
spec 1469 5 1470
spec 1407 1 1471
mp 845 1472 928
mp 884 1352 1473
intro 1474
mp 1350 928 1475
intro 1476
gen 1477
mp 890 928 1478
intro 1479
dne 1480
intro 1481
gen 1482
mp 1244 1296 1483
gen 1484
mp 893 1215 1485
intro 1486
* 127 569
s 1488
+ 1489 1
= 1490 1322
imp 1491 89
all 1492
imp 1493 89
+ 1327 1488
= 17 1495
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
imp 1494 1500
imp 1501 89
imp 1502 89
imp 1319 1503
imp 1504 89
imp 1505 89
imp 232 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
s 747
= 169 1515
imp 1516 89
all 1517
imp 1518 89
imp 1519 1423
all 1520
all 1521
* 252 576
s 1523
+ 1524 1
s 846
* 1526 5
s 1527
= 1525 1528
imp 1529 89
all 1530
imp 1531 89
* 1 1528
+ 1533 1523
= 17 1534
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 1532 1539
imp 1540 89
imp 1541 89
imp 1522 1542
imp 1543 89
imp 1544 89
imp 232 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
= 7 438
imp 1554 89
all 1555
imp 1556 89
* 1 438
+ 1558 5
= 569 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
imp 1557 1564
imp 1565 89
imp 1566 251
imp 1519 1567
all 1568
all 1569
imp 1570 89
imp 1541 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
s 1086
* 1579 5
s 1580
= 722 1581
imp 1582 89
all 1583
imp 1584 89
* 1 1581
+ 1586 112
= 17 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 1585 1592
imp 1593 89
s 780
= 169 1595
imp 1596 89
all 1597
imp 1598 89
imp 585 251
imp 1599 1600
all 1601
all 1602
imp 1603 89
imp 1594 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
* 17 127
= 780 749
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 746 1618
imp 1619 89
imp 1620 251
imp 740 1621
all 1622
all 1623
imp 1624 89
imp 736 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
all 1633
all 1634
spec 772 5 928
spec 1635 1 1636
spec 770 356 1637
spec 1612 1613 1638
* 5 1114
s 1640
+ 1641 1
= 1642 258
imp 1643 89
all 1644
imp 1645 89
+ 263 1640
= 127 1647
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
imp 1646 1652
imp 1653 89
imp 251 1654
imp 1599 1655
all 1656
all 1657
* 569 747
s 1659
+ 1660 1
= 1661 1581
imp 1662 89
all 1663
imp 1664 89
+ 1586 1659
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1665 1671
imp 1672 89
imp 1673 89
imp 1658 1674
imp 1675 89
imp 1676 89
imp 232 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
s 1114
= 169 1686
imp 1687 89
all 1688
imp 1689 89
v n11
* 5 1691
s 1692
+ 1693 1
= 1694 258
imp 1695 89
all 1696
imp 1697 89
+ 263 1692
= 127 1699
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
imp 1698 1704
imp 1705 89
imp 251 1706
imp 1690 1707
all 1708
all 1709
* 576 780
s 1711
+ 1712 1
s 1515
* 1714 5
s 1715
= 1713 1716
imp 1717 89
all 1718
imp 1719 89
* 1 1716
+ 1721 1711
= 17 1722
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
imp 1720 1727
imp 1728 89
imp 1729 89
imp 1710 1730
imp 1731 89
imp 1732 89
imp 232 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
= 112 225
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
imp 223 1746
imp 1747 89
= 252 244
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 242 1753
imp 1754 89
= 252 1647
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
imp 1646 1760
imp 1761 89
imp 1755 1762
imp 1599 1763
all 1764
all 1765
= 112 1666
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 1665 1771
imp 1772 89
imp 1773 89
imp 1766 1774
imp 1775 89
imp 1776 89
imp 1748 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
spec 1739 5 928
spec 1780 1 928
* 51 112
s 1785
= 217 1786
imp 1787 89
all 1788
imp 1789 89
* 1 1786
+ 1791 51
= 127 1792
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1790 1797
imp 1798 89
= 289 846
imp 1800 89
all 1801
imp 1802 89
= 289 1086
imp 1804 89
all 1805
imp 1806 89
* 51 127
s 1808
= 7 1809
imp 1810 89
all 1811
imp 1812 89
* 1 1809
+ 1814 5
= 252 1815
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
imp 1813 1820
imp 1821 89
* 51 17
s 1823
= 7 1824
imp 1825 89
all 1826
imp 1827 89
* 1 1824
+ 1829 5
= 112 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1828 1835
imp 1836 89
imp 1822 1837
imp 1807 1838
spec 1569 0 928
spec 1839 51 1840
spec 293 252 928
mp 1803 1841 1842
mp 1799 1843 928
mp 232 928 1844
= 5 576
imp 1846 89
* 256 252
s 1848
= 1410 1849
imp 1850 89
all 1851
imp 1852 89
* 1 1849
+ 1854 1408
= 569 1855
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
imp 1853 1860
imp 1861 89
+ 256 1
= 1863 1515
imp 1864 89
all 1865
imp 1866 89
s 356
+ 1868 1
= 1869 1595
imp 1870 89
all 1871
imp 1872 89
* 1868 569
s 1874
= 7 1875
imp 1876 89
all 1877
imp 1878 89
* 1 1875
+ 1880 5
= 576 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 1879 1886
imp 1887 89
* 1868 127
s 1889
= 7 1890
imp 1891 89
all 1892
imp 1893 89
* 1 1890
+ 1895 5
= 252 1896
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
imp 1894 1901
imp 1902 89
imp 1888 1903
imp 1873 1904
* 1 747
imp 756 1566
imp 1690 1907
all 1908
spec 1909 6 928
spec 1905 1906 1910
= 722 5
imp 1912 89
all 1913
imp 1914 89
= 1869 6
imp 1916 89
all 1917
imp 1918 89
imp 1915 1919
spec 175 6 928
spec 1920 576 1921
mp 934 1922 928
mp 1867 1911 1923
= 722 780
imp 1925 89
all 1926
imp 1927 89
* 356 569
s 1929
= 7 1930
imp 1931 89
all 1932
imp 1933 89
* 1 1930
+ 1935 5
= 576 1936
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
imp 1934 1941
imp 1942 89
= 1642 1875
imp 1944 89
all 1945
imp 1946 89
+ 1880 1640
= 576 1948
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
imp 1947 1953
imp 1954 89
imp 1943 1955
imp 1928 1956
= 169 1114
imp 1958 89
all 1959
imp 1960 89
* 256 576
s 1962
= 1694 1963
imp 1964 89
all 1965
imp 1966 89
* 1 1963
+ 1968 1692
= 747 1969
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
imp 1967 1974
imp 1975 89
imp 756 1976
imp 1961 1977
all 1978
spec 1979 5 928
spec 1957 1 1980
mp 934 1981 928
all 1909
s 1691
= 169 1984
imp 1985 89
all 1986
imp 1987 89
imp 1988 790
all 1989
all 1990
= 722 1595
imp 1992 89
all 1993
imp 1994 89
imp 681 1943
imp 1995 1996
imp 1991 1997
v n12
s 1999
= 169 2000
imp 2001 89
all 2002
imp 2003 89
* 168 780
s 2005
= 7 2006
imp 2007 89
all 2008
imp 2009 89
* 1 2006
+ 2011 5
= 1114 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
imp 2010 2017
imp 2018 89
imp 2019 756
imp 2004 2020
all 2021
all 2022
imp 1566 756
imp 1690 2024
imp 2023 2025
all 2026
* 168 1114
s 2028
= 7 2029
imp 2030 89
all 2031
imp 2032 89
* 1 2029
+ 2034 5
= 1691 2035
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
imp 2033 2040
imp 2041 89
imp 2042 789
imp 568 2043
all 2044
all 2045
imp 585 789
imp 797 2047
imp 2046 2048
all 2049
all 2050
* 168 1691
s 2052
= 7 2053
imp 2054 89
all 2055
imp 2056 89
* 1 2053
+ 2058 5
= 1999 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2057 2064
imp 2065 89
= 1114 578
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
imp 575 2071
imp 2072 89
imp 2066 2073
imp 568 2074
all 2075
all 2076
= 747 700
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
imp 698 2082
imp 2083 89
imp 2084 2019
imp 797 2085
imp 2077 2086
all 2087
all 2088
all 2089
* 168 1999
s 2091
= 7 2092
imp 2093 89
all 2094
imp 2095 89
v n13
* 1 2092
+ 2098 5
= 2097 2099
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
imp 2096 2104
imp 2105 89
imp 2106 585
imp 568 2107
all 2108
all 2109
imp 804 2042
imp 797 2111
imp 2110 2112
all 2113
all 2114
all 2115
all 2116
v n14
= 2118 782
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
imp 779 2123
imp 2124 89
imp 2125 585
imp 568 2126
all 2127
all 2128
= 1999 578
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 575 2134
imp 2135 89
imp 804 2136
imp 797 2137
imp 2129 2138
all 2139
all 2140
all 2141
all 2142
all 2143
spec 813 252 928
spec 2144 127 2145
spec 2117 112 2146
spec 2090 17 2147
spec 2051 1086 2148
spec 2027 5 2149
spec 1998 1 2150
mp 1983 2151 928
mp 1519 2152 928
mp 251 2153 928
mp 1566 1982 2154
mp 1862 1924 2155
intro 2156
= 25 747
imp 2158 89
all 2159
imp 2160 89
= 17 1
imp 2162 89
imp 2163 1915
imp 121 2164
spec 210 5 928
spec 2165 576 2166
= 722 6
imp 2168 89
all 2169
imp 2170 89
imp 2171 121
spec 325 5 928
spec 2172 576 2173
mp 1519 2174 928
mp 2161 2167 2175
mp 1847 2176 928
mp 934 2157 2177
mp 1422 928 2178
intro 2179
* 17 1114
s 2181
+ 2182 1
s 6
* 2184 127
s 2185
= 2183 2186
imp 2187 89
all 2188
imp 2189 89
* 1 2186
+ 2191 2181
= 252 2192
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
imp 2190 2197
imp 2198 89
= 1 17
refl 5
law 2201
subst 2200 5 576 928 2202
s 1595
* 2204 127
s 2205
= 1642 2206
imp 2207 89
all 2208
imp 2209 89
* 1 2206
+ 2211 1640
= 252 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 2210 2217
imp 2218 89
* 1515 112
s 2220
= 7 2221
imp 2222 89
all 2223
imp 2224 89
* 1 2221
+ 2226 5
= 127 2227
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
imp 2225 2232
imp 2233 89
+ 1086 1
= 2235 2221
imp 2236 89
all 2237
imp 2238 89
+ 2226 576
= 127 2240
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 2239 2245
imp 2246 89
+ 1515 1
* 1595 127
s 2249
= 2248 2250
imp 2251 89
all 2252
imp 2253 89
* 1 2250
+ 2255 747
= 252 2256
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 2254 2261
imp 2262 89
= 7 2250
imp 2264 89
all 2265
imp 2266 89
+ 2255 5
= 252 2268
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
imp 2267 2273
imp 2274 89
= 576 1
imp 2275 2276
imp 2263 2277
* 1686 252
s 2279
= 169 2280
imp 2281 89
all 2282
imp 2283 89
* 1 2280
+ 2285 17
= 569 2286
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
imp 2284 2291
imp 2292 89
= 7 2280
imp 2294 89
all 2295
imp 2296 89
+ 2285 5
= 569 2298
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
imp 2297 2303
imp 2304 89
imp 2305 104
imp 2293 2306
all 2307
= 169 1930
imp 2309 89
all 2310
imp 2311 89
+ 1935 17
= 576 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2312 2318
imp 2319 89
imp 1943 104
imp 2320 2321
all 2322
all 2323
= 747 519
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 517 2329
imp 2330 89
= 747 674
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
imp 673 2336
imp 2337 89
imp 2338 104
imp 2331 2339
all 2340
all 2341
all 2342
spec 687 112 928
spec 2343 17 2344
spec 2324 576 2345
spec 2308 569 2346
spec 2278 1 2347
* 1515 252
s 2349
= 2235 2350
imp 2351 89
all 2352
imp 2353 89
* 1 2350
+ 2355 576
= 569 2356
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
imp 2354 2361
imp 2362 89
= 2248 1515
imp 2364 89
all 2365
imp 2366 89
+ 1595 1
= 2368 1595
imp 2369 89
all 2370
imp 2371 89
* 1595 569
s 2373
= 7 2374
imp 2375 89
all 2376
imp 2377 89
* 1 2374
+ 2379 5
= 576 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2378 2385
imp 2386 89
imp 2387 2275
imp 2372 2388
spec 1909 576 928
spec 2389 569 2390
spec 92 1086 928
mp 2367 2391 2392
mp 2363 2393 928
mp 2247 2348 2394
= 169 482
imp 2396 89
all 2397
imp 2398 89
* 1 482
+ 2400 17
= 252 2401
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2399 2406
imp 2407 89
subst 2408 5 576 928 928
mp 2234 2395 2409
subst 2219 569 1 2410 928
subst 2199 576 5 2203 2411
mp 1422 928 2412
intro 2413
mp 1847 2180 2414
intro 2415
dne 2416
intro 2417
intro 2418
gen 2419
gen 2420
mp 1522 928 2421
mp 1541 2422 928
intro 2423
mp 1544 1845 2424
intro 2425
mp 1547 1784 2426
intro 2427
mp 1782 1783 2428
intro 2429
intro 2430
mp 1570 928 928
intro 2432
intro 2433
mp 1572 928 2434
intro 2435
dne 2436
mp 1570 2431 2437
intro 2438
mp 1541 928 928
intro 2440
intro 2441
mp 1572 928 2442
intro 2443
dne 2444
mp 1541 2439 2445
intro 2446
mp 1573 2447 928
mp 1741 928 2448
intro 2449
gen 2450
mp 1575 928 2451
intro 2452
dne 2453
mp 1685 928 2454
intro 2455
gen 2456
mp 1578 1639 2457
intro 2458
dne 2459
intro 2460
mp 736 928 928
intro 2462
intro 2463
mp 835 928 2464
intro 2465
dne 2466
mp 736 2461 2467
intro 2468
mp 833 928 928
intro 2470
intro 2471
mp 835 928 2472
intro 2473
dne 2474
mp 833 2469 2475
intro 2476
mp 836 928 928
intro 2478
intro 2479
mp 838 928 2480
intro 2481
dne 2482
mp 836 2477 2483
intro 2484
mp 232 928 928
intro 2486
intro 2487
mp 838 928 2488
intro 2489
dne 2490
mp 232 2485 2491
intro 2492
mp 839 2493 928
mp 1553 928 2494
intro 2495
gen 2496
mp 841 928 2497
intro 2498
dne 2499
mp 1514 928 2500
intro 2501
gen 2502
mp 844 928 2503
intro 2504
dne 2505
intro 2506
gen 2507
gen 2508
gen 2509
mp 888 1487 2510
intro 2511
* 356 576
s 2513
= 7 2514
imp 2515 89
all 2516
imp 2517 89
* 1 2514
+ 2519 5
= 747 2520
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
imp 2518 2525
imp 2526 89
imp 2527 89
all 2528
imp 789 89
all 2530
imp 2531 89
= 1114 244
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 242 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
all 2542
spec 393 569 928
spec 2543 252 2544
spec 2532 5 2545
= 169 2514
imp 2547 89
all 2548
imp 2549 89
+ 2519 17
= 747 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2550 2556
imp 2557 89
* 618 747
s 2559
= 7 2560
imp 2561 89
all 2562
imp 2563 89
* 1 2560
+ 2565 5
= 780 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2564 2571
imp 2572 89
= 169 441
imp 2574 89
all 2575
imp 2576 89
* 1 441
+ 2578 17
= 569 2579
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 2577 2584
imp 2585 89
= 7 441
imp 2587 89
all 2588
imp 2589 89
+ 2578 5
= 569 2591
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 2590 2596
imp 2597 89
* 618 569
s 2599
= 169 2600
imp 2601 89
all 2602
imp 2603 89
* 1 2600
+ 2605 17
= 576 2606
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
imp 2604 2611
imp 2612 89
= 7 2600
imp 2614 89
all 2615
imp 2616 89
+ 2605 5
= 576 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2617 2623
imp 2624 89
imp 2625 104
imp 2613 2626
* 620 576
s 2628
= 169 2629
imp 2630 89
all 2631
imp 2632 89
* 1 2629
+ 2634 17
= 747 2635
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
imp 2633 2640
imp 2641 89
= 7 2629
imp 2643 89
all 2644
imp 2645 89
+ 2634 5
= 747 2647
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
imp 2646 2652
imp 2653 89
imp 2654 104
imp 2642 2655
all 2656
* 356 747
s 2658
= 169 2659
imp 2660 89
all 2661
imp 2662 89
* 1 2659
+ 2664 17
= 780 2665
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 2663 2670
imp 2671 89
= 7 2659
imp 2673 89
all 2674
imp 2675 89
+ 2664 5
= 780 2677
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 2676 2682
imp 2683 89
imp 2684 104
imp 2672 2685
all 2686
all 2687
= 1114 519
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 517 2693
imp 2694 89
= 1114 674
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 673 2700
imp 2701 89
imp 2702 104
imp 2695 2703
all 2704
all 2705
all 2706
spec 687 252 928
spec 2707 127 2708
spec 2688 17 2709
spec 2657 1 2710
spec 2627 5 2711
= 722 127
imp 2713 89
all 2714
imp 2715 89
= 619 252
imp 2717 89
all 2718
imp 2719 89
imp 2573 2625
imp 2720 2721
imp 740 2020
all 2723
spec 2724 17 928
spec 2722 1 2725
mp 2716 2726 928
mp 2527 2727 928
mp 2598 2712 2728
mp 2586 2729 928
subst 2573 1 5 2730 928
mp 2558 928 2731
intro 2732
gen 2733
mp 2529 2546 2734
intro 2735
dne 2736
intro 2737
intro 2738
intro 2739
gen 2740
gen 2741
gen 2742
gen 2743
gen 2744
gen 2745
gen 2746
mp 814 2512 2747
intro 2748
imp 421 341
imp 302 2750
all 2751
+ 252 17
+ 2753 1
= 2754 5
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 2752 2759
imp 2760 89
imp 2761 89
imp 302 2762
imp 2763 89
imp 2764 89
all 2765
+ 569 112
+ 2767 1
= 2768 5
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 344 2773
imp 2774 89
imp 2775 89
imp 302 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
spec 354 113 928
spec 2781 5 2782
imp 789 251
imp 1160 2784
all 2785
all 2786
imp 2787 89
imp 1178 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 756 707
imp 740 2797
all 2798
all 2799
imp 2800 89
all 2801
+ 252 1
= 2803 5
imp 2804 89
all 2805
imp 2806 89
= 8 252
imp 2808 89
all 2809
imp 2810 89
imp 2811 341
imp 302 2812
all 2813
+ 569 1
= 2815 5
imp 2816 89
all 2817
imp 2818 89
imp 789 707
imp 1160 2820
all 2821
all 2822
imp 2823 89
all 2824
imp 2825 89
imp 2819 2826
imp 2814 2827
imp 302 2828
+ 576 1
= 2830 5
imp 2831 89
all 2832
imp 2833 89
imp 2019 707
imp 568 2835
all 2836
all 2837
imp 2838 89
all 2839
imp 2840 89
imp 2834 2841
imp 344 2842
imp 302 2843
all 2844
+ 747 1
= 2846 5
imp 2847 89
all 2848
imp 2849 89
= 1691 578
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 575 2855
imp 2856 89
imp 2857 707
imp 568 2858
all 2859
all 2860
imp 2861 89
all 2862
imp 2863 89
imp 2850 2864
imp 344 2865
imp 302 2866
all 2867
all 2868
spec 720 127 928
spec 2869 112 2870
spec 2845 17 2871
spec 2829 1 2872
mp 302 2873 928
mp 2752 2874 928
= 2803 2753
imp 2876 89
all 2877
imp 2878 89
= 2815 2767
imp 2880 89
all 2881
imp 2882 89
imp 2772 2819
imp 2883 2884
= 2830 17
imp 2886 89
all 2887
imp 2888 89
imp 108 2834
imp 2889 2890
all 2891
+ 127 5
spec 125 127 928
spec 2892 2893 2894
spec 2885 1 2895
= 2893 2893
spec 2877 5 928
refl 2893
law 2899
mp 2897 2898 2900
intro 2901
mp 2879 2896 2902
mp 2758 2903 928
mp 2807 2875 2904
+ 620 1
= 2906 939
imp 2907 89
all 2908
imp 2909 89
+ 944 252
= 17 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
imp 2910 2916
imp 2917 89
imp 2019 251
imp 934 2919
all 2920
all 2921
imp 2922 89
imp 2918 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
* 620 112
s 2932
= 619 2933
imp 2934 89
all 2935
imp 2936 89
* 1 2933
+ 2938 127
= 5 2939
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
imp 2937 2944
imp 2945 89
= 127 1559
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
imp 1557 2951
imp 2952 89
= 112 1559
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
imp 1557 2958
imp 2959 89
imp 2953 2960
imp 1160 2961
all 2962
all 2963
imp 2964 89
imp 2946 2965
imp 2966 89
imp 2967 89
all 2968
imp 2811 473
imp 302 2970
all 2971
= 8 569
imp 2973 89
all 2974
imp 2975 89
imp 2976 554
imp 302 2977
all 2978
* 846 127
s 2980
= 169 2981
imp 2982 89
all 2983
imp 2984 89
* 1 2981
+ 2986 17
= 5 2987
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 2985 2992
imp 2993 89
= 252 578
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 575 2999
imp 3000 89
imp 3001 592
imp 934 3002
all 3003
all 3004
imp 3005 89
imp 2994 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 337 3011
imp 2979 3012
imp 550 3013
imp 337 425
imp 302 3015
all 3016
= 5 2579
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 2577 3022
imp 3023 89
= 569 749
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 746 3029
imp 3030 89
= 112 749
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 746 3036
imp 3037 89
imp 3031 3038
imp 568 3039
all 3040
all 3041
imp 3042 89
imp 3024 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 421 3048
imp 3017 3049
imp 417 3050
all 3051
spec 608 1 928
spec 607 5 3053
spec 3052 112 3054
spec 3014 17 3055
mp 298 3056 928
mp 2972 3057 928
= 2768 17
imp 3059 89
all 3060
imp 3061 89
= 113 2767
imp 3063 89
all 3064
imp 3065 89
+ 576 127
= 128 3067
imp 3068 89
all 3069
imp 3070 89
+ 3067 1
= 3072 5
imp 3073 89
all 3074
imp 3075 89
imp 3076 692
imp 3071 3077
= 2803 17
imp 3079 89
all 3080
imp 3081 89
imp 108 2807
imp 3082 3083
all 3084
spec 125 17 928
spec 3085 2753 3086
spec 3078 5 3087
+ 17 252
= 3089 2753
spec 3064 252 928
+ 1 112
= 113 3092
spec 15 17 928
spec 3093 252 3094
mp 3090 3091 3095
intro 3096
mp 3066 3088 3097
mp 3062 3098 928
mp 117 3058 3099
+ 846 1
= 3101 1088
imp 3102 89
all 3103
imp 3104 89
+ 1093 569
= 17 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
imp 3105 3111
imp 3112 89
imp 2042 251
imp 1082 3114
all 3115
all 3116
imp 3117 89
imp 3113 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
spec 3124 1 928
imp 789 2960
imp 1160 3128
all 3129
all 3130
imp 3131 89
imp 2946 3132
imp 3133 89
spec 2926 17 928
mp 2946 928 928
= 722 747
imp 3137 89
all 3138
imp 3139 89
= 252 1936
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 1934 3145
imp 3146 89
= 127 1936
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
imp 1934 3152
imp 3153 89
imp 3147 3154
imp 3140 3155
= 252 749
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
imp 746 3161
imp 3162 89
imp 3031 3163
imp 1082 3164
all 3165
spec 3166 5 928
spec 3156 1 3167
mp 1160 3168 928
* 356 780
s 3170
= 7 3171
imp 3172 89
all 3173
imp 3174 89
* 1 3171
+ 3176 5
= 1114 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3175 3182
imp 3183 89
imp 3184 3147
imp 3140 3185
imp 2042 3031
imp 1082 3187
all 3188
spec 3189 5 928
spec 3186 1 3190
mp 1160 3191 928
mp 789 3192 928
mp 2953 3169 3193
intro 3194
intro 3195
gen 3196
gen 3197
mp 3131 3136 3198
intro 3199
mp 3134 3135 3200
intro 3201
mp 2928 3127 3202
intro 3203
intro 3204
mp 2964 928 928
intro 3206
intro 3207
mp 2966 928 3208
intro 3209
dne 3210
mp 2964 3205 3211
intro 3212
intro 3136
intro 3214
mp 2966 928 3215
intro 3216
dne 3217
mp 2946 3213 3218
intro 3219
mp 2967 3220 928
mp 3126 928 3221
intro 3222
gen 3223
mp 2969 3100 3224
intro 3225
dne 3226
mp 2931 928 3227
intro 3228
gen 3229
mp 2802 2905 3230
intro 3231
dne 3232
intro 3233
mp 2758 928 928
intro 3235
intro 3236
mp 2760 928 3237
intro 3238
dne 3239
mp 2758 3234 3240
intro 3241
mp 2752 928 928
intro 3243
intro 3244
mp 2760 928 3245
intro 3246
dne 3247
mp 2752 3242 3248
intro 3249
mp 2761 928 928
intro 3251
intro 3252
mp 2763 928 3253
intro 3254
dne 3255
mp 2761 3250 3256
intro 3257
mp 302 928 928
intro 3259
intro 3260
mp 2763 928 3261
intro 3262
dne 3263
mp 302 3258 3264
intro 3265
mp 2764 3266 928
mp 2796 928 3267
intro 3268
gen 3269
mp 2766 2783 3270
intro 3271
dne 3272
gen 3273
gen 3274
gen 3275
gen 3276
mp 773 2749 3277
intro 3278
= 169 127
imp 3280 89
all 3281
imp 3282 89
imp 756 2960
imp 3283 3284
all 3285
all 3286
imp 3287 89
all 3288
imp 3289 89
imp 337 3290
all 3291
= 25 17
imp 3293 89
all 3294
imp 3295 89
spec 3291 5 928
spec 92 5 928
mp 3296 3297 3298
intro 3299
= 169 618
imp 3301 89
all 3302
imp 3303 89
imp 3304 3284
all 3305
all 3306
imp 3307 89
all 3308
imp 3309 89
imp 480 3310
imp 3291 3311
all 3312
= 2 17
imp 3314 89
all 3315
imp 3316 89
imp 236 708
all 3318
all 3319
imp 3320 89
all 3321
imp 3322 89
imp 3317 3323
ind 3291
= 0 244
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 242 3330
imp 3331 89
imp 1566 3332
imp 236 3333
all 3334
all 3335
spec 3321 0 928
= 169 17
imp 3338 89
all 3339
imp 3340 89
spec 181 5 928
= 722 0
imp 3343 89
all 3344
imp 3345 89
imp 97 1915
imp 3346 3347
= 619 17
imp 3349 89
all 3350
imp 3351 89
= 619 5
imp 3353 89
all 3354
imp 3355 89
imp 108 3356
imp 3352 3357
all 3358
spec 125 6 928
spec 3359 0 3360
spec 3348 5 3361
mp 236 3362 928
spec 97 5 928
mp 3317 3363 3364
mp 3341 3342 3365
intro 3366
dne 3367
intro 3368
intro 3369
gen 3370
gen 3371
mp 3336 3337 3372
intro 3373
intro 3374
mp 3324 3325 3375
mp 337 928 928
= 169 620
imp 3378 89
all 3379
imp 3380 89
imp 789 592
imp 3381 3382
all 3383
all 3384
imp 3385 89
all 3386
imp 3387 89
imp 1943 89
all 3389
imp 756 89
all 3391
imp 3392 89
= 780 244
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 242 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
all 3403
spec 393 252 928
spec 3404 127 3405
spec 3393 5 3406
imp 2019 3038
imp 850 3408
all 3409
all 3410
imp 3411 89
all 3412
imp 3413 89
* 618 252
s 3415
= 169 3416
imp 3417 89
all 3418
imp 3419 89
* 1 3416
+ 3421 17
= 5 3422
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
imp 3420 3427
imp 3428 89
imp 3163 3038
imp 740 3430
all 3431
all 3432
imp 3433 89
imp 3429 3434
imp 3435 89
imp 3436 89
all 3437
= 289 252
imp 3439 89
all 3440
imp 3441 89
= 59 569
imp 3443 89
all 3444
imp 3445 89
imp 2811 3446
imp 302 3447
all 3448
* 620 569
s 3450
= 169 3451
imp 3452 89
all 3453
imp 3454 89
* 1 3451
+ 3456 17
= 5 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 3455 3462
imp 3463 89
= 569 782
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 779 3469
imp 3470 89
= 112 782
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 779 3476
imp 3477 89
imp 3471 3478
imp 1160 3479
all 3480
all 3481
imp 3482 89
imp 3464 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 2811 3488
imp 3449 3489
imp 3442 3490
= 289 569
imp 3492 89
all 3493
imp 3494 89
= 59 576
imp 3496 89
all 3497
imp 3498 89
imp 337 3499
imp 302 3500
all 3501
= 5 2551
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
imp 2550 3507
imp 3508 89
= 576 2012
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
imp 2010 3514
imp 3515 89
= 112 2012
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
imp 2010 3521
imp 3522 89
imp 3516 3523
imp 568 3524
all 3525
all 3526
imp 3527 89
imp 3509 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 2976 3533
imp 3502 3534
imp 3495 3535
all 3536
= 747 578
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 575 3542
imp 3543 89
imp 3544 592
imp 568 3545
all 3546
all 3547
imp 3548 89
imp 564 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 337 3554
imp 557 3555
imp 550 3556
all 3557
all 3558
spec 608 5 928
spec 3559 112 3560
spec 3537 17 3561
spec 3491 1 3562
mp 417 3563 928
= 8 576
imp 3565 89
all 3566
imp 3567 89
imp 3568 3446
imp 302 3569
spec 3570 1 928
mp 302 3571 928
= 128 569
imp 3573 89
all 3574
imp 3575 89
= 25 252
imp 3577 89
all 3578
imp 3579 89
imp 2807 108
imp 3580 3581
spec 125 1 928
spec 124 112 3583
spec 3582 252 3584
mp 421 3585 928
mp 3576 3586 928
mp 2976 3572 3587
intro 3588
intro 3589
gen 3590
mp 428 3564 3591
= 2830 127
imp 3593 89
all 3594
imp 3595 89
imp 2850 108
imp 2161 3597
spec 124 569 3583
spec 3598 112 3599
* 618 576
s 3601
= 7 3602
imp 3603 89
all 3604
imp 3605 89
* 1 3602
+ 3607 5
= 747 3608
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
imp 3606 3613
imp 3614 89
= 8 747
imp 3616 89
all 3617
imp 3618 89
imp 3615 3619
= 8 780
imp 3621 89
all 3622
imp 3623 89
imp 789 3624
all 3625
= 8 1114
imp 3627 89
all 3628
imp 3629 89
imp 2539 3630
all 3631
all 3632
spec 613 569 928
spec 3633 252 3634
spec 3626 17 3635
spec 3620 1 3636
mp 1943 3637 928
mp 3568 3600 3638
mp 3596 3639 928
mp 421 3592 3640
imp 2042 3478
imp 1300 3642
all 3643
all 3644
imp 3645 89
all 3646
imp 3647 89
spec 3646 1 928
= 5 252
imp 3650 89
= 722 576
imp 3652 89
all 3653
imp 3654 89
= 569 2677
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 2676 3660
imp 3661 89
= 127 2677
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 2676 3667
imp 3668 89
imp 3662 3669
imp 3655 3670
= 252 2012
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 2010 3676
imp 3677 89
imp 3516 3678
imp 934 3679
all 3680
spec 3681 5 928
spec 3671 1 3682
mp 740 3683 928
* 356 1114
s 3685
= 7 3686
imp 3687 89
all 3688
imp 3689 89
* 1 3686
+ 3691 5
= 1691 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3690 3697
imp 3698 89
imp 3699 3662
imp 3655 3700
imp 2066 3516
imp 934 3702
all 3703
spec 3704 5 928
spec 3701 1 3705
mp 740 3706 928
mp 2019 3707 928
mp 3163 3684 3708
intro 3709
= 25 569
imp 3711 89
all 3712
imp 3713 89
spec 2165 252 2166
spec 2172 252 2173
mp 850 3716 928
mp 3714 3715 3717
mp 3651 3718 928
mp 740 3710 3719
mp 3038 928 3720
intro 3721
* 6 747
s 3723
= 169 3724
imp 3725 89
all 3726
imp 3727 89
* 1 3724
+ 3729 17
= 127 3730
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
imp 3728 3735
imp 3736 89
subst 2200 5 252 928 2202
* 846 780
s 3739
= 7 3740
imp 3741 89
all 3742
imp 3743 89
* 1 3740
+ 3745 5
= 1114 3746
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
imp 3744 3751
imp 3752 89
* 1086 747
s 3754
= 7 3755
imp 3756 89
all 3757
imp 3758 89
* 1 3755
+ 3760 5
= 127 3761
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
imp 3759 3766
imp 3767 89
= 619 3740
imp 3769 89
all 3770
imp 3771 89
+ 3745 127
= 1114 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 3772 3778
imp 3779 89
* 1086 1114
s 3781
= 2906 3782
imp 3783 89
all 3784
imp 3785 89
* 1 3782
+ 3787 252
= 1691 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 3786 3793
imp 3794 89
= 7 3782
imp 3796 89
all 3797
imp 3798 89
+ 3787 5
= 1691 3800
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
imp 3799 3805
imp 3806 89
= 127 1
imp 3807 3808
imp 3795 3809
* 1515 1691
s 3811
= 169 3812
imp 3813 89
all 3814
imp 3815 89
* 1 3812
+ 3817 17
= 1999 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 3816 3823
imp 3824 89
= 7 3812
imp 3826 89
all 3827
imp 3828 89
+ 3817 5
= 1999 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3829 3835
imp 3836 89
imp 3837 104
imp 3825 3838
all 3839
* 356 1999
s 3841
= 169 3842
imp 3843 89
all 3844
imp 3845 89
* 1 3842
+ 3847 17
= 2097 3848
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
imp 3846 3853
imp 3854 89
= 7 3842
imp 3856 89
all 3857
imp 3858 89
+ 3847 5
= 2097 3860
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
imp 3859 3865
imp 3866 89
imp 3867 104
imp 3855 3868
all 3869
all 3870
= 2118 519
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
imp 517 3876
imp 3877 89
= 2118 674
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
imp 673 3883
imp 3884 89
imp 3885 104
imp 3878 3886
all 3887
all 3888
all 3889
spec 687 780 928
spec 3890 747 3891
spec 3871 252 3892
spec 3840 112 3893
spec 3810 1 3894
mp 3780 3895 928
mp 3753 3896 928
subst 3768 112 1 3897 928
intro 3898
* 6 1114
s 3900
= 169 3901
imp 3902 89
all 3903
imp 3904 89
* 1 3901
+ 3906 17
= 1691 3907
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 3905 3912
imp 3913 89
= 1 569
refl 252
law 3916
subst 3915 252 5 3738 3917
subst 3914 5 252 3918 928
mp 3753 3899 3919
subst 3737 252 5 3738 3920
mp 3038 928 3921
intro 3922
mp 3651 3722 3923
intro 3924
dne 3925
intro 3926
intro 3927
gen 3928
gen 3929
mp 3411 3649 3930
intro 3931
intro 3932
mp 3433 928 928
intro 3934
intro 3935
mp 3435 928 3936
intro 3937
dne 3938
mp 3433 3933 3939
intro 3940
mp 3429 928 928
intro 3942
intro 3943
mp 3435 928 3944
intro 3945
dne 3946
mp 3429 3941 3947
intro 3948
mp 3436 3949 928
mp 3648 928 3950
intro 3951
gen 3952
mp 3438 3641 3953
intro 3954
dne 3955
mp 3414 928 3956
intro 3957
gen 3958
mp 3390 3407 3959
intro 3960
dne 3961
mp 3388 928 3962
intro 3963
gen 3964
mp 3289 3377 3965
intro 3966
dne 3967
intro 3968
= 25 168
imp 3970 89
all 3971
imp 3972 89
imp 186 108
imp 3973 3974
spec 124 193 3583
spec 3975 17 3976
spec 102 1 928
mp 102 3977 3978
mp 480 3979 928
mp 337 3969 3980
intro 3981
intro 3982
gen 3983
mp 3313 3376 3984
mp 3292 3300 3985
intro 3986
intro 3987
intro 3988
gen 3989
gen 3990
gen 3991
gen 3992
mp 721 3279 3993
intro 3994
+ 527 5
= 3996 252
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
imp 673 4001
imp 4002 89
+ 527 17
= 4004 252
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
imp 517 4009
imp 4010 89
= 722 3416
imp 4012 89
all 4013
imp 4014 89
* 3416 1
+ 4016 112
= 4017 569
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
imp 4015 4022
imp 4023 89
= 7 3416
imp 4025 89
all 4026
imp 4027 89
+ 4016 5
= 4029 569
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
imp 4028 4034
imp 4035 89
imp 4036 2162
imp 4024 4037
* 3451 1
+ 4039 17
= 4040 576
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 3455 4045
imp 4046 89
= 7 3451
imp 4048 89
all 4049
imp 4050 89
+ 4039 5
= 4052 576
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
imp 4051 4057
imp 4058 89
imp 4059 104
imp 4047 4060
all 4061
= 644 747
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
imp 643 4067
imp 4068 89
= 362 747
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 360 4074
imp 4075 89
imp 4076 104
imp 4069 4077
all 4078
all 4079
spec 663 127 928
spec 4080 237 4081
spec 4062 5 4082
spec 4038 1 4083
+ 3421 5
= 569 4085
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
imp 4028 4090
imp 4091 89
imp 4092 4036
* 571 1
+ 4094 5
= 4095 576
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 575 4100
imp 4101 89
imp 585 4102
all 4103
= 747 244
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
imp 242 4109
imp 4110 89
= 376 747
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
imp 242 4116
imp 4117 89
imp 4111 4118
all 4119
all 4120
spec 668 127 928
spec 4121 112 4122
spec 4104 17 4123
spec 4093 5 4124
mp 526 4125 928
mp 4011 4084 4126
spec 4093 1 4124
mp 681 4128 928
mp 4003 4127 4129
intro 4130
intro 4131
gen 4132
gen 4133
gen 4134
gen 4135
gen 4136
mp 688 3995 4137
intro 4138
mp 242 928 928
intro 4140
intro 4141
mp 250 928 4142
intro 4143
dne 4144
mp 242 928 4145
mp 248 928 928
intro 4147
intro 4148
mp 250 928 4149
intro 4150
dne 4151
spec 4006 1 928
* 485 5
+ 4154 17
= 4155 1
= 1 252
refl 127
law 4158
subst 4157 127 244 928 4159
= 4155 42
= 527 518
spec 66 238 928
spec 4162 1 4163
refl 376
law 4165
subst 4161 375 243 4164 4166
subst 4156 244 127 4160 4167
mp 377 4153 4168
intro 4169
mp 4008 928 4170
intro 4171
gen 4172
mp 247 4152 4173
intro 4174
dne 4175
mp 380 4146 4176
intro 4177
intro 4178
gen 4179
gen 4180
gen 4181
gen 4182
mp 669 4139 4183
intro 4184
imp 630 89
all 4186
= 112 17
+ 625 17
= 626 4189
+ 1 127
= 4191 3092
= 127 112
imp 4192 4193
+ 1 252
= 4195 13
= 252 5
imp 4196 4197
all 4198
spec 46 112 928
spec 4199 17 4200
spec 4194 625 4201
* 620 17
+ 4203 127
= 4204 1
= 569 1
* 620 1
+ 4207 112
+ 4203 112
= 4208 4209
= 1 5
imp 337 2162
imp 121 4212
spec 214 5 928
spec 4213 1 4214
= 722 620
imp 4216 89
all 4217
imp 4218 89
= 619 846
imp 4220 89
all 4221
imp 4222 89
+ 1164 112
= 4224 569
+ 4207 127
= 4226 569
imp 4227 204
imp 4225 4228
imp 4223 4229
= 2906 1086
imp 4231 89
all 4232
imp 4233 89
+ 938 127
= 4235 576
* 846 1
+ 4237 252
= 4238 576
imp 4239 204
imp 4236 4240
imp 4234 4241
all 4242
= 3101 1515
imp 4244 89
all 4245
imp 4246 89
+ 1087 252
= 4248 747
* 1086 1
+ 4250 17
= 4251 747
imp 4252 204
imp 4249 4253
imp 4247 4254
all 4255
all 4256
= 619 1595
imp 4258 89
all 4259
imp 4260 89
* 1515 5
+ 4262 112
= 4263 780
* 1515 1
+ 4265 17
= 4266 780
imp 4267 204
imp 4264 4268
imp 4261 4269
all 4270
all 4271
all 4272
= 626 1114
= 629 1114
imp 4275 204
imp 4274 4276
imp 624 4277
all 4278
all 4279
all 4280
all 4281
spec 638 252 928
spec 4282 127 4283
spec 4273 17 4284
spec 4257 112 4285
spec 4243 1 4286
spec 4230 5 4287
mp 4219 4288 928
mp 630 4289 928
mp 627 4290 928
mp 108 4215 4291
= 2906 846
imp 4293 89
all 4294
imp 4295 89
= 4204 569
= 4208 569
imp 4298 337
imp 4297 4299
imp 4296 4300
= 3101 1086
imp 4302 89
all 4303
imp 4304 89
+ 938 252
= 4306 576
+ 4237 127
= 4308 576
imp 4309 204
imp 4307 4310
imp 4305 4311
all 4312
= 2235 1515
imp 4314 89
all 4315
imp 4316 89
+ 1087 569
= 4318 747
imp 4319 4253
imp 4317 4320
all 4321
all 4322
spec 4273 112 4284
spec 4323 17 4324
spec 4313 5 4325
spec 4301 1 4326
mp 624 4327 928
mp 627 4328 928
mp 630 4329 928
mp 204 4292 4330
subst 2200 5 1 4331 2202
refl 1
law 4333
subst 4211 1 5 4332 4334
refl 4189
law 4336
subst 4210 5 1 4335 4337
= 1 4224
refl 629
law 4340
subst 4339 629 252 928 4341
subst 4206 629 4189 4338 4342
subst 4205 252 4189 4343 928
mp 4190 4202 4344
mp 4188 928 4345
intro 4346
gen 4347
mp 4187 928 4348
intro 4349
dne 4350
mp 37 928 4351
intro 4352
gen 4353
mp 647 928 4354
intro 4355
dne 4356
intro 4357
mp 655 928 928
intro 4359
intro 4360
mp 657 928 4361
intro 4362
dne 4363
mp 655 4358 4364
intro 4365
mp 360 928 928
intro 4367
intro 4368
mp 657 928 4369
intro 4370
dne 4371
mp 360 4366 4372
intro 4373
mp 658 4374 928
intro 4375
mp 648 928 928
intro 4377
intro 4378
mp 650 928 4379
intro 4380
dne 4381
mp 648 4376 4382
intro 4383
mp 643 928 928
intro 4385
intro 4386
mp 650 928 4387
intro 4388
dne 4389
mp 643 4384 4390
intro 4391
mp 651 4392 928
intro 4393
intro 4394
gen 4395
gen 4396
gen 4397
gen 4398
mp 664 4185 4399
intro 4400
s 4204
+ 4402 1
= 4403 4204
imp 4404 89
all 4405
imp 4406 89
spec 181 626 928
+ 4224 1
= 4409 4204
imp 4410 89
all 4411
imp 4412 89
= 4403 4224
imp 4414 89
all 4415
imp 4416 89
* 846 112
+ 4418 252
s 4419
+ 4420 1
* 846 17
+ 4422 127
= 4421 4423
imp 4424 89
all 4425
imp 4426 89
+ 4423 1
= 4428 5
imp 4429 89
all 4430
imp 4431 89
= 4421 5
imp 4433 89
all 4434
imp 4435 89
imp 4432 4436
imp 4427 4437
* 1086 127
+ 4439 569
s 4440
+ 4441 1
= 4442 17
imp 4443 89
all 4444
imp 4445 89
= 4442 5
imp 4447 89
all 4448
imp 4449 89
imp 108 4450
imp 4446 4451
all 4452
s 626
spec 125 4454 928
spec 4453 629 4455
spec 4438 626 4456
+ 4203 620
+ 4458 1
= 4459 4224
imp 4460 89
all 4461
imp 4462 89
= 4403 4458
imp 4464 89
all 4465
imp 4466 89
+ 4418 846
= 4421 4468
imp 4469 89
all 4470
imp 4471 89
+ 4468 1
= 4473 5
imp 4474 89
all 4475
imp 4476 89
imp 4477 4436
imp 4472 4478
+ 625 618
spec 4453 4480 4455
spec 4479 629 4481
+ 4203 618
+ 4483 1
= 4484 4458
imp 4485 89
all 4486
imp 4487 89
= 4403 4483
imp 4489 89
all 4490
imp 4491 89
+ 4418 620
= 4421 4493
imp 4494 89
all 4495
imp 4496 89
+ 4493 1
= 4498 5
imp 4499 89
all 4500
imp 4501 89
imp 4502 4436
imp 4497 4503
+ 625 356
spec 4453 4505 4455
spec 4504 4480 4506
= 4454 4505
= 4402 1
imp 4509 4436
spec 110 4454 928
spec 4510 4505 4511
= 1 4483
addS 625 112
law 4514
refl 4505
law 4516
subst 4513 4505 4454 4515 4517
mp 4508 4512 4518
mp 4492 4507 4519
+ 4203 1
= 4521 4203
imp 4522 89
all 4523
imp 4524 89
+ 4418 1
= 4526 4418
imp 4527 89
all 4528
imp 4529 89
= 2906 5
imp 4531 89
all 4532
imp 4533 89
+ 4418 5
= 4498 4535
imp 4536 89
all 4537
imp 4538 89
imp 4534 4539
imp 4530 4540
+ 4439 1
= 4542 4439
imp 4543 89
all 4544
imp 4545 89
+ 4439 17
+ 4547 1
+ 4439 5
= 4548 4549
imp 4550 89
all 4551
imp 4552 89
imp 108 4553
imp 4546 4554
all 4555
+ 2349 1
= 4557 112
imp 4558 89
all 4559
imp 4560 89
+ 2349 17
+ 4562 1
= 4563 135
imp 4564 89
all 4565
imp 4566 89
imp 108 4567
imp 4561 4568
all 4569
all 4570
spec 144 625 928
spec 4571 625 4572
spec 4556 356 4573
spec 4541 618 4574
spec 92 625 928
mp 4525 4575 4576
mp 624 4577 928
mp 4488 4520 4578
mp 4467 4482 4579
+ 1164 1
= 4581 4224
imp 4582 89
all 4583
imp 4584 89
= 4459 1164
imp 4586 89
all 4587
imp 4588 89
= 4473 4422
imp 4590 89
all 4591
imp 4592 89
+ 4422 1
= 4594 5
imp 4595 89
all 4596
imp 4597 89
imp 4598 4477
imp 4593 4599
+ 4439 1086
+ 4601 1
= 4602 17
imp 4603 89
all 4604
imp 4605 89
= 4602 5
imp 4607 89
all 4608
imp 4609 89
imp 108 4610
imp 4606 4611
all 4612
spec 125 4480 928
spec 4613 628 4614
spec 4600 629 4615
* 620 168
+ 4617 1
= 4618 1164
imp 4619 89
all 4620
imp 4621 89
= 4459 4617
imp 4623 89
all 4624
imp 4625 89
* 846 356
= 4473 4627
imp 4628 89
all 4629
imp 4630 89
+ 4627 1
= 4632 5
imp 4633 89
all 4634
imp 4635 89
imp 4636 4477
imp 4631 4637
* 618 6
spec 4613 4639 4614
spec 4638 628 4640
= 4480 4639
= 4458 1
imp 4643 4477
spec 110 4480 928
spec 4644 4639 4645
= 1 4617
mulS 618 5
law 4648
refl 4639
law 4650
subst 4647 4639 4480 4649 4651
mp 4642 4646 4652
mp 4626 4641 4653
= 2906 620
imp 4655 89
all 4656
imp 4657 89
= 3101 846
imp 4659 89
all 4660
imp 4661 89
= 4632 938
imp 4663 89
all 4664
imp 4665 89
imp 1915 4666
imp 4662 4667
= 2235 1086
imp 4669 89
all 4670
imp 4671 89
* 1086 17
+ 4673 1
= 4674 1087
imp 4675 89
all 4676
imp 4677 89
imp 108 4678
imp 4672 4679
all 4680
= 2248 112
imp 4682 89
all 4683
imp 4684 89
* 1515 17
+ 4686 1
= 4687 148
imp 4688 89
all 4689
imp 4690 89
imp 108 4691
imp 4685 4692
all 4693
all 4694
spec 157 618 928
spec 4695 618 4696
spec 4681 6 4697
spec 4668 1 4698
spec 92 618 928
mp 4658 4699 4700
mp 186 4701 928
mp 4622 4654 4702
mp 4589 4616 4703
= 629 629
spec 4583 17 928
mp 4705 4706 4341
intro 4707
mp 4585 4704 4708
mp 4463 4580 4709
mp 4417 4457 4710
= 629 626
= 4224 1
imp 4713 4432
spec 110 629 928
spec 4714 626 4715
= 1 4204
refl 626
law 4718
subst 4717 626 252 928 4719
subst 4713 252 626 4720 928
mp 4712 4716 4721
mp 4413 4711 4722
mp 4407 4408 4723
intro 4724
imp 204 89
spec 616 1 928
spec 615 5 4727
mp 4726 4728 928
mp 186 4725 4729
intro 4730
dne 4731
intro 4732
intro 4733
intro 4734
gen 4735
gen 4736
gen 4737
gen 4738
gen 4739
gen 4740
mp 639 4401 4741
intro 4742
imp 4211 89
spec 210 1 928
spec 209 5 4745
imp 345 337
spec 206 5 928
spec 4747 1 4748
mp 200 4749 928
mp 204 4746 4750
imp 2162 121
spec 110 5 928
spec 4752 1 4753
subst 4211 1 5 928 4334
mp 104 4754 4755
mp 108 928 4756
intro 4757
mp 4744 4751 4758
intro 4759
gen 4760
gen 4761
mp 617 4743 4762
intro 4763
+ 5 243
= 4765 127
spec 3578 243 928
* 5 485
+ 17 4768
= 4769 1
= 25 42
spec 15 5 928
spec 4771 243 4772
subst 4770 244 127 4160 4773
mp 4766 4767 4774
intro 4775
mp 3580 928 4776
intro 4777
gen 4778
mp 247 4152 4779
intro 4780
dne 4781
intro 4782
gen 4783
gen 4784
gen 4785
gen 4786
mp 614 4764 4787
intro 4788
= 7 127
imp 4790 89
all 4791
imp 4792 89
* 6 252
s 4794
* 4795 1
* 3416 17
s 4797
= 4796 4798
imp 4799 89
all 4800
imp 4801 89
imp 4793 4802
all 4803
imp 4804 89
all 4805
imp 204 425
imp 302 4807
all 4808
* 6 569
s 4810
* 4811 1
* 1930 17
s 4813
= 4812 4814
imp 4815 89
all 4816
imp 4817 89
imp 480 4818
all 4819
imp 4820 89
all 4821
imp 4822 89
imp 4809 4823
imp 417 4824
spec 499 17 928
spec 4825 5 4826
mp 550 4827 928
mp 557 4828 928
+ 3421 112
= 5 4830
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
imp 4015 4835
imp 4836 89
imp 756 3038
imp 740 4838
all 4839
all 4840
imp 4841 89
imp 4837 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
s 4154
* 484 252
+ 4849 17
* 4848 4850
+ 252 4851
= 4852 519
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
imp 517 4857
imp 4858 89
* 3451 112
s 4860
* 3450 576
+ 4862 127
* 4861 4863
+ 576 4864
= 4865 578
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
imp 575 4870
imp 4871 89
imp 585 4872
imp 568 4873
all 4874
all 4875
imp 4876 89
imp 4859 4877
imp 4878 89
s 375
* 237 127
+ 4881 5
* 4880 4882
+ 127 4883
spec 4845 4884 928
= 25 484
imp 4886 89
all 4887
imp 4888 89
imp 121 2171
spec 175 5 928
spec 4890 237 4891
= 128 484
imp 4893 89
all 4894
imp 4895 89
= 25 127
imp 4897 89
all 4898
imp 4899 89
= 113 252
imp 4901 89
all 4902
imp 4903 89
imp 2807 121
imp 4904 4905
= 128 17
imp 4907 89
all 4908
imp 4909 89
imp 108 692
imp 4910 4911
all 4912
spec 125 5 928
spec 4913 112 4914
spec 4906 237 4915
mp 4900 4916 928
+ 1808 1
= 4918 484
imp 4919 89
all 4920
imp 4921 89
= 128 1808
imp 4923 89
all 4924
imp 4925 89
* 51 252
= 2803 4927
imp 4928 89
all 4929
imp 4930 89
+ 4927 1
= 4932 5
imp 4933 89
all 4934
imp 4935 89
imp 4936 2807
imp 4931 4937
= 2815 17
imp 4939 89
all 4940
imp 4941 89
imp 108 2819
imp 4942 4943
all 4944
spec 125 112 928
spec 4945 1785 4946
spec 4938 237 4947
= 112 1785
imp 3808 2807
spec 110 112 928
spec 4950 1785 4951
= 1 1808
spec 56 112 928
refl 1785
law 4955
subst 4953 1785 112 4954 4956
mp 4949 4952 4957
mp 4926 4948 4958
= 128 127
imp 4960 89
all 4961
imp 4962 89
= 289 356
imp 4964 89
all 4965
imp 4966 89
= 289 618
imp 4968 89
all 4969
imp 4970 89
= 4932 625
imp 4972 89
all 4973
imp 4974 89
imp 2807 4975
imp 4971 4976
= 289 620
imp 4978 89
all 4979
imp 4980 89
+ 1823 1
= 4982 1164
imp 4983 89
all 4984
imp 4985 89
imp 108 4986
imp 4981 4987
all 4988
= 4982 148
imp 4990 89
all 4991
imp 4992 89
imp 108 4993
imp 550 4994
all 4995
all 4996
spec 157 51 928
spec 4997 168 4998
spec 4989 112 4999
spec 4977 112 5000
spec 293 17 928
mp 4967 5001 5002
spec 92 112 928
mp 4963 5003 5004
mp 4922 4959 5005
mp 4896 4917 5006
mp 4889 4892 5007
mp 517 928 5008
* 1 4882
+ 5010 127
* 5011 238
+ 5012 5
= 4884 5013
spec 4854 5011 928
s 527
* 5016 4850
+ 252 5017
* 1 4850
+ 5019 252
* 5020 485
+ 5021 17
= 5018 5022
s 4016
* 3415 569
+ 5025 5
* 5024 5026
+ 569 5027
* 1 5026
+ 5029 569
* 5030 3416
+ 5031 5
= 5028 5032
all 5033
s 4039
* 3450 17
+ 5036 5
* 5035 5037
+ 17 5038
* 1 5037
+ 5040 17
* 5041 3451
+ 5042 5
= 5039 5043
all 5044
all 5045
spec 512 237 928
spec 5046 127 5047
spec 5034 5 5048
spec 5023 1 5049
mp 5014 5015 5050
intro 5051
mp 4856 5009 5052
intro 5053
mp 4859 928 5054
= 4094 4864
imp 5056 89
all 5057
imp 5058 89
* 2514 1
= 5060 5
imp 5061 89
all 5062
imp 5063 89
+ 747 5
= 5065 2551
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
imp 2550 5070
imp 5071 89
imp 5064 5072
imp 2558 5073
+ 5025 112
* 4798 5075
= 169 2560
imp 5077 89
all 5078
imp 5079 89
+ 2565 17
= 780 5081
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
imp 5080 5086
imp 5087 89
* 2560 1
= 5089 5
imp 5090 89
all 5091
imp 5092 89
+ 780 5
= 5094 5081
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
imp 5080 5099
imp 5100 89
imp 5093 5101
imp 5088 5102
all 5103
= 169 3171
imp 5105 89
all 5106
imp 5107 89
+ 3176 17
= 1114 5109
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
imp 5108 5114
imp 5115 89
* 3171 1
= 5117 5
imp 5118 89
all 5119
imp 5120 89
+ 1114 5
= 5122 5109
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
imp 5108 5127
imp 5128 89
imp 5121 5129
imp 5116 5130
all 5131
all 5132
= 1691 519
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 517 5138
imp 5139 89
+ 1691 5
= 5141 519
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
imp 517 5146
imp 5147 89
imp 531 5148
imp 5140 5149
all 5150
all 5151
all 5152
spec 545 569 928
spec 5153 252 5154
spec 5133 5 5155
spec 5104 1 5156
spec 5074 5076 5157
mp 585 5158 928
= 4094 4861
imp 5160 89
all 5161
imp 5162 89
* 846 576
s 5164
* 5165 127
s 5166
= 5060 5167
imp 5168 89
all 5169
imp 5170 89
* 5167 5
= 5060 5172
imp 5173 89
all 5174
imp 5175 89
imp 5171 5176
= 5089 17
imp 5178 89
all 5179
imp 5180 89
= 5089 69
imp 5182 89
all 5183
imp 5184 89
imp 5181 5185
all 5186
spec 322 4795 928
spec 5187 4798 5188
spec 5177 5075 5189
= 7 569
imp 5191 89
all 5192
imp 5193 89
* 6 576
s 5195
* 5196 1
= 5197 5167
imp 5198 89
all 5199
imp 5200 89
imp 5194 5201
spec 5202 5 928
mp 568 5203 928
mp 5163 5190 5204
mp 5059 5159 5205
intro 5206
intro 5207
gen 5208
gen 5209
mp 4876 5055 5210
intro 5211
mp 4879 4885 5212
intro 5213
mp 4847 928 5214
intro 5215
gen 5216
mp 4806 4829 5217
intro 5218
dne 5219
intro 5220
intro 5221
intro 5222
gen 5223
gen 5224
gen 5225
gen 5226
mp 609 4789 5227
intro 5228
mp 517 928 928
intro 5230
intro 5231
mp 525 928 5232
intro 5233
dne 5234
mp 517 928 5235
mp 523 928 928
intro 5237
intro 5238
mp 525 928 5239
intro 5240
dne 5241
+ 569 17
= 5243 4830
imp 5244 89
all 5245
imp 5246 89
= 4016 17
imp 5248 89
all 5249
+ 576 112
+ 3456 127
= 5251 5252
imp 5253 89
all 5254
imp 5255 89
* 8 3416
+ 5257 112
= 5243 5258
spec 5254 8 928
* 18 3451
+ 5261 127
= 3092 5262
* 5 3416
+ 5264 112
= 1 576
refl 569
law 5267
subst 5266 569 5265 928 5268
* 17 3451
+ 5270 127
+ 5271 1
= 5272 5262
= 1 112
* 3451 5
= 1 5275
refl 4016
law 5277
subst 5276 4016 17 928 5278
refl 17
law 5280
subst 5274 17 4016 5279 5281
+ 5271 5275
= 5283 1
* 127 252
* 1 5285
* 1 252
* 5 5285
+ 253 112
+ 5288 5289
+ 5 5290
+ 5287 5291
+ 5286 5292
+ 1 5293
= 1 5262
= 5262 1
+ 5288 253
+ 5 5297
+ 5287 5298
+ 5286 5299
+ 1 5300
+ 5301 112
* 252 569
* 5 5303
* 17 5303
* 17 569
+ 5305 5306
+ 17 5307
+ 1245 5308
+ 5304 5309
+ 5 5310
+ 5311 127
= 5312 1
+ 5300 112
+ 1 5314
+ 5310 127
+ 5 5316
= 5317 8
= 5316 1
+ 5299 112
+ 5286 5320
+ 5309 127
+ 5304 5322
+ 5304 1
= 5323 5324
= 5322 1
+ 5298 112
+ 5287 5327
+ 5308 127
+ 1245 5329
+ 1245 1
= 5330 5331
= 5329 1
+ 5297 112
+ 5 5334
+ 5307 127
+ 17 5336
= 5337 25
+ 5307 1
+ 5306 1
+ 5305 5340
= 5339 5341
* 569 576
* 112 5343
+ 5344 5
+ 5345 1
+ 5344 8
= 5346 5347
all 5348
spec 23 5288 928
spec 5349 253 5350
spec 5342 112 5351
refl 5335
law 5353
subst 5338 5334 5290 5352 5354
+ 5308 1
+ 17 5339
= 5356 5357
+ 112 8
= 159 5359
all 5360
spec 23 5 928
spec 5361 5297 5362
spec 5358 112 5363
subst 5333 5335 5291 5355 5364
refl 5328
law 5366
subst 5332 5327 5291 5365 5367
+ 5309 1
+ 1245 5356
= 5369 5370
* 17 576
+ 5372 5
+ 5373 1
+ 5372 8
= 5374 5375
all 5376
spec 23 5287 928
spec 5377 5298 5378
spec 5371 112 5379
subst 5326 5328 5292 5368 5380
refl 5321
law 5382
subst 5325 5320 5292 5381 5383
+ 5310 1
+ 5304 5369
= 5385 5386
* 17 5343
+ 5388 5
+ 5389 1
+ 5388 8
= 5390 5391
all 5392
spec 23 5286 928
spec 5393 5299 5394
spec 5387 112 5395
subst 5319 5321 5293 5384 5396
refl 5315
law 5398
subst 5318 5314 5293 5397 5399
+ 5311 1
+ 5 5385
= 5401 5402
spec 23 1 928
spec 22 5300 5404
spec 5403 112 5405
subst 5313 5315 5294 5400 5406
= 5262 4191
= 5261 1
+ 5285 252
+ 51 5410
* 13 5411
+ 5 17
+ 5303 569
+ 51 5414
* 5413 5415
= 5416 1
+ 5286 5287
+ 1 5418
+ 5419 5298
+ 5304 1245
+ 5 5421
+ 5422 5308
= 5423 1
+ 5418 5298
+ 1 5425
+ 5421 5308
+ 5 5427
= 5428 8
+ 5421 1
+ 5304 5331
= 5430 5431
spec 5393 5287 5394
spec 5432 5298 5433
refl 5426
law 5435
subst 5429 5425 5300 5434 5436
+ 5422 1
+ 5 5430
= 5438 5439
spec 22 5418 5404
spec 5440 5298 5441
subst 5424 5426 5301 5437 5442
* 1 5411
* 5 5411
+ 5444 5445
* 5 5415
* 17 5415
+ 5447 5448
= 5449 1
+ 5419 5445
+ 5422 5448
= 5452 5438
= 5448 1
* 5 51
* 5 5410
+ 5455 5456
* 17 51
* 17 5414
+ 5458 5459
= 5460 1
+ 5 5456
+ 17 5459
= 5463 25
+ 5303 1
* 17 5465
+ 5305 70
= 5466 5467
* 112 8
+ 148 311
= 5469 5470
all 5471
spec 74 5 928
spec 5472 5285 5473
spec 5468 252 5474
refl 5462
law 5476
subst 5464 5456 5297 5475 5477
+ 1 5459
= 5460 5479
spec 53 5 928
refl 5457
law 5482
subst 5480 5455 5 5481 5483
subst 5461 5462 5298 5478 5484
* 17 289
+ 5458 70
= 5486 5487
spec 5472 51 5473
spec 5488 5410 5489
subst 5454 5457 5298 5485 5490
refl 5451
law 5492
subst 5453 5445 5298 5491 5493
+ 1 5448
= 5449 5495
= 5447 1
* 1 5410
+ 52 5498
* 5 5414
+ 5455 5500
= 5501 1
+ 1 5498
+ 5 5500
= 5504 8
* 5 5465
+ 5304 59
= 5506 5507
spec 74 1 928
spec 73 5285 5509
spec 5508 252 5510
refl 5503
law 5512
subst 5505 5498 5418 5511 5513
+ 1 5500
= 5501 5515
spec 53 1 928
refl 5499
law 5518
subst 5516 52 1 5517 5519
subst 5502 5503 5419 5514 5520
* 5 289
+ 5455 59
= 5522 5523
spec 73 51 5509
spec 5524 5410 5525
subst 5497 5499 5419 5521 5526
refl 5446
law 5528
subst 5496 5444 5419 5527 5529
subst 5450 5451 5420 5494 5530
* 5413 1
+ 59 70
= 5532 5533
spec 80 1 928
spec 79 5 5535
spec 5534 5411 5536
subst 5417 5446 5420 5531 5537
subst 5417 5420 5301 5443 5538
* 13 3416
* 5413 3451
= 5541 5532
= 3451 1
+ 5410 51
+ 5414 51
= 5545 1
+ 51 252
+ 5285 5547
+ 5303 289
+ 51 5465
= 5549 5550
+ 5343 8
+ 5343 1
+ 5 5553
= 5552 5554
all 5555
spec 34 5285 928
spec 5556 51 5557
spec 5551 252 5558
+ 252 51
+ 5285 5560
+ 569 51
+ 5303 5562
= 5563 5465
+ 1 569
= 2815 5565
spec 15 252 928
spec 5566 51 5567
refl 5561
law 5569
subst 5564 5560 5547 5568 5570
+ 5414 1
+ 5303 2815
= 5572 5573
+ 5343 5
+ 5575 1
= 5576 5552
all 5577
spec 23 5285 928
spec 5578 252 5579
spec 5574 51 5580
subst 5546 5561 5548 5571 5581
subst 5546 5548 5411 5559 5582
s 5410
= 1 5545
+ 5410 0
s 5586
+ 5414 0
s 5588
= 5589 193
add0 5410
law 5591
refl 5587
law 5593
subst 5590 5586 5410 5592 5594
addS 5410 0
law 5596
subst 5546 5587 5584 5595 5597
refl 5544
law 5599
subst 5585 5544 5584 5598 5600
= 3451 193
= 3450 1
+ 51 127
* 5604 252
* 5547 569
= 5606 1
+ 252 5285
spec 5566 5285 5567
+ 4927 5285
* 51 569
+ 5611 5303
+ 1 5303
= 5612 5613
spec 56 252 928
refl 5610
law 5616
subst 5614 4927 252 5615 5617
* 5547 1
* 252 1
+ 55 5620
= 5619 5621
+ 51 5
* 5623 1
+ 55 59
= 5624 5625
all 5626
spec 80 51 928
spec 5627 127 5628
spec 5622 252 5629
subst 5607 5610 5608 5618 5630
subst 5607 5608 5410 5609 5631
* 1 569
= 3450 5633
= 620 1
+ 127 51
= 2803 4195
spec 15 127 928
spec 5637 51 5638
= 1 5560
= 5560 1
+ 127 0
s 5642
+ 252 0
s 5644
= 5645 193
add0 127
law 5647
refl 5643
law 5649
subst 5646 5642 127 5648 5650
addS 127 0
law 5652
subst 5641 5643 618 5651 5653
refl 5636
law 5655
subst 5640 5636 618 5654 5656
subst 5635 5636 5604 5639 5657
refl 3415
law 5659
subst 5634 618 5604 5658 5660
subst 5603 5605 5410 5632 5661
refl 3416
law 5663
subst 5602 3415 5410 5662 5664
subst 5543 5584 5544 5601 5665
subst 5543 5544 5411 5583 5666
refl 5540
law 5668
subst 5542 3416 5411 5667 5669
= 5261 3456
spec 4771 1 4772
refl 5257
law 5673
subst 5671 8 13 5672 5674
subst 5409 5540 5412 5670 5675
subst 5409 5412 5301 5539 5676
refl 5258
law 5678
subst 5408 5257 5301 5677 5679
subst 5296 5302 5294 5407 5680
subst 5295 5258 5294 5681 5679
+ 5291 5419
+ 5306 127
+ 5305 5684
+ 17 5685
+ 5686 5422
= 5687 1
+ 5287 5290
+ 5286 5689
+ 1 5690
+ 5 5691
+ 1245 5685
+ 5304 5693
+ 5 5694
+ 17 5695
= 5696 1
+ 5 5690
+ 1 5698
+ 17 5694
+ 5 5700
= 5701 8
= 5700 1
+ 5 5689
+ 5286 5704
+ 17 5693
+ 5304 5706
= 5707 5324
+ 17 5331
+ 1245 25
= 5709 5710
+ 5 113
= 5359 5712
all 5713
spec 34 5 928
spec 5714 5287 5715
spec 5711 5290 5716
refl 5705
law 5718
subst 5708 5704 5292 5717 5719
+ 17 5324
+ 5304 25
= 5721 5722
spec 5714 5286 5715
spec 5723 5689 5724
subst 5703 5705 5293 5720 5725
refl 5699
law 5727
subst 5702 5698 5293 5726 5728
spec 5714 1 5715
spec 32 5690 5730
subst 5697 5699 5294 5729 5731
+ 5290 5419
+ 5 5733
+ 5685 5422
+ 17 5735
= 5736 25
= 5735 1
+ 5287 5289
+ 5286 5739
+ 1 5740
+ 5288 5741
+ 1245 5684
+ 5304 5743
+ 5 5744
+ 5305 5745
= 5746 1
+ 5288 5740
+ 1 5748
+ 5305 5744
+ 5 5750
= 5751 8
= 5750 1
+ 5288 5739
+ 5286 5754
+ 5305 5743
+ 5304 5756
= 5757 5324
+ 5305 5331
+ 5305 1
+ 1245 5760
= 5759 5761
+ 5344 1
+ 5 5763
= 5347 5764
all 5765
spec 34 5288 928
spec 5766 5287 5767
spec 5762 5289 5768
refl 5755
law 5770
subst 5758 5754 5689 5769 5771
+ 5305 5324
+ 5304 5760
= 5773 5774
spec 5766 5286 5767
spec 5775 5739 5776
subst 5753 5755 5690 5772 5777
refl 5749
law 5779
subst 5752 5748 5690 5778 5780
+ 5305 8
+ 5 5760
= 5782 5783
spec 5766 1 5767
spec 5784 5740 5785
subst 5747 5749 5691 5781 5786
+ 5289 5419
+ 5288 5788
+ 5684 5422
+ 5305 5790
= 5791 5760
= 5790 1
+ 5287 112
+ 5286 5794
+ 1 5795
+ 253 5796
+ 1245 127
+ 5304 5798
+ 5 5799
+ 5306 5800
= 5801 1
+ 253 5795
+ 1 5803
+ 5306 5799
+ 5 5805
= 5806 8
= 5805 1
+ 253 5794
+ 5286 5809
+ 5306 5798
+ 5304 5811
= 5812 5324
+ 5306 5331
+ 1245 5340
= 5814 5815
+ 1441 8
+ 1441 1
+ 5 5818
= 5817 5819
all 5820
spec 34 253 928
spec 5821 5287 5822
spec 5816 112 5823
refl 5810
law 5825
subst 5813 5809 5739 5824 5826
+ 5306 5324
+ 5304 5340
= 5828 5829
spec 5821 5286 5822
spec 5830 5794 5831
subst 5808 5810 5740 5827 5832
refl 5804
law 5834
subst 5807 5803 5740 5833 5835
+ 5306 8
+ 5 5340
= 5837 5838
spec 5821 1 5822
spec 5839 5795 5840
subst 5802 5804 5741 5836 5841
+ 112 5419
+ 253 5843
+ 127 5422
+ 5306 5845
= 5846 5340
= 5845 1
+ 112 5418
+ 1 5849
+ 127 5421
+ 5 5851
= 5852 8
= 5851 1
+ 112 5287
+ 5286 5855
+ 127 1245
+ 5304 5857
= 5858 5324
= 128 4191
spec 15 112 928
spec 5860 5287 5861
refl 5856
law 5863
subst 5859 5855 5794 5862 5864
+ 127 5324
+ 5304 128
= 5866 5867
+ 252 8
+ 5 2803
= 5869 5870
all 5871
spec 34 112 928
spec 5872 5286 5873
spec 5868 5287 5874
subst 5854 5856 5795 5865 5875
refl 5850
law 5877
subst 5853 5849 5795 5876 5878
+ 127 8
+ 5 128
= 5880 5881
spec 5872 1 5873
spec 5882 5418 5883
subst 5848 5850 5796 5879 5884
refl 5844
law 5886
subst 5847 5843 5796 5885 5887
+ 5684 1
+ 5306 128
= 5889 5890
+ 1441 5
+ 5892 1
= 5893 5817
all 5894
spec 23 253 928
spec 5895 112 5896
spec 5891 5419 5897
subst 5793 5844 5797 5888 5898
subst 5793 5797 5741 5842 5899
refl 5789
law 5901
subst 5792 5788 5741 5900 5902
+ 5685 1
+ 5305 5889
= 5904 5905
spec 5349 5289 5350
spec 5906 5419 5907
subst 5738 5789 5742 5903 5908
subst 5738 5742 5691 5787 5909
refl 5734
law 5911
subst 5737 5733 5691 5910 5912
+ 5686 1
+ 17 5904
= 5914 5915
spec 5361 5290 5362
spec 5916 5419 5917
subst 5688 5734 5692 5913 5918
subst 5688 5692 5294 5732 5919
+ 5291 4016
+ 5686 5275
= 5922 5914
= 5275 1
* 5411 1
* 5415 5
= 5926 1
* 5410 1
+ 55 5928
* 5414 5
+ 218 5930
= 5931 1
+ 1 5928
+ 5 5930
= 5934 8
= 5930 1
* 5285 1
+ 5937 5620
* 5303 5
* 569 5
+ 5939 5940
= 5941 1
+ 5286 5620
+ 5304 5940
= 5944 5324
* 569 1
= 5946 5633
spec 66 252 928
spec 5947 1 5948
refl 5943
law 5950
subst 5945 5620 5287 5949 5951
+ 1 5940
= 5941 5953
= 5939 1
* 127 5287
* 252 1245
= 5957 1
* 1 127
* 5959 252
* 253 1
* 5 5620
= 5961 5962
spec 86 1 928
spec 85 127 5964
spec 5963 252 5965
* 127 1
* 5967 252
* 252 5
* 5969 569
= 5970 5633
= 5620 5287
spec 66 127 928
spec 5972 1 5973
refl 5968
law 5975
subst 5971 5967 5959 5974 5976
= 1 5970
* 5969 1
* 252 59
= 5979 5980
* 5940 1
* 569 59
= 5982 5983
all 5984
spec 86 127 928
spec 5985 1 5986
spec 5981 252 5987
subst 5978 5968 5956 5988 5976
subst 5958 5968 5960 5977 5989
subst 5958 5960 5286 5966 5990
* 127 5620
* 252 5940
= 5993 5620
refl 5992
law 5995
subst 5994 5620 5287 5949 5996
* 5303 1
* 252 5946
= 5998 5999
spec 5985 252 5986
spec 6000 1 6001
subst 5955 5992 5956 5997 6002
subst 5955 5956 5286 5991 6003
refl 5938
law 6005
subst 5954 5937 5286 6004 6006
subst 5942 5943 5418 5952 6007
* 5414 1
+ 5998 5946
= 6009 6010
* 5575 1
* 5343 1
+ 6013 59
= 6012 6014
all 6015
spec 80 5285 928
spec 6016 252 6017
spec 6011 1 6018
subst 5936 5938 5418 6008 6019
refl 5933
law 6021
subst 5935 5928 5418 6020 6022
+ 1 5930
= 5931 6024
spec 56 1 928
refl 5929
law 6027
subst 6025 55 1 6026 6028
subst 5932 5933 5419 6023 6029
* 5415 1
+ 55 6009
= 6031 6032
spec 5627 5410 5628
spec 6033 1 6034
subst 5927 5929 5419 6030 6035
= 5275 64
subst 6037 3416 5411 5667 5278
subst 5924 5925 5419 6036 6038
refl 5921
law 6040
subst 5923 4016 5419 6039 6041
+ 1 5275
= 5283 6043
= 5271 1
= 5271 4191
= 5270 1
= 5270 70
refl 5264
law 6049
subst 6048 3416 5411 5667 6050
subst 6047 5445 5298 5491 6051
refl 5265
law 6053
subst 6046 5264 5298 6052 6054
subst 6045 5327 5291 5365 6055
+ 5265 4016
refl 6057
law 6058
subst 6044 5265 5291 6056 6059
subst 5284 5921 5683 6042 6060
subst 5284 5683 5294 5920 6061
subst 5284 5294 5258 5682 6062
subst 5273 4016 17 5282 6063
subst 5263 5265 569 5269 6064
mp 5259 5260 6065
intro 6066
mp 5256 928 6067
intro 6068
gen 6069
mp 5250 928 6070
intro 6071
dne 6072
mp 5247 928 6073
intro 6074
gen 6075
mp 522 5242 6076
intro 6077
dne 6078
mp 536 5236 6079
intro 6080
intro 6081
intro 6082
gen 6083
gen 6084
gen 6085
gen 6086
gen 6087
mp 546 5229 6088
intro 6089
* 127 112
+ 6091 17
* 723 6092
+ 112 6093
= 6094 1
* 5 112
* 1 6096
* 17 112
* 1 6098
* 112 112
* 17 6100
* 1 6101
+ 17 6098
+ 5 6103
+ 6102 6104
+ 6099 6105
+ 6097 6106
+ 64 6107
* 5 6092
+ 6109 112
* 6110 618
+ 6111 17
= 1 6112
= 6112 1
+ 6102 6103
+ 6099 6115
+ 6097 6116
+ 64 6117
+ 6118 5
* 5 17
* 5 1613
* 112 127
* 5 6122
* 127 127
* 112 6124
* 5 6125
+ 112 6122
+ 6126 6127
+ 6123 6128
+ 6121 6129
+ 6120 6130
+ 6131 17
= 6132 1
+ 6117 5
+ 64 6134
+ 6130 17
+ 6120 6136
+ 6120 1
= 6137 6138
= 6136 1
+ 6116 5
+ 6097 6141
+ 6129 17
+ 6121 6143
+ 6121 1
= 6144 6145
= 6143 1
+ 6115 5
+ 6099 6148
+ 6128 17
+ 6123 6150
+ 6123 1
= 6151 6152
= 6150 1
+ 6103 5
+ 6102 6155
+ 6127 17
+ 6126 6157
+ 6126 1
= 6158 6159
= 6157 1
+ 5 6098
+ 17 6162
+ 112 25
+ 17 113
= 6164 6165
all 5882
spec 34 17 928
spec 6167 5 6168
spec 6166 6098 6169
+ 6098 5
+ 17 6171
+ 6122 17
+ 112 6173
= 6174 113
+ 6122 1
+ 1 6122
= 6176 6177
spec 15 6098 928
spec 6178 5 6179
refl 6172
law 6181
subst 6175 6171 6162 6180 6182
+ 6127 1
+ 112 6176
= 6184 6185
+ 2893 1
= 6187 5880
all 6188
spec 23 17 928
spec 6189 6098 6190
spec 6186 5 6191
subst 6161 6172 6163 6183 6192
subst 6161 6163 6104 6170 6193
refl 6156
law 6195
subst 6160 6155 6104 6194 6196
+ 6128 1
+ 6126 6184
= 6198 6199
* 252 252
* 127 6201
* 17 6202
+ 6203 5
+ 6204 1
+ 6203 8
= 6205 6206
all 6207
spec 23 6102 928
spec 6208 6103 6209
spec 6200 5 6210
subst 6154 6156 6105 6197 6211
refl 6149
law 6213
subst 6153 6148 6105 6212 6214
+ 6129 1
+ 6123 6198
= 6216 6217
* 17 5285
+ 6219 5
+ 6220 1
+ 6219 8
= 6221 6222
all 6223
spec 23 6099 928
spec 6224 6115 6225
spec 6218 5 6226
subst 6147 6149 6106 6215 6227
refl 6142
law 6229
subst 6146 6141 6106 6228 6230
+ 6130 1
+ 6121 6216
= 6232 6233
* 17 854
+ 6235 5
+ 6236 1
+ 6235 8
= 6237 6238
all 6239
spec 23 6097 928
spec 6240 6116 6241
spec 6234 5 6242
subst 6140 6142 6107 6231 6243
refl 6135
law 6245
subst 6139 6134 6107 6244 6246
+ 6131 1
+ 6120 6232
= 6248 6249
+ 6171 1
+ 6098 8
= 6251 6252
all 6253
spec 23 64 928
spec 6254 6117 6255
spec 6250 5 6256
subst 6133 6135 6108 6247 6257
= 6112 42
= 6111 1
+ 6099 17
+ 64 6261
+ 51 112
* 6262 6263
+ 6123 112
+ 6120 6265
* 6266 5604
= 6267 1
+ 64 6097
+ 6269 6116
+ 6120 6121
+ 6271 1
+ 6120 6145
= 6272 6273
spec 6254 6097 6255
spec 6274 6116 6275
* 64 6263
* 6261 6263
+ 6277 6278
* 6120 5604
* 6265 5604
+ 6280 6281
= 6282 1
+ 6269 6278
+ 6271 6281
= 6285 6272
= 6281 1
+ 6099 6102
+ 6288 6103
+ 6123 6126
+ 6290 1
+ 6123 6159
= 6291 6292
spec 6224 6102 6225
spec 6293 6103 6294
* 6099 6263
* 17 6263
+ 6296 6297
* 6123 5604
* 112 5604
+ 6299 6300
= 6301 1
+ 6288 6297
+ 6290 6300
= 6304 6291
= 6300 1
+ 5458 6098
* 112 51
+ 6308 6122
= 6309 6177
spec 53 17 928
refl 6307
law 6312
subst 6310 5458 17 6311 6313
* 112 289
+ 6308 311
= 6315 6316
* 127 8
* 127 5
+ 6319 5967
= 6318 6320
all 6321
spec 74 17 928
spec 6322 51 6323
spec 6317 112 6324
subst 6306 6307 6103 6314 6325
refl 6303
law 6327
subst 6305 6297 6103 6326 6328
+ 1 6300
= 6301 6330
= 6299 1
* 6099 51
* 6099 112
+ 6333 6334
* 6123 51
* 6123 127
+ 6336 6337
= 6338 1
+ 6099 6334
+ 6123 6337
= 6341 6152
= 6337 1
* 6098 112
* 1 6344
* 6122 127
* 5 6346
= 6347 59
* 6122 1
* 112 5967
= 6349 6350
* 6319 1
* 127 59
= 6352 6353
all 6354
spec 86 17 928
spec 6355 112 6356
spec 6351 112 6357
refl 6345
law 6359
subst 6348 6344 6101 6358 6360
* 6123 1
* 5 6349
= 6362 6363
spec 85 6098 5964
spec 6364 112 6365
subst 6343 6345 6102 6361 6366
refl 6340
law 6368
subst 6342 6334 6102 6367 6369
+ 1 6337
= 6338 6371
spec 53 6099 928
refl 6335
law 6374
subst 6372 6333 6099 6373 6375
subst 6339 6340 6288 6370 6376
* 6123 289
+ 6336 6362
= 6378 6379
* 6219 8
* 6219 5
* 6219 1
+ 6382 6383
= 6381 6384
all 6385
spec 74 6099 928
spec 6386 51 6387
spec 6380 112 6388
subst 6332 6335 6288 6377 6389
refl 6298
law 6391
subst 6331 6296 6288 6390 6392
subst 6302 6303 6289 6329 6393
* 6265 1
+ 6362 311
= 6395 6396
* 6220 1
+ 6383 59
= 6398 6399
all 6400
spec 80 6099 928
spec 6401 17 6402
spec 6397 6263 6403
subst 6287 6298 6289 6394 6404
subst 6287 6289 6116 6295 6405
refl 6284
law 6407
subst 6286 6278 6116 6406 6408
+ 1 6281
= 6282 6410
= 6280 1
* 64 51
* 64 112
+ 6413 6414
* 6120 51
* 6120 127
+ 6416 6417
= 6418 1
+ 64 6414
+ 6120 6417
= 6421 6138
* 6120 1
* 5 70
= 6423 6424
spec 85 5 5964
spec 6425 112 6426
refl 6420
law 6428
subst 6422 6414 6097 6427 6429
+ 1 6417
= 6418 6431
spec 53 64 928
refl 6415
law 6434
subst 6432 6413 64 6433 6435
subst 6419 6420 6269 6430 6436
* 6120 289
+ 6416 6423
= 6438 6439
* 6098 8
* 6098 5
* 6098 1
+ 6442 6443
= 6441 6444
all 6445
spec 74 64 928
spec 6446 51 6447
spec 6440 112 6448
subst 6412 6415 6269 6437 6449
refl 6279
law 6451
subst 6411 6277 6269 6450 6452
subst 6283 6284 6270 6409 6453
* 6266 1
+ 6423 6395
= 6455 6456
* 6171 1
+ 6443 59
= 6458 6459
all 6460
spec 80 64 928
spec 6461 6261 6462
spec 6457 6263 6463
subst 6268 6279 6270 6454 6464
subst 6268 6270 6118 6276 6465
* 6262 356
* 6266 618
= 6468 6455
= 618 1
+ 112 51
spec 5860 51 5861
= 1 5636
= 5636 1
+ 112 0
s 6475
= 5643 193
add0 112
law 6478
refl 6476
law 6480
subst 6477 6475 112 6479 6481
addS 112 0
law 6483
subst 6474 6476 356 6482 6484
refl 6471
law 6486
subst 6473 6471 356 6485 6487
subst 6470 6471 6263 6472 6488
refl 6467
law 6490
subst 6469 356 6263 6489 6491
* 1 618
= 6111 6493
= 6110 1
+ 64 6099
+ 6496 17
+ 6120 6123
+ 6498 1
+ 6120 6152
= 6499 6500
spec 6254 6099 6255
spec 6501 17 6502
= 6110 3092
= 6109 1
* 1 6162
* 5 25
+ 6120 59
= 6507 6508
spec 73 5 5509
spec 6509 6098 6510
= 6109 59
= 6092 1
= 6092 42
= 5967 5959
spec 66 112 928
spec 6515 17 6516
refl 502
law 6518
subst 6514 406 6098 6517 6519
subst 6513 6171 6162 6180 6520
refl 505
law 6522
subst 6512 502 6162 6521 6523
subst 6505 6506 6496 6511 6524
refl 506
law 6526
subst 6504 505 6496 6525 6527
subst 6495 6497 6262 6503 6528
refl 507
law 6530
subst 6494 506 6262 6529 6531
subst 6260 6467 6264 6492 6532
subst 6260 6264 6118 6466 6533
refl 508
law 6535
subst 6259 507 6118 6534 6536
subst 6114 6119 6108 6258 6537
subst 6113 508 6108 6538 6536
+ 6102 6162
+ 6099 6540
+ 6097 6541
+ 64 6542
+ 17 6543
+ 17 6122
+ 6126 6545
+ 6123 6546
+ 6121 6547
+ 6120 6548
+ 112 6549
= 6550 1
+ 17 6542
+ 64 6552
+ 112 6548
+ 6120 6554
= 6555 6138
= 6554 1
+ 17 6541
+ 6097 6558
+ 112 6547
+ 6121 6560
= 6561 6145
= 6560 1
+ 17 6540
+ 6099 6564
+ 112 6546
+ 6123 6566
= 6567 6152
= 6566 1
+ 6102 6163
+ 112 6545
+ 6126 6571
= 6572 6159
refl 6570
law 6574
subst 6573 6163 6104 6170 6575
+ 112 6159
+ 6126 113
= 6577 6578
spec 6167 6102 6168
spec 6579 6162 6580
subst 6569 6570 6105 6576 6581
refl 6565
law 6583
subst 6568 6564 6105 6582 6584
+ 112 6152
+ 6123 113
= 6586 6587
spec 6167 6099 6168
spec 6588 6540 6589
subst 6563 6565 6106 6585 6590
refl 6559
law 6592
subst 6562 6558 6106 6591 6593
+ 112 6145
+ 6121 113
= 6595 6596
spec 6167 6097 6168
spec 6597 6541 6598
subst 6557 6559 6107 6594 6599
refl 6553
law 6601
subst 6556 6552 6107 6600 6602
+ 112 6138
+ 6120 113
= 6604 6605
spec 6167 64 6168
spec 6606 6542 6607
subst 6551 6553 6108 6603 6608
= 6094 113
= 6093 1
* 1 112
+ 1 6612
+ 51 6613
* 6614 6162
* 5 127
+ 5 6616
+ 51 6617
* 6618 6545
= 6619 1
+ 6097 6288
+ 64 6621
+ 6162 6622
+ 6121 6290
+ 6120 6624
+ 6545 6625
= 6626 1
+ 6102 6098
+ 6099 6628
+ 6097 6629
+ 64 6630
+ 5 6631
+ 6126 6122
+ 6123 6633
+ 6121 6634
+ 6120 6635
+ 17 6636
= 6637 1
+ 5 6630
+ 64 6639
+ 17 6635
+ 6120 6641
= 6642 6138
= 6641 1
+ 5 6629
+ 6097 6645
+ 17 6634
+ 6121 6647
= 6648 6145
= 6647 1
+ 5 6628
+ 6099 6651
+ 17 6633
+ 6123 6653
= 6654 6152
+ 17 6159
+ 6126 25
= 6656 6657
spec 5714 6102 5715
spec 6658 6098 6659
refl 6652
law 6661
subst 6655 6651 6540 6660 6662
+ 17 6152
+ 6123 25
= 6664 6665
spec 5714 6099 5715
spec 6666 6628 6667
subst 6650 6652 6541 6663 6668
refl 6646
law 6670
subst 6649 6645 6541 6669 6671
+ 17 6145
+ 6121 25
= 6673 6674
spec 5714 6097 5715
spec 6675 6629 6676
subst 6644 6646 6542 6672 6677
refl 6640
law 6679
subst 6643 6639 6542 6678 6680
+ 17 6138
+ 6120 25
= 6682 6683
spec 5714 64 5715
spec 6684 6630 6685
subst 6638 6640 6543 6681 6686
+ 6098 6622
+ 5 6688
+ 6122 6625
+ 17 6690
= 6691 25
= 6690 1
+ 6098 6621
+ 64 6694
+ 6122 6624
+ 6120 6696
= 6697 6138
= 6696 1
+ 6098 6288
+ 6097 6700
+ 6122 6290
+ 6121 6702
= 6703 6145
= 6702 1
+ 6098 6102
+ 6099 6706
+ 6122 6126
+ 6123 6708
= 6709 6152
spec 6178 6102 6179
refl 6707
law 6712
subst 6710 6706 6628 6711 6713
+ 6122 6152
+ 6123 6176
= 6715 6716
+ 5285 8
+ 5285 1
+ 5 6719
= 6718 6720
all 6721
spec 34 6098 928
spec 6722 6099 6723
spec 6717 6102 6724
subst 6705 6707 6629 6714 6725
refl 6701
law 6727
subst 6704 6700 6629 6726 6728
+ 6122 6145
+ 6121 6176
= 6730 6731
spec 6722 6097 6723
spec 6732 6288 6733
subst 6699 6701 6630 6729 6734
refl 6695
law 6736
subst 6698 6694 6630 6735 6737
+ 6122 6138
+ 6120 6176
= 6739 6740
spec 6722 64 6723
spec 6741 6621 6742
subst 6693 6695 6631 6738 6743
refl 6689
law 6745
subst 6692 6688 6631 6744 6746
+ 6545 1
+ 17 6176
= 6748 6749
spec 5361 6098 5362
spec 6750 6622 6751
subst 6627 6689 6632 6747 6752
subst 6627 6632 6543 6687 6753
* 51 6162
* 6613 6162
+ 6755 6756
* 51 6545
* 6617 6545
+ 6758 6759
= 6760 1
+ 6162 6756
+ 6545 6759
= 6763 6748
= 6759 1
+ 6097 6102
+ 6496 6766
+ 6121 6126
+ 6498 6768
= 6769 1
+ 6099 6766
+ 64 6771
+ 6123 6768
+ 6120 6773
= 6774 6138
+ 6123 6145
+ 6121 6152
= 6776 6777
+ 6219 1
+ 5 6779
= 6222 6780
all 6781
spec 34 6099 928
spec 6782 6097 6783
spec 6778 6102 6784
refl 6772
law 6786
subst 6775 6771 6621 6785 6787
spec 6501 6766 6502
subst 6770 6772 6622 6788 6789
* 6612 6162
+ 6506 6791
* 5 6545
* 6616 6545
+ 6793 6794
= 6795 1
+ 6496 6791
+ 6498 6794
= 6798 6499
= 6794 1
* 6612 5
* 6612 6098
+ 6801 6802
* 6616 17
* 6616 6122
+ 6804 6805
= 6806 1
+ 6097 6802
+ 6121 6805
= 6809 6145
= 6805 1
* 112 6098
* 1 6812
* 127 6122
* 5 6814
= 6815 59
= 6814 1
* 406 112
* 6091 127
= 6819 5959
refl 6818
law 6821
subst 6820 406 6098 6517 6822
= 1 6819
* 6091 1
* 127 311
= 6825 6826
all 5981
spec 86 112 928
spec 6828 17 6829
spec 6827 112 6830
subst 6824 6818 6812 6831 6822
subst 6817 6818 6344 6823 6832
subst 6817 6344 6101 6358 6833
refl 6813
law 6835
subst 6816 6812 6101 6834 6836
* 6616 1
* 5 5967
= 6838 6839
spec 85 112 5964
spec 6840 6098 6841
subst 6811 6813 6102 6837 6842
refl 6808
law 6844
subst 6810 6802 6102 6843 6845
+ 1 6805
= 6806 6847
= 6804 1
* 1 148
* 5 146
= 6851 59
spec 6515 5 6516
refl 6850
law 6854
subst 6852 148 6096 6853 6855
spec 6840 5 6841
subst 6849 6850 6097 6856 6857
refl 6803
law 6859
subst 6848 6801 6097 6858 6860
subst 6807 6808 6766 6846 6861
* 6616 25
+ 6804 6838
= 6863 6864
* 17 252
* 6866 8
* 6866 5
* 6866 1
+ 6868 6869
= 6867 6870
all 6871
spec 74 6612 928
spec 6872 5 6873
spec 6865 6098 6874
subst 6800 6803 6766 6862 6875
refl 6797
law 6877
subst 6799 6791 6766 6876 6878
+ 1 6794
= 6795 6880
refl 6792
law 6882
subst 6881 6506 6496 6511 6883
subst 6796 6797 6767 6879 6884
* 6617 1
+ 59 6838
= 6886 6887
spec 79 6612 5535
spec 6888 6162 6889
subst 6765 6792 6767 6885 6890
subst 6765 6767 6622 6790 6891
refl 6762
law 6893
subst 6764 6756 6622 6892 6894
+ 1 6759
= 6760 6896
= 6758 1
* 51 6098
+ 218 6899
* 51 6122
+ 1823 6901
= 6902 1
+ 5 6899
+ 17 6901
= 6905 25
spec 56 6098 928
refl 6904
law 6908
subst 6906 6899 6098 6907 6909
+ 1 6901
= 6902 6911
spec 56 5 928
refl 6900
law 6914
subst 6912 218 5 6913 6915
subst 6903 6904 6162 6910 6916
* 51 25
+ 1823 55
= 6918 6919
* 51 8
+ 218 55
= 6921 6922
all 6923
spec 74 51 928
spec 6924 5 6925
spec 6920 6098 6926
subst 6898 6900 6162 6917 6927
refl 6757
law 6929
subst 6897 6755 6162 6928 6930
subst 6761 6762 6623 6895 6931
* 6618 1
+ 55 6886
= 6933 6934
spec 5627 6613 5628
spec 6935 6162 6936
subst 6620 6757 6623 6932 6937
subst 6620 6623 6543 6754 6938
* 6614 502
* 6618 6092
= 6941 6933
refl 6940
law 6943
subst 6942 502 6162 6521 6944
* 1 6092
= 6093 6946
= 723 1
+ 6613 51
+ 6617 51
= 6950 1
+ 51 6612
+ 1 6952
+ 5 289
+ 51 8
= 6954 6955
spec 34 1 928
spec 33 51 6957
spec 6956 6612 6958
+ 6612 51
+ 1 6960
+ 6616 51
+ 5 6962
= 6963 8
+ 6616 1
+ 1 6616
= 6965 6966
spec 15 6612 928
spec 6967 51 6968
refl 6961
law 6970
subst 6964 6960 6952 6969 6971
+ 6617 1
+ 5 6965
= 6973 6974
spec 22 6612 5404
spec 6975 51 6976
subst 6951 6961 6953 6972 6977
subst 6951 6953 6614 6959 6978
s 6613
= 1 6950
+ 6613 0
s 6982
+ 6617 0
s 6984
= 6985 193
add0 6613
law 6987
refl 6983
law 6989
subst 6986 6982 6613 6988 6990
addS 6613 0
law 6992
subst 6951 6983 6980 6991 6993
refl 6949
law 6995
subst 6981 6949 6980 6994 6996
= 723 193
= 625 1
* 6263 1
* 5604 5
= 7001 1
+ 55 311
+ 218 6319
= 7004 1
+ 1 311
+ 5 6319
= 7007 8
spec 6515 1 6516
refl 7006
law 7010
subst 7008 311 6612 7009 7011
+ 1 6319
= 7004 7013
refl 7003
law 7015
subst 7014 55 1 6026 7016
subst 7005 7006 6613 7012 7017
* 5604 1
+ 55 5967
= 7019 7020
spec 5627 112 5628
spec 7021 1 7022
subst 7002 7003 6613 7018 7023
= 625 64
refl 361
law 7026
subst 7025 356 6263 6489 7027
subst 6999 7000 6613 7024 7028
refl 501
law 7030
subst 6998 361 6613 7029 7031
subst 6948 6980 6949 6997 7032
subst 6948 6949 6614 6979 7033
refl 503
law 7035
subst 6947 501 6614 7034 7036
subst 6611 6940 6615 6945 7037
subst 6611 6615 6543 6939 7038
refl 504
law 7040
subst 6610 503 6543 7039 7041
subst 6095 6544 6108 6609 7042
subst 6095 6108 508 6539 7043
gen 7044
gen 7045
gen 7046
gen 7047
mp 513 6090 7048
intro 7049
imp 480 4802
all 7051
imp 7052 89
all 7053
imp 7054 89
imp 204 7055
all 7056
spec 7056 1 928
spec 92 1 928
mp 92 7058 7059
intro 7060
imp 360 4802
all 7062
imp 7063 89
all 7064
imp 7065 89
imp 436 7066
imp 7056 7067
all 7068
= 7 0
imp 7070 89
all 7071
imp 7072 89
imp 7073 491
all 7074
imp 7075 89
all 7076
imp 7077 89
imp 97 7078
ind 7056
* 6 112
s 7081
* 7082 1
* 238 0
s 7084
= 7083 7085
imp 7086 89
all 7087
imp 7088 89
imp 7073 7089
all 7090
spec 7076 0 928
spec 181 1 928
imp 97 186
imp 236 7094
= 722 17
imp 7096 89
all 7097
imp 7098 89
imp 108 1915
imp 7099 7100
all 7101
spec 125 193 928
spec 7102 0 7103
spec 7095 1 7104
mp 7073 7105 928
spec 97 1 928
mp 97 7106 7107
mp 180 7093 7108
intro 7109
dne 7110
intro 7111
gen 7112
mp 7091 7092 7113
intro 7114
intro 7115
mp 7079 7080 7116
spec 3975 5 3976
mp 102 7118 3978
mp 436 7119 928
mp 204 928 7120
= 7 618
imp 7122 89
all 7123
imp 7124 89
* 3451 17
s 7126
= 4812 7127
imp 7128 89
all 7129
imp 7130 89
imp 7125 7131
all 7132
imp 7133 89
all 7134
imp 7135 89
* 441 5
= 7137 5024
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
all 7142
= 113 112
imp 7144 89
all 7145
imp 7146 89
* 571 5
= 7148 5035
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
imp 4793 7155
imp 4963 7156
imp 3449 7157
imp 3442 7158
imp 2976 3499
imp 302 7160
all 7161
* 742 5
s 5060
= 7163 7164
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 436 7171
imp 3580 7172
imp 7162 7173
imp 3495 7174
all 7175
= 289 576
imp 7177 89
all 7178
imp 7179 89
= 59 747
imp 7181 89
all 7182
imp 7183 89
imp 421 7184
imp 302 7185
all 7186
* 775 5
* 2659 1
s 7189
= 7188 7190
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 436 7197
imp 432 7198
imp 7187 7199
imp 7180 7200
all 7201
all 7202
spec 457 112 928
spec 7203 17 7204
spec 7176 17 7205
spec 7159 5 7206
mp 417 7207 928
mp 428 7208 928
spec 92 17 928
mp 7147 7209 7210
mp 797 7211 928
= 7 620
imp 7213 89
all 7214
imp 7215 89
* 5165 17
s 7217
= 5197 7218
imp 7219 89
all 7220
imp 7221 89
imp 7216 7222
all 7223
imp 7224 89
all 7225
imp 7226 89
= 7 846
imp 7228 89
all 7229
imp 7230 89
* 3724 1
* 3755 17
s 7233
= 7232 7234
imp 7235 89
all 7236
imp 7237 89
imp 7231 7238
all 7239
imp 7240 89
all 7241
imp 7242 89
* 127 7218
+ 7244 17
* 5165 7245
s 7246
= 5197 7247
imp 7248 89
all 7249
imp 7250 89
imp 7216 7251
all 7252
* 17 5024
+ 7254 1
spec 7241 7255 928
* 775 1
= 7257 5
imp 7258 89
all 7259
imp 7260 89
s 5275
* 4861 7262
* 112 7262
+ 7264 5
* 3451 7265
s 7266
= 1 7247
* 5165 1
s 7269
* 127 7270
+ 7271 1
* 5165 7272
s 7273
* 5167 7270
= 7274 7275
* 3755 1
s 7277
* 5 7278
+ 7279 1
* 3755 7280
s 7281
* 3755 5
s 7283
* 7284 7278
= 7282 7285
all 7286
spec 468 3451 928
spec 7287 112 7288
spec 7276 5 7289
refl 7267
law 7291
subst 7268 7267 7263 7290 7292
= 1 127
imp 7294 89
* 5167 7218
= 5197 7296
imp 7297 89
all 7298
imp 7299 89
* 3755 252
s 7301
= 7257 7302
imp 7303 89
all 7304
imp 7305 89
* 7302 5
= 7257 7307
imp 7308 89
all 7309
imp 7310 89
imp 7306 7311
= 5117 17
imp 7313 89
all 7314
imp 7315 89
= 5117 69
imp 7317 89
all 7318
imp 7319 89
imp 7316 7320
all 7321
* 193 569
s 7323
spec 322 7324 928
spec 7322 4861 7325
spec 7312 7262 7326
= 7 252
imp 7328 89
all 7329
imp 7330 89
= 7232 7302
imp 7332 89
all 7333
imp 7334 89
imp 5194 7335
spec 7336 1 928
spec 209 127 4745
spec 325 1 928
spec 324 127 7339
mp 7216 7340 928
mp 2811 7338 7341
mp 7295 7342 928
mp 7331 7337 7343
mp 5201 7327 7344
mp 7300 928 7345
intro 7346
* 3755 112
s 7348
* 7302 7349
= 7232 7350
imp 7351 89
all 7352
imp 7353 89
subst 4211 1 127 928 4334
* 846 747
s 7356
* 7357 1
= 7358 5
imp 7359 89
all 7360
imp 7361 89
* 7262 4861
= 1 7296
* 5167 1
* 1 5167
= 7365 7366
spec 66 4861 928
spec 7367 7262 7368
refl 7263
law 7370
subst 7364 7263 7363 7369 7371
* 2629 1
= 7373 7218
imp 7374 89
all 7375
imp 7376 89
= 7358 7349
imp 7378 89
all 7379
imp 7380 89
* 7349 5
= 7358 7382
imp 7383 89
all 7384
imp 7385 89
imp 7381 7386
* 1086 780
s 7388
* 7389 1
= 7390 17
imp 7391 89
all 7392
imp 7393 89
= 7390 69
imp 7395 89
all 7396
imp 7397 89
imp 7394 7398
all 7399
spec 322 2600 928
spec 7400 7262 7401
spec 7387 4861 7402
* 2600 17
= 7404 7262
spec 7375 17 928
mp 7405 7406 928
intro 7407
mp 7377 7403 7408
subst 7362 7363 7263 7372 7409
subst 7354 127 1 7355 7410
mp 7300 928 7411
intro 7412
mp 7295 7347 7413
intro 7414
dne 7415
subst 7261 7263 7267 7293 7416
intro 7417
gen 7418
mp 7253 7256 7419
intro 7420
mp 7243 928 7421
intro 7422
gen 7423
mp 7140 928 7424
intro 7425
dne 7426
mp 7227 928 7427
intro 7428
gen 7429
mp 7143 7212 7430
intro 7431
dne 7432
mp 7136 928 7433
intro 7434
gen 7435
mp 7054 7121 7436
intro 7437
dne 7438
intro 7439
intro 7440
gen 7441
mp 7069 7117 7442
mp 7057 7061 7443
intro 7444
intro 7445
gen 7446
gen 7447
mp 500 7050 7448
intro 7449
s 148
* 17 7451
+ 7452 5
* 112 7453
s 7454
= 7455 1
* 17 17
* 5 7457
* 1 7458
+ 1351 6120
+ 7459 7460
+ 51 7461
s 406
* 7463 7451
= 1 7464
= 7464 1
+ 51 6120
+ 51 1351
* 7467 7468
+ 51 6098
+ 51 6096
* 7470 7471
= 7472 1
+ 7459 6120
+ 7468 7474
* 5 6101
+ 7476 6098
+ 7471 7477
= 7478 1
+ 1351 7474
+ 51 7480
+ 6096 7477
+ 51 7482
= 7483 289
+ 7476 1
+ 6096 7485
+ 6096 1
+ 7476 7487
= 7486 7488
+ 1613 8
+ 1613 1
+ 5 7491
= 7490 7492
all 7493
spec 34 1351 928
spec 7494 7459 7495
spec 7489 6120 7496
refl 7481
law 7498
subst 7484 7480 7461 7497 7499
+ 7471 1
+ 51 7487
= 7501 7502
+ 5623 1
= 7504 6955
all 7505
spec 23 51 928
spec 7506 1351 7507
spec 7503 7474 7508
subst 7479 7481 7462 7500 7509
* 51 7468
* 6120 7468
+ 7511 7512
* 51 7471
* 6098 7471
+ 7514 7515
= 7516 1
+ 7468 7512
+ 7471 7515
= 7519 7501
= 7515 1
+ 6120 7459
+ 6098 1
+ 1 6098
= 7523 7524
spec 15 6120 928
spec 7525 7459 7526
* 6120 1351
+ 6416 7528
* 6098 51
* 6098 6096
+ 7530 7531
= 7532 1
+ 6120 7528
+ 6098 7531
= 7535 7523
= 7531 1
* 1 7457
* 5 7538
* 5 6100
* 17 7540
= 7541 1
* 64 7457
spec 6425 7457 6426
* 59 7457
* 69 6100
* 1 6100
= 7546 7547
= 70 1351
spec 66 5 928
spec 7549 1 7550
refl 7545
law 7552
subst 7548 59 64 7551 7553
= 1 7546
* 148 1
* 112 59
= 7556 7557
all 7558
spec 86 5 928
spec 7559 1 7560
spec 84 7457 7561
subst 7555 7545 7539 7562 7553
subst 7542 7545 7543 7554 7563
subst 7542 7543 7459 7544 7564
* 17 1351
* 5 7566
* 112 6096
* 17 7568
= 7569 70
= 7568 1
* 1351 17
* 6096 1
* 5 311
= 7573 7574
spec 85 17 5964
spec 7575 17 7576
* 70 17
* 148 112
= 7579 6612
= 311 6612
spec 66 17 928
spec 7581 1 7582
refl 7578
law 7584
subst 7580 70 1351 7583 7585
= 1 7579
spec 6355 1 6356
spec 7558 17 7588
subst 7587 7578 7566 7589 7585
subst 7571 7578 7572 7586 7590
subst 7571 7572 7538 7577 7591
refl 7567
law 7593
subst 7570 7566 7538 7592 7594
* 17 311
= 6443 7596
spec 7559 17 7560
spec 7597 1351 7598
subst 7537 7567 7539 7595 7599
subst 7537 7539 7459 7565 7600
refl 7534
law 7602
subst 7536 7528 7459 7601 7603
+ 1 7531
= 7532 7605
spec 53 6120 928
refl 7529
law 7608
subst 7606 6416 6120 7607 7609
subst 7533 7534 7522 7604 7610
* 6098 289
+ 7530 6443
= 7612 7613
* 6122 8
* 6122 5
+ 7616 6349
= 7615 7617
all 7618
spec 74 6120 928
spec 7619 51 7620
spec 7614 1351 7621
subst 7521 7529 7522 7611 7622
subst 7521 7522 7474 7527 7623
refl 7518
law 7625
subst 7520 7512 7474 7624 7626
+ 1 7515
= 7516 7628
= 7514 1
* 51 51
* 51 1351
+ 7631 7632
* 51 6096
+ 7631 7634
= 7635 1
+ 51 7632
+ 51 7634
= 7638 289
spec 56 1351 928
refl 7637
law 7641
subst 7639 7632 1351 7640 7642
+ 1 7634
= 7635 7644
spec 56 51 928
refl 7633
law 7647
subst 7645 7631 51 7646 7648
subst 7636 7637 7468 7643 7649
* 51 289
+ 7631 55
= 7651 7652
spec 6924 51 6925
spec 7653 1351 7654
subst 7630 7633 7468 7650 7655
refl 7513
law 7657
subst 7629 7511 7468 7656 7658
subst 7517 7518 7475 7627 7659
* 7470 1
+ 55 6443
= 7661 7662
spec 5627 6120 5628
spec 7663 7468 7664
subst 7473 7513 7475 7660 7665
subst 7473 7475 7462 7510 7666
* 7467 459
* 7470 7451
= 7669 7661
= 7451 1
+ 1351 51
+ 1 6096
= 7487 7673
spec 15 1351 928
spec 7674 51 7675
s 1351
+ 6096 51
= 1 7678
= 7678 1
+ 1351 0
s 7681
+ 6096 0
s 7683
= 7684 193
add0 1351
law 7686
refl 7682
law 7688
subst 7685 7681 1351 7687 7689
addS 1351 0
law 7691
subst 7680 7682 7677 7690 7692
refl 7672
law 7694
subst 7679 7672 7677 7693 7695
= 7451 193
refl 459
law 7698
subst 7697 70 1351 7583 7699
subst 7671 7677 7672 7696 7700
subst 7671 7672 7468 7676 7701
refl 7668
law 7703
subst 7670 459 7468 7702 7704
* 1 7451
= 7464 7706
= 7463 1
+ 6120 51
spec 7525 51 7526
s 6120
+ 6098 51
= 1 7712
= 7712 1
+ 6120 0
s 7715
+ 6098 0
s 7717
= 7718 193
add0 6120
law 7720
refl 7716
law 7722
subst 7719 7715 6120 7721 7723
addS 6120 0
law 7725
subst 7714 7716 7711 7724 7726
refl 7709
law 7728
subst 7713 7709 7711 7727 7729
= 7463 193
spec 7581 5 7582
refl 464
law 7733
subst 7731 69 6120 7732 7734
subst 7708 7711 7709 7730 7735
subst 7708 7709 7467 7710 7736
refl 465
law 7738
subst 7707 464 7467 7737 7739
subst 7466 7668 7469 7705 7740
subst 7466 7469 7462 7667 7741
subst 7465 465 7462 7742 7739
+ 7461 51
+ 6096 6098
+ 7476 7745
+ 7746 51
= 7747 1
+ 51 7460
+ 7459 7749
+ 7476 289
+ 51 7485
= 7751 7752
* 17 6125
+ 7754 8
+ 7754 1
+ 5 7756
= 7755 7757
all 7758
spec 34 7459 928
spec 7759 51 7760
spec 7753 7460 7761
+ 7460 51
+ 7459 7763
+ 7745 51
+ 7476 7765
= 7766 7485
= 7765 1
+ 1351 7467
+ 6096 289
= 7770 7502
spec 7494 51 7495
spec 7771 6120 7772
+ 1351 7709
+ 6096 7712
= 7775 7487
refl 7774
law 7777
subst 7776 7709 7467 7710 7778
+ 7745 1
+ 6096 7523
= 7780 7781
+ 1613 5
+ 7783 1
= 7784 7490
all 7785
spec 23 1351 928
spec 7786 6120 7787
spec 7782 51 7788
subst 7768 7774 7769 7779 7789
subst 7768 7769 7749 7773 7790
refl 7764
law 7792
subst 7767 7763 7749 7791 7793
+ 7746 1
+ 7476 7780
= 7795 7796
+ 7754 5
+ 7798 1
= 7799 7755
all 7800
spec 23 7459 928
spec 7801 7460 7802
spec 7797 51 7803
subst 7748 7764 7750 7794 7804
subst 7748 7750 7462 7762 7805
s 7461
= 1 7747
+ 7461 0
s 7809
+ 7746 0
s 7811
= 7812 193
add0 7461
law 7814
refl 7810
law 7816
subst 7813 7809 7461 7815 7817
addS 7461 0
law 7819
subst 7748 7810 7807 7818 7820
refl 7744
law 7822
subst 7808 7744 7807 7821 7823
= 7455 193
= 7454 1
* 1 6120
+ 7827 5
+ 1 7828
* 17 7829
* 5 6098
+ 7831 17
+ 5 7832
* 112 7833
= 7834 1
* 17 7828
+ 70 7836
* 112 7832
+ 148 7838
= 7839 1
+ 1351 7836
+ 6096 7838
= 7842 7487
= 7838 1
* 17 7827
+ 7845 69
* 112 7831
+ 7847 406
= 7848 1
+ 7459 69
+ 7476 406
= 7851 7485
refl 7850
law 7853
subst 7852 69 6120 7732 7854
+ 1 406
= 7848 7856
= 7847 1
* 17 6120
* 1 7859
* 5 6812
= 7861 59
= 6812 1
* 6120 17
spec 7597 17 7598
* 69 17
= 6818 6612
refl 7866
law 7868
subst 7867 69 6120 7732 7869
= 1 6818
* 406 1
* 112 70
= 7872 7873
spec 6355 5 6356
spec 7874 17 7875
subst 7871 7866 7859 7876 7869
subst 7863 7866 7864 7870 7877
subst 7863 7864 7458 7865 7878
refl 7860
law 7880
subst 7862 7859 7458 7879 7881
* 1351 6120
spec 7575 6120 7576
* 70 6120
* 148 6098
= 7886 6099
refl 7885
law 7888
subst 7887 70 1351 7583 7889
= 1 7886
spec 7558 6120 7588
subst 7891 7885 7845 7892 7889
subst 7858 7885 7883 7890 7893
subst 7858 7883 7860 7884 7894
subst 7858 7860 7459 7882 7895
refl 7846
law 7897
subst 7857 7845 7459 7896 7898
subst 7849 7850 7474 7855 7899
+ 7831 1
* 112 7901
+ 7847 311
= 7902 7903
spec 6322 7827 6323
spec 7904 5 7905
subst 7844 7846 7474 7900 7906
refl 7841
law 7908
subst 7843 7836 7474 7907 7909
+ 1 7838
= 7839 7911
refl 7837
law 7913
subst 7912 70 1351 7583 7914
subst 7840 7841 7480 7910 7915
spec 6322 1 6323
spec 5471 7828 7917
subst 7835 7837 7480 7916 7918
subst 7835 7480 7461 7497 7919
= 7454 311
= 7453 1
+ 7828 1
+ 7832 5
= 7924 1
+ 7827 13
+ 7831 8
+ 5 7901
= 7927 7928
* 17 6122
+ 7930 8
+ 7930 1
+ 5 7932
= 7931 7933
all 7934
spec 34 7827 928
spec 7935 1 7936
spec 7929 5 7937
+ 7827 8
+ 7831 18
= 7940 7901
refl 7939
law 7942
subst 7941 8 13 5672 7943
+ 7832 1
+ 7831 25
= 7945 7946
+ 7930 5
+ 7948 1
= 7949 7931
all 7950
spec 23 7827 928
spec 7951 5 7952
spec 7947 1 7953
subst 7925 7939 7926 7944 7954
subst 7925 7926 7829 7938 7955
= 7453 13
= 7452 1
* 5 7468
* 17 7471
= 7960 1
+ 5 7827
spec 4771 7827 4772
* 5 1351
+ 5455 7964
* 17 6096
+ 5458 7966
= 7967 1
+ 5 7964
+ 17 7966
= 7970 25
= 7966 1
* 64 17
spec 6425 17 6426
* 59 17
* 69 112
= 7976 6612
refl 7975
law 7978
subst 7977 59 64 7551 7979
= 1 7976
spec 84 17 7561
subst 7981 7975 7964 7982 7979
subst 7972 7975 7973 7980 7983
subst 7972 7973 7827 7974 7984
refl 7969
law 7986
subst 7971 7964 7827 7985 7987
+ 1 7966
= 7967 7989
refl 7965
law 7991
subst 7990 5455 5 5481 7992
subst 7968 7969 7962 7988 7993
spec 5488 1351 5489
subst 7961 7965 7962 7994 7995
subst 7961 7962 7828 7963 7996
= 7452 70
refl 460
law 7999
subst 7998 459 7468 7702 8000
subst 7958 7959 7828 7997 8001
refl 461
law 8003
subst 7957 460 7828 8002 8004
subst 7922 7923 7829 7956 8005
refl 462
law 8007
subst 7921 461 7829 8006 8008
subst 7826 7830 7461 7920 8009
refl 463
law 8011
subst 7825 462 7461 8010 8012
subst 7456 7807 7744 7824 8013
subst 7456 7744 7462 7806 8014
subst 7456 7462 465 7743 8015
gen 8016
gen 8017
gen 8018
mp 469 7450 8019
intro 8020
* 1930 5
* 2600 1
s 8023
= 8022 8024
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
= 58 252
imp 8032 89
all 8033
spec 3448 193 928
spec 293 1 928
mp 293 8035 8036
= 113 127
imp 8038 89
all 8039
imp 8040 89
imp 692 186
imp 3283 8042
spec 7102 17 7103
spec 8043 112 8044
+ 193 5
= 8046 17
spec 478 5 928
+ 6 17
= 8049 1
+ 51 13
+ 168 5
= 1 8052
= 8052 1
+ 51 17
+ 8055 5
= 8056 1
+ 51 18
= 8058 289
refl 6955
law 8060
subst 8059 8 13 5672 8061
+ 8055 1
+ 51 25
= 8063 8064
spec 7506 5 7507
spec 8065 1 8066
subst 8057 6955 8051 8062 8067
= 8052 13
= 168 1
+ 5 51
spec 4771 51 4772
+ 17 51
= 1 8073
= 8073 1
+ 5 0
s 8076
+ 17 0
s 8078
= 8079 193
add0 5
law 8081
refl 8077
law 8083
subst 8080 8076 5 8082 8084
addS 5 0
law 8086
subst 8075 8077 6 8085 8087
refl 8071
law 8089
subst 8074 8071 6 8088 8090
subst 8070 8071 5623 8072 8091
refl 7
law 8093
subst 8069 6 5623 8092 8094
subst 8054 7504 8051 8068 8095
subst 8053 7 8051 8096 8094
+ 289 5
spec 7506 1 7507
spec 7505 5 8099
= 8049 42
= 6 1
+ 1 51
spec 15 1 928
spec 14 51 8104
= 1 8071
= 8071 1
+ 1 0
s 8108
= 8077 193
add0 1
law 8111
refl 8109
law 8113
subst 8110 8108 1 8112 8114
addS 1 0
law 8116
subst 8107 8109 193 8115 8117
refl 8103
law 8119
subst 8106 8103 193 8118 8120
subst 8102 8103 289 8105 8121
refl 8046
law 8123
subst 8101 193 289 8122 8124
subst 8050 8098 8051 8100 8125
subst 8050 8051 7 8097 8126
subst 8050 7 17 928 8127
mp 8047 8048 8128
intro 8129
mp 480 8045 8130
mp 8041 8131 928
mp 4793 8037 8132
* 3602 5
s 7373
= 8134 8135
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
* 1930 1
* 1929 1929
* 1929 8144
s 8145
= 8143 8146
imp 8147 89
all 8148
= 289 1929
imp 8150 89
all 8151
imp 8152 89
spec 404 437 928
= 289 625
imp 8155 89
all 8156
imp 8157 89
imp 302 8158
imp 4971 8159
spec 309 168 928
spec 8160 252 8161
mp 4967 8162 5002
mp 3495 8163 928
mp 8153 8154 8164
* 620 747
s 8166
* 8167 5
s 7358
= 8168 8169
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
* 618 17
* 618 3601
* 8177 8178
+ 8179 5
* 3602 8180
= 8181 8135
imp 8182 89
all 8183
imp 8184 89
* 356 1929
* 988 8186
+ 8187 1
spec 8174 8188 928
* 1930 8188
* 2600 8187
s 8191
= 8190 8192
spec 8183 8187 928
= 8181 1
* 1930 8187
+ 8196 8143
* 3602 8179
+ 8198 8134
= 8199 1
+ 8196 8146
* 3601 3601
* 3601 8202
s 8203
+ 8198 8204
= 8205 1
* 570 8187
s 8207
+ 8196 8208
* 2513 8179
s 8210
+ 8198 8211
= 8212 1
+ 1930 570
* 8214 8187
s 8215
+ 3602 2513
* 8217 8179
s 8218
* 1 8179
s 8220
= 8219 8221
= 1 2629
= 2629 1
+ 356 168
* 8225 569
s 8226
+ 618 356
* 8228 576
s 8229
= 8230 1
+ 1929 570
s 8232
= 1 8217
+ 3602 1
+ 3601 1
s 8236
= 8235 8237
spec 11 1929 928
spec 8238 570 8239
refl 8214
law 8241
subst 8234 8214 8233 8240 8242
= 8230 193
* 8228 1
+ 628 361
= 8245 8246
+ 620 5
* 8248 1
+ 4207 59
= 8249 8250
all 8251
spec 80 356 928
spec 8252 168 8253
spec 8247 569 8254
refl 8227
law 8256
subst 8244 8226 8232 8255 8257
subst 8231 8233 8214 8243 8258
* 1 576
s 8260
= 2629 8261
+ 356 17
s 8263
= 1 8228
addS 356 17
law 8266
refl 8225
law 8268
subst 8265 8225 8264 8267 8269
= 620 193
+ 618 112
= 1 8272
refl 8263
law 8274
subst 8273 8263 127 928 8275
refl 618
law 8277
subst 8271 127 8263 8276 8278
subst 5635 8264 8225 8270 8279
refl 2600
law 8281
subst 8262 618 8225 8280 8282
subst 8224 8227 8214 8259 8283
subst 8223 2600 8214 8284 8282
refl 8216
law 8286
subst 8222 8214 2600 8285 8287
+ 8196 8207
s 8289
+ 8198 8210
s 8291
= 8292 193
= 1 8218
* 8217 1
* 3602 1
* 2513 1
+ 8296 8297
= 8295 8298
+ 8167 5
* 8300 1
* 8167 1
+ 8302 59
= 8301 8303
all 8304
spec 80 1930 928
spec 8305 570 8306
spec 8299 8187 8307
refl 8215
law 8309
subst 8294 8215 8289 8308 8310
refl 8290
law 8312
subst 8293 8289 8215 8311 8313
addS 8196 8207
law 8315
subst 8213 8290 8216 8314 8316
subst 8213 8216 8192 8288 8317
+ 8198 193
= 8205 8319
= 1 8210
= 8210 1
* 168 988
* 569 8186
* 8323 8324
* 576 8178
* 1 8326
= 8327 8203
* 356 8177
= 1 8329
= 8329 1
* 168 5
* 356 8332
* 356 17
* 618 8334
= 8335 628
refl 8333
law 8337
subst 8336 8332 569 928 8338
+ 7831 6096
+ 6120 8340
+ 5 8341
= 1 8335
= 8335 1
+ 5 6120
* 6263 8345
* 5604 6103
= 8347 1
+ 8345 8340
+ 6103 1
+ 17 7523
= 8350 8351
spec 5361 6120 5362
spec 8352 8340 8353
* 51 8345
* 112 8345
+ 8355 8356
* 51 6103
* 127 6103
+ 8358 8359
= 8360 1
+ 8345 8356
+ 6103 8359
= 8363 8350
= 8359 1
+ 6096 7831
+ 1 1613
= 7491 8367
spec 15 6096 928
spec 8368 7831 8369
* 112 6120
+ 148 8371
* 127 6098
+ 146 8373
= 8374 1
+ 6096 8371
+ 1613 8373
= 8377 7491
= 8373 1
* 5 406
* 17 6091
= 8381 70
refl 8380
law 8383
subst 8382 406 6098 6517 8384
* 6096 17
* 1613 1
* 17 5967
= 8387 8388
spec 7559 112 7560
spec 8389 17 8390
* 148 17
* 146 112
= 8393 6612
refl 8392
law 8395
subst 8394 148 6096 6853 8396
= 1 8393
* 146 1
* 127 70
= 8399 8400
spec 6828 5 6829
spec 8401 17 8402
subst 8398 8392 8371 8403 8396
subst 8379 8392 8386 8397 8404
subst 8379 8386 8380 8391 8405
subst 8379 8380 7831 8385 8406
refl 8376
law 8408
subst 8378 8371 7831 8407 8409
+ 1 8373
= 8374 8411
refl 8372
law 8413
subst 8412 148 6096 6853 8414
subst 8375 8376 8366 8410 8415
* 127 25
+ 146 5967
= 8417 8418
* 252 8
+ 5969 5620
= 8420 8421
all 8422
spec 74 112 928
spec 8423 5 8424
spec 8419 6120 8425
subst 8365 8372 8366 8416 8426
subst 8365 8366 8340 8370 8427
refl 8362
law 8429
subst 8364 8356 8340 8428 8430
+ 1 8359
= 8360 8432
= 8358 1
* 51 6120
+ 218 8435
+ 1823 6899
= 8437 1
+ 5 8435
+ 17 6899
= 8440 25
spec 56 6120 928
refl 8439
law 8443
subst 8441 8435 6120 8442 8444
+ 1 6899
= 8437 8446
refl 8436
law 8448
subst 8447 218 5 6913 8449
subst 8438 8439 8345 8445 8450
spec 6920 6120 6926
subst 8434 8436 8345 8451 8452
refl 8357
law 8454
subst 8433 8355 8345 8453 8455
subst 8361 8362 8349 8431 8456
spec 7021 8345 7022
subst 8348 8357 8349 8457 8458
subst 8348 8349 8342 8354 8459
* 6263 8332
* 5604 8334
= 8462 7019
= 8334 1
* 8055 5
* 6263 17
= 8466 1
+ 218 69
+ 1823 406
= 8469 1
+ 5 69
+ 17 406
= 8472 25
refl 8471
law 8474
subst 8473 69 6120 7732 8475
= 8469 7856
refl 8468
law 8478
subst 8477 218 5 6913 8479
subst 8470 8471 8345 8476 8480
= 7000 7003
spec 5627 17 5628
spec 8482 5 8483
subst 8467 8468 8345 8481 8484
= 8334 1351
= 356 1
spec 3093 51 3094
= 1 6471
= 6471 1
= 6476 193
add0 17
law 8492
refl 8079
law 8494
subst 8491 8078 17 8493 8495
addS 17 0
law 8497
subst 8490 8079 168 8496 8498
refl 8073
law 8500
subst 8489 8073 168 8499 8501
subst 8487 8073 8055 8488 8502
refl 8332
law 8504
subst 8486 168 8055 8503 8505
subst 8464 8465 8345 8485 8506
refl 8461
law 8508
subst 8463 8332 8345 8507 8509
* 1 8334
= 8335 8511
subst 8512 356 6263 6489 8338
subst 8344 8461 8346 8510 8513
subst 8344 8346 8342 8460 8514
subst 8343 8333 8342 8515 8338
+ 5 6096
* 8055 8517
+ 17 1613
* 6263 8519
= 8520 1
+ 6120 7831
+ 8517 8522
+ 6098 7930
+ 8519 8524
= 8525 1
+ 6096 8522
+ 5 8527
+ 1613 8524
+ 17 8529
= 8530 25
= 8529 1
+ 6120 8366
+ 1613 7930
+ 6098 8534
= 8535 7523
refl 8533
law 8537
subst 8536 8366 8340 8370 8538
+ 1613 7523
+ 6098 7491
= 8540 8541
+ 854 8
+ 854 1
+ 5 8544
= 8543 8545
all 8546
spec 34 6096 928
spec 8547 6120 8548
spec 8542 7831 8549
subst 8532 8533 8341 8539 8550
refl 8528
law 8552
subst 8531 8527 8341 8551 8553
+ 8519 1
+ 17 7491
= 8555 8556
spec 5361 6096 5362
spec 8557 8522 8558
subst 8526 8528 8342 8554 8559
* 51 8517
* 17 8517
+ 8561 8562
* 51 8519
* 112 8519
+ 8564 8565
= 8566 1
+ 8517 8562
+ 8519 8565
= 8569 8555
= 8565 1
+ 69 7966
* 112 1613
+ 406 8573
= 8574 1
+ 6120 7966
+ 6098 8573
= 8577 7523
= 8573 1
* 6120 112
spec 7597 112 7598
* 406 127
= 8582 5959
refl 7976
law 8584
subst 8583 69 6120 7732 8585
= 1 8582
spec 7874 112 7875
subst 8587 7976 7966 8588 8585
subst 8579 7976 8580 8586 8589
subst 8579 8580 7831 8581 8590
refl 8576
law 8592
subst 8578 7966 7831 8591 8593
+ 1 8573
= 8574 8595
refl 8572
law 8597
subst 8596 69 6120 7732 8598
subst 8575 8576 8522 8594 8599
* 112 25
+ 406 311
= 8601 8602
spec 6322 5 6323
spec 8603 6096 8604
subst 8571 8572 8522 8600 8605
refl 8568
law 8607
subst 8570 8562 8522 8606 8608
+ 1 8565
= 8566 8610
= 8564 1
+ 218 7634
* 51 1613
+ 1823 8614
= 8615 1
+ 5 7634
+ 17 8614
= 8618 25
spec 56 6096 928
refl 8617
law 8621
subst 8619 7634 6096 8620 8622
+ 1 8614
= 8615 8624
refl 8613
law 8626
subst 8625 218 5 6913 8627
subst 8616 8617 8517 8623 8628
spec 6920 6096 6926
subst 8612 8613 8517 8629 8630
refl 8563
law 8632
subst 8611 8561 8517 8631 8633
subst 8567 8568 8523 8609 8634
spec 8482 8517 8483
subst 8521 8563 8523 8635 8636
subst 8521 8523 8342 8560 8637
* 8055 988
* 6263 8177
= 8640 7000
= 8177 1
* 6263 5
* 5604 17
= 8644 1
+ 218 148
+ 1823 146
= 8647 1
+ 5 148
+ 17 146
= 8650 25
refl 8649
law 8652
subst 8651 148 6096 6853 8653
+ 1 146
= 8647 8655
refl 8646
law 8657
subst 8656 218 5 6913 8658
subst 8648 8649 8517 8654 8659
spec 7021 5 7022
subst 8645 8646 8517 8660 8661
= 8177 1351
refl 988
law 8664
subst 8663 356 6263 6489 8665
subst 8642 8643 8517 8662 8666
refl 8639
law 8668
subst 8641 988 8517 8667 8669
* 1 8177
= 8329 8671
refl 8323
law 8673
subst 8672 168 8055 8503 8674
subst 8331 8639 8518 8670 8675
subst 8331 8518 8342 8638 8676
subst 8331 8342 8333 8516 8677
subst 8331 8333 1929 8339 8678
subst 8330 8323 1929 8679 8674
* 3601 1
= 8681 8203
= 1 8326
= 8326 1
* 569 356
* 8685 1929
* 576 618
* 8687 3601
* 1 3601
= 8688 8689
* 576 1
= 8691 8260
spec 66 569 928
spec 8692 356 8693
refl 8686
law 8695
subst 8690 8685 1929 8694 8696
= 1 8688
* 8687 1
* 576 628
= 8699 8700
* 747 5
* 8702 1
* 747 59
= 8703 8704
all 8705
spec 86 569 928
spec 8706 356 8707
spec 8701 1929 8708
subst 8698 8686 8324 8709 8696
subst 8684 8686 8144 8697 8710
refl 8324
law 8712
subst 8683 8324 8144 8711 8713
refl 8145
law 8715
subst 8682 8144 8324 8714 8716
subst 8328 1929 8323 8680 8717
* 8177 1
* 2513 8719
* 8329 8691
= 8720 8721
* 2559 59
* 747 1
* 625 8724
= 8723 8725
all 8726
* 4203 59
* 1164 70
= 8728 8729
all 8730
all 8731
spec 412 168 928
spec 8732 569 8733
spec 8727 988 8734
spec 8722 8186 8735
subst 8322 8325 8145 8718 8736
refl 8207
law 8738
subst 8321 8207 8145 8737 8739
refl 8201
law 8741
subst 8320 8145 8207 8740 8742
subst 8206 8209 8192 8318 8743
+ 8198 1
= 8199 8745
refl 8197
law 8747
subst 8746 8143 8146 928 8748
subst 8200 8201 8192 8744 8749
+ 8179 1
* 3602 8751
+ 8198 8296
= 8752 8753
* 8167 8
+ 8168 8302
= 8755 8756
all 8757
spec 74 1930 928
spec 8758 8187 8759
spec 8754 1 8760
subst 8195 8197 8192 8750 8761
mp 8193 8194 8762
intro 8763
mp 8185 8189 8764
intro 8765
mp 8176 928 8766
intro 8767
gen 8768
mp 8149 8165 8769
intro 8770
dne 8771
mp 8142 928 8772
intro 8773
gen 8774
mp 8034 8133 8775
intro 8776
dne 8777
mp 8031 928 8778
intro 8779
gen 8780
mp 435 928 8781
intro 8782
dne 8783
intro 8784
intro 8785
intro 8786
intro 8787
gen 8788
gen 8789
gen 8790
gen 8791
mp 458 8021 8792
intro 8793
* 6091 69
= 8795 1
* 112 83
* 112 69
* 127 8798
= 8799 1
* 112 6424
* 146 148
= 1 8802
spec 8401 70 8402
refl 408
law 8805
subst 8803 408 8801 8804 8806
= 8799 5967
= 8798 1
* 17 148
= 1 8810
= 8810 1
= 8810 70
refl 6424
law 8814
subst 8813 70 1351 7583 8815
subst 8812 7964 7827 7985 8816
subst 8811 6424 7827 8817 8815
* 17 64
= 8371 1
* 1 69
= 8380 59
refl 8821
law 8823
subst 8822 69 6120 7732 8824
* 1351 5
spec 7575 5 7576
* 70 5
= 8392 1351
refl 8828
law 8830
subst 8829 70 1351 7583 8831
= 1 8392
spec 7558 5 7588
subst 8833 8828 8819 8834 8831
subst 8820 8828 8826 8832 8835
subst 8820 8826 8821 8827 8836
subst 8820 8821 7827 8825 8837
= 8798 311
refl 83
law 8840
subst 8839 59 64 7551 8841
subst 8809 8819 7827 8838 8842
subst 8809 7827 6424 8818 8843
refl 8797
law 8845
subst 8808 83 6424 8844 8846
subst 8800 8801 408 8807 8847
spec 6827 59 6830
subst 8796 8797 408 8848 8849
gen 8850
gen 8851
gen 8852
gen 8853
mp 413 8794 8854
intro 8855
spec 395 1 928
mp 302 8857 928
* 168 1
* 17 7457
s 8860
= 8859 8861
imp 8862 89
all 8863
imp 8864 89
s 59
* 6 8866
= 8867 399
spec 8863 8866 928
s 64
* 193 8870
* 1 1
* 1 8872
s 8873
= 8871 8874
subst 2200 5 193 928 2202
* 6 5
s 8877
* 2184 8878
= 8879 1
+ 8872 8873
+ 8872 8881
+ 8872 8882
+ 1 8883
+ 1 8884
+ 1 8885
+ 51 8886
+ 51 8887
* 193 193
* 193 8889
s 8890
* 6 6
* 6 8892
s 8893
= 1 8894
= 8894 1
+ 8887 51
+ 397 398
+ 397 8898
+ 397 8899
+ 5 8900
+ 5 8901
+ 5 8902
+ 51 8903
+ 8904 51
= 8905 1
+ 8886 51
+ 51 8907
+ 8903 51
+ 51 8909
= 8910 289
= 8909 1
+ 51 8885
+ 1 8913
spec 6956 8885 6958
+ 8885 51
+ 1 8916
+ 8902 51
+ 5 8918
= 8919 8
= 8918 1
+ 51 8884
+ 1 8922
spec 6956 8884 6958
+ 8884 51
+ 1 8925
+ 8901 51
+ 5 8927
= 8928 8
= 8927 1
+ 51 8883
+ 1 8931
spec 6956 8883 6958
+ 8883 51
+ 1 8934
+ 8900 51
+ 5 8936
= 8937 8
= 8936 1
+ 51 8882
+ 8872 8940
+ 397 289
+ 397 1
+ 51 8943
= 8942 8944
+ 7457 8
+ 7457 1
+ 5 8947
= 8946 8948
all 8949
spec 34 8872 928
spec 8950 51 8951
spec 8945 8882 8952
+ 8882 51
+ 8872 8954
+ 8899 51
+ 397 8956
= 8957 8943
= 8956 1
+ 51 8881
+ 8872 8960
spec 8945 8881 8952
+ 8881 51
+ 8872 8963
+ 8898 51
+ 397 8965
= 8966 8943
= 8965 1
+ 51 8873
+ 8872 8969
spec 8945 8873 8952
+ 8873 51
+ 8872 8972
+ 398 51
+ 397 8974
= 8975 8943
+ 398 1
+ 1 398
= 8977 8978
spec 15 8873 928
spec 8979 51 8980
refl 8973
law 8982
subst 8976 8972 8969 8981 8983
+ 8898 1
+ 397 8977
= 8985 8986
+ 7457 5
+ 8988 1
= 8989 8946
all 8990
spec 23 8872 928
spec 8991 8873 8992
spec 8987 51 8993
subst 8968 8973 8970 8984 8994
subst 8968 8970 8960 8971 8995
refl 8964
law 8997
subst 8967 8963 8960 8996 8998
+ 8899 1
+ 397 8985
= 9000 9001
spec 8991 8881 8992
spec 9002 51 9003
subst 8959 8964 8961 8999 9004
subst 8959 8961 8940 8962 9005
refl 8955
law 9007
subst 8958 8954 8940 9006 9008
+ 8900 1
+ 397 9000
= 9010 9011
spec 8991 8882 8992
spec 9012 51 9013
subst 8939 8955 8941 9009 9014
subst 8939 8941 8931 8953 9015
refl 8935
law 9017
subst 8938 8934 8931 9016 9018
+ 8901 1
+ 5 9010
= 9020 9021
spec 22 8883 5404
spec 9022 51 9023
subst 8930 8935 8932 9019 9024
subst 8930 8932 8922 8933 9025
refl 8926
law 9027
subst 8929 8925 8922 9026 9028
+ 8902 1
+ 5 9020
= 9030 9031
spec 22 8884 5404
spec 9032 51 9033
subst 8921 8926 8923 9029 9034
subst 8921 8923 8913 8924 9035
refl 8917
law 9037
subst 8920 8916 8913 9036 9038
+ 8903 1
+ 5 9030
= 9040 9041
spec 22 8885 5404
spec 9042 51 9043
subst 8912 8917 8914 9039 9044
subst 8912 8914 8887 8915 9045
refl 8908
law 9047
subst 8911 8907 8887 9046 9048
+ 8904 1
+ 51 9040
= 9050 9051
spec 7506 8886 7507
spec 9052 51 9053
subst 8906 8908 8888 9049 9054
s 8887
= 1 8905
+ 8887 0
s 9058
+ 8904 0
s 9060
= 9061 193
add0 8887
law 9063
refl 9059
law 9065
subst 9062 9058 8887 9064 9066
addS 8887 0
law 9068
subst 8906 9059 9056 9067 9069
refl 8897
law 9071
subst 9057 8897 9056 9070 9072
= 8894 193
= 8893 1
+ 1 8872
+ 1 9076
+ 51 9077
* 289 9078
+ 5 397
+ 5 9080
+ 51 9081
* 5623 9082
= 9083 1
+ 1 8882
+ 9078 9085
+ 5 8899
+ 9082 9087
= 9088 1
+ 9077 9085
+ 51 9090
+ 9081 9087
+ 51 9092
= 9093 289
= 9092 1
+ 9076 9085
+ 1 9096
+ 9080 9087
+ 5 9098
= 9099 8
= 9098 1
+ 8872 9085
+ 1 9102
+ 397 9087
+ 5 9104
= 9105 8
+ 397 8
+ 5 8943
= 9107 9108
spec 8950 1 8951
spec 9109 8882 9110
refl 9103
law 9112
subst 9106 9102 8884 9111 9113
+ 9080 1
= 9115 9108
spec 22 8872 5404
spec 9116 9085 9117
subst 9101 9103 8885 9114 9118
refl 9097
law 9120
subst 9100 9096 8885 9119 9121
+ 9081 1
+ 5 9115
= 9123 9124
spec 22 9076 5404
spec 9125 9085 9126
subst 9095 9097 8886 9122 9127
refl 9091
law 9129
subst 9094 9090 8886 9128 9130
+ 9082 1
+ 51 9123
= 9132 9133
spec 7506 9077 7507
spec 9134 9085 9135
subst 9089 9091 8887 9131 9136
* 51 9078
* 1 9078
+ 9138 9139
* 51 9082
* 5 9082
+ 9141 9142
= 9143 1
+ 9078 9139
+ 9082 9142
= 9146 9132
= 9142 1
* 1 9077
+ 52 9149
* 5 9081
+ 5455 9151
= 9152 1
+ 1 9149
+ 5 9151
= 9155 8
= 9151 1
* 1 9076
+ 8872 9158
* 5 9080
+ 397 9160
= 9161 8943
* 5 8
+ 397 59
= 9163 9164
spec 73 1 5509
spec 9165 8872 9166
refl 9159
law 9168
subst 9162 9158 8881 9167 9169
spec 9165 9076 9166
subst 9157 9159 8882 9170 9171
refl 9154
law 9173
subst 9156 9149 8882 9172 9174
+ 1 9151
= 9152 9176
refl 9150
law 9178
subst 9177 52 1 5517 9179
subst 9153 9154 9085 9175 9180
spec 5524 9077 5525
subst 9148 9150 9085 9181 9182
refl 9145
law 9184
subst 9147 9139 9085 9183 9185
+ 1 9142
= 9143 9187
= 9141 1
* 51 9077
+ 7631 9190
* 51 9081
+ 7631 9192
= 9193 1
+ 51 9190
+ 51 9192
= 9196 289
= 9192 1
* 51 9076
+ 55 9199
* 51 9080
+ 218 9201
= 9202 1
+ 1 9199
+ 5 9201
= 9205 8
= 9201 1
* 51 8872
+ 55 9208
* 51 397
+ 218 9210
= 9211 1
+ 1 9208
+ 5 9210
= 9214 8
spec 56 8872 928
refl 9213
law 9217
subst 9215 9208 8872 9216 9218
+ 1 9210
= 9211 9220
refl 9209
law 9222
subst 9221 55 1 6026 9223
subst 9212 9213 9076 9219 9224
spec 6924 1 6925
spec 6923 8872 9226
subst 9207 9209 9076 9225 9227
refl 9204
law 9229
subst 9206 9199 9076 9228 9230
+ 1 9201
= 9202 9232
refl 9200
law 9234
subst 9233 55 1 6026 9235
subst 9203 9204 9077 9231 9236
spec 6923 9076 9226
subst 9198 9200 9077 9237 9238
refl 9195
law 9240
subst 9197 9190 9077 9239 9241
+ 1 9192
= 9193 9243
refl 9191
law 9245
subst 9244 7631 51 7646 9246
subst 9194 9195 9078 9242 9247
spec 7653 9077 7654
subst 9189 9191 9078 9248 9249
refl 9140
law 9251
subst 9188 9138 9078 9250 9252
subst 9144 9145 9086 9186 9253
spec 5627 1 5628
spec 5626 9078 9255
subst 9084 9140 9086 9254 9256
subst 9084 9086 8887 9137 9257
* 289 8889
* 5623 8892
= 9260 5624
= 8892 1
* 289 289
* 5623 5623
= 9264 1
+ 289 9076
spec 7505 9076 8099
* 1 289
+ 7651 9268
* 51 5623
* 5 5623
+ 9270 9271
= 9272 1
+ 289 9268
+ 5623 9271
= 9275 7504
= 9271 1
+ 52 8872
+ 5455 397
+ 1 397
= 9279 9280
refl 9278
law 9282
subst 9281 52 1 5517 9283
spec 5524 1 5525
subst 9277 9278 9076 9284 9285
refl 9274
law 9287
subst 9276 9268 9076 9286 9288
+ 1 9271
= 9272 9290
= 9270 1
+ 7631 218
= 9293 1
+ 51 55
+ 51 218
= 9296 289
refl 9295
law 9298
subst 9297 55 1 6026 9299
+ 1 218
= 9293 9301
refl 7652
law 9303
subst 9302 7631 51 7646 9304
subst 9294 9295 289 9300 9305
spec 7653 1 7654
subst 9292 7652 289 9306 9307
refl 9269
law 9309
subst 9291 7651 289 9308 9310
subst 9273 9274 9266 9289 9311
spec 5626 289 9255
subst 9265 9269 9266 9312 9313
subst 9265 9266 9078 9267 9314
* 289 193
* 5623 6
= 9317 5624
refl 9316
law 9319
subst 9318 193 289 8122 9320
* 1 6
= 8892 9322
refl 8889
law 9324
subst 9323 193 289 8122 9325
subst 9262 9316 9263 9321 9326
subst 9262 9263 9078 9315 9327
refl 9259
law 9329
subst 9261 8889 9078 9328 9330
* 1 8892
= 8893 9332
refl 8890
law 9334
subst 9333 193 289 8122 9335
subst 9075 9259 9079 9331 9336
subst 9075 9079 8887 9258 9337
refl 8891
law 9339
subst 9074 8890 8887 9338 9340
subst 8896 9056 8897 9073 9341
subst 8896 8897 8888 9055 9342
subst 8895 8891 8888 9343 9340
+ 51 289
+ 51 9076
* 9345 9346
+ 51 5623
+ 51 9080
* 9348 9349
= 9350 1
+ 1 9085
+ 51 9352
+ 9346 9353
+ 5 9087
+ 51 9355
+ 9349 9356
= 9357 1
+ 9076 9353
+ 51 9359
+ 9080 9356
+ 51 9361
= 9362 289
= 9361 1
+ 8872 9353
+ 1 9365
+ 397 9356
+ 5 9367
= 9368 8
= 9367 1
+ 8872 9352
+ 51 9371
+ 397 9355
+ 51 9373
= 9374 289
= 9373 1
spec 9109 9085 9110
subst 9376 9103 8885 9114 9377
refl 9372
law 9379
subst 9375 9371 8885 9378 9380
spec 8945 9352 8952
subst 9370 9372 8913 9381 9382
refl 9366
law 9384
subst 9369 9365 8913 9383 9385
spec 9116 9353 9117
subst 9364 9366 8914 9386 9387
subst 9364 8914 8887 8915 9388
refl 9360
law 9390
subst 9363 9359 8887 9389 9391
+ 9349 1
+ 51 9115
= 9393 9394
spec 7506 9076 7507
spec 9395 9353 9396
subst 9358 9360 8888 9392 9397
* 51 9346
* 289 9346
+ 9399 9400
* 51 9349
* 5623 9349
+ 9402 9403
= 9404 1
+ 9346 9400
+ 9349 9403
= 9407 9393
= 9403 1
+ 1 8881
+ 9346 9410
+ 5 8898
+ 9349 9412
= 9413 1
+ 9076 9410
+ 51 9415
+ 9080 9412
+ 51 9417
= 9418 289
= 9417 1
+ 8872 9410
+ 1 9421
+ 397 9412
+ 5 9423
= 9424 8
spec 9109 8881 9110
refl 9422
law 9427
subst 9425 9421 9085 9426 9428
spec 9116 9410 9117
subst 9420 9422 9352 9429 9430
refl 9416
law 9432
subst 9419 9415 9352 9431 9433
spec 9395 9410 9396
subst 9414 9416 9353 9434 9435
* 1 9346
+ 9399 9437
* 5 9349
+ 9402 9439
= 9440 1
+ 9346 9437
+ 9349 9439
= 9443 9393
= 9439 1
+ 52 9158
+ 5455 9160
= 9447 1
+ 1 9158
+ 5 9160
= 9450 8
refl 9449
law 9452
subst 9451 9158 8881 9167 9453
+ 1 9160
= 9447 9455
refl 9446
law 9457
subst 9456 52 1 5517 9458
subst 9448 9449 9410 9454 9459
spec 5524 9076 5525
subst 9445 9446 9410 9460 9461
refl 9442
law 9463
subst 9444 9437 9410 9462 9464
+ 1 9439
= 9440 9466
= 9402 1
+ 7631 9199
+ 7631 9201
= 9470 1
+ 51 9199
+ 51 9201
= 9473 289
refl 9472
law 9475
subst 9474 9199 9076 9228 9476
= 9470 9232
refl 9469
law 9479
subst 9478 7631 51 7646 9480
subst 9471 9472 9346 9477 9481
spec 7653 9076 7654
subst 9468 9469 9346 9482 9483
refl 9438
law 9485
subst 9467 9399 9346 9484 9486
subst 9441 9442 9411 9465 9487
spec 5626 9346 9255
subst 9409 9438 9411 9488 9489
subst 9409 9411 9353 9436 9490
refl 9406
law 9492
subst 9408 9400 9353 9491 9493
+ 1 9403
= 9404 9495
refl 9401
law 9497
subst 9496 9399 9346 9484 9498
subst 9405 9406 9354 9494 9499
* 9348 1
+ 55 5624
= 9501 9502
spec 5627 289 5628
spec 9503 9346 9504
subst 9351 9401 9354 9500 9505
subst 9351 9354 8888 9398 9506
* 193 1
s 9508
* 9345 9509
* 9348 8878
= 9511 9501
= 8878 1
+ 9076 51
+ 9080 51
= 9515 1
+ 51 8872
+ 1 9517
spec 6956 8872 6958
+ 8872 51
+ 1 9520
+ 397 51
+ 5 9522
= 9523 8
= 8943 9280
spec 15 8872 928
spec 9525 51 9526
refl 9521
law 9528
subst 9524 9520 9517 9527 9529
spec 9116 51 9117
subst 9516 9521 9518 9530 9531
subst 9516 9518 9346 9519 9532
s 9076
= 1 9515
+ 9076 0
s 9536
+ 9080 0
s 9538
= 9539 193
add0 9076
law 9541
refl 9537
law 9543
subst 9540 9536 9076 9542 9544
addS 9076 0
law 9546
subst 9516 9537 9534 9545 9547
refl 9514
law 9549
subst 9535 9514 9534 9548 9550
= 8878 193
= 8877 1
* 289 1
* 5623 5
= 9555 1
+ 55 8872
+ 218 397
= 9558 9280
refl 9557
law 9560
subst 9559 55 1 6026 9561
spec 5626 1 9255
subst 9556 9557 9076 9562 9563
= 8877 64
refl 9508
law 9566
subst 9565 193 289 8122 9567
subst 9553 9554 9076 9564 9568
refl 9509
law 9570
subst 9552 9508 9076 9569 9571
subst 9513 9534 9514 9551 9572
subst 9513 9514 9346 9533 9573
refl 9510
law 9575
subst 9512 9509 9346 9574 9576
* 1 8878
= 8879 9578
s 193
= 2184 1
+ 289 51
+ 5623 51
= 9583 1
+ 51 8103
+ 51 8071
= 9586 289
refl 9585
law 9588
subst 9587 8103 289 8105 9589
spec 7505 51 8099
subst 9584 9585 9345 9590 9591
s 289
= 1 9583
+ 289 0
s 9595
+ 5623 0
s 9597
= 9598 193
add0 289
law 9600
refl 9596
law 9602
subst 9599 9595 289 9601 9603
addS 289 0
law 9605
subst 9584 9596 9593 9604 9606
refl 9582
law 9608
subst 9594 9582 9593 9607 9609
= 2184 193
refl 9580
law 9612
subst 9611 193 289 8122 9613
subst 9581 9593 9582 9610 9614
subst 9581 9582 9345 9592 9615
* 9580 9509
refl 9617
law 9618
subst 9579 9580 9345 9616 9619
subst 8880 9510 9347 9577 9620
subst 8880 9347 8888 9507 9621
subst 8880 8888 8891 9344 9622
subst 8875 193 5 8876 9623
mp 8868 8869 9624
intro 9625
mp 8865 928 9626
intro 9627
gen 9628
mp 196 8858 9629
intro 9630
dne 9631
intro 9632
gen 9633
mp 405 8856 9634
intro 9635
spec 198 1 928
= 0 1
imp 9638 89
imp 302 9639
spec 189 0 928
spec 9640 1 9641
mp 302 9642 928
subst 4211 1 0 928 4334
mp 9638 9643 9644
intro 9645
mp 192 9637 9646
intro 9647
gen 9648
mp 396 9636 9649
intro 9650
imp 383 89
all 9652
= 3996 17
imp 9654 89
all 9655
imp 9656 89
imp 9657 89
imp 673 9658
imp 9659 89
imp 9660 89
all 9661
imp 9662 89
* 193 5
spec 373 9664 928
spec 9663 17 9665
imp 681 89
all 9667
imp 9668 89
spec 9667 1 928
imp 4003 681
* 438 1
+ 9672 5
= 9673 569
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
imp 1557 9678
imp 9679 89
imp 9680 1566
all 9681
= 376 576
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
imp 242 9687
imp 9688 89
= 576 244
imp 9690 89
all 9691
imp 9692 89
imp 9693 89
imp 242 9694
imp 9695 89
imp 9689 9696
all 9697
all 9698
spec 387 112 928
spec 9699 17 9700
spec 9682 5 9701
spec 9671 1 9702
mp 383 9703 928
mp 251 9670 9704
intro 9705
mp 9669 928 9706
intro 9707
gen 9708
mp 9653 9666 9709
intro 9710
dne 9711
gen 9712
gen 9713
gen 9714
mp 394 9651 9715
intro 9716
mp 382 928 4142
intro 9718
dne 9719
mp 242 928 9720
mp 380 928 928
intro 9722
intro 9723
mp 382 928 9724
intro 9725
dne 9726
spec 521 1 928
= 252 1
= 1 4155
subst 9730 376 127 928 4166
subst 9729 376 244 4167 9731
mp 245 9728 9732
intro 9733
mp 523 928 9734
intro 9735
gen 9736
mp 379 9727 9737
intro 9738
dne 9739
mp 248 9721 9740
intro 9741
intro 9742
gen 9743
gen 9744
gen 9745
gen 9746
mp 388 9717 9747
intro 9748
= 362 168
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
imp 360 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 372 9759
all 9760
= 7 168
imp 9762 89
all 9763
imp 9764 89
+ 8859 5
= 9766 0
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
imp 9765 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
ind 372
+ 58 0
= 9778 0
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
imp 293 9783
imp 9784 89
spec 9774 0 928
mp 293 928 8036
* 193 0
+ 9788 0
= 9789 0
spec 9780 0 928
* 6 0
+ 9792 0
= 9793 1
mul0 193
law 9795
add0 9788
law 9797
subst 9794 9788 0 9796 9798
mp 9790 9791 9799
intro 9800
mp 9782 9787 9801
intro 9802
mp 9785 9786 9803
intro 9804
mp 9776 9777 9805
+ 628 5
= 9807 356
imp 9808 89
all 9809
imp 9810 89
imp 9811 89
imp 7125 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
mp 366 928 928
intro 9818
intro 9819
mp 368 928 9820
intro 9821
dne 9822
+ 4207 5
= 9824 618
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
imp 7216 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
= 6 356
imp 9835 89
= 1863 618
imp 9837 89
all 9838
imp 9839 89
+ 628 168
= 9841 356
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
imp 9840 9846
imp 9847 89
spec 9832 6 928
imp 8070 89
= 1869 5
imp 9851 89
all 9852
imp 9853 89
imp 9850 9854
imp 1915 9855
spec 210 6 928
spec 9856 356 9857
mp 3304 9858 928
mp 9836 9859 928
mp 9840 928 9860
+ 361 6
= 9862 168
spec 9843 1 928
+ 625 168
= 9865 1
s 362
s 4189
= 9868 193
refl 9867
law 9870
subst 9869 362 17 928 9871
addS 361 5
law 9873
subst 9866 9867 168 9872 9874
mp 9863 9864 9875
intro 9876
mp 9845 9861 9877
intro 9878
mp 9848 9849 9879
intro 9880
mp 9834 928 9881
intro 9882
+ 628 0
= 9884 356
imp 9885 89
all 9886
imp 9887 89
imp 9888 89
imp 4971 9889
imp 9890 89
spec 9832 0 928
spec 293 112 928
mp 4971 928 9893
* 356 193
+ 9895 0
= 9896 168
spec 9886 193 928
+ 4639 0
= 9899 1
+ 361 356
= 4480 1
+ 64 1
+ 64 168
= 9903 9904
= 1 618
= 1 168
refl 6
law 9908
subst 9907 6 356 928 9909
refl 356
law 9911
subst 9906 356 6 9910 9912
+ 58 6
refl 9914
law 9915
subst 9905 6 356 9913 9916
subst 9902 9862 168 9875 9917
mulS 356 1
law 9919
add0 9895
law 9921
subst 9900 9895 9901 9920 9922
subst 9900 9901 168 9918 9923
mp 9897 9898 9924
intro 9925
mp 9888 9894 9926
intro 9927
mp 9891 9892 9928
intro 9929
mp 9834 928 9930
intro 9931
mp 9836 9883 9932
intro 9933
dne 9934
mp 9834 928 9935
intro 9936
gen 9937
mp 365 9823 9938
intro 9939
dne 9940
intro 9941
mp 368 928 4369
intro 9943
dne 9944
mp 360 9942 9945
mp 9817 928 9946
intro 9947
gen 9948
mp 371 928 9949
intro 9950
dne 9951
intro 9952
gen 9953
mp 9761 9806 9954
gen 9955
mp 374 9749 9956
intro 9957
= 8 356
imp 9959 89
all 9960
imp 9961 89
imp 9962 341
imp 302 9963
all 9964
imp 9965 345
imp 9966 89
imp 9967 89
imp 302 9968
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
imp 353 9973
all 9974
= 8 0
imp 9976 89
all 9977
imp 9978 89
imp 9979 341
imp 302 9980
all 9981
imp 9982 200
imp 9983 89
imp 9984 89
imp 302 9985
imp 9986 89
imp 9987 89
all 9988
imp 9989 89
ind 353
= 59 168
imp 9992 89
all 9993
imp 9994 89
imp 9979 9995
imp 302 9996
all 9997
imp 102 89
imp 9998 9999
imp 10000 89
imp 10001 89
imp 293 10002
imp 10003 89
spec 9988 193 928
= 289 0
imp 10006 89
all 10007
imp 10008 89
spec 181 0 928
imp 108 302
imp 298 10011
all 10012
spec 125 51 928
spec 10013 1 10014
spec 10012 0 10015
mp 302 10016 928
mp 9979 10017 928
mp 10009 10010 10018
intro 10019
dne 10020
intro 10021
intro 10022
gen 10023
mp 9998 928 10024
mp 102 10025 3978
intro 10026
mp 10001 9787 10027
intro 10028
mp 10004 10005 10029
intro 10030
mp 9990 9991 10031
= 8 618
imp 10033 89
all 10034
imp 10035 89
imp 10036 341
imp 302 10037
all 10038
imp 692 89
imp 10039 10040
imp 10041 89
imp 10042 89
imp 302 10043
imp 10044 89
imp 10045 89
all 10046
imp 10047 89
* 5 168
= 289 10049
imp 10050 89
all 10051
imp 10052 89
* 17 356
= 59 10054
imp 10055 89
all 10056
imp 10057 89
imp 9962 10058
imp 302 10059
all 10060
= 113 10049
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
imp 10061 10066
imp 10067 89
imp 10068 89
imp 10053 10069
imp 10070 89
spec 10046 9322 928
= 289 168
imp 10073 89
all 10074
imp 10075 89
spec 309 1 928
spec 308 6 10077
mp 302 10078 928
spec 293 5 928
mp 10076 10079 10080
mp 10053 928 10081
imp 9907 89
= 70 112
imp 10084 89
all 10085
imp 10086 89
= 70 148
imp 10088 89
all 10089
imp 10090 89
imp 10087 10091
spec 322 1 928
spec 321 5 10093
spec 10092 168 10094
imp 421 473
imp 302 10096
spec 10097 1 928
mp 302 10098 928
spec 324 17 7339
spec 209 168 4745
mp 9962 10101 928
mp 10083 10102 928
mp 360 10100 10103
mp 337 10099 10104
mp 341 10095 10105
mp 10058 928 10106
intro 10107
= 64 10049
spec 10056 5 928
= 1351 10054
subst 4211 1 168 928 4334
* 1 356
= 361 10113
spec 66 168 928
spec 10114 5 10115
subst 10111 168 1 10112 10116
mp 10109 10110 10117
intro 10118
mp 10058 928 10119
intro 10120
mp 10083 10108 10121
intro 10122
dne 10123
intro 10124
intro 10125
gen 10126
mp 10061 928 10127
= 8 10049
imp 10129 89
all 10130
imp 10131 89
spec 3085 1 3086
spec 4912 9322 10133
mp 121 10134 928
spec 332 1 928
spec 331 6 10136
mp 10076 10137 10080
mp 10132 10135 10138
mp 10065 10128 10139
intro 10140
mp 10068 10082 10141
intro 10142
mp 10071 10072 10143
intro 10144
intro 10145
mp 121 928 928
intro 10147
intro 10148
mp 346 928 10149
intro 10150
dne 10151
mp 121 10146 10152
intro 10153
mp 344 928 928
intro 10155
intro 10156
mp 346 928 10157
intro 10158
dne 10159
mp 344 10154 10160
intro 10161
mp 347 928 928
intro 10163
intro 10164
mp 349 928 10165
intro 10166
dne 10167
mp 347 10162 10168
intro 10169
mp 349 928 3261
intro 10171
dne 10172
mp 302 10170 10173
intro 10174
mp 350 10175 928
mp 10048 928 10176
intro 10177
gen 10178
mp 352 928 10179
intro 10180
dne 10181
intro 10182
gen 10183
mp 9975 10032 10184
gen 10185
mp 355 9958 10186
intro 10187
+ 5458 1
= 10189 69
imp 10190 89
all 10191
imp 10192 89
= 25 5458
imp 10194 89
all 10195
imp 10196 89
= 113 6308
imp 10198 89
all 10199
imp 10200 89
+ 6308 1
= 10202 5
imp 10203 89
all 10204
imp 10205 89
imp 10206 121
imp 10201 10207
spec 4913 5455 4914
spec 10208 59 10209
= 5 5455
spec 4752 5455 4753
= 1 5458
refl 5455
law 10214
subst 10213 5455 5 5481 10215
mp 10211 10212 10216
mp 10197 10210 10217
= 10202 148
imp 10219 89
all 10220
imp 10221 89
imp 302 10222
imp 7147 10223
= 147 6319
imp 10225 89
all 10226
imp 10227 89
imp 108 10228
imp 4963 10229
all 10230
= 2803 112
imp 10232 89
all 10233
imp 10234 89
* 252 17
+ 10236 1
= 10237 148
imp 10238 89
all 10239
imp 10240 89
imp 108 10241
imp 10235 10242
all 10243
all 10244
spec 157 5 928
spec 10245 5 10246
spec 10231 51 10247
spec 10224 1 10248
mp 3296 10249 3298
mp 302 10250 928
mp 10193 10218 10251
intro 10252
gen 10253
gen 10254
mp 333 10188 10255
intro 10256
+ 8073 1
= 10258 8071
imp 10259 89
all 10260
imp 10261 89
= 6187 18
imp 10263 89
all 10264
imp 10265 89
imp 10266 4910
all 10267
spec 166 5 928
spec 10268 1 10269
spec 164 51 10270
= 169 8071
imp 10272 89
all 10273
imp 10274 89
= 10258 168
imp 10276 89
all 10277
imp 10278 89
+ 6471 1
= 10280 356
imp 10281 89
all 10282
imp 10283 89
= 10280 5
imp 10285 89
all 10286
imp 10287 89
imp 1915 10288
imp 10284 10289
+ 5636 1
= 10291 17
imp 10292 89
all 10293
imp 10294 89
= 10291 5
imp 10296 89
all 10297
imp 10298 89
imp 108 10299
imp 10295 10300
all 10301
spec 125 8071 928
spec 10302 6 10303
spec 10290 8103 10304
= 8071 6
imp 8075 10288
spec 110 8071 928
spec 10307 6 10308
subst 9907 6 5623 8092 9909
subst 8075 5623 6 10310 8072
mp 10306 10309 10311
mp 10279 10305 10312
= 7 8071
imp 10314 89
all 10315
imp 10316 89
= 722 168
imp 10318 89
all 10319
imp 10320 89
imp 186 1915
imp 10321 10322
spec 3359 193 3360
spec 10323 8103 10324
mp 173 10325 928
= 193 8103
imp 8102 186
spec 110 193 928
spec 10328 8103 10329
subst 8106 8103 289 8105 8120
subst 8102 289 8103 10331 8122
mp 10327 10330 10332
mp 10317 10326 10333
mp 10275 10313 10334
mp 10262 10271 10335
intro 10336
gen 10337
gen 10338
mp 326 10257 10339
intro 10340
= 5967 406
imp 10342 89
all 10343
imp 10344 89
* 112 64
= 10346 69
spec 10343 64 928
* 127 6120
= 10349 1
* 311 5
* 6319 17
= 10352 1351
refl 10351
law 10354
subst 10353 311 17 928 10355
= 1 10352
spec 6828 1 6829
spec 6354 5 10358
subst 10357 10351 10346 10359 10355
subst 10350 10351 69 10356 10360
mp 10347 10348 10361
intro 10362
mp 10345 928 10363
intro 10364
gen 10365
mp 314 928 10366
intro 10367
dne 10368
intro 10369
gen 10370
gen 10371
gen 10372
mp 323 10341 10373
intro 10374
+ 7631 1
= 10376 69
imp 10377 89
all 10378
imp 10379 89
= 289 7631
imp 10381 89
all 10382
imp 10383 89
= 10376 5
imp 10385 89
all 10386
imp 10387 89
imp 10388 302
imp 10384 10389
spec 10013 7631 10014
spec 10390 59 10391
= 51 7631
= 51 1
imp 10394 302
spec 110 51 928
spec 10395 7631 10396
= 1 7631
refl 7631
law 10399
subst 10398 7631 51 7646 10400
mp 10393 10397 10401
mp 10384 10392 10402
= 10376 148
imp 10404 89
all 10405
imp 10406 89
imp 302 10407
imp 550 10408
= 4982 6319
imp 10410 89
all 10411
imp 10412 89
imp 108 10413
imp 417 10414
all 10415
spec 4997 5 4998
spec 10416 51 10417
spec 10409 1 10418
mp 298 10419 928
mp 302 10420 928
mp 10380 10403 10421
intro 10422
intro 10423
gen 10424
gen 10425
mp 310 10375 10426
intro 10427
imp 97 293
spec 175 0 928
spec 10429 1 10430
mp 97 10431 7107
gen 10432
mp 294 10428 10433
intro 10434
= 51 225
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
imp 223 10440
imp 10441 89
= 51 244
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
imp 242 10447
imp 10448 89
s 6616
+ 10450 1
= 10451 258
imp 10452 89
all 10453
imp 10454 89
+ 263 6616
= 51 10456
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
imp 10455 10461
imp 10462 89
imp 10449 10463
imp 236 10464
all 10465
all 10466
imp 10442 89
imp 10467 10468
imp 10469 89
imp 10470 89
imp 10442 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
spec 285 51 928
s 7631
= 217 10478
imp 10479 89
all 10480
imp 10481 89
* 1 10478
+ 10483 51
= 51 10484
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
imp 10482 10489
imp 10490 89
* 168 51
s 10492
= 7 10493
imp 10494 89
all 10495
imp 10496 89
* 1 10493
+ 10498 5
= 51 10499
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
imp 10497 10504
imp 10505 89
s 6096
+ 10507 1
* 256 51
s 10509
= 10508 10510
imp 10511 89
all 10512
imp 10513 89
* 1 10510
+ 10515 6096
= 51 10516
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
imp 10514 10521
imp 10522 89
imp 10506 10523
imp 236 10524
all 10525
all 10526
imp 10491 89
imp 10527 10528
imp 10529 89
imp 10530 89
imp 10491 10531
imp 10532 89
spec 10474 51 928
+ 216 0
= 10535 10478
spec 10480 0 928
= 10535 1
+ 51 51
= 1 10478
= 10478 1
= 1 10539
= 10539 1
+ 51 0
s 10544
= 10545 193
add0 51
law 10547
refl 10545
law 10549
subst 10546 10544 51 10548 10550
addS 51 0
law 10552
subst 10543 10545 216 10551 10553
refl 10539
law 10555
subst 10542 10539 216 10554 10556
= 10478 193
refl 10478
law 10559
subst 10558 7631 51 7646 10560
subst 10541 216 10539 10557 10561
subst 10540 10478 10539 10562 10560
+ 10539 0
add0 10539
law 10565
= 10535 8108
refl 10535
law 10568
subst 10567 216 10539 10557 10569
subst 10538 10564 10539 10566 10570
subst 10538 10539 10478 10563 10571
mp 10536 10537 10572
intro 10573
mp 10482 928 10574
* 0 10478
+ 10576 51
= 51 10577
spec 10486 0 928
= 1 10577
= 10577 1
+ 0 51
spec 3 51 928
= 10577 8103
= 10576 1
* 0 10539
spec 49 10539 928
= 10576 48
refl 10576
law 10589
subst 10588 10478 10539 10562 10590
subst 10585 10586 0 10587 10591
refl 10577
law 10593
subst 10584 10576 0 10592 10594
subst 10581 10582 51 10583 10595
subst 10580 10577 51 10596 10594
mp 10578 10579 10597
intro 10598
mp 10488 10575 10599
intro 10600
mp 10491 928 10601
mp 10527 928 3372
mp 10491 10603 10601
intro 10604
mp 10530 10602 10605
intro 10606
mp 10533 10534 10607
intro 10608
mp 10476 10477 10609
intro 10610
gen 10611
mp 288 10435 10612
intro 10613
spec 3359 1 3360
spec 7101 5 10615
spec 2165 1 2166
mp 108 10617 928
mp 187 10618 928
mp 186 10616 10619
mp 204 10620 928
mp 3341 3342 10621
intro 10622
dne 10623
intro 10624
intro 10625
gen 10626
gen 10627
mp 215 10614 10628
intro 10629
mp 192 9637 928
= 619 112
imp 10632 89
all 10633
imp 10634 89
spec 10633 1 928
+ 618 5
= 10637 1
= 1 133
refl 135
law 10640
subst 10639 135 17 928 10641
subst 5274 17 135 10642 5281
= 10637 128
+ 51 3092
+ 112 193
+ 127 6
= 1 10647
= 10647 1
+ 112 289
+ 127 5623
= 10651 1
+ 51 113
+ 51 2893
= 10654 289
spec 5860 1 5861
refl 10653
law 10657
subst 10655 113 3092 10656 10658
+ 127 289
+ 51 128
= 10660 10661
spec 5872 51 5873
spec 10662 1 10663
subst 10652 10653 10645 10659 10664
= 10647 128
refl 10646
law 10667
subst 10666 193 289 8122 10668
subst 10649 10650 10645 10665 10669
subst 10648 10646 10645 10670 10668
+ 6263 1
+ 5604 5
= 10673 1
+ 5604 1
= 10675 10661
spec 7506 112 7507
spec 10676 1 10677
subst 10674 10653 10645 10659 10678
= 10637 13
refl 722
law 10681
subst 10680 356 6263 6489 10682
subst 10638 10672 10645 10679 10683
subst 10638 10645 10646 10671 10684
subst 10644 193 5 8876 10685
subst 10638 135 17 10643 10686
mp 7096 10636 10687
intro 10688
mp 10635 928 10689
intro 10690
gen 10691
mp 196 10631 10692
intro 10693
dne 10694
mp 7099 928 10695
intro 10696
= 112 1
= 112 113
= 1 6475
refl 8078
law 10701
subst 10700 8078 17 8493 10702
subst 10699 0 1 9644 10703
subst 10698 25 5 928 10704
mp 37 928 10705
intro 10706
dne 10707
mp 7099 928 10708
intro 10709
mp 192 10697 10710
intro 10711
dne 10712
mp 7099 928 10713
intro 10714
gen 10715
mp 107 928 10716
intro 10717
dne 10718
intro 10719
intro 10720
gen 10721
gen 10722
mp 211 10630 10723
intro 10724
imp 186 89
= 8 168
imp 10727 89
all 10728
imp 10729 89
imp 10726 10730
all 10731
imp 206 10732
all 10733
imp 97 89
imp 10735 9979
all 10736
ind 206
mp 97 928 7107
intro 10739
dne 10740
intro 10741
gen 10742
mp 10737 10738 10743
= 25 356
imp 10745 89
all 10746
imp 10747 89
spec 175 1 928
spec 174 17 10749
imp 10040 421
spec 10751 1 928
= 619 6
imp 10753 89
all 10754
imp 10755 89
imp 692 10756
spec 175 17 928
spec 10757 1 10758
mp 121 10759 928
subst 3356 193 5 8876 10760
mp 7099 928 10761
intro 10762
mp 345 10752 10763
mp 337 10750 10764
subst 10036 193 5 8876 10765
mp 10748 928 10766
intro 10767
gen 10768
mp 196 10631 10769
intro 10770
dne 10771
mp 10730 928 10772
intro 10773
spec 97 6 928
subst 9962 0 1 9644 10775
mp 10730 928 10776
intro 10777
mp 192 10774 10778
intro 10779
dne 10780
intro 10781
gen 10782
intro 10783
gen 10784
mp 10734 10744 10785
mp 207 10725 10786
intro 10787
= 193 0
imp 10789 89
= 6 193
imp 10791 89
all 10792
imp 10793 89
imp 10790 10794
imp 198 10795
all 10796
= 0 0
imp 10798 89
= 0 193
imp 10800 89
all 10801
imp 10802 89
imp 10799 10803
ind 198
refl 0
law 10806
mp 10798 928 10807
intro 10808
dne 10809
intro 10810
mp 10804 10805 10811
= 193 193
spec 10792 1 928
refl 193
law 10815
mp 10813 10814 10816
intro 10817
intro 10818
intro 10819
gen 10820
mp 10797 10812 10821
mp 199 10788 10822
intro 10823
mp 186 10616 928
spec 110 1 928
spec 109 5 10826
subst 2200 5 1 928 2202
mp 4211 10827 10828
mp 204 10825 10829
mp 3341 3342 10830
intro 10831
intro 10832
gen 10833
gen 10834
mp 190 10824 10835
intro 10836
nz 1
law 10838
+ 5 193
= 10840 8076
+ 1 6
= 10842 8108
= 6 0
imp 10843 10844
+ 1 168
= 10846 13
= 168 5
imp 10847 10848
all 10849
spec 46 193 928
spec 10850 0 10851
spec 10845 5 10852
+ 17 6
= 10854 1
= 1 8078
refl 8076
law 10857
subst 10856 8076 5 8082 10858
subst 8054 5 8076 10859 928
+ 17 5623
= 10861 1
+ 17 289
= 10863 8064
spec 5714 51 5715
spec 10864 1 10865
subst 10862 6955 8051 8062 10866
= 10854 25
refl 10840
law 10869
subst 10868 193 289 8122 10870
subst 10855 6954 8051 10867 10871
subst 10855 8051 7 8097 10872
subst 10855 7 8076 10860 10873
mp 10841 10853 10874
mp 10789 10839 10875
mp 89 928 10876
intro 10877
gen 10878
mp 179 928 10879
intro 10880
dne 10881
intro 10882
gen 10883
mp 182 10837 10884
intro 10885
spec 10319 1 928
+ 356 5
= 10888 193
= 1 135
refl 25
law 10891
subst 10890 25 5 928 10892
subst 2200 5 25 10893 2202
= 10888 1
+ 51 42
s 25
s 135
= 1 10898
= 10898 1
+ 42 51
+ 5 112
+ 10902 51
= 10903 1
+ 1 8055
spec 6956 17 6958
+ 1 8073
+ 5 6471
= 10908 8
refl 10907
law 10910
subst 10909 8073 8055 8488 10911
+ 10902 1
= 10913 5712
spec 22 17 5404
spec 10914 51 10915
subst 10904 10907 10905 10912 10916
subst 10904 10905 10896 10906 10917
s 42
= 1 10903
+ 42 0
s 10921
+ 10902 0
s 10923
= 10924 193
add0 42
law 10926
refl 10922
law 10928
subst 10925 10921 42 10927 10929
addS 42 0
law 10931
subst 10904 10922 10919 10930 10932
refl 10901
law 10934
subst 10920 10901 10919 10933 10935
= 10898 193
spec 3093 1 3094
refl 10897
law 10939
subst 10937 25 42 10938 10940
subst 10900 10919 10901 10936 10941
subst 10900 10901 10896 10918 10942
subst 10899 10897 10896 10943 10940
+ 6263 5
= 10945 1
+ 51 135
= 10947 289
refl 8064
law 10949
subst 10948 25 42 10938 10950
= 10672 10653
spec 7506 17 7507
spec 10952 1 10953
subst 10946 8064 10896 10951 10954
= 10888 13
refl 169
law 10957
subst 10956 168 8055 8503 10958
subst 10895 8063 10896 10955 10959
subst 10895 10896 10897 10944 10960
subst 10889 25 5 10894 10961
mp 170 10887 10962
intro 10963
mp 10321 928 10964
intro 10965
gen 10966
mp 107 928 10967
intro 10968
dne 10969
intro 10970
gen 10971
gen 10972
mp 176 10886 10973
intro 10974
spec 130 1 928
+ 113 5
= 10977 18
= 6187 113
= 2893 112
imp 10979 10980
= 2754 8
= 2753 5
imp 10982 10983
all 10984
spec 40 113 928
spec 10985 17 10986
spec 10981 5 10987
+ 2893 17
= 10989 1
+ 1 10902
+ 133 5
= 1 10992
= 10992 1
+ 17 127
+ 10995 5
= 10996 1
+ 5 3092
spec 32 112 5730
+ 17 2893
= 11000 25
refl 5712
law 11002
subst 11001 113 3092 10656 11003
+ 10995 1
+ 17 128
= 11005 11006
spec 5361 112 5362
spec 11007 1 11008
subst 10997 5712 10998 11004 11009
subst 10997 10998 10991 10999 11010
= 10992 13
spec 5860 5 5861
refl 159
law 11014
subst 11012 135 10902 11013 11015
subst 10994 10913 10991 11011 11016
subst 10993 159 10991 11017 11015
+ 3092 5
+ 5 127
+ 11020 17
= 11021 1
+ 1 135
+ 5 133
= 11024 8
refl 11023
law 11026
subst 11025 135 10902 11013 11027
+ 11020 1
= 11029 5881
spec 22 112 5404
spec 11030 5 11031
subst 11022 11023 10991 11028 11032
= 10989 42
refl 10977
law 11035
subst 11034 113 3092 10656 11036
subst 10990 11019 10991 11033 11037
subst 10990 10991 159 11018 11038
subst 10990 159 18 928 11039
mp 10978 10988 11040
mp 114 10976 11041
intro 11042
mp 132 928 11043
intro 11044
gen 11045
mp 162 928 11046
intro 11047
dne 11048
intro 11049
gen 11050
gen 11051
gen 11052
mp 167 10975 11053
intro 11054
* 252 112
+ 11056 1
= 11057 146
imp 11058 89
all 11059
imp 11060 89
* 569 127
+ 11062 1
= 11063 11056
imp 11064 89
all 11065
imp 11066 89
+ 6096 5967
+ 11056 11068
= 11069 146
spec 11065 11068 928
+ 1613 64
+ 11062 11072
= 11073 6612
= 1 5243
refl 532
law 11076
subst 11075 532 127 928 11077
subst 4157 127 532 11078 4159
* 5243 5
+ 1613 11080
+ 11062 11081
* 5243 1
= 11082 11083
= 1 2893
refl 113
law 11086
subst 11085 113 17 928 11087
subst 5274 17 113 11088 5281
= 11082 1
+ 6096 854
+ 5287 11091
+ 64 11092
* 532 113
* 5243 2893
= 1 11095
= 11095 1
+ 5 252
* 11098 3092
+ 17 569
* 11100 11020
= 11101 1
+ 64 6096
+ 5287 854
+ 11103 11104
+ 6120 1613
+ 1245 1488
+ 11106 11107
= 11108 1
+ 6096 11104
+ 64 11110
+ 1613 11107
+ 6120 11112
= 11113 6138
+ 1613 5331
+ 1245 7491
= 11115 11116
spec 8547 5287 8548
spec 11117 854 11118
refl 11111
law 11120
subst 11114 11110 11092 11119 11121
+ 11106 1
+ 6120 7491
= 11123 11124
spec 6254 6096 6255
spec 11125 11104 11126
subst 11109 11111 11093 11122 11127
* 5 3092
* 252 3092
+ 11129 11130
* 17 11020
* 569 11020
+ 11132 11133
= 11134 1
+ 11103 11130
+ 11106 11133
= 11137 11123
= 11133 1
+ 5620 11056
+ 5940 11062
= 11141 1
+ 5287 11056
+ 1245 11062
= 11144 5331
spec 5947 112 5948
refl 11143
law 11147
subst 11145 11056 854 11146 11148
+ 1 11062
= 11141 11150
refl 11140
law 11152
subst 11151 5620 5287 5949 11153
subst 11142 11143 11104 11149 11154
* 569 8
+ 5940 5946
= 11156 11157
* 576 8
* 576 5
+ 11160 8691
= 11159 11161
all 11162
spec 74 252 928
spec 11163 1 11164
spec 11158 112 11165
subst 11139 11140 11104 11155 11166
refl 11136
law 11168
subst 11138 11130 11104 11167 11169
+ 1 11133
= 11134 11171
= 11132 1
+ 59 6096
+ 69 1613
= 11175 8367
refl 11174
law 11177
subst 11176 59 64 7551 11178
spec 5472 1 5473
spec 72 112 11180
subst 11173 11174 11103 11179 11181
refl 11131
law 11183
subst 11172 11129 11103 11182 11184
subst 11135 11136 11105 11170 11185
* 11100 1
+ 70 5946
= 11187 11188
* 135 1
+ 311 59
= 11190 11191
all 11192
spec 80 5 928
spec 11193 252 11194
spec 11189 3092 11195
subst 11102 11131 11105 11186 11196
subst 11102 11105 11093 11128 11197
* 11098 113
* 11100 2893
= 11200 11187
refl 11199
law 11202
subst 11201 113 3092 10656 11203
* 1 2893
= 11095 11205
spec 5566 5 5567
refl 11094
law 11208
subst 11206 532 11098 11207 11209
subst 11097 11199 11099 11204 11210
subst 11097 11099 11093 11198 11211
subst 11096 11094 11093 11212 11209
+ 5287 6096
+ 64 11214
+ 854 11215
+ 1245 1613
+ 6120 11217
+ 1488 11218
= 11219 1
+ 854 11214
+ 64 11221
+ 1488 11217
+ 6120 11223
= 11224 6138
= 11223 1
+ 854 6096
+ 5287 11227
+ 1488 1613
+ 1245 11229
= 11230 5331
+ 1488 1
+ 1 1488
= 11232 11233
spec 15 854 928
spec 11234 6096 11235
refl 11228
law 11237
subst 11231 11227 11091 11236 11238
+ 1488 5331
+ 1245 11232
= 11240 11241
+ 1523 8
+ 1523 1
+ 5 11244
= 11243 11245
all 11246
spec 34 854 928
spec 11247 5287 11248
spec 11242 6096 11249
subst 11226 11228 11092 11239 11250
refl 11222
law 11252
subst 11225 11221 11092 11251 11253
+ 1488 6138
+ 6120 11232
= 11255 11256
spec 11247 64 11248
spec 11257 11214 11258
subst 11220 11222 11093 11254 11259
* 532 1
+ 6096 11261
+ 854 11262
+ 1488 11081
= 11264 11232
= 11081 1
+ 64 5287
+ 6096 11267
+ 6120 1245
+ 1613 11269
= 11270 1
+ 6096 5287
+ 64 11272
+ 1613 1245
+ 6120 11274
= 11275 6138
spec 8368 5287 8369
refl 11273
law 11278
subst 11276 11272 11214 11277 11279
+ 1613 6138
= 11281 11124
spec 8547 64 8548
spec 11282 5287 11283
subst 11271 11273 11215 11280 11284
= 11081 7491
= 11080 1
* 11098 1
* 11100 5
= 11289 1
+ 59 5620
+ 69 5940
= 11292 1
+ 64 5620
+ 6120 5940
= 11295 6138
refl 11294
law 11297
subst 11296 5620 5287 5949 11298
= 11292 5953
refl 11291
law 11301
subst 11300 59 64 7551 11302
subst 11293 11294 11267 11299 11303
spec 11189 1 11195
subst 11290 11291 11267 11304 11305
= 11080 64
refl 11261
law 11308
subst 11307 532 11098 11207 11309
subst 11287 11288 11267 11306 11310
refl 11262
law 11312
subst 11286 11261 11267 11311 11313
subst 11266 11268 11215 11285 11314
refl 11263
law 11316
subst 11265 11262 11215 11315 11317
+ 1 11081
= 11082 11319
+ 11056 11262
refl 11321
law 11322
subst 11320 11056 854 11146 11323
subst 11090 11263 11216 11318 11324
subst 11090 11216 11093 11260 11325
subst 11090 11093 11094 11213 11326
subst 11084 113 17 11089 11327
subst 11074 532 127 11079 11328
mp 11070 11071 11329
intro 11330
mp 11067 928 11331
intro 11332
gen 11333
mp 116 928 11334
intro 11335
dne 11336
mp 11061 928 11337
intro 11338
gen 11339
mp 131 928 11340
intro 11341
dne 11342
intro 11343
intro 11344
gen 11345
gen 11346
gen 11347
gen 11348
mp 158 11055 11349
intro 11350
+ 252 112
+ 11352 1
= 11353 133
imp 11354 89
all 11355
imp 11356 89
+ 569 127
+ 11358 1
= 11359 11352
imp 11360 89
all 11361
imp 11362 89
+ 11352 8
= 11364 133
spec 11361 8 928
+ 11358 18
= 11367 3092
+ 5243 1
= 11367 11369
= 11367 1
+ 112 252
+ 5 11372
+ 1 11373
+ 532 113
+ 5243 2893
= 1 11376
= 11376 1
+ 11098 3092
+ 11100 11020
= 11380 1
+ 1 11372
+ 5 11382
spec 32 11372 5730
+ 252 3092
+ 5 11385
+ 569 11020
+ 17 11387
= 11388 25
= 11387 1
+ 1 11352
+ 5 11358
= 11392 8
spec 5566 112 5567
refl 11391
law 11395
subst 11393 11352 11372 11394 11396
+ 569 8
+ 5 2815
= 11398 11399
+ 576 8
+ 5 2830
= 11401 11402
all 11403
spec 34 252 928
spec 11404 1 11405
spec 11400 112 11406
subst 11390 11391 11382 11397 11407
refl 11386
law 11409
subst 11389 11385 11382 11408 11410
+ 11100 1
+ 17 2815
= 11412 11413
spec 5361 252 5362
spec 11414 3092 11415
subst 11381 11386 11383 11411 11416
subst 11381 11383 11374 11384 11417
+ 11098 113
+ 11100 2893
= 11420 11412
refl 11419
law 11422
subst 11421 113 3092 10656 11423
+ 1 2893
= 11376 11425
refl 11375
law 11427
subst 11426 532 11098 11207 11428
subst 11378 11419 11379 11424 11429
subst 11378 11379 11374 11418 11430
subst 11377 11375 11374 11431 11428
+ 11372 13
+ 127 569
+ 11434 5413
= 11435 1
+ 1 11098
+ 112 11437
+ 5 11100
+ 127 11439
= 11440 1
+ 112 11098
+ 1 11442
+ 127 11100
+ 5 11444
= 11445 8
+ 127 25
= 11447 11006
spec 5872 5 5873
spec 11448 252 11449
refl 11443
law 11451
subst 11446 11442 11373 11450 11452
spec 5882 11098 5883
subst 11441 11443 11374 11453 11454
+ 252 13
+ 112 11456
+ 569 5413
+ 127 11458
= 11459 128
= 11458 1
+ 1 532
+ 5 5243
= 11463 8
refl 11462
law 11465
subst 11464 532 11098 11207 11466
spec 11400 5 11406
subst 11461 11462 11437 11467 11468
refl 11457
law 11470
subst 11460 11456 11437 11469 11471
+ 11434 1
+ 127 2815
= 11473 11474
+ 532 1
= 11476 5869
all 11477
spec 23 112 928
spec 11478 252 11479
spec 11475 13 11480
subst 11436 11457 11438 11472 11481
subst 11436 11438 11374 11455 11482
+ 11372 8
+ 11434 18
= 11485 11473
refl 11484
law 11487
subst 11486 8 13 5672 11488
+ 1 18
= 11367 11490
refl 11364
law 11492
subst 11491 11352 11372 11394 11493
subst 11371 11484 11433 11489 11494
subst 11371 11433 11374 11483 11495
subst 11371 11374 11375 11432 11496
subst 11370 113 17 11089 11497
subst 11368 532 127 11079 11498
mp 11365 11366 11499
intro 11500
mp 11363 928 11501
intro 11502
gen 11503
mp 116 928 11504
intro 11505
dne 11506
mp 11357 928 11507
intro 11508
gen 11509
mp 131 928 11510
intro 11511
dne 11512
intro 11513
intro 11514
gen 11515
gen 11516
gen 11517
gen 11518
mp 145 11351 11519
intro 11520
= 5880 17
spec 10233 8 928
+ 252 18
= 11524 1
= 11524 13
= 1 2753
subst 11527 2893 112 928 2900
refl 112
law 11529
subst 7294 112 2893 11528 11530
+ 1 11020
+ 2753 5
= 1 11533
= 11533 1
+ 3089 5
= 11536 1
+ 5 4191
spec 32 127 5730
+ 17 532
= 11540 25
spec 5637 1 5638
refl 5881
law 11543
subst 11541 128 4191 11542 11544
+ 3089 1
+ 17 2803
= 11546 11547
spec 5361 127 5362
spec 11548 1 11549
subst 11537 5881 11538 11545 11550
subst 11537 11538 11532 11539 11551
= 11533 13
spec 5637 5 5638
refl 6187
law 11555
subst 11553 2893 11020 11554 11556
subst 11535 11029 11532 11552 11557
subst 11534 6187 11532 11558 11556
+ 127 13
+ 252 5413
= 11561 1
+ 5 2753
= 11563 8
refl 11425
law 11565
subst 11564 2893 11020 11554 11566
all 11400
spec 34 127 928
spec 11568 1 11569
spec 5871 5 11570
subst 11562 11425 11532 11567 11571
= 11524 2803
refl 5880
law 11574
subst 11573 8 13 5672 11575
subst 11525 11560 11532 11572 11576
subst 11525 11532 6187 11559 11577
subst 11526 2893 112 11531 11578
subst 11525 113 17 11089 11579
mp 11522 11523 11580
intro 11581
mp 10235 928 11582
intro 11583
gen 11584
mp 116 928 11585
intro 11586
dne 11587
mp 4910 928 11588
intro 11589
gen 11590
mp 116 928 11591
intro 11592
dne 11593
intro 11594
intro 11595
gen 11596
gen 11597
gen 11598
mp 126 11521 11599
intro 11600
= 8076 1
spec 106 0 928
= 8078 1
subst 11604 5 1 928 8082
mp 11602 11603 11605
intro 11606
intro 11607
gen 11608
gen 11609
mp 111 11601 11610
intro 11611
= 8103 193
spec 100 51 928
= 1 6
subst 11615 193 289 8122 10816
subst 8107 289 193 11616 8105
mp 11613 11614 11617
intro 11618
gen 11619
mp 103 11612 11620
intro 11621
spec 95 1 928
spec 3 1 928
mp 3 11623 11624
intro 11625
gen 11626
mp 98 11622 11627
intro 11628
= 8108 1
spec 90 0 928
mp 11630 11631 8112
intro 11632
gen 11633
mp 93 11629 11634
intro 11635
* 69 193
* 5 193
* 17 11638
= 11637 11639
imp 84 11640
all 11641
* 59 0
* 1 0
* 5 11644
= 11643 11645
ind 84
* 69 0
= 11648 1
* 5 0
* 17 0
= 11651 70
= 1 11650
mul0 1
law 11654
refl 11644
law 11656
subst 11653 11644 0 11655 11657
refl 11650
law 11659
subst 11652 0 11644 11658 11660
= 1 11651
mul0 5
law 11663
subst 11662 11650 0 11664 11660
subst 9638 11650 11645 11661 11665
mul0 59
law 11667
subst 11649 0 11645 11666 11668
mp 11646 11647 11669
* 406 6
= 11671 1
+ 82 69
* 406 5
+ 11674 406
= 11675 1
+ 83 69
+ 8798 406
= 11678 1
+ 59 5
* 17 11680
+ 69 17
* 112 11682
= 11683 311
* 17 6
= 1 11685
mulS 5 1
law 11687
refl 11638
law 11689
subst 11686 11638 11680 11688 11690
refl 11681
law 11692
subst 11684 11680 11638 11691 11693
= 1 11683
+ 69 1
* 112 11696
+ 8798 311
= 11697 11698
spec 6322 59 6323
spec 11699 5 11700
subst 11695 11681 11677 11701 11693
subst 11679 11681 11639 11694 11702
= 11675 7856
refl 11673
law 11705
subst 11704 82 83 928 11706
subst 11676 11677 11639 11703 11707
mulS 69 1
law 11709
subst 11672 11673 11639 11708 11710
intro 11711
gen 11712
mp 11642 11670 11713
gen 11714
gen 11715
mp 87 11636 11716
intro 11717
+ 112 17
* 11719 5
= 11720 1
* 1 18
* 5 11719
= 11723 1
+ 1351 64
+ 6096 6120
= 11726 1
+ 70 64
+ 148 6120
+ 148 1
= 11729 11730
spec 66 1 928
spec 65 5 11732
refl 11728
law 11734
subst 11731 64 59 11733 11735
+ 1 6120
= 11726 11737
spec 65 17 11732
refl 11725
law 11740
subst 11738 1351 70 11739 11741
subst 11727 11728 77 11736 11742
* 5 113
+ 6096 59
= 11744 11745
spec 73 17 5509
spec 11746 5 11747
subst 11724 11725 77 11743 11748
* 11719 1
* 1 11719
= 11750 11751
spec 66 18 928
spec 11752 1 11753
subst 11721 11722 77 11749 11754
gen 11755
gen 11756
gen 11757
mp 81 11718 11758
intro 11759
* 17 10840
* 17 193
+ 69 11762
= 11761 11763
imp 72 11764
all 11765
* 5 8108
+ 59 11650
= 11767 11768
ind 72
* 17 8076
= 11771 1
= 69 1
+ 59 0
+ 69 0
= 11775 11696
refl 11774
law 11777
subst 11776 0 11650 11665 11778
= 1 11775
add0 59
law 11781
subst 11780 11774 59 11782 11778
subst 11773 11774 11768 11779 11783
= 11771 70
refl 11767
law 11786
subst 11785 8108 1 8112 11787
subst 11772 59 11768 11784 11788
mp 11769 11770 11789
* 112 10854
= 11791 1
* 17 9
s 18
* 112 11794
= 11795 1
+ 68 17
* 112 18
+ 11798 112
= 11799 1
+ 71 17
+ 406 148
+ 11802 112
= 11803 1
+ 70 17
+ 69 11805
+ 148 112
+ 406 11807
+ 406 1
= 11808 11809
* 112 6
= 1 11811
mulS 17 1
law 11813
refl 11762
law 11815
subst 11812 11762 11805 11814 11816
refl 11806
law 11818
subst 11810 11805 11762 11817 11819
+ 11802 1
+ 406 11730
= 11821 11822
+ 6091 5
+ 11824 1
+ 6091 8
= 11825 11826
all 11827
spec 23 69 928
spec 11828 70 11829
spec 11823 17 11830
subst 11804 11806 11763 11820 11831
= 11799 3092
refl 11797
law 11834
subst 11833 68 71 928 11835
subst 11800 11801 11763 11832 11836
mulS 17 8
law 11838
subst 11796 11797 11763 11837 11839
= 11791 311
addS 5 1
law 11842
refl 11761
law 11844
subst 11841 10840 9 11843 11845
subst 11792 11793 11763 11840 11846
intro 11847
gen 11848
mp 11766 11790 11849
gen 11850
gen 11851
mp 75 11760 11852
intro 11853
= 11638 9664
imp 65 11855
all 11856
= 11644 48
ind 65
= 11650 1
* 0 5
= 1 11861
spec 49 1 928
refl 48
law 11864
subst 11862 48 0 11863 11865
subst 11860 0 48 11866 11655
mp 11858 11859 11867
= 11685 1
= 11682 1
+ 64 5
* 6 17
= 1 11872
spec 62 1 928
spec 61 5 11874
refl 9664
law 11876
subst 11873 9664 11871 11875 11877
= 11682 42
refl 11680
law 11880
subst 11879 59 64 928 11881
subst 11870 11871 9664 11878 11882
subst 11869 11680 9664 11883 11688
intro 11884
gen 11885
mp 11857 11868 11886
gen 11887
mp 67 11854 11888
intro 11889
* 6 193
+ 11638 193
= 11891 11892
imp 61 11893
all 11894
+ 11644 0
= 9788 11896
ind 61
= 9792 1
+ 11650 0
= 1 11900
add0 11644
law 11902
refl 11896
law 11904
subst 11901 11896 11644 11903 11905
subst 9638 11644 11896 11906 11658
subst 11899 0 11896 11907 9796
mp 11897 11898 11908
* 168 6
= 11910 1
+ 8332 168
= 11912 1
+ 60 6
+ 69 5
+ 11915 168
= 11916 1
+ 60 5
s 11918
+ 11915 17
s 11920
= 11921 1
+ 11680 1
s 11923
+ 11682 5
s 11925
= 11926 1
+ 11680 193
+ 11682 6
= 11929 10842
refl 11928
law 11931
subst 11930 11680 11638 11691 11932
= 1 11929
addS 11680 1
law 11935
subst 11934 11928 11924 11936 11932
subst 11927 11928 11892 11933 11937
= 11921 193
+ 11915 1
+ 11696 5
= 11940 11941
+ 502 1
+ 11809 5
= 11943 11944
all 11945
spec 29 59 928
spec 11946 1 11947
spec 11942 5 11948
refl 11919
law 11950
subst 11939 11918 11923 11949 11951
subst 11922 11924 11892 11938 11952
addS 60 5
law 11954
subst 11917 11919 11892 11953 11955
= 11912 10846
subst 11957 58 60 928 9916
subst 11913 11914 11892 11956 11958
mulS 6 1
law 11960
subst 11911 9914 11892 11959 11961
intro 11962
gen 11963
mp 11895 11909 11964
gen 11965
mp 63 11890 11966
intro 11967
* 51 193
= 11969 193
imp 56 11970
all 11971
* 51 0
= 11973 0
ind 56
mul0 51
law 11976
mp 11974 11975 11977
* 51 6
= 11979 1
+ 55 51
+ 218 51
= 11982 1
+ 55 0
s 11984
+ 218 0
s 11986
= 11987 1
s 55
= 219 193
refl 11989
law 11991
subst 11990 55 1 928 11992
= 11987 193
add0 55
law 11995
refl 11985
law 11997
subst 11994 11984 55 11996 11998
subst 11988 11989 193 11993 11999
addS 55 0
law 12001
subst 11983 11985 193 12000 12002
mulS 51 1
law 12004
subst 11980 11981 193 12003 12005
intro 12006
gen 12007
mp 11972 11978 12008
mp 57 11968 12009
intro 12010
= 5455 1
+ 11644 1
+ 11650 5
= 12014 1
= 12014 13
refl 12013
law 12017
subst 12016 11644 0 11655 12018
subst 12015 2 1 11624 12019
mulS 1 0
law 12021
subst 12012 12013 1 12020 12022
gen 12023
mp 54 12011 12024
intro 12025
* 0 193
= 12027 0
imp 49 12028
all 12029
* 0 0
= 12031 0
ind 49
mul0 0
law 12034
mp 12032 12033 12035
* 0 6
= 12037 1
+ 48 0
+ 11861 0
= 12040 1
add0 48
law 12042
subst 12041 48 0 928 12043
mulS 0 1
law 12045
subst 12038 12039 0 12044 12046
intro 12047
gen 12048
mp 12030 12036 12049
mp 50 12026 12050
intro 12051
= 113 25
imp 12053 4188
= 128 8
= 127 5
imp 12055 12056
all 12057
spec 40 17 928
spec 12058 5 12059
spec 12054 1 12060
= 135 1
= 10902 1
spec 14 5 8104
subst 12063 13 8 12064 928
subst 12062 42 8 12065 10938
mp 36 12061 12066
intro 12067
gen 12068
gen 12069
gen 12070
mp 47 12052 12071
intro 12072
+ 17 193
= 12074 10840
imp 12075 37
imp 38 12076
all 12077
= 8076 8108
imp 12079 104
ind 38
subst 11604 8108 1 8112 928
subst 2162 8076 1 12082 10859
intro 12083
mp 12080 12081 12084
= 10897 9
inj 25 8
law 12087
+ 112 6
= 12089 1
subst 12090 10840 9 11843 928
= 1 12089
addS 17 1
law 12093
refl 12074
law 12095
subst 12092 12074 10897 12094 12096
subst 10900 12074 9 12091 12097
mp 12086 12088 12098
mp 36 928 12099
intro 12100
intro 12101
gen 12102
mp 12078 12085 12103
gen 12104
gen 12105
mp 41 12073 12106
intro 12107
+ 112 18
= 12109 1
+ 11719 5
= 12111 1
+ 5413 1
+ 17 112
+ 12114 1
= 12115 6165
spec 5361 17 5362
spec 12116 1 12117
= 12111 13
spec 3093 5 3094
refl 19
law 12121
subst 12119 18 5413 12120 12122
subst 12112 12113 31 12118 12123
= 1 12111
+ 11719 1
= 12126 6164
spec 6189 5 6190
spec 12127 1 12128
subst 12125 19 20 12129 12122
subst 12110 19 31 12124 12130
gen 12131
gen 12132
gen 12133
mp 35 12108 12134
intro 12135
+ 17 13
+ 135 17
= 1 12138
spec 6189 1 6190
spec 5360 5 12140
refl 26
law 12142
subst 12139 26 12137 12141 12143
= 12109 113
refl 20
law 12146
subst 12145 8 13 5672 12147
subst 12110 12137 26 12144 12148
subst 12112 20 26 12149 12129
gen 12150
gen 12151
gen 12152
mp 30 12136 12153
intro 12154
+ 18 193
+ 17 10840
= 12156 12157
imp 21 12158
all 12159
+ 8 0
+ 5 8108
= 12161 12162
ind 21
+ 18 0
= 12165 1
= 18 25
= 1 8076
refl 8108
law 12169
subst 12168 8108 1 8112 12170
refl 8
law 12172
subst 12167 1 8108 12171 12173
add0 8
law 12175
subst 12166 8 12162 12174 12176
mp 12163 12164 12177
+ 11719 6
= 12179 1
s 19
s 12111
= 12182 1
s 20
s 12109
= 12185 1
+ 17 9
+ 112 11794
= 12188 113
= 1 10854
subst 12190 10840 9 11843 10870
refl 12187
law 12192
subst 12189 9 10840 12191 12193
= 1 12188
addS 17 8
law 12196
subst 12195 12187 12184 12197 12193
subst 12186 12187 12157 12194 12198
= 12182 193
refl 12181
law 12201
subst 12200 19 20 928 12202
subst 12183 12184 12157 12199 12203
addS 18 1
law 12205
subst 12180 12181 12157 12204 12206
intro 12207
gen 12208
mp 12160 12178 12209
gen 12210
gen 12211
mp 24 12155 12212
intro 12213
= 10840 8046
imp 14 12215
all 12216
= 8108 2
ind 14
+ 0 5
= 1 12220
refl 2
law 12222
subst 12221 2 1 11624 12223
subst 11602 1 2 12224 8112
mp 12218 12219 12225
= 11794 1
s 13
= 1 8049
spec 11 1 928
spec 10 5 12230
subst 12229 8046 12228 12231 8124
= 11794 193
refl 9
law 12234
subst 12233 8 13 928 12235
subst 12227 12228 8046 12232 12236
subst 10855 9 8046 12237 11843
intro 12238
gen 12239
mp 12217 12226 12240
gen 12241
mp 16 12214 12242
intro 12243
+ 6 193
s 10840
= 12245 12246
imp 10 12247
all 12248
+ 193 0
= 12250 8109
ind 10
+ 6 0
= 12253 1
subst 10791 1 8108 12171 10816
add0 193
law 12256
subst 12254 193 8109 12255 12257
mp 12251 12252 12258
+ 168 6
= 12260 1
s 7
s 8052
= 12263 1
s 9
s 11794
= 12266 193
refl 12265
law 12268
subst 12267 9 10840 12191 12269
= 12263 193
refl 12262
law 12272
subst 12271 7 9 928 12273
subst 12264 12265 12246 12270 12274
addS 6 1
law 12276
subst 12261 12262 12246 12275 12277
intro 12278
gen 12279
mp 12249 12259 12280
gen 12281
mp 12 12244 12282
intro 12283
+ 0 193
= 12285 193
imp 3 12286
all 12287
+ 0 0
= 12289 0
ind 3
add0 0
law 12292
mp 12290 12291 12293
+ 0 6
= 12295 1
s 2
s 12220
= 12298 193
refl 12297
law 12300
subst 12299 2 1 928 12301
addS 0 1
law 12303
subst 12296 12297 193 12302 12304
intro 12305
gen 12306
mp 12288 12294 12307
mp 4 12284 12308"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n3) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n3)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n2))))))))))))) :=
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
