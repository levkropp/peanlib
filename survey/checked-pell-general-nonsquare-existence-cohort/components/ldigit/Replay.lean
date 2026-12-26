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
s 0
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n4
= 12 13
imp 14 6
all 15
imp 16 6
* 13 0
+ 18 10
s 19
+ 20 2
* 13 4
= 21 22
imp 23 6
all 24
imp 25 6
imp 17 26
imp 9 27
all 28
all 29
all 30
all 31"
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
= 8 5
bot
imp 67 68
all 69
imp 70 68
all 71
= 5 1
= 25 5
imp 74 68
all 75
imp 76 68
imp 73 77
all 78
all 79
v n3
+ 81 1
= 82 17
imp 83 68
all 84
imp 85 68
= 82 5
imp 87 68
all 88
imp 89 68
imp 77 90
imp 86 91
all 92
all 93
all 94
v n4
+ 96 1
= 97 81
imp 98 68
all 99
imp 100 68
+ 96 17
+ 102 1
+ 81 5
= 103 104
imp 105 68
all 106
imp 107 68
imp 77 108
imp 101 109
all 110
all 111
all 112
all 113
* 96 17
+ 115 1
* 81 5
= 116 117
imp 118 68
all 119
imp 120 68
imp 77 121
imp 101 122
all 123
all 124
all 125
all 126
s 96
+ 128 1
= 129 81
imp 130 68
all 131
imp 132 68
s 102
+ 134 1
= 135 104
imp 136 68
all 137
imp 138 68
imp 77 139
imp 133 140
all 141
all 142
all 143
all 144
s 81
* 96 146
+ 147 1
* 96 5
= 148 149
imp 150 68
all 151
imp 152 68
* 96 81
+ 154 17
s 155
+ 156 1
= 157 147
imp 158 68
all 159
imp 160 68
v n5
* 162 96
+ 163 81
s 164
+ 165 1
* 162 128
= 166 167
imp 168 68
all 169
imp 170 68
+ 167 1
= 172 5
imp 173 68
all 174
imp 175 68
= 166 5
imp 177 68
all 178
imp 179 68
imp 176 180
imp 171 181
* 81 1
v n6
* 184 162
+ 185 96
s 186
+ 187 1
= 188 17
imp 189 68
all 190
imp 191 68
= 188 5
imp 193 68
all 194
imp 195 68
imp 77 196
imp 192 197
all 198
s 17
* 81 200
* 81 17
+ 202 5
s 203
hyp
spec 94 204 205
spec 199 201 206
spec 182 183 207
+ 17 154
s 209
+ 210 1
= 211 147
imp 212 68
all 213
imp 214 68
= 157 210
imp 216 68
all 217
imp 218 68
+ 81 163
s 220
= 166 221
imp 222 68
all 223
imp 224 68
+ 221 1
= 226 5
imp 227 68
all 228
imp 229 68
imp 230 180
imp 225 231
+ 5 202
s 233
spec 199 234 206
spec 232 201 235
= 204 234
= 156 1
imp 238 180
spec 79 204 205
spec 239 234 240
* 17 81
+ 5 242
+ 39 243
= 1 210
= 210 1
+ 243 39
* 81 96
+ 17 248
+ 249 39
= 250 1
+ 39 242
+ 5 252
+ 39 1
+ 17 254
+ 39 25
= 255 256
+ 81 8
+ 5 82
= 258 259
all 260
spec 34 5 205
spec 261 39 262
spec 257 242 263
+ 242 39
+ 5 265
+ 248 39
+ 17 267
= 268 25
+ 248 1
+ 1 248
= 270 271
spec 15 242 205
spec 272 39 273
refl 266
law 275
subst 269 265 252 274 276
+ 249 1
+ 17 270
= 278 279
+ 104 1
= 281 258
all 282
spec 23 5 205
spec 283 242 284
spec 280 39 285
subst 251 266 253 277 286
subst 251 253 244 264 287
s 243
= 1 250
+ 243 0
s 291
+ 249 0
s 293
s 1
= 294 295
add0 243
law 297
refl 292
law 299
subst 296 291 243 298 300
addS 243 0
law 302
subst 251 292 289 301 303
refl 247
law 305
subst 290 247 289 304 306
= 210 295
= 209 25
* 96 1
* 1 96
= 310 311
spec 51 81 205
spec 312 17 313
refl 233
law 315
subst 309 202 242 314 316
refl 234
law 318
subst 308 233 243 317 319
subst 246 289 247 307 320
subst 246 247 244 288 321
subst 245 234 244 322 319
= 156 295
= 155 1
+ 242 5
spec 272 5 273
+ 1 17
= 155 328
refl 203
law 330
subst 329 202 242 314 331
subst 325 326 243 327 332
refl 204
law 334
subst 324 203 243 333 335
subst 238 289 247 307 336
subst 238 247 244 288 337
subst 238 244 234 323 338
mp 237 241 339
mp 219 236 340
+ 96 154
+ 342 1
= 343 147
imp 344 68
all 345
imp 346 68
= 211 342
imp 348 68
all 349
imp 350 68
+ 162 163
= 226 352
imp 353 68
all 354
imp 355 68
+ 352 1
= 357 5
imp 358 68
all 359
imp 360 68
imp 361 230
imp 356 362
+ 96 185
s 364
+ 365 1
= 366 17
imp 367 68
all 368
imp 369 68
= 366 5
imp 371 68
all 372
imp 373 68
imp 77 374
imp 370 375
all 376
+ 81 202
spec 94 234 205
spec 377 378 379
spec 363 201 380
+ 154 1
= 382 154
imp 383 68
all 384
imp 385 68
+ 200 1
= 387 96
imp 388 68
all 389
imp 390 68
+ 146 1
= 392 162
imp 393 68
all 394
imp 395 68
+ 163 1
= 397 5
imp 398 68
all 399
imp 400 68
+ 162 5
= 226 402
imp 403 68
all 404
imp 405 68
imp 401 406
imp 396 407
= 129 184
imp 409 68
all 410
imp 411 68
+ 184 5
= 135 413
imp 414 68
all 415
imp 416 68
imp 77 417
imp 412 418
all 419
s 162
+ 421 1
= 422 81
imp 423 68
all 424
imp 425 68
+ 162 17
s 427
+ 428 1
= 429 104
imp 430 68
all 431
imp 432 68
imp 77 433
imp 426 434
all 435
all 436
spec 144 5 205
spec 437 81 438
spec 420 202 439
spec 408 202 440
mp 391 441 205
spec 71 202 205
mp 386 442 443
mp 351 381 444
= 378 201
= 342 1
imp 447 361
spec 79 378 205
spec 448 201 449
+ 242 81
= 1 147
= 147 1
+ 39 17
* 81 454
+ 39 81
* 96 456
= 457 1
+ 81 242
+ 1 96
= 97 460
spec 15 81 205
spec 461 242 462
* 81 39
+ 464 202
* 96 39
+ 466 154
= 467 1
= 342 97
refl 378
law 470
subst 469 202 242 314 471
+ 1 154
= 467 473
spec 41 81 205
refl 465
law 476
subst 474 464 81 475 477
subst 468 378 459 472 478
* 96 254
+ 466 310
= 480 481
* 162 8
* 162 5
* 162 1
+ 484 485
= 483 486
all 487
spec 59 81 205
spec 488 39 489
spec 482 17 490
subst 458 465 459 479 491
subst 458 459 451 463 492
= 147 310
= 146 1
+ 17 39
+ 1 81
= 82 497
spec 15 17 205
spec 498 39 499
+ 81 39
= 1 501
= 501 1
+ 17 0
s 504
+ 81 0
s 506
= 507 295
add0 17
law 509
refl 505
law 511
subst 508 504 17 510 512
addS 17 0
law 514
subst 503 505 200 513 515
refl 496
law 517
subst 502 496 200 516 518
subst 495 496 454 500 519
refl 201
law 521
subst 494 200 454 520 522
subst 453 455 451 493 523
subst 452 201 451 524 522
subst 447 459 451 463 472
subst 447 451 201 525 526
mp 446 450 527
mp 347 445 528
mp 215 341 529
mp 161 208 530
= 392 5
imp 532 68
all 533
imp 534 68
= 97 96
imp 536 68
all 537
imp 538 68
+ 162 1
= 540 162
imp 541 68
all 542
imp 543 68
= 129 5
imp 545 68
all 546
imp 547 68
= 172 484
imp 549 68
all 550
imp 551 68
imp 548 552
imp 544 553
+ 184 1
= 555 184
imp 556 68
all 557
imp 558 68
* 184 17
+ 560 1
* 184 5
= 561 562
imp 563 68
all 564
imp 565 68
imp 77 566
imp 559 567
all 568
v n7
+ 570 1
= 571 81
imp 572 68
all 573
imp 574 68
* 570 17
+ 576 1
= 577 117
imp 578 68
all 579
imp 580 68
imp 77 581
imp 575 582
all 583
all 584
spec 126 81 205
spec 585 81 586
spec 569 200 587
spec 554 1 588
spec 71 81 205
mp 539 589 590
mp 535 591 205
mp 153 531 592
intro 593
intro 594
gen 595
gen 596
gen 597
gen 598
intro 599
+ 128 17
+ 601 1
= 602 104
imp 603 68
all 604
imp 605 68
= 135 601
imp 607 68
all 608
imp 609 68
+ 162 81
s 611
+ 612 1
+ 421 81
= 613 614
imp 615 68
all 616
imp 617 68
+ 614 1
= 619 5
imp 620 68
all 621
imp 622 68
= 613 5
imp 624 68
all 625
imp 626 68
imp 623 627
imp 618 628
+ 184 96
s 630
+ 631 1
= 632 17
imp 633 68
all 634
imp 635 68
= 632 5
imp 637 68
all 638
imp 639 68
imp 77 640
imp 636 641
all 642
+ 146 5
s 104
spec 94 645 205
spec 643 644 646
spec 629 25 647
= 645 644
= 134 1
imp 650 627
spec 79 645 205
spec 651 644 652
= 1 601
s 97
= 129 655
spec 11 81 205
spec 656 5 657
refl 644
law 659
subst 654 644 645 658 660
mp 649 653 661
mp 610 648 662
= 422 96
imp 664 68
all 665
imp 666 68
+ 96 5
= 619 668
imp 669 68
all 670
imp 671 68
imp 90 672
imp 667 673
s 184
+ 675 1
= 676 162
imp 677 68
all 678
imp 679 68
+ 675 17
+ 681 1
= 682 402
imp 683 68
all 684
imp 685 68
imp 77 686
imp 680 687
all 688
s 570
+ 690 1
= 691 81
imp 692 68
all 693
imp 694 68
+ 690 17
+ 696 1
= 697 104
imp 698 68
all 699
imp 700 68
imp 77 701
imp 695 702
all 703
all 704
spec 113 146 205
spec 705 17 706
spec 689 5 707
spec 674 1 708
mp 133 709 205
mp 77 710 205
mp 606 663 711
intro 712
intro 713
gen 714
gen 715
gen 716
gen 717
mp 145 600 718
intro 719
* 162 81
+ 721 1
= 722 115
imp 723 68
all 724
imp 725 68
* 184 96
+ 727 1
= 728 721
imp 729 68
all 730
imp 731 68
* 5 81
+ 733 310
+ 721 734
= 735 115
spec 730 734 205
* 17 96
+ 738 49
+ 727 739
* 1 81
= 740 741
= 1 162
+ 184 17
= 1 744
refl 402
law 746
subst 745 402 96 205 747
refl 96
law 749
subst 743 96 402 748 750
* 744 5
+ 738 752
+ 727 753
* 744 1
= 754 755
= 1 81
= 1 668
refl 82
law 759
subst 758 82 17 205 760
refl 17
law 762
subst 757 17 82 761 763
= 754 1
* 1 162
* 81 162
+ 733 767
+ 766 768
+ 49 769
* 402 82
* 744 668
= 1 772
= 772 1
+ 5 162
* 775 497
+ 17 184
+ 5 96
* 777 778
= 779 1
+ 49 733
+ 766 767
+ 781 782
* 5 17
+ 784 738
* 5 184
* 96 184
+ 786 787
+ 785 788
= 789 1
+ 733 782
+ 49 791
+ 738 788
+ 784 793
+ 784 1
= 794 795
+ 786 1
+ 738 797
+ 738 1
+ 786 799
= 798 800
+ 767 8
+ 767 1
+ 5 803
= 802 804
all 805
spec 34 733 205
spec 806 766 807
spec 801 767 808
refl 792
law 810
subst 796 791 769 809 811
+ 785 1
+ 784 799
= 813 814
+ 326 1
+ 242 8
= 816 817
all 818
spec 23 49 205
spec 819 733 820
spec 815 782 821
subst 790 792 770 812 822
* 5 497
* 162 497
+ 824 825
* 17 778
* 184 778
+ 827 828
= 829 1
+ 781 825
+ 785 828
= 832 813
= 828 1
+ 485 721
+ 562 727
= 836 1
+ 766 721
+ 786 727
= 839 797
* 184 1
* 1 184
= 841 842
spec 51 162 205
spec 843 81 844
refl 838
law 846
subst 840 721 767 845 847
+ 1 727
= 836 849
spec 843 1 844
refl 835
law 852
subst 850 485 766 851 853
subst 837 838 782 848 854
* 184 8
+ 562 841
= 856 857
* 570 8
* 570 5
* 570 1
+ 860 861
= 859 862
all 863
spec 59 162 205
spec 864 1 865
spec 858 81 866
subst 834 835 782 855 867
refl 831
law 869
subst 833 825 782 868 870
+ 1 828
= 829 872
= 827 1
+ 44 733
+ 54 738
+ 1 738
= 876 877
* 1 17
= 55 879
spec 51 5 205
spec 880 1 881
refl 875
law 883
subst 878 44 49 882 884
* 81 8
+ 117 183
= 886 887
all 888
spec 59 5 205
spec 889 1 890
spec 57 81 891
subst 874 875 781 885 892
refl 826
law 894
subst 873 824 781 893 895
subst 830 831 783 871 896
* 777 1
+ 55 841
= 898 899
* 104 1
+ 183 44
= 901 902
all 903
spec 65 5 205
spec 904 162 905
spec 900 497 906
subst 780 826 783 897 907
subst 780 783 770 823 908
* 775 82
* 777 668
= 911 898
spec 461 1 462
refl 910
law 914
subst 912 82 497 913 915
* 1 668
= 772 917
+ 1 184
= 555 919
spec 15 162 205
spec 920 5 921
refl 771
law 923
subst 918 402 775 922 924
subst 774 910 776 916 925
subst 774 776 770 909 926
subst 773 771 770 927 924
+ 766 733
+ 49 929
+ 767 930
+ 786 738
+ 784 932
+ 787 933
= 934 1
+ 767 929
+ 49 936
+ 787 932
+ 784 938
= 939 795
= 938 1
+ 767 733
+ 766 942
+ 787 738
+ 786 944
= 945 797
+ 787 1
+ 1 787
= 947 948
spec 15 767 205
spec 949 733 950
refl 943
law 952
subst 946 942 768 951 953
+ 787 797
+ 786 947
= 955 956
* 162 570
+ 958 8
+ 958 1
+ 5 960
= 959 961
all 962
spec 34 767 205
spec 963 766 964
spec 957 733 965
subst 941 943 769 954 966
refl 937
law 968
subst 940 936 769 967 969
+ 787 795
+ 784 947
= 971 972
spec 963 49 964
spec 973 929 974
subst 935 937 770 970 975
* 402 1
+ 733 977
+ 767 978
+ 787 753
= 980 947
= 753 1
+ 49 766
+ 733 983
+ 784 786
+ 738 985
= 986 1
+ 733 766
+ 49 988
+ 738 786
+ 784 990
= 991 795
= 799 877
spec 15 733 205
spec 993 766 994
refl 989
law 996
subst 992 988 929 995 997
+ 738 795
= 999 814
spec 806 49 807
spec 1000 766 1001
subst 987 989 930 998 1002
= 753 799
= 752 1
* 775 1
* 777 5
= 1007 1
+ 44 485
+ 54 562
= 1010 1
+ 49 485
+ 784 562
= 1013 795
refl 1012
law 1015
subst 1014 485 766 851 1016
+ 1 562
= 1010 1018
refl 1009
law 1020
subst 1019 44 49 882 1021
subst 1011 1012 983 1017 1022
spec 900 1 906
subst 1008 1009 983 1023 1024
= 752 49
refl 977
law 1027
subst 1026 402 775 922 1028
subst 1005 1006 983 1025 1029
refl 978
law 1031
subst 1004 977 983 1030 1032
subst 982 984 930 1003 1033
refl 979
law 1035
subst 981 978 930 1034 1036
+ 1 753
= 754 1038
+ 721 978
refl 1040
law 1041
subst 1039 721 767 845 1042
subst 765 979 931 1037 1043
subst 765 931 770 976 1044
subst 765 770 771 928 1045
subst 756 82 17 764 1046
subst 742 402 96 751 1047
mp 736 737 1048
intro 1049
mp 732 205 1050
intro 1051
gen 1052
mp 85 205 1053
intro 1054
dne 1055
mp 726 205 1056
intro 1057
gen 1058
mp 100 205 1059
intro 1060
dne 1061
intro 1062
intro 1063
gen 1064
gen 1065
gen 1066
gen 1067
mp 127 720 1068
intro 1069
+ 611 1
= 1071 102
imp 1072 68
all 1073
imp 1074 68
+ 630 1
= 1076 611
imp 1077 68
all 1078
imp 1079 68
+ 611 8
= 1081 102
spec 1078 8 205
+ 630 18
= 1084 497
+ 744 1
= 1084 1086
= 1084 1
+ 81 162
+ 5 1089
+ 1 1090
+ 402 82
+ 744 668
= 1 1093
= 1093 1
+ 775 497
+ 777 778
= 1097 1
+ 1 1089
+ 5 1099
spec 261 1 262
spec 32 1089 1101
+ 162 497
+ 5 1103
+ 184 778
+ 17 1105
= 1106 25
= 1105 1
+ 1 611
+ 5 630
= 1110 8
spec 920 81 921
refl 1109
law 1113
subst 1111 611 1089 1112 1114
+ 184 8
+ 5 555
= 1116 1117
+ 570 8
+ 5 571
= 1119 1120
all 1121
spec 34 162 205
spec 1122 1 1123
spec 1118 81 1124
subst 1108 1109 1099 1115 1125
refl 1104
law 1127
subst 1107 1103 1099 1126 1128
+ 777 1
+ 17 555
= 1130 1131
spec 283 162 284
spec 1132 497 1133
subst 1098 1104 1100 1129 1134
subst 1098 1100 1091 1102 1135
+ 775 82
+ 777 668
= 1138 1130
refl 1137
law 1140
subst 1139 82 497 913 1141
+ 1 668
= 1093 1143
refl 1092
law 1145
subst 1144 402 775 922 1146
subst 1095 1137 1096 1142 1147
subst 1095 1096 1091 1136 1148
subst 1094 1092 1091 1149 1146
+ 1089 13
+ 96 184
+ 5 17
+ 1152 1153
= 1154 1
+ 1 775
+ 81 1156
+ 5 777
+ 96 1158
= 1159 1
+ 81 775
+ 1 1161
+ 96 777
+ 5 1163
= 1164 8
+ 96 25
+ 17 97
= 1166 1167
+ 162 8
+ 5 540
= 1169 1170
all 1171
spec 34 81 205
spec 1172 5 1173
spec 1168 162 1174
refl 1162
law 1176
subst 1165 1161 1090 1175 1177
+ 96 8
+ 5 97
= 1179 1180
spec 1172 1 1173
spec 1181 775 1182
subst 1160 1162 1091 1178 1183
+ 162 13
+ 81 1185
+ 184 1153
+ 96 1187
= 1188 97
= 1187 1
+ 1 402
+ 5 744
= 1192 8
refl 1191
law 1194
subst 1193 402 775 922 1195
spec 1118 5 1124
subst 1190 1191 1156 1196 1197
refl 1186
law 1199
subst 1189 1185 1156 1198 1200
+ 1152 1
+ 96 555
= 1202 1203
+ 402 1
= 1205 1169
all 1206
spec 23 81 205
spec 1207 162 1208
spec 1204 13 1209
subst 1155 1186 1157 1201 1210
subst 1155 1157 1091 1184 1211
+ 1089 8
+ 1152 18
= 1214 1202
= 25 328
spec 15 5 205
spec 1216 1 1217
refl 1213
law 1219
subst 1215 8 13 1218 1220
+ 1 18
= 1084 1222
refl 1081
law 1224
subst 1223 611 1089 1112 1225
subst 1088 1213 1151 1221 1226
subst 1088 1151 1091 1212 1227
subst 1088 1091 1092 1150 1228
subst 1087 82 17 764 1229
subst 1085 402 96 751 1230
mp 1082 1083 1231
intro 1232
mp 1080 205 1233
intro 1234
gen 1235
mp 85 205 1236
intro 1237
dne 1238
mp 1075 205 1239
intro 1240
gen 1241
mp 100 205 1242
intro 1243
dne 1244
intro 1245
intro 1246
gen 1247
gen 1248
gen 1249
gen 1250
mp 114 1070 1251
intro 1252
= 97 17
imp 1254 68
all 1255
imp 1256 68
= 540 81
imp 1258 68
all 1259
imp 1260 68
= 1179 17
spec 1259 8 205
+ 162 18
= 1264 1
= 1264 13
= 1 96
= 1 427
refl 668
law 1269
subst 1268 668 81 205 1270
refl 81
law 1272
subst 1267 81 668 1271 1273
+ 1 778
+ 668 1
+ 427 5
= 1 1277
= 1277 1
+ 778 1
+ 17 162
+ 1281 5
= 1282 1
+ 5 460
spec 32 96 1101
+ 17 402
= 1286 25
+ 1 162
= 540 1288
spec 15 96 205
spec 1289 1 1290
refl 1180
law 1292
subst 1287 97 460 1291 1293
+ 1281 1
+ 17 540
= 1295 1296
spec 283 96 284
spec 1297 1 1298
subst 1283 1180 1284 1294 1299
subst 1283 1284 1275 1285 1300
= 1277 13
spec 1289 5 1290
refl 1276
law 1304
subst 1302 668 778 1303 1305
subst 1279 1280 1275 1301 1306
subst 1278 1276 1275 1307 1305
+ 96 13
+ 162 1153
= 1310 1
+ 5 427
= 1312 8
refl 1143
law 1314
subst 1313 668 778 1303 1315
all 1118
spec 34 96 205
spec 1317 1 1318
spec 1171 5 1319
subst 1311 1143 1275 1316 1320
= 1264 540
refl 1179
law 1323
subst 1322 8 13 1218 1324
subst 1265 1309 1275 1321 1325
subst 1265 1275 1276 1308 1326
subst 1266 668 81 1274 1327
subst 1265 82 17 764 1328
mp 1262 1263 1329
intro 1330
mp 1261 205 1331
intro 1332
gen 1333
mp 85 205 1334
intro 1335
dne 1336
mp 1257 205 1337
intro 1338
gen 1339
mp 85 205 1340
intro 1341
dne 1342
intro 1343
intro 1344
gen 1345
gen 1346
gen 1347
mp 95 1253 1348
intro 1349
+ 5 0
= 1351 1
spec 75 0 205
= 504 1
add0 5
law 1355
subst 1354 5 1 205 1356
mp 1352 1353 1357
intro 1358
intro 1359
gen 1360
gen 1361
mp 80 1350 1362
intro 1363
+ 1 0
= 1365 1
spec 69 0 205
add0 1
law 1368
mp 1366 1367 1369
intro 1370
gen 1371
mp 72 1364 1372
intro 1373
+ 81 17
* 1375 5
= 1376 1
* 1 18
* 5 1375
= 1379 1
+ 879 49
+ 733 784
= 1382 1
+ 55 49
+ 117 784
+ 117 1
= 1385 1386
spec 51 1 205
spec 50 5 1388
refl 1384
law 1390
subst 1387 49 44 1389 1391
+ 1 784
= 1382 1393
spec 50 17 1388
refl 1381
law 1396
subst 1394 879 55 1395 1397
subst 1383 1384 62 1392 1398
* 5 82
+ 733 44
= 1400 1401
spec 59 1 205
spec 58 17 1403
spec 1402 5 1404
subst 1380 1381 62 1399 1405
* 1375 1
* 1 1375
= 1407 1408
spec 51 18 205
spec 1409 1 1410
subst 1377 1378 62 1406 1411
gen 1412
gen 1413
gen 1414
mp 66 1374 1415
intro 1416
+ 5 295
* 17 1418
* 17 295
+ 54 1420
= 1419 1421
imp 57 1422
all 1423
* 5 1365
* 5 0
+ 44 1426
= 1425 1427
ind 57
* 17 1351
= 1430 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 1434 1435
* 17 0
= 1 1437
mul0 5
law 1439
refl 1426
law 1441
subst 1438 1426 0 1440 1442
refl 1433
law 1444
subst 1436 0 1426 1443 1445
= 1 1434
add0 44
law 1448
subst 1447 1433 44 1449 1445
subst 1432 1433 1427 1446 1450
= 1430 55
refl 1425
law 1453
subst 1452 1365 1 1369 1454
subst 1431 44 1427 1451 1455
mp 1428 1429 1456
+ 17 6
* 81 1458
= 1459 1
* 17 9
s 18
* 81 1462
= 1463 1
+ 53 17
* 81 18
+ 1466 81
= 1467 1
+ 56 17
+ 202 117
+ 1470 81
= 1471 1
+ 55 17
+ 54 1473
+ 117 81
+ 202 1475
+ 202 1
= 1476 1477
* 81 6
= 1 1479
mulS 17 1
law 1481
refl 1420
law 1483
subst 1480 1420 1473 1482 1484
refl 1474
law 1486
subst 1478 1473 1420 1485 1487
+ 1470 1
+ 202 1386
= 1489 1490
+ 154 5
+ 1492 1
+ 154 8
= 1493 1494
all 1495
spec 23 54 205
spec 1496 55 1497
spec 1491 17 1498
subst 1472 1474 1421 1488 1499
= 1467 497
refl 1465
law 1502
subst 1501 53 56 205 1503
subst 1468 1469 1421 1500 1504
mulS 17 8
law 1506
subst 1464 1465 1421 1505 1507
= 1459 183
addS 5 1
law 1510
refl 1419
law 1512
subst 1509 1418 9 1511 1513
subst 1460 1461 1421 1508 1514
intro 1515
gen 1516
mp 1424 1457 1517
gen 1518
gen 1519
mp 60 1417 1520
intro 1521
* 5 295
* 295 5
= 1523 1524
imp 50 1525
all 1526
* 1 0
= 1528 36
ind 50
= 1426 1
* 0 5
= 1 1532
spec 37 1 205
refl 36
law 1535
subst 1533 36 0 1534 1536
mul0 1
law 1538
subst 1531 0 36 1537 1539
mp 1529 1530 1540
* 17 6
= 1542 1
+ 44 5
+ 54 17
= 1545 1
+ 49 5
* 6 17
= 1 1548
spec 47 1 205
spec 46 5 1550
refl 1524
law 1552
subst 1549 1524 1547 1551 1553
= 1545 328
refl 1544
law 1556
subst 1555 44 49 205 1557
subst 1546 1547 1524 1554 1558
mulS 5 1
law 1560
subst 1543 1544 1524 1559 1561
intro 1562
gen 1563
mp 1527 1541 1564
gen 1565
mp 52 1522 1566
intro 1567
* 6 295
+ 1523 295
= 1569 1570
imp 46 1571
all 1572
* 295 0
+ 1528 0
= 1574 1575
ind 46
* 6 0
= 1578 1
= 0 1
+ 1426 0
= 1 1581
add0 1528
law 1583
refl 1575
law 1585
subst 1582 1575 1528 1584 1586
= 1 1426
refl 1528
law 1589
subst 1588 1528 0 1539 1590
subst 1580 1528 1575 1587 1591
mul0 295
law 1593
subst 1579 0 1575 1592 1594
mp 1576 1577 1595
* 200 6
= 1597 1
+ 43 6
* 200 5
+ 1600 200
= 1601 1
+ 45 6
+ 54 5
+ 1604 200
= 1605 1
+ 45 5
s 1607
+ 1604 17
s 1609
= 1610 1
+ 1544 1
s 1612
+ 1545 5
s 1614
= 1615 1
+ 1544 295
+ 1545 6
+ 1 6
= 1618 1619
= 1 1542
refl 1523
law 1622
subst 1621 1523 1544 1561 1623
refl 1617
law 1625
subst 1620 1544 1523 1624 1626
= 1 1618
addS 1544 1
law 1629
subst 1628 1617 1613 1630 1626
subst 1616 1617 1570 1627 1631
= 1610 295
+ 1604 1
+ 1435 5
= 1634 1635
+ 203 1
+ 1477 5
= 1637 1638
all 1639
spec 29 44 205
spec 1640 1 1641
spec 1636 5 1642
refl 1608
law 1644
subst 1633 1607 1612 1643 1645
subst 1611 1613 1570 1632 1646
addS 45 5
law 1648
subst 1606 1608 1570 1647 1649
+ 1 200
= 1601 1651
refl 1599
law 1653
subst 1652 43 45 205 1654
subst 1602 1603 1570 1650 1655
mulS 6 1
law 1657
subst 1598 1599 1570 1656 1658
intro 1659
gen 1660
mp 1573 1596 1661
gen 1662
mp 48 1568 1663
intro 1664
* 5 39
= 1666 1
+ 1528 1
+ 1426 5
= 1669 1
spec 3 1 205
= 1669 13
refl 1668
law 1673
subst 1672 1528 0 1539 1674
subst 1670 2 1 1671 1675
mulS 1 0
law 1677
subst 1667 1668 1 1676 1678
gen 1679
mp 42 1665 1680
intro 1681
* 0 295
= 1683 0
imp 37 1684
all 1685
* 0 0
= 1687 0
ind 37
mul0 0
law 1690
mp 1688 1689 1691
* 0 6
= 1693 1
+ 36 0
+ 1532 0
= 1696 1
add0 36
law 1698
subst 1697 36 0 205 1699
mulS 0 1
law 1701
subst 1694 1695 0 1700 1702
intro 1703
gen 1704
mp 1686 1692 1705
mp 38 1682 1706
intro 1707
+ 81 18
= 1709 1
+ 1375 5
= 1711 1
+ 1153 1
+ 17 81
+ 1714 1
+ 17 82
= 1715 1716
spec 283 17 284
spec 1717 1 1718
= 1711 13
spec 498 5 499
refl 19
law 1722
subst 1720 18 1153 1721 1723
subst 1712 1713 31 1719 1724
= 1 1711
+ 1375 1
+ 81 25
= 1727 1728
= 1276 1179
all 1730
spec 23 17 205
spec 1731 5 1732
spec 1729 1 1733
subst 1726 19 20 1734 1723
subst 1710 19 31 1725 1735
gen 1736
gen 1737
gen 1738
mp 35 1708 1739
intro 1740
+ 17 13
+ 104 17
= 1 1743
spec 1731 1 1732
spec 282 5 1745
refl 26
law 1747
subst 1744 26 1742 1746 1748
= 1709 82
refl 20
law 1751
subst 1750 8 13 1218 1752
subst 1710 1742 26 1749 1753
subst 1712 20 26 1754 1734
gen 1755
gen 1756
gen 1757
mp 30 1741 1758
intro 1759
+ 18 295
+ 17 1418
= 1761 1762
imp 21 1763
all 1764
+ 8 0
+ 5 1365
= 1766 1767
ind 21
+ 18 0
= 1770 1
= 18 25
= 1 1351
refl 1365
law 1774
subst 1773 1365 1 1369 1775
refl 8
law 1777
subst 1772 1 1365 1776 1778
add0 8
law 1780
subst 1771 8 1767 1779 1781
mp 1768 1769 1782
+ 1375 6
= 1784 1
s 19
s 1711
= 1787 1
s 20
s 1709
= 1790 1
+ 17 9
+ 81 1462
= 1793 82
= 1 1458
refl 1418
law 1796
subst 1795 1418 9 1511 1797
refl 1792
law 1799
subst 1794 9 1418 1798 1800
= 1 1793
addS 17 8
law 1803
subst 1802 1792 1789 1804 1800
subst 1791 1792 1762 1801 1805
= 1787 295
refl 1786
law 1808
subst 1807 19 20 205 1809
subst 1788 1789 1762 1806 1810
addS 18 1
law 1812
subst 1785 1786 1762 1811 1813
intro 1814
gen 1815
mp 1765 1783 1816
gen 1817
gen 1818
mp 24 1760 1819
intro 1820
+ 295 5
= 1418 1822
imp 14 1823
all 1824
= 1365 2
ind 14
+ 0 5
= 1 1828
refl 2
law 1830
subst 1829 2 1 1671 1831
subst 1352 1 2 1832 1369
mp 1826 1827 1833
= 1458 1
= 1462 1
s 13
+ 6 17
= 1 1838
spec 11 1 205
spec 10 5 1840
refl 1822
law 1842
subst 1839 1822 1837 1841 1843
= 1462 295
refl 9
law 1846
subst 1845 8 13 205 1847
subst 1836 1837 1822 1844 1848
subst 1835 9 1822 1849 1511
intro 1850
gen 1851
mp 1825 1834 1852
gen 1853
mp 16 1821 1854
intro 1855
+ 6 295
s 1418
= 1857 1858
imp 10 1859
all 1860
+ 295 0
s 1365
= 1862 1863
ind 10
+ 6 0
= 1866 1
= 6 295
refl 295
law 1869
subst 1868 1 1365 1776 1870
add0 295
law 1872
subst 1867 295 1863 1871 1873
mp 1864 1865 1874
+ 200 6
= 1876 1
s 7
+ 200 5
s 1879
= 1880 1
s 9
s 1462
= 1883 295
refl 1882
law 1885
subst 1884 9 1418 1798 1886
= 1880 295
refl 1878
law 1889
subst 1888 7 9 205 1890
subst 1881 1882 1858 1887 1891
addS 6 1
law 1893
subst 1877 1878 1858 1892 1894
intro 1895
gen 1896
mp 1861 1875 1897
gen 1898
mp 12 1856 1899
intro 1900
+ 0 295
= 1902 295
imp 3 1903
all 1904
+ 0 0
= 1906 0
ind 3
add0 0
law 1909
mp 1907 1908 1910
+ 0 6
= 1912 1
s 2
s 1828
= 1915 295
refl 1914
law 1917
subst 1916 2 1 205 1918
addS 0 1
law 1920
subst 1913 1914 295 1919 1921
intro 1922
gen 1923
mp 1905 1911 1924
mp 4 1901 1925"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ ((n0 * n1) + n2)) + n4) = (n0 * n3)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → (∃ n4 : Nat, (((Nat.succ ((n0 * n1) + n2)) + n4) = (n0 * n3))))))))) :=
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
