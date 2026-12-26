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
  peanis_table% "v n2
* 0 0
s 1
v n0
+ 2 3
v n3
v n1
* 6 6
* 5 7
z
s 9
s 10
s 11
s 12
* 13 5
+ 14 11
+ 8 15
= 4 16
bot
imp 17 18
all 19
imp 20 18
s 8
+ 22 3
+ 1 15
= 23 24
imp 25 18
all 26
imp 27 18
* 3 3
* 0 29
= 7 30
imp 31 18
* 6 3
= 33 9
* 5 5
+ 35 3
v n4
* 37 1
+ 38 6
= 36 39
+ 10 3
+ 0 6
= 41 42
imp 43 18
all 44
imp 45 18
s 42
+ 47 3
v n5
* 13 49
+ 50 11
= 48 51
imp 52 18
all 53
imp 54 18
imp 55 18
imp 46 56
imp 57 18
imp 58 18
imp 40 59
imp 60 18
imp 61 18
imp 34 62
imp 63 18
imp 64 18
all 65
imp 66 18
imp 67 18
all 68
imp 69 18
imp 32 70
imp 28 71
imp 21 72
all 73
all 74
all 75"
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
* 0 1
= 42 0
all 43
s 0
* 45 1
= 46 1
all 47
* 6 1
* 5 1
+ 50 1
= 49 51
all 52
all 53
* 1 5
= 50 55
all 56
all 57
* 17 8
* 17 5
* 17 1
+ 60 61
= 59 62
all 63
all 64
all 65
* 18 1
+ 61 50
= 67 68
all 69
all 70
all 71
* 60 1
* 17 50
= 73 74
all 75
all 76
all 77
= 2 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 5 1
= 25 5
imp 86 80
all 87
imp 88 80
imp 85 89
all 90
all 91
v n3
+ 93 1
= 94 17
imp 95 80
all 96
imp 97 80
= 94 5
imp 99 80
all 100
imp 101 80
imp 89 102
imp 98 103
all 104
all 105
all 106
+ 93 5
+ 108 1
= 109 18
imp 110 80
all 111
imp 112 80
imp 113 98
all 114
all 115
all 116
s 17
+ 118 1
= 119 6
imp 120 80
all 121
imp 122 80
imp 89 123
all 124
all 125
= 1 0
imp 127 80
s 1
= 5 129
imp 130 80
all 131
imp 132 80
imp 128 133
all 134
imp 89 80
= 8 17
imp 137 80
all 138
imp 139 80
imp 136 140
all 141
all 142
imp 85 80
= 119 5
imp 145 80
all 146
imp 147 80
imp 144 148
imp 89 149
all 150
all 151
= 7 17
imp 153 80
all 154
imp 155 80
imp 136 156
all 157
all 158
+ 45 1
= 160 6
imp 161 80
all 162
imp 163 80
all 164
= 160 5
imp 166 80
all 167
imp 168 80
imp 169 87
imp 170 80
imp 171 80
all 172
imp 173 80
imp 148 174
all 175
all 176
s 108
+ 178 1
= 179 18
imp 180 80
all 181
imp 182 80
s 93
+ 184 1
= 185 17
imp 186 80
all 187
imp 188 80
imp 183 189
all 190
all 191
all 192
* 17 17
+ 194 1
* 5 5
* 93 196
= 195 197
imp 198 80
all 199
imp 200 80
imp 201 80
= 50 0
* 93 93
+ 204 1
v n4
* 206 194
+ 207 5
= 205 208
= 160 18
imp 210 80
all 211
imp 212 80
s 18
+ 214 1
s 45
s 216
s 217
v n5
* 218 219
+ 220 216
= 215 221
imp 222 80
all 223
imp 224 80
imp 225 80
imp 213 226
imp 227 80
imp 228 80
imp 209 229
imp 230 80
imp 231 80
imp 203 232
imp 233 80
imp 234 80
all 235
imp 236 80
imp 237 80
all 238
imp 239 80
hyp
s 197
+ 242 1
= 243 194
imp 244 80
all 245
imp 246 80
+ 197 1
= 248 194
imp 249 80
imp 169 250
imp 251 80
imp 252 80
all 253
s 207
+ 255 1
= 256 5
imp 257 80
all 258
imp 259 80
+ 207 1
= 261 5
imp 262 80
imp 169 263
imp 264 80
imp 265 80
all 266
imp 267 80
imp 260 268
* 1 1
* 17 270
spec 176 271 241
spec 269 196 272
mp 247 273 241
* 206 206
+ 275 1
* 219 204
+ 277 5
= 276 278
v n6
* 218 280
+ 281 216
= 215 282
imp 283 80
all 284
imp 285 80
imp 286 80
imp 213 287
imp 288 80
imp 289 80
imp 279 290
imp 291 80
imp 292 80
imp 203 293
imp 294 80
imp 295 80
all 296
imp 297 80
imp 298 80
all 299
imp 300 80
spec 299 1 241
* 1 0
= 303 0
+ 194 0
= 305 248
+ 5 0
= 160 307
imp 308 80
all 309
imp 310 80
s 307
+ 312 1
* 218 206
+ 314 216
= 313 315
imp 316 80
all 317
imp 318 80
imp 319 80
imp 311 320
imp 321 80
imp 322 80
imp 306 323
imp 324 80
imp 325 80
imp 304 326
imp 327 80
spec 235 0 241
mul0 1
law 330
mp 304 241 331
+ 204 0
= 333 1
= 1 208
refl 248
law 336
subst 335 248 194 241 337
add0 194
law 339
subst 334 194 248 338 340
mp 306 241 341
= 160 45
imp 343 80
all 344
imp 345 80
imp 169 169
imp 346 347
+ 1 0
= 160 17
imp 350 80
all 351
imp 352 80
imp 89 169
imp 353 354
all 355
spec 106 45 241
spec 356 45 357
spec 348 349 358
= 45 45
= 45 1
imp 361 169
spec 91 45 241
spec 362 45 363
refl 45
law 365
mp 360 364 366
mp 346 359 367
= 8 307
imp 369 80
all 370
imp 371 80
spec 356 1 357
spec 355 349 373
mp 169 374 241
= 1 349
spec 91 1 241
spec 90 349 377
= 1 307
add0 1
law 380
refl 349
law 382
subst 379 349 1 381 383
mp 376 378 384
mp 372 375 385
mp 311 368 386
mp 311 241 387
= 7 315
imp 389 80
all 390
imp 391 80
= 313 6
imp 393 80
all 394
imp 395 80
+ 17 0
s 397
+ 398 1
= 399 118
imp 400 80
all 401
imp 402 80
= 399 5
imp 404 80
all 405
imp 406 80
imp 148 407
imp 403 408
* 218 93
+ 410 216
+ 93 0
s 412
+ 413 1
= 414 17
imp 415 80
all 416
imp 417 80
= 414 5
imp 419 80
all 420
imp 421 80
imp 89 422
imp 418 423
all 424
s 349
spec 106 426 241
spec 425 129 427
spec 409 411 428
= 426 129
= 312 1
imp 431 407
spec 91 426 241
spec 432 129 433
= 1 6
= 6 1
+ 1 45
spec 15 1 241
spec 14 45 438
+ 5 45
= 1 440
= 440 1
= 312 129
refl 426
law 444
subst 443 349 1 381 445
addS 1 0
law 447
subst 442 426 129 446 448
refl 437
law 450
subst 441 437 129 449 451
subst 436 437 160 439 452
refl 129
law 454
subst 435 129 160 453 455
subst 431 129 437 452 446
subst 431 437 160 439 457
subst 431 160 129 456 458
mp 430 434 459
mp 396 429 460
+ 315 1
= 462 315
imp 463 80
all 464
imp 465 80
= 119 221
imp 467 80
all 468
imp 469 80
+ 221 1
= 471 5
imp 472 80
all 473
imp 474 80
imp 475 148
imp 470 476
= 185 5
imp 478 80
all 479
imp 480 80
imp 89 481
imp 189 482
all 483
spec 106 129 241
spec 484 411 485
spec 477 411 486
+ 5 207
s 488
+ 489 1
+ 315 207
= 490 491
imp 492 80
all 493
imp 494 80
+ 221 5
= 215 496
imp 497 80
all 498
imp 499 80
imp 500 470
spec 192 1 241
spec 191 411 502
spec 501 197 503
s 204
+ 505 1
= 506 491
imp 507 80
all 508
imp 509 80
= 490 505
imp 511 80
all 512
imp 513 80
+ 17 277
s 515
+ 516 1
s 275
= 517 518
imp 519 80
all 520
imp 521 80
+ 518 1
= 523 5
imp 524 80
all 525
imp 526 80
= 517 5
imp 528 80
all 529
imp 530 80
imp 527 531
imp 522 532
+ 411 197
* 280 275
+ 93 535
s 536
+ 537 1
= 538 17
imp 539 80
all 540
imp 541 80
= 538 5
imp 543 80
all 544
imp 545 80
imp 89 546
imp 542 547
all 548
s 194
+ 1 197
s 551
spec 106 552 241
spec 549 550 553
spec 533 534 554
= 552 550
= 489 1
imp 557 531
spec 91 552 241
spec 558 550 559
= 489 129
= 1 204
refl 194
law 563
subst 562 194 248 338 564
* 5 93
* 5 566
+ 1 567
+ 45 568
s 248
s 208
= 1 571
= 571 1
+ 568 45
* 17 206
* 17 575
+ 5 576
+ 577 45
= 578 1
+ 45 567
+ 1 580
+ 5 160
+ 45 8
= 582 583
spec 34 1 241
spec 33 45 585
spec 584 567 586
+ 567 45
+ 1 588
+ 576 45
+ 5 590
= 591 8
+ 576 1
+ 1 576
= 593 594
spec 15 567 241
spec 595 45 596
refl 589
law 598
subst 592 588 580 597 599
+ 577 1
+ 5 593
= 601 602
spec 23 1 241
spec 22 567 604
spec 603 45 605
subst 579 589 581 600 606
subst 579 581 569 587 607
s 568
= 1 578
+ 568 0
s 611
+ 577 0
s 613
= 614 129
add0 568
law 616
refl 612
law 618
subst 615 611 568 617 619
addS 568 0
law 621
subst 579 612 609 620 622
refl 574
law 624
subst 610 574 609 623 625
= 571 129
= 208 1
+ 567 1
spec 595 1 596
= 208 13
= 207 1
* 93 5
* 5 633
* 206 17
* 17 635
= 636 61
* 206 1
* 1 206
= 638 639
spec 57 93 241
spec 640 5 641
refl 634
law 643
subst 637 633 566 642 644
* 566 5
* 575 1
* 17 638
= 647 648
* 633 1
* 93 50
= 650 651
all 652
spec 77 5 241
spec 653 93 654
spec 649 5 655
* 633 5
* 635 17
* 1 17
= 658 659
refl 657
law 661
subst 660 633 566 642 662
= 1 658
* 635 1
* 206 61
= 665 666
* 219 5
* 668 1
* 219 50
= 669 670
all 671
spec 77 93 241
spec 672 5 673
spec 667 5 674
subst 664 657 197 675 662
subst 632 657 646 663 676
subst 632 646 634 656 677
subst 632 634 567 645 678
subst 631 197 567 679 337
subst 628 629 568 630 680
refl 570
law 682
subst 627 248 568 681 683
subst 573 609 574 626 684
subst 573 574 569 608 685
subst 572 570 569 686 683
= 488 8
refl 551
law 689
subst 688 197 567 679 690
refl 552
law 692
subst 561 551 568 691 693
subst 557 609 574 626 694
subst 557 574 569 608 695
subst 557 569 570 687 696
subst 561 248 194 565 697
mp 556 560 698
mp 514 555 699
+ 207 315
+ 701 1
= 702 491
imp 703 80
all 704
imp 705 80
= 506 701
imp 707 80
all 708
imp 709 80
+ 277 221
= 523 711
imp 712 80
all 713
imp 714 80
+ 711 1
= 716 5
imp 717 80
all 718
imp 719 80
imp 720 527
imp 715 721
* 219 219
s 723
+ 724 1
= 725 17
imp 726 80
all 727
imp 728 80
= 725 5
imp 730 80
all 731
imp 732 80
imp 89 733
imp 729 734
all 735
+ 197 411
spec 106 550 241
spec 736 737 738
spec 722 534 739
mp 710 740 241
= 737 534
= 701 1
imp 743 720
spec 91 737 241
spec 744 534 745
+ 93 93
+ 93 747
+ 93 748
+ 567 749
+ 45 750
+ 45 751
= 1 491
= 491 1
+ 45 749
+ 45 755
+ 756 567
+ 206 206
+ 206 758
+ 206 759
+ 45 760
+ 45 761
+ 762 576
= 763 1
+ 755 567
+ 45 765
+ 761 576
+ 45 767
= 768 160
= 767 1
+ 749 567
+ 45 771
+ 760 576
+ 45 773
= 774 160
= 773 1
+ 567 748
+ 93 777
+ 206 593
+ 206 1
+ 576 780
= 779 781
+ 219 8
+ 219 1
+ 5 784
= 783 785
all 786
spec 34 93 241
spec 787 567 788
spec 782 748 789
+ 748 567
+ 93 791
+ 759 576
+ 206 793
= 794 780
= 793 1
+ 567 747
+ 93 797
spec 782 747 789
+ 747 567
+ 93 800
+ 758 576
+ 206 802
= 803 780
= 802 1
+ 567 93
+ 93 806
spec 782 93 789
+ 93 567
+ 93 809
+ 206 576
+ 206 811
= 812 780
+ 1 206
= 780 814
spec 15 93 241
spec 815 567 816
refl 810
law 818
subst 813 809 806 817 819
+ 758 1
+ 206 780
= 821 822
+ 219 5
+ 824 1
= 825 783
all 826
spec 23 93 241
spec 827 93 828
spec 823 567 829
subst 805 810 807 820 830
subst 805 807 797 808 831
refl 801
law 833
subst 804 800 797 832 834
+ 759 1
+ 206 821
= 836 837
spec 827 747 828
spec 838 567 839
subst 796 801 798 835 840
subst 796 798 777 799 841
refl 792
law 843
subst 795 791 777 842 844
+ 760 1
+ 206 836
= 846 847
spec 827 748 828
spec 848 567 849
subst 776 792 778 845 850
subst 776 778 750 790 851
refl 772
law 853
subst 775 771 750 852 854
+ 761 1
+ 45 846
= 856 857
+ 45 5
+ 859 1
= 860 583
all 861
spec 23 45 241
spec 862 749 863
spec 858 567 864
subst 770 772 751 855 865
refl 766
law 867
subst 769 765 751 866 868
+ 762 1
+ 45 856
= 870 871
spec 862 755 863
spec 872 567 873
subst 764 766 752 869 874
+ 756 197
+ 762 207
= 877 870
refl 876
law 879
subst 878 197 567 679 880
+ 1 207
= 491 882
= 315 1
+ 45 45
+ 749 885
+ 760 885
= 887 1
+ 45 748
+ 45 889
+ 93 890
+ 45 759
+ 45 892
+ 206 893
= 894 1
+ 93 889
+ 45 896
+ 206 892
+ 45 898
= 899 160
+ 206 160
+ 45 780
= 901 902
spec 787 45 788
spec 903 748 904
refl 897
law 906
subst 900 896 755 905 907
spec 903 889 904
subst 895 897 756 908 909
+ 748 885
+ 93 911
+ 759 885
+ 206 913
= 914 780
= 913 1
+ 45 747
+ 45 917
+ 93 918
+ 45 758
+ 45 920
+ 206 921
= 922 1
+ 93 917
+ 45 924
+ 206 920
+ 45 926
= 927 160
spec 903 747 904
refl 925
law 930
subst 928 924 889 929 931
spec 903 917 904
subst 923 925 890 932 933
+ 747 885
+ 93 935
+ 758 885
+ 206 937
= 938 780
= 937 1
+ 45 93
+ 45 941
+ 93 942
+ 45 206
+ 45 944
+ 206 945
= 946 1
+ 93 941
+ 45 948
+ 206 944
+ 45 950
= 951 160
spec 903 93 904
refl 949
law 954
subst 952 948 917 953 955
spec 903 941 904
subst 947 949 918 956 957
+ 93 885
+ 93 959
+ 206 885
+ 206 961
= 962 780
= 961 1
+ 93 45
+ 45 965
+ 206 45
+ 45 967
= 968 160
spec 815 45 816
refl 966
law 971
subst 969 965 941 970 972
spec 903 45 904
subst 964 966 942 973 974
refl 960
law 976
subst 963 959 942 975 977
spec 823 885 829
subst 940 960 943 978 979
subst 940 943 918 958 980
refl 936
law 982
subst 939 935 918 981 983
spec 838 885 839
subst 916 936 919 984 985
subst 916 919 890 934 986
refl 912
law 988
subst 915 911 890 987 989
spec 848 885 849
subst 888 912 891 990 991
subst 888 891 756 910 992
+ 749 216
+ 760 216
= 995 846
= 1 885
= 885 1
+ 45 0
s 999
= 1000 129
add0 45
law 1002
refl 1000
law 1004
subst 1001 999 45 1003 1005
addS 45 0
law 1007
subst 998 1000 216 1006 1008
refl 885
law 1010
subst 997 885 216 1009 1011
refl 994
law 1013
subst 996 216 885 1012 1014
+ 1 216
= 315 1016
= 314 1
+ 45 885
+ 45 1019
* 1020 93
* 1020 206
= 1022 1
* 45 93
* 1019 93
+ 1024 1025
* 45 206
* 1019 206
+ 1027 1028
= 1029 1
+ 93 1025
+ 206 1028
= 1032 780
= 1028 1
* 885 93
+ 1024 1035
* 885 206
+ 1027 1037
= 1038 1
+ 93 1035
+ 206 1037
= 1041 780
= 1037 1
+ 1024 1024
+ 1027 1027
= 1045 1
+ 93 1024
+ 206 1027
= 1048 780
spec 47 93 241
refl 1047
law 1051
subst 1049 1024 93 1050 1052
+ 1 1027
= 1045 1054
refl 1044
law 1056
subst 1055 1024 93 1050 1057
subst 1046 1047 747 1053 1058
* 885 1
+ 46 46
= 1060 1061
* 859 1
+ 46 50
= 1063 1064
all 1065
spec 71 45 241
spec 1066 45 1067
spec 1062 93 1068
subst 1043 1044 747 1059 1069
refl 1040
law 1071
subst 1042 1035 747 1070 1072
+ 1 1037
= 1038 1074
refl 1036
law 1076
subst 1075 1024 93 1050 1077
subst 1039 1040 748 1073 1078
* 1019 1
+ 46 1060
= 1080 1081
spec 1066 885 1067
spec 1082 93 1083
subst 1034 1036 748 1079 1084
refl 1031
law 1086
subst 1033 1025 748 1085 1087
+ 1 1028
= 1029 1089
refl 1026
law 1091
subst 1090 1024 93 1050 1092
subst 1030 1031 749 1088 1093
* 1020 1
+ 46 1080
= 1095 1096
spec 1066 1019 1067
spec 1097 93 1098
subst 1023 1026 749 1094 1099
= 314 639
= 218 1
+ 1019 45
= 1103 1
+ 885 45
+ 45 1105
= 1106 160
+ 885 1
+ 45 160
= 1108 1109
spec 862 45 863
spec 1110 45 1111
refl 1106
law 1113
subst 1107 1105 1019 1112 1114
+ 1019 1
+ 45 1108
= 1116 1117
spec 862 885 863
spec 1118 45 1119
subst 1104 1106 1020 1115 1120
s 1019
= 1 1103
+ 1019 0
s 1124
= 1125 129
add0 1019
law 1127
refl 1125
law 1129
subst 1126 1124 1019 1128 1130
addS 1019 0
law 1132
subst 1104 1125 1122 1131 1133
refl 1103
law 1135
subst 1123 1103 1122 1134 1136
= 218 129
= 217 1
s 885
= 1 1105
= 1105 1
+ 885 0
s 1143
= 1144 129
add0 885
law 1146
refl 1144
law 1148
subst 1145 1143 885 1147 1149
addS 885 0
law 1151
subst 1142 1144 1140 1150 1152
refl 1105
law 1154
subst 1141 1105 1140 1153 1155
= 217 129
refl 217
law 1158
subst 1157 216 885 1012 1159
subst 1139 1140 1105 1156 1160
subst 1139 1105 1019 1112 1161
refl 218
law 1163
subst 1138 217 1019 1162 1164
subst 1102 1122 1103 1137 1165
subst 1102 1103 1020 1121 1166
refl 410
law 1168
subst 1101 218 1020 1167 1169
subst 1018 1021 749 1100 1170
refl 411
law 1172
subst 1017 410 749 1171 1173
subst 884 994 886 1015 1174
subst 884 886 756 993 1175
refl 534
law 1177
subst 883 411 756 1176 1178
subst 754 876 757 881 1179
subst 754 757 752 875 1180
subst 753 534 752 1181 1178
+ 567 756
+ 576 762
= 1184 1
+ 567 755
+ 45 1186
+ 576 761
+ 45 1188
= 1189 160
+ 576 160
+ 45 593
= 1191 1192
* 93 219
* 93 1194
+ 1195 8
+ 1195 1
+ 5 1197
= 1196 1198
all 1199
spec 34 567 241
spec 1200 45 1201
spec 1193 749 1202
refl 1187
law 1204
subst 1190 1186 751 1203 1205
spec 1193 755 1202
subst 1185 1187 752 1206 1207
+ 567 411
+ 576 315
= 1210 593
refl 1209
law 1212
subst 1211 411 756 1176 1213
+ 1 315
= 701 1215
refl 737
law 1217
subst 1216 197 567 679 1218
subst 743 1209 1183 1214 1219
subst 743 1183 752 1208 1220
subst 743 752 534 1182 1221
mp 742 746 1222
mp 706 741 1223
mp 510 700 1224
mp 495 504 1225
mp 392 487 1226
= 411 411
imp 884 475
spec 91 411 241
spec 1229 411 1230
mp 1228 1231 1173
mp 466 1227 1232
mp 392 461 1233
mp 319 388 1234
intro 1235
mp 322 342 1236
intro 1237
mp 325 332 1238
intro 1239
mp 328 329 1240
intro 1241
mp 237 302 1242
intro 1243
intro 1244
mp 249 241 241
intro 1246
intro 1247
mp 251 241 1248
intro 1249
dne 1250
mp 249 1245 1251
intro 1252
mp 169 241 241
intro 1254
intro 1255
mp 251 241 1256
intro 1257
dne 1258
mp 169 1253 1259
intro 1260
mp 252 1261 241
mp 301 241 1262
intro 1263
gen 1264
mp 254 274 1265
intro 1266
dne 1267
intro 1268
= 205 5
imp 1270 80
all 1271
imp 1272 80
imp 1273 80
= 7 204
imp 1275 80
all 1276
imp 1277 80
imp 1274 1278
spec 158 196 241
spec 1279 271 1280
mp 202 1281 241
mp 247 1269 1282
mp 240 241 1283
intro 1284
+ 550 1
= 1286 197
imp 1287 80
all 1288
imp 1289 80
imp 169 199
imp 1291 80
imp 1292 80
all 1293
= 506 5
imp 1295 80
all 1296
imp 1297 80
imp 169 1271
imp 1299 80
imp 1300 80
all 1301
imp 1302 80
imp 1298 1303
spec 176 196 241
spec 1304 271 1305
mp 1290 1306 241
+ 207 0
= 205 1308
+ 0 5
= 160 1310
imp 1311 80
all 1312
imp 1313 80
s 1310
+ 1315 1
= 1316 221
imp 1317 80
all 1318
imp 1319 80
imp 1320 80
imp 1314 1321
imp 1322 80
imp 1323 80
imp 1309 1324
imp 1325 80
imp 1326 80
imp 43 1327
imp 1328 80
imp 1329 80
all 1330
imp 1331 80
spec 299 0 241
+ 197 0
= 195 1334
= 1316 315
imp 1336 80
all 1337
imp 1338 80
imp 1339 80
imp 1314 1340
imp 1341 80
imp 1342 80
imp 1335 1343
imp 1344 80
imp 1345 80
imp 43 1346
imp 1347 80
spec 1330 1 241
spec 43 1 241
mp 43 241 1350
+ 204 5
= 1352 1
= 1 1308
= 1308 1
+ 567 0
add0 567
law 1357
= 1308 349
refl 1334
law 1360
subst 1359 197 567 679 1361
subst 1355 1356 567 1358 1362
subst 1354 1334 567 1363 1361
subst 632 567 1334 1364 679
subst 1353 197 1334 1365 241
mp 1335 241 1366
spec 348 2 358
mp 346 1368 367
= 8 1310
imp 1370 80
all 1371
imp 1372 80
spec 355 2 373
mp 169 1374 241
= 1 2
spec 90 2 377
= 1 1310
spec 3 1 241
refl 2
law 1380
subst 1378 2 1 1379 1381
mp 1376 1377 1382
mp 1373 1375 1383
mp 1314 1369 1384
mp 1314 241 1385
= 1316 6
imp 1387 80
all 1388
imp 1389 80
+ 0 17
s 1391
+ 1392 1
= 1393 118
imp 1394 80
all 1395
imp 1396 80
= 1393 5
imp 1398 80
all 1399
imp 1400 80
imp 148 1401
imp 1397 1402
+ 0 93
s 1404
+ 1405 1
= 1406 17
imp 1407 80
all 1408
imp 1409 80
= 1406 5
imp 1411 80
all 1412
imp 1413 80
imp 89 1414
imp 1410 1415
all 1416
s 2
spec 106 1418 241
spec 1417 129 1419
spec 1403 411 1420
= 1418 129
= 1315 1
imp 1423 1401
spec 91 1418 241
spec 1424 129 1425
= 1315 129
refl 1418
law 1428
subst 1427 2 1 1379 1429
subst 1423 129 437 452 1430
subst 1423 437 160 439 1431
subst 1423 160 129 456 1432
mp 1422 1426 1433
mp 1390 1421 1434
+ 5 204
s 1436
+ 1437 1
+ 315 204
= 1438 1439
imp 1440 80
all 1441
imp 1442 80
spec 501 194 503
= 256 1439
imp 1445 80
all 1446
imp 1447 80
= 1438 255
imp 1449 80
all 1450
imp 1451 80
+ 17 275
s 1453
+ 1454 1
s 277
= 1455 1456
imp 1457 80
all 1458
imp 1459 80
+ 1456 1
= 1461 5
imp 1462 80
all 1463
imp 1464 80
= 1455 5
imp 1466 80
all 1467
imp 1468 80
imp 1465 1469
imp 1460 1470
+ 411 194
+ 93 723
s 1473
+ 1474 1
= 1475 17
imp 1476 80
all 1477
imp 1478 80
= 1475 5
imp 1480 80
all 1481
imp 1482 80
imp 89 1483
imp 1479 1484
all 1485
+ 1 194
s 1487
spec 106 1488 241
spec 1486 242 1489
spec 1471 1472 1490
= 1488 242
= 1437 1
imp 1493 1469
spec 91 1488 241
spec 1494 242 1495
= 1437 129
= 1 207
= 1 1352
refl 195
law 1500
subst 1499 195 197 241 1501
refl 197
law 1503
subst 1498 197 195 1502 1504
+ 45 1487
s 195
s 1352
= 1 1508
= 1508 1
+ 1487 45
+ 1436 45
= 1512 1
+ 45 194
+ 1 1514
spec 584 194 586
+ 194 45
+ 1 1517
+ 204 45
+ 5 1519
= 1520 8
+ 1 204
= 205 1522
spec 15 194 241
spec 1523 45 1524
refl 1518
law 1526
subst 1521 1517 1514 1525 1527
+ 1436 1
+ 5 205
= 1529 1530
spec 22 194 604
spec 1531 45 1532
subst 1513 1518 1515 1528 1533
subst 1513 1515 1506 1516 1534
= 1 1512
+ 1487 0
s 1537
+ 1436 0
s 1539
= 1540 129
add0 1487
law 1542
refl 1538
law 1544
subst 1541 1537 1487 1543 1545
addS 1487 0
law 1547
subst 1513 1538 1488 1546 1548
refl 1511
law 1550
subst 1536 1511 1488 1549 1551
= 1508 129
spec 1523 1 1524
refl 1507
law 1555
subst 1553 195 1487 1554 1556
subst 1510 1488 1511 1552 1557
subst 1510 1511 1506 1535 1558
subst 1509 1507 1506 1559 1556
subst 1493 1511 1506 1535 1552
subst 1493 1506 1507 1560 1561
subst 1497 195 197 1505 1562
mp 1492 1496 1563
mp 1452 1491 1564
+ 204 315
+ 1566 1
= 1567 1439
imp 1568 80
all 1569
imp 1570 80
= 256 1566
imp 1572 80
all 1573
imp 1574 80
+ 275 221
= 1461 1576
imp 1577 80
all 1578
imp 1579 80
+ 1576 1
= 1581 5
imp 1582 80
all 1583
imp 1584 80
imp 1585 1465
imp 1580 1586
s 535
+ 1588 1
= 1589 17
imp 1590 80
all 1591
imp 1592 80
= 1589 5
imp 1594 80
all 1595
imp 1596 80
imp 89 1597
imp 1593 1598
all 1599
+ 194 411
spec 106 242 241
spec 1600 1601 1602
spec 1587 1472 1603
mp 1575 1604 241
= 1601 1472
= 1566 1
imp 1607 1585
spec 91 1601 241
spec 1608 1472 1609
+ 194 749
+ 45 1611
+ 45 1612
= 1 1439
= 1439 1
+ 756 194
+ 762 204
= 1617 1
+ 755 194
+ 45 1619
+ 761 204
+ 45 1621
= 1622 160
= 1621 1
+ 749 194
+ 45 1625
+ 760 204
+ 45 1627
= 1628 160
= 1627 1
+ 194 748
+ 93 1631
+ 206 205
+ 204 780
= 1633 1634
spec 787 194 788
spec 1635 748 1636
+ 748 194
+ 93 1638
+ 759 204
+ 206 1640
= 1641 780
= 1640 1
+ 194 747
+ 93 1644
spec 1635 747 1636
+ 747 194
+ 93 1647
+ 758 204
+ 206 1649
= 1650 780
= 1649 1
+ 194 93
+ 93 1653
spec 1635 93 1636
+ 93 194
+ 93 1656
+ 206 204
+ 206 1658
= 1659 780
spec 815 194 816
refl 1657
law 1662
subst 1660 1656 1653 1661 1663
spec 823 194 829
subst 1652 1657 1654 1664 1665
subst 1652 1654 1644 1655 1666
refl 1648
law 1668
subst 1651 1647 1644 1667 1669
spec 838 194 839
subst 1643 1648 1645 1670 1671
subst 1643 1645 1631 1646 1672
refl 1639
law 1674
subst 1642 1638 1631 1673 1675
spec 848 194 849
subst 1630 1639 1632 1676 1677
subst 1630 1632 1611 1637 1678
refl 1626
law 1680
subst 1629 1625 1611 1679 1681
spec 858 194 864
subst 1624 1626 1612 1682 1683
refl 1620
law 1685
subst 1623 1619 1612 1684 1686
spec 872 194 873
subst 1618 1620 1613 1687 1688
= 1439 1522
refl 1472
law 1691
subst 1690 411 756 1176 1692
subst 1615 1616 1613 1689 1693
subst 1614 1472 1613 1694 1692
+ 194 756
+ 204 762
= 1697 1
+ 194 755
+ 45 1699
+ 204 761
+ 45 1701
= 1702 160
+ 204 160
+ 45 205
= 1704 1705
+ 275 8
+ 5 276
= 1707 1708
all 1709
spec 34 194 241
spec 1710 45 1711
spec 1706 749 1712
refl 1700
law 1714
subst 1703 1699 1612 1713 1715
spec 1706 755 1712
subst 1698 1700 1613 1716 1717
= 1566 205
refl 1601
law 1720
subst 1719 411 756 1176 1721
subst 1607 1696 1613 1718 1722
subst 1607 1613 1472 1695 1723
mp 1606 1610 1724
mp 1571 1605 1725
mp 1448 1565 1726
mp 1443 1444 1727
mp 392 487 1728
mp 466 1729 1232
mp 392 1435 1730
mp 1339 1386 1731
intro 1732
mp 1342 1367 1733
intro 1734
mp 1345 1351 1735
intro 1736
mp 1348 1349 1737
intro 1738
mp 1332 1333 1739
intro 1740
intro 1741
mp 198 241 241
intro 1743
intro 1744
mp 1291 241 1745
intro 1746
dne 1747
mp 198 1742 1748
intro 1749
mp 1291 241 1256
intro 1751
dne 1752
mp 169 1750 1753
intro 1754
mp 1292 1755 241
mp 301 241 1756
intro 1757
gen 1758
mp 1294 1307 1759
intro 1760
dne 1761
intro 1762
= 196 271
imp 1764 80
= 194 1
imp 1766 80
imp 1767 1298
imp 1273 1768
spec 151 196 241
spec 1769 271 1770
mp 201 1771 241
mp 1765 1772 241
mp 1290 1763 1773
mp 240 241 1774
intro 1775
mp 202 1285 1776
intro 1777
dne 1778
intro 1779
intro 1780
intro 1781
gen 1782
gen 1783
gen 1784
intro 1785
+ 184 5
+ 1787 1
= 1788 18
imp 1789 80
all 1790
imp 1791 80
s 206
+ 1793 5
+ 1794 1
= 1795 108
imp 1796 80
all 1797
imp 1798 80
+ 1793 1
= 1800 93
imp 1801 80
all 1802
imp 1803 80
imp 1799 1804
s 219
+ 1806 5
+ 1807 1
= 1808 18
imp 1809 80
all 1810
imp 1811 80
+ 1806 1
= 1813 17
imp 1814 80
all 1815
imp 1816 80
imp 1812 1817
all 1818
spec 116 118 241
spec 1819 5 1820
spec 1805 1 1821
= 1788 178
imp 1823 80
all 1824
imp 1825 80
+ 1793 17
+ 1827 1
+ 206 17
s 1829
= 1828 1830
imp 1831 80
all 1832
imp 1833 80
+ 1830 1
= 1835 5
imp 1836 80
all 1837
imp 1838 80
= 1828 5
imp 1840 80
all 1841
imp 1842 80
imp 1839 1843
imp 1834 1844
+ 1806 93
+ 1846 1
= 1847 17
imp 1848 80
all 1849
imp 1850 80
= 1847 5
imp 1852 80
all 1853
imp 1854 80
imp 89 1855
imp 1851 1856
all 1857
s 25
spec 106 119 241
spec 1858 1859 1860
spec 1845 8 1861
= 119 1859
= 1787 1
imp 1864 1843
spec 91 119 241
spec 1865 1859 1866
s 94
= 185 1868
spec 11 17 241
spec 1869 1 1870
mp 1863 1867 1871
mp 1826 1862 1872
mp 183 1873 241
mp 1792 1822 1874
intro 1875
gen 1876
gen 1877
gen 1878
mp 193 1786 1879
intro 1880
imp 169 96
imp 1882 80
imp 1883 80
all 1884
imp 1885 80
+ 17 129
= 1887 5
imp 1888 80
imp 164 1889
imp 1890 80
spec 1884 129 241
spec 164 1 241
mp 164 241 1893
+ 93 6
= 1895 1
+ 1 17
+ 45 1897
= 1 1787
+ 45 17
+ 1900 1
+ 941 5
= 1902 1
+ 45 25
+ 45 108
= 1905 160
+ 1 93
= 94 1907
spec 15 17 241
spec 1908 1 1909
refl 1904
law 1911
subst 1906 25 1897 1910 1912
+ 941 1
+ 45 94
= 1914 1915
spec 862 17 863
spec 1916 1 1917
subst 1903 1904 1898 1913 1918
= 1787 13
= 184 1
+ 17 45
spec 1908 45 1909
= 1 965
= 965 1
= 413 129
add0 17
law 1927
refl 398
law 1929
subst 1926 397 17 1928 1930
addS 17 0
law 1932
subst 1925 398 118 1931 1933
refl 1922
law 1935
subst 1924 1922 118 1934 1936
subst 1921 1922 1900 1923 1937
refl 119
law 1939
subst 1920 118 1900 1938 1940
subst 1864 1901 1898 1919 1941
subst 1899 119 1898 1942 1940
+ 17 160
+ 93 859
= 1945 1
+ 93 160
= 1947 1915
+ 206 8
+ 5 780
= 1949 1950
all 1951
spec 34 17 241
spec 1952 45 1953
spec 1948 1 1954
subst 1946 1904 1898 1913 1955
= 1895 94
refl 1887
law 1958
subst 1957 129 160 453 1959
subst 1896 1944 1898 1956 1960
subst 1896 1898 119 1943 1961
subst 1896 119 5 241 1962
mp 1888 1894 1963
intro 1964
mp 1891 1892 1965
intro 1966
mp 1886 241 1967
intro 1968
gen 1969
mp 147 241 1970
intro 1971
dne 1972
intro 1973
gen 1974
gen 1975
mp 177 1881 1976
intro 1977
imp 83 164
spec 125 0 241
spec 1979 1 1980
spec 83 1 241
mp 83 1981 1982
gen 1983
mp 165 1978 1984
intro 1985
= 1 5
imp 1987 80
spec 151 1 241
spec 150 5 1989
imp 102 80
= 8 93
imp 1992 80
all 1993
imp 1994 80
imp 1991 1995
spec 142 5 241
spec 1996 1 1997
mp 136 1998 241
mp 140 1990 1999
= 17 1
imp 2001 102
spec 91 5 241
spec 2002 1 2003
refl 1
law 2005
subst 1987 1 5 241 2006
mp 85 2004 2007
mp 89 241 2008
intro 2009
mp 1988 2000 2010
intro 2011
gen 2012
gen 2013
mp 159 1986 2014
intro 2015
spec 134 1 241
mp 128 2017 241
spec 1802 1 241
= 1794 1
= 1 93
= 1 1829
refl 108
law 2023
subst 2022 108 17 241 2024
refl 17
law 2026
subst 2021 17 108 2025 2027
= 1794 780
= 1 17
refl 5
law 2031
subst 2030 5 129 241 2032
+ 45 1907
+ 93 129
+ 206 6
= 1 2036
= 2036 1
+ 206 859
= 2039 1
+ 206 5
+ 45 2041
= 2042 160
spec 815 1 816
refl 1915
law 2045
subst 2043 94 1907 2044 2046
spec 903 1 904
subst 2040 1915 2034 2047 2048
= 2036 780
refl 2035
law 2051
subst 2050 129 160 453 2052
subst 2038 1947 2034 2049 2053
subst 2037 2035 2034 2054 2052
+ 944 5
= 2056 1
+ 944 1
= 2058 902
spec 862 93 863
spec 2059 1 2060
subst 2057 1915 2034 2047 2061
= 1794 13
= 1793 1
= 1 967
= 967 1
+ 206 0
s 2067
= 2068 129
add0 93
law 2070
refl 413
law 2072
subst 2069 412 93 2071 2073
addS 93 0
law 2075
subst 2066 413 184 2074 2076
refl 965
law 2078
subst 2065 965 184 2077 2079
subst 2064 965 941 970 2080
refl 185
law 2082
subst 2063 184 941 2081 2083
subst 2020 1914 2034 2062 2084
subst 2020 2034 2035 2055 2085
subst 2029 129 5 2033 2086
subst 2020 108 17 2028 2087
mp 186 2019 2088
intro 2089
mp 1804 241 2090
intro 2091
gen 2092
mp 132 2018 2093
intro 2094
dne 2095
mp 189 241 2096
intro 2097
= 93 1
= 93 94
subst 1987 1 0 241 2006
= 1 412
refl 397
law 2103
subst 2102 397 17 1928 2104
subst 2100 0 1 2101 2105
subst 2099 25 5 241 2106
mp 37 241 2107
intro 2108
dne 2109
mp 189 241 2110
intro 2111
mp 128 2098 2112
intro 2113
dne 2114
mp 189 241 2115
intro 2116
gen 2117
mp 88 241 2118
intro 2119
dne 2120
intro 2121
intro 2122
gen 2123
gen 2124
mp 152 2016 2125
intro 2126
imp 148 80
= 8 118
imp 2129 80
all 2130
imp 2131 80
imp 2128 2132
all 2133
imp 142 2134
all 2135
imp 83 80
= 8 0
imp 2138 80
all 2139
imp 2140 80
imp 2137 2141
all 2142
ind 142
mp 83 241 1982
intro 2145
dne 2146
intro 2147
gen 2148
mp 2143 2144 2149
= 25 184
imp 2151 80
all 2152
imp 2153 80
= 8 1793
imp 2155 80
all 2156
imp 2157 80
spec 125 1 241
spec 124 17 2159
= 780 5
imp 2161 80
all 2162
imp 2163 80
imp 2164 80
= 8 206
imp 2166 80
all 2167
imp 2168 80
imp 2165 2169
spec 2170 1 241
= 1800 5
imp 2172 80
all 2173
imp 2174 80
= 1800 6
imp 2176 80
all 2177
imp 2178 80
imp 2164 2179
spec 125 17 241
spec 2180 1 2181
mp 102 2182 241
subst 2175 129 5 2033 2183
mp 189 241 2184
intro 2185
mp 1991 2171 2186
mp 1995 2160 2187
subst 2158 129 5 2033 2188
mp 2154 241 2189
intro 2190
gen 2191
mp 132 2018 2192
intro 2193
dne 2194
mp 2132 241 2195
intro 2196
= 8 184
imp 2198 80
all 2199
imp 2200 80
spec 83 6 241
subst 2201 0 1 2101 2202
mp 2132 241 2203
intro 2204
mp 128 2197 2205
intro 2206
dne 2207
intro 2208
gen 2209
intro 2210
gen 2211
mp 2136 2150 2212
mp 143 2127 2213
intro 2214
= 129 0
imp 2216 80
= 6 129
imp 2218 80
all 2219
imp 2220 80
imp 2217 2221
imp 134 2222
all 2223
= 0 0
imp 2225 80
= 0 129
imp 2227 80
all 2228
imp 2229 80
imp 2226 2230
ind 134
refl 0
law 2233
mp 2225 241 2234
intro 2235
dne 2236
intro 2237
mp 2231 2232 2238
= 129 129
spec 2219 1 241
mp 2240 2241 455
intro 2242
intro 2243
intro 2244
gen 2245
mp 2224 2239 2246
mp 135 2215 2247
intro 2248
= 185 118
imp 2250 80
all 2251
imp 2252 80
spec 2251 1 241
= 1787 129
= 1 108
refl 25
law 2257
subst 2256 25 5 241 2258
subst 2030 5 25 2259 2032
= 1 178
= 178 1
+ 1897 45
+ 5 93
+ 2264 45
= 2265 1
+ 1 1900
spec 584 17 586
+ 1 1922
+ 5 965
= 2270 8
refl 2269
law 2272
subst 2271 1922 1900 1923 2273
+ 2264 1
+ 5 94
= 2275 2276
spec 22 17 604
spec 2277 45 2278
subst 2266 2269 2267 2274 2279
subst 2266 2267 1898 2268 2280
s 1897
= 1 2265
+ 1897 0
s 2284
+ 2264 0
s 2286
= 2287 129
add0 1897
law 2289
refl 2285
law 2291
subst 2288 2284 1897 2290 2292
addS 1897 0
law 2294
subst 2266 2285 2282 2293 2295
refl 2263
law 2297
subst 2283 2263 2282 2296 2298
= 178 129
refl 1859
law 2301
subst 2300 25 1897 1910 2302
subst 2262 2282 2263 2299 2303
subst 2262 2263 1898 2281 2304
subst 2261 1859 1898 2305 2302
subst 1864 1898 1859 2306 1942
subst 2255 25 5 2260 2307
mp 120 2254 2308
intro 2309
mp 2253 241 2310
intro 2311
gen 2312
mp 88 241 2313
intro 2314
dne 2315
intro 2316
gen 2317
gen 2318
mp 126 2249 2319
intro 2320
= 780 93
imp 2322 80
all 2323
imp 2324 80
spec 2323 1 241
+ 94 5
= 2327 18
+ 2041 1
= 2329 94
= 2041 93
imp 2330 2331
+ 219 17
+ 2333 1
= 2334 8
= 2333 5
imp 2335 2336
all 2337
spec 40 94 241
spec 2338 17 2339
spec 2332 5 2340
+ 2041 17
= 2342 1
+ 1 2264
+ 1829 5
= 1 2345
= 2345 1
+ 17 206
+ 2348 5
= 2349 1
+ 5 1907
+ 93 8
= 2352 2276
all 2353
spec 34 5 241
spec 2354 1 2355
spec 32 93 2356
+ 17 2041
= 2358 25
refl 2276
law 2360
subst 2359 94 1907 2044 2361
+ 2348 1
+ 17 780
= 2363 2364
= 109 2352
all 2366
spec 23 5 241
spec 2367 93 2368
spec 2365 1 2369
subst 2350 2276 2351 2362 2370
subst 2350 2351 2344 2357 2371
= 2345 13
spec 815 5 816
refl 109
law 2375
subst 2373 108 2264 2374 2376
subst 2347 2275 2344 2372 2377
subst 2346 109 2344 2378 2376
+ 1907 5
+ 5 206
+ 2381 17
= 2382 1
+ 1 108
+ 5 1829
= 2385 8
refl 2384
law 2387
subst 2386 108 2264 2374 2388
+ 2381 1
= 2390 1950
spec 22 93 604
spec 2391 5 2392
subst 2383 2384 2344 2389 2393
= 2342 1897
refl 2327
law 2396
subst 2395 94 1907 2044 2397
subst 2343 2380 2344 2394 2398
subst 2343 2344 109 2379 2399
subst 2343 109 18 241 2400
mp 2328 2341 2401
mp 95 2326 2402
intro 2403
mp 2325 241 2404
intro 2405
gen 2406
mp 112 241 2407
intro 2408
dne 2409
intro 2410
gen 2411
gen 2412
gen 2413
mp 117 2321 2414
intro 2415
= 780 17
imp 2417 80
all 2418
imp 2419 80
= 784 93
imp 2421 80
all 2422
imp 2423 80
= 1949 17
spec 2422 8 241
+ 219 18
= 2427 1
= 1 2041
refl 94
law 2430
subst 2429 94 17 241 2431
subst 2021 17 94 2432 2027
= 2427 13
= 1 206
= 1 2333
refl 2041
law 2437
subst 2436 2041 93 241 2438
refl 93
law 2440
subst 2435 93 2041 2439 2441
+ 1 2381
+ 2333 5
= 1 2444
= 2444 1
+ 17 219
+ 2447 5
= 2448 1
+ 5 814
spec 32 206 2356
+ 17 824
= 2452 25
+ 1 219
= 784 2454
spec 15 206 241
spec 2455 1 2456
refl 1950
law 2458
subst 2453 780 814 2457 2459
+ 2447 1
+ 17 784
= 2461 2462
spec 2367 206 2368
spec 2463 1 2464
subst 2449 1950 2450 2460 2465
subst 2449 2450 2443 2451 2466
= 2444 13
spec 2455 5 2456
refl 2329
law 2470
subst 2468 2041 2381 2469 2471
subst 2446 2390 2443 2467 2472
subst 2445 2329 2443 2473 2471
+ 206 13
+ 5 17
+ 219 2476
= 2477 1
+ 1 2041
+ 5 2333
= 2480 8
refl 2479
law 2482
subst 2481 2041 2381 2469 2483
+ 280 8
+ 280 1
+ 5 2486
= 2485 2487
all 2488
spec 34 206 241
spec 2489 1 2490
spec 786 5 2491
subst 2478 2479 2443 2484 2492
= 2427 784
= 25 1897
spec 15 5 241
spec 2495 1 2496
refl 1949
law 2498
subst 2494 8 13 2497 2499
subst 2428 2475 2443 2493 2500
subst 2428 2443 2329 2474 2501
subst 2434 2041 93 2442 2502
subst 2428 94 17 2433 2503
mp 2425 2426 2504
intro 2505
mp 2424 241 2506
intro 2507
gen 2508
mp 97 241 2509
intro 2510
dne 2511
mp 2420 241 2512
intro 2513
gen 2514
mp 97 241 2515
intro 2516
dne 2517
intro 2518
intro 2519
gen 2520
gen 2521
gen 2522
mp 107 2416 2523
intro 2524
= 307 1
spec 87 0 241
= 397 1
add0 5
law 2529
subst 2528 5 1 241 2530
mp 2526 2527 2531
intro 2532
intro 2533
gen 2534
gen 2535
mp 92 2525 2536
intro 2537
spec 81 1 241
mp 3 2539 1379
intro 2540
gen 2541
mp 84 2538 2542
intro 2543
* 60 129
* 5 129
* 17 2546
= 2545 2547
imp 75 2548
all 2549
* 50 0
* 5 303
= 2551 2552
ind 75
* 60 0
= 2555 1
= 0 1
* 5 0
* 17 0
= 2559 61
= 1 2558
refl 303
law 2562
subst 2561 303 0 331 2563
refl 2558
law 2565
subst 2560 0 303 2564 2566
= 1 2559
mul0 5
law 2569
subst 2568 2558 0 2570 2566
subst 2557 2558 2552 2567 2571
mul0 50
law 2573
subst 2556 0 2552 2572 2574
mp 2553 2554 2575
* 93 17
* 2577 6
= 2578 1
+ 73 60
* 2577 5
+ 2581 2577
= 2582 1
+ 74 60
* 93 60
+ 2585 2577
= 2586 1
+ 50 5
* 17 2588
+ 60 17
* 93 2590
* 93 1
= 2591 2592
* 17 6
= 1 2594
mulS 5 1
law 2596
refl 2546
law 2598
subst 2595 2546 2588 2597 2599
refl 2589
law 2601
subst 2593 2588 2546 2600 2602
= 1 2591
+ 60 1
* 93 2605
+ 2585 2592
= 2606 2607
* 206 8
* 206 5
+ 2610 638
= 2609 2611
all 2612
spec 65 17 241
spec 2613 50 2614
spec 2608 5 2615
subst 2604 2589 2584 2616 2602
subst 2587 2589 2547 2603 2617
+ 1 2577
= 2582 2619
refl 2580
law 2621
subst 2620 73 74 241 2622
subst 2583 2584 2547 2618 2623
mulS 60 1
law 2625
subst 2579 2580 2547 2624 2626
intro 2627
gen 2628
mp 2550 2576 2629
gen 2630
gen 2631
mp 78 2544 2632
intro 2633
+ 93 17
* 2635 5
= 2636 1
* 1 18
* 5 2635
= 2639 1
+ 659 55
* 5 17
+ 566 2642
= 2643 1
+ 61 55
+ 633 2642
+ 633 1
= 2646 2647
spec 57 1 241
spec 56 5 2649
refl 2645
law 2651
subst 2648 55 50 2650 2652
+ 1 2642
= 2643 2654
spec 56 17 2649
refl 2641
law 2657
subst 2655 659 61 2656 2658
subst 2644 2645 68 2653 2659
* 5 94
+ 566 50
= 2661 2662
spec 65 1 241
spec 64 17 2664
spec 2663 5 2665
subst 2640 2641 68 2660 2666
* 2635 1
* 1 2635
= 2668 2669
spec 57 18 241
spec 2670 1 2671
subst 2637 2638 68 2667 2672
gen 2673
gen 2674
gen 2675
mp 72 2634 2676
intro 2677
+ 5 129
* 17 2679
* 17 129
+ 60 2681
= 2680 2682
imp 63 2683
all 2684
* 5 349
+ 50 2558
= 2686 2687
ind 63
* 17 307
= 2690 1
= 60 1
+ 50 0
+ 60 0
= 2694 2605
refl 2693
law 2696
subst 2695 0 2558 2571 2697
= 1 2694
add0 50
law 2700
subst 2699 2693 50 2701 2697
subst 2692 2693 2687 2698 2702
= 2690 61
refl 2686
law 2705
subst 2704 349 1 381 2706
subst 2691 50 2687 2703 2707
mp 2688 2689 2708
+ 17 6
* 93 2710
= 2711 1
* 17 9
* 93 214
= 2714 1
+ 59 17
* 93 18
+ 2717 93
= 2718 1
+ 62 17
+ 2577 633
+ 2721 93
= 2722 1
+ 61 17
+ 60 2724
+ 633 93
+ 2577 2726
+ 2577 1
= 2727 2728
* 93 6
= 1 2730
mulS 17 1
law 2732
refl 2681
law 2734
subst 2731 2681 2724 2733 2735
refl 2725
law 2737
subst 2729 2724 2681 2736 2738
+ 2721 1
+ 2577 2647
= 2740 2741
* 206 93
+ 2743 5
+ 2744 1
+ 2743 8
= 2745 2746
all 2747
spec 23 60 241
spec 2748 61 2749
spec 2742 17 2750
subst 2723 2725 2682 2739 2751
= 2718 1907
refl 2716
law 2754
subst 2753 59 62 241 2755
subst 2719 2720 2682 2752 2756
mulS 17 8
law 2758
subst 2715 2716 2682 2757 2759
= 2711 2592
addS 5 1
law 2762
refl 2680
law 2764
subst 2761 2679 9 2763 2765
subst 2712 2713 2682 2760 2766
intro 2767
gen 2768
mp 2685 2709 2769
gen 2770
gen 2771
mp 66 2678 2772
intro 2773
* 129 5
= 2546 2775
imp 56 2776
all 2777
= 303 42
ind 56
= 2558 1
* 0 5
= 1 2782
refl 42
law 2784
subst 2783 42 0 1350 2785
subst 2781 0 42 2786 331
mp 2779 2780 2787
= 2594 1
= 2590 1
+ 55 5
* 6 17
= 1 2792
spec 53 1 241
spec 52 5 2794
refl 2775
law 2796
subst 2793 2775 2791 2795 2797
= 2590 1897
refl 2588
law 2800
subst 2799 50 55 241 2801
subst 2790 2791 2775 2798 2802
subst 2789 2588 2775 2803 2597
intro 2804
gen 2805
mp 2778 2788 2806
gen 2807
mp 58 2774 2808
intro 2809
* 6 129
+ 2546 129
= 2811 2812
imp 52 2813
all 2814
* 129 0
+ 303 0
= 2816 2817
ind 52
* 6 0
= 2820 1
+ 2558 0
= 1 2822
add0 303
law 2824
refl 2817
law 2826
subst 2823 2817 303 2825 2827
subst 2557 303 2817 2828 2564
mul0 129
law 2830
subst 2821 0 2817 2829 2831
mp 2818 2819 2832
* 118 6
= 2834 1
+ 49 6
* 118 5
+ 2837 118
= 2838 1
+ 51 6
+ 60 5
+ 2841 118
= 2842 1
+ 51 5
s 2844
+ 2841 17
s 2846
= 2847 1
+ 2588 1
s 2849
+ 2590 5
s 2851
= 2852 1
+ 2588 129
+ 2590 6
+ 1 6
= 2855 2856
refl 2854
law 2858
subst 2857 2588 2546 2600 2859
= 1 2855
addS 2588 1
law 2862
subst 2861 2854 2850 2863 2859
subst 2853 2854 2812 2860 2864
= 2847 129
+ 2841 1
+ 2605 5
= 2867 2868
+ 2577 5
+ 2870 1
+ 2728 5
= 2871 2872
all 2873
spec 29 50 241
spec 2874 1 2875
spec 2869 5 2876
refl 2845
law 2878
subst 2866 2844 2849 2877 2879
subst 2848 2850 2812 2865 2880
addS 51 5
law 2882
subst 2843 2845 2812 2881 2883
+ 1 118
= 2838 2885
refl 2836
law 2887
subst 2886 49 51 241 2888
subst 2839 2840 2812 2884 2889
mulS 6 1
law 2891
subst 2835 2836 2812 2890 2892
intro 2893
gen 2894
mp 2815 2833 2895
gen 2896
mp 54 2810 2897
intro 2898
* 45 129
= 2900 129
imp 47 2901
all 2902
* 45 0
= 2904 0
ind 47
mul0 45
law 2907
mp 2905 2906 2908
* 45 6
= 2910 1
+ 46 45
* 45 5
+ 2913 45
= 2914 1
+ 46 0
s 2916
+ 2913 0
s 2918
= 2919 1
s 46
s 2913
= 2922 129
refl 2921
law 2924
subst 2923 46 1 241 2925
= 2919 129
add0 46
law 2928
refl 2917
law 2930
subst 2927 2916 46 2929 2931
subst 2920 2921 129 2926 2932
addS 46 0
law 2934
subst 2915 2917 129 2933 2935
mulS 45 1
law 2937
subst 2911 2912 129 2936 2938
intro 2939
gen 2940
mp 2903 2909 2941
mp 48 2899 2942
intro 2943
* 0 129
= 2945 0
imp 43 2946
all 2947
* 0 0
= 2949 0
ind 43
mul0 0
law 2952
mp 2950 2951 2953
* 0 6
= 2955 1
+ 42 0
+ 2782 0
= 2958 1
add0 42
law 2960
subst 2959 42 0 241 2961
mulS 0 1
law 2963
subst 2956 2957 0 2962 2964
intro 2965
gen 2966
mp 2948 2954 2967
mp 44 2944 2968
intro 2969
= 1887 2679
imp 2971 37
imp 38 2972
all 2973
= 307 349
imp 2975 85
ind 38
subst 2528 349 1 381 241
= 1 397
refl 307
law 2980
subst 2979 307 5 2530 2981
subst 2001 307 1 2978 2982
intro 2983
mp 2976 2977 2984
= 1859 9
inj 25 8
law 2987
subst 1896 2679 9 2763 241
= 1 1895
addS 17 1
law 2991
subst 2990 1887 1859 2992 1959
subst 2262 1887 9 2989 2993
mp 2986 2988 2994
mp 36 241 2995
intro 2996
intro 2997
gen 2998
mp 2974 2985 2999
gen 3000
gen 3001
mp 41 2970 3002
intro 3003
+ 93 18
= 3005 1
+ 2635 5
= 3007 1
+ 2476 1
+ 17 93
+ 3010 1
+ 17 94
= 3011 3012
spec 2367 17 2368
spec 3013 1 3014
= 3007 13
spec 1908 5 1909
refl 19
law 3018
subst 3016 18 2476 3017 3019
subst 3008 3009 31 3015 3020
= 1 3007
+ 2635 1
+ 93 25
= 3023 3024
= 2329 1949
all 3026
spec 23 17 241
spec 3027 5 3028
spec 3025 1 3029
subst 3022 19 20 3030 3019
subst 3006 19 31 3021 3031
gen 3032
gen 3033
gen 3034
mp 35 3004 3035
intro 3036
+ 17 13
+ 108 17
= 1 3039
spec 3027 1 3028
spec 2366 5 3041
refl 26
law 3043
subst 3040 26 3038 3042 3044
= 3005 94
refl 20
law 3047
subst 3046 8 13 2497 3048
subst 3006 3038 26 3045 3049
subst 3008 20 26 3050 3030
gen 3051
gen 3052
gen 3053
mp 30 3037 3054
intro 3055
+ 18 129
+ 17 2679
= 3057 3058
imp 21 3059
all 3060
+ 8 0
+ 5 349
= 3062 3063
ind 21
+ 18 0
= 3066 1
= 18 25
refl 8
law 3069
subst 3068 1 349 384 3070
add0 8
law 3072
subst 3067 8 3063 3071 3073
mp 3064 3065 3074
+ 2635 6
= 3076 1
s 19
s 3007
= 3079 1
s 20
s 3005
= 3082 1
+ 17 9
+ 93 214
= 3085 94
= 1 2710
refl 2679
law 3088
subst 3087 2679 9 2763 3089
refl 3084
law 3091
subst 3086 9 2679 3090 3092
= 1 3085
addS 17 8
law 3095
subst 3094 3084 3081 3096 3092
subst 3083 3084 3058 3093 3097
= 3079 129
refl 3078
law 3100
subst 3099 19 20 241 3101
subst 3080 3081 3058 3098 3102
addS 18 1
law 3104
subst 3077 3078 3058 3103 3105
intro 3106
gen 3107
mp 3061 3075 3108
gen 3109
gen 3110
mp 24 3056 3111
intro 3112
+ 129 5
= 2679 3114
imp 14 3115
all 3116
= 349 2
ind 14
subst 2526 1 2 1382 381
mp 3118 3119 3120
= 2710 1
= 214 1
s 13
+ 6 17
= 1 3125
spec 11 1 241
spec 10 5 3127
refl 3114
law 3129
subst 3126 3114 3124 3128 3130
= 214 129
refl 9
law 3133
subst 3132 8 13 241 3134
subst 3123 3124 3114 3131 3135
subst 3122 9 3114 3136 2763
intro 3137
gen 3138
mp 3117 3121 3139
gen 3140
mp 16 3113 3141
intro 3142
+ 6 129
s 2679
= 3144 3145
imp 10 3146
all 3147
+ 129 0
= 3149 426
ind 10
+ 6 0
= 3152 1
subst 2218 1 349 384 455
add0 129
law 3155
subst 3153 129 426 3154 3156
mp 3150 3151 3157
+ 118 6
= 3159 1
s 7
+ 118 5
s 3162
= 3163 1
s 9
s 214
= 3166 129
refl 3165
law 3168
subst 3167 9 2679 3090 3169
= 3163 129
refl 3161
law 3172
subst 3171 7 9 241 3173
subst 3164 3165 3145 3170 3174
addS 6 1
law 3176
subst 3160 3161 3145 3175 3177
intro 3178
gen 3179
mp 3148 3158 3180
gen 3181
mp 12 3143 3182
intro 3183
+ 0 129
= 3185 129
imp 3 3186
all 3187
+ 0 0
= 3189 0
ind 3
add0 0
law 3192
mp 3190 3191 3193
+ 0 6
= 3195 1
subst 1427 2 1 241 1429
addS 0 1
law 3198
subst 3196 1418 129 3197 3199
intro 3200
gen 3201
mp 3188 3194 3202
mp 4 3184 3203"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (n1 * n1)) + n3) = ((n0 * (n2 * n2)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (n0 * (n2 * n2))) + n3) = ((n1 * n1) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → False)) → False) → ((((n1 * n1) = (n0 * (n2 * n2))) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((n3 * n4) = 0) → ((((((n1 * n1) + n4) = ((n0 * (n2 * n2)) + n3)) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n3 + n4)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (n3 + n4)) + n5) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (n1 * n1)) + n3) = ((n0 * (n2 * n2)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))) → ((∃ n3 : Nat, (((Nat.succ (n0 * (n2 * n2))) + n3) = ((n1 * n1) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))) → ((((n1 * n1) = (n0 * (n2 * n2))) → False) → (∃ n3 : Nat, (∃ n4 : Nat, (((n3 * n4) = 0) ∧ ((((n1 * n1) + n4) = ((n0 * (n2 * n2)) + n3)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n3 + n4))) ∧ (∃ n5 : Nat, (((Nat.succ (n3 + n4)) + n5) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))))))))))) :=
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
