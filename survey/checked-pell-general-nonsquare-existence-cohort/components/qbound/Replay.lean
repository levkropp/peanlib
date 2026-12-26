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
  peanis_table% "v n1
v n0
* 0 1
z
= 2 3
= 0 3
bot
imp 5 6
= 1 3
imp 7 8
imp 4 9
all 10
all 11
s 3
+ 13 1
v n6
v n5
+ 15 16
= 14 17
imp 18 6
all 19
imp 20 6
v n3
* 3 0
v n4
+ 16 24
* 25 1
+ 23 26
+ 22 27
v n2
* 25 0
* 3 1
+ 30 31
+ 29 32
= 28 33
+ 29 0
+ 35 1
+ 24 22
= 36 37
imp 38 6
all 39
imp 40 6
imp 34 41
imp 4 42
imp 21 43
all 44
all 45
all 46
all 47
all 48
all 49
imp 12 50"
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
* 96 17
+ 102 1
* 81 5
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
= 44 0
= 5 0
imp 116 68
= 1 0
imp 117 118
imp 115 119
all 120
all 121
imp 122 122
v n5
+ 124 96
* 125 1
+ 81 126
* 125 5
+ 17 128
= 127 129
+ 96 81
= 19 131
imp 132 68
all 133
imp 134 68
hyp
= 97 131
imp 137 68
all 138
imp 139 68
= 19 96
imp 141 68
all 142
imp 143 68
+ 81 17
+ 145 1
= 146 124
imp 147 68
all 148
imp 149 68
+ 124 1
= 151 5
imp 152 68
all 153
imp 154 68
= 146 5
imp 156 68
all 157
imp 158 68
imp 155 159
imp 150 160
+ 131 1
= 162 17
imp 163 68
all 164
imp 165 68
= 162 5
imp 167 68
all 168
imp 169 68
imp 77 170
imp 166 171
all 172
spec 94 8 136
spec 173 81 174
spec 161 145 175
= 25 96
imp 177 68
all 178
imp 179 68
= 19 17
imp 181 68
all 182
imp 183 68
= 146 81
imp 185 68
all 186
imp 187 68
imp 90 159
imp 188 189
spec 173 5 174
spec 190 81 191
= 18 1
imp 193 159
spec 79 8 136
spec 194 5 195
= 25 17
= 1 5
= 55 0
= 17 0
imp 200 68
imp 201 118
imp 199 202
mp 122 136 136
spec 121 5 204
spec 203 1 205
mp 115 206 136
mp 117 207 136
refl 1
law 209
subst 198 1 0 208 210
add0 5
law 212
subst 197 0 1 211 213
mp 67 196 214
mp 184 192 215
= 97 96
imp 217 68
all 218
imp 219 68
= 82 124
imp 221 68
all 222
imp 223 68
imp 155 90
imp 224 225
= 97 17
imp 227 68
all 228
imp 229 68
= 97 5
imp 231 68
all 232
imp 233 68
imp 77 234
imp 230 235
all 236
spec 94 5 136
spec 237 81 238
spec 226 81 239
v n6
+ 241 124
* 242 17
+ 243 1
= 244 96
imp 245 68
all 246
imp 247 68
= 25 243
imp 249 68
all 250
imp 251 68
v n7
+ 253 241
* 254 81
= 82 255
imp 256 68
all 257
imp 258 68
+ 255 1
= 260 5
imp 261 68
all 262
imp 263 68
imp 264 90
imp 259 265
spec 237 128 238
spec 266 81 267
* 39 17
+ 269 1
= 270 243
imp 271 68
all 272
imp 273 68
= 25 269
imp 275 68
all 276
imp 277 68
* 39 81
= 82 279
imp 280 68
all 281
imp 282 68
+ 279 1
= 284 5
imp 285 68
all 286
imp 287 68
imp 288 90
imp 283 289
* 39 5
spec 237 291 238
spec 290 128 292
= 5 291
= 17 1
imp 295 90
spec 79 5 136
spec 296 291 297
= 1 269
spec 41 5 136
refl 291
law 301
subst 299 291 5 300 302
mp 294 298 303
mp 278 293 304
= 244 243
imp 306 68
all 307
imp 308 68
= 284 255
imp 310 68
all 311
imp 312 68
imp 264 288
imp 313 314
* 39 96
+ 316 1
= 317 17
imp 318 68
all 319
imp 320 68
= 317 5
imp 322 68
all 323
imp 324 68
imp 77 325
imp 321 326
all 327
spec 94 291 136
spec 328 128 329
spec 315 128 330
imp 197 68
all 332
imp 333 68
+ 39 1
= 335 242
imp 336 68
all 337
imp 338 68
= 335 254
imp 340 68
all 341
imp 342 68
* 254 5
= 284 344
imp 345 68
all 346
imp 347 68
imp 90 348
imp 343 349
v n8
+ 351 253
= 335 352
imp 353 68
all 354
imp 355 68
* 352 5
= 270 357
imp 358 68
all 359
imp 360 68
imp 77 361
imp 356 362
all 363
= 335 81
imp 365 68
all 366
imp 367 68
= 270 104
imp 369 68
all 370
imp 371 68
imp 77 372
imp 368 373
all 374
all 375
spec 113 39 136
spec 376 125 377
spec 364 5 378
spec 350 5 379
mp 339 380 136
spec 71 5 136
mp 334 381 382
mp 274 331 383
= 128 128
= 243 1
imp 386 264
spec 79 128 136
spec 387 128 388
refl 128
law 390
mp 385 389 391
mp 309 384 392
mp 274 305 393
mp 252 268 394
= 260 255
imp 396 68
all 397
imp 398 68
imp 264 264
imp 399 400
* 352 96
+ 402 1
= 403 17
imp 404 68
all 405
imp 406 68
= 403 5
imp 408 68
all 409
imp 410 68
imp 77 411
imp 407 412
all 413
spec 94 128 136
spec 414 128 415
spec 401 81 416
mp 309 417 392
+ 81 243
+ 419 1
= 420 96
imp 421 68
all 422
imp 423 68
= 244 419
imp 425 68
all 426
imp 427 68
+ 96 255
= 260 429
imp 430 68
all 431
imp 432 68
+ 429 1
= 434 5
imp 435 68
all 436
imp 437 68
imp 438 264
imp 433 439
spec 414 129 415
spec 440 81 441
+ 128 17
= 443 129
spec 426 17 136
+ 243 81
= 446 1
* 5 96
* 5 124
+ 449 17
+ 448 450
= 1 419
= 419 1
+ 448 449
+ 17 454
* 17 124
* 17 241
+ 456 457
+ 81 458
= 459 1
+ 17 449
+ 448 461
+ 81 457
+ 456 463
+ 456 1
= 464 465
+ 1 81
= 82 467
spec 15 17 136
spec 468 449 469
refl 462
law 471
subst 466 461 450 470 472
+ 81 465
+ 456 82
= 474 475
+ 96 8
+ 5 97
= 477 478
all 479
spec 34 17 136
spec 480 448 481
spec 476 449 482
subst 460 462 451 473 483
= 419 82
+ 96 124
* 486 5
+ 124 241
* 488 17
= 489 1
* 96 5
* 124 5
+ 491 492
* 124 17
* 241 17
+ 494 495
= 496 1
+ 448 492
+ 456 495
= 499 465
* 241 1
* 1 241
= 501 502
spec 51 124 136
spec 503 5 504
refl 498
law 506
subst 500 492 449 505 507
+ 1 495
= 496 509
* 124 1
* 1 124
= 511 512
spec 51 96 136
spec 513 5 514
refl 493
law 516
subst 510 491 448 515 517
subst 497 498 454 508 518
* 488 1
+ 511 501
= 520 521
+ 241 5
* 523 1
+ 501 44
= 524 525
all 526
spec 65 96 136
spec 527 124 528
spec 522 5 529
subst 490 493 454 519 530
* 1 17
= 243 532
+ 241 1
+ 1 241
= 534 535
spec 15 124 136
spec 536 96 537
subst 533 125 486 538 391
subst 386 487 454 531 539
refl 129
law 541
subst 485 128 454 540 542
subst 453 455 451 484 543
subst 452 129 451 544 542
+ 454 17
+ 458 1
+ 457 1
+ 456 548
= 547 549
* 81 241
+ 551 5
+ 552 1
+ 551 8
= 553 554
all 555
spec 23 448 136
spec 556 449 557
spec 550 17 558
= 446 467
refl 443
law 561
subst 560 128 454 540 562
subst 447 546 451 559 563
subst 447 451 129 545 564
mp 444 445 565
intro 566
mp 428 442 567
= 129 81
imp 453 438
spec 79 129 136
spec 570 81 571
* 242 1
+ 96 573
= 574 96
* 242 0
+ 96 576
= 577 1
+ 81 0
add0 81
law 580
= 577 97
* 125 0
= 576 1
* 486 0
mul0 486
law 586
* 1 0
= 576 588
refl 583
law 590
subst 589 125 486 538 591
subst 584 585 0 587 592
+ 81 583
refl 594
law 595
subst 582 583 0 593 596
subst 578 579 81 581 597
subst 575 0 1 211 598
* 242 5
+ 96 600
= 1 601
refl 127
law 603
subst 602 127 129 136 604
subst 453 127 81 599 605
subst 453 129 81 606 542
mp 569 572 607
mp 424 568 608
mp 248 418 609
mp 248 395 610
mp 180 240 611
= 81 81
= 96 1
imp 614 155
spec 79 81 136
spec 615 81 616
refl 81
law 618
mp 613 617 619
mp 220 612 620
mp 180 216 621
mp 144 176 622
= 145 145
spec 138 17 136
refl 145
law 626
mp 624 625 627
intro 628
mp 140 623 629
mp 135 136 630
intro 631
= 82 131
imp 633 68
all 634
imp 635 68
= 19 81
imp 637 68
all 638
imp 639 68
= 146 96
imp 641 68
all 642
imp 643 68
imp 234 159
imp 644 645
spec 173 17 174
spec 646 145 647
= 8 81
imp 649 68
all 650
imp 651 68
= 19 5
imp 653 68
all 654
imp 655 68
= 146 17
imp 657 68
all 658
imp 659 68
imp 77 159
imp 660 661
spec 173 1 174
spec 662 17 663
= 8 1
spec 194 1 195
= 13 5
= 1 17
refl 5
law 669
subst 668 5 0 136 670
spec 3 1 136
subst 667 0 5 671 672
mp 665 666 673
mp 656 664 674
= 82 81
imp 676 68
all 677
imp 678 68
imp 234 77
imp 180 680
spec 94 1 136
spec 93 17 682
spec 681 17 683
+ 600 1
= 685 81
imp 686 68
all 687
imp 688 68
= 8 600
imp 690 68
all 691
imp 692 68
* 254 17
= 25 694
imp 695 68
all 696
imp 697 68
+ 694 1
= 699 5
imp 700 68
all 701
imp 702 68
imp 703 77
imp 698 704
spec 93 126 682
spec 705 17 706
+ 291 1
= 708 600
imp 709 68
all 710
imp 711 68
= 8 291
imp 713 68
all 714
imp 715 68
= 270 5
imp 717 68
all 718
imp 719 68
imp 720 77
imp 278 721
spec 93 40 682
spec 722 126 723
= 1 40
spec 79 1 136
spec 78 40 726
= 1 291
spec 41 1 136
refl 40
law 730
subst 728 40 1 729 731
mp 725 727 732
mp 716 724 733
= 685 600
imp 735 68
all 736
imp 737 68
= 270 694
imp 739 68
all 740
imp 741 68
imp 703 720
imp 742 743
= 284 17
imp 745 68
all 746
imp 747 68
imp 77 288
imp 748 749
all 750
spec 94 40 136
spec 751 126 752
spec 744 126 753
= 270 344
imp 755 68
all 756
imp 757 68
imp 77 758
imp 343 759
spec 364 1 378
spec 760 1 761
mp 339 762 136
spec 71 1 136
mp 71 763 764
mp 712 754 765
= 126 126
= 600 1
imp 768 703
spec 79 126 136
spec 769 126 770
refl 126
law 772
mp 767 771 773
mp 738 766 774
mp 712 734 775
mp 693 707 776
= 699 694
imp 778 68
all 779
imp 780 68
imp 703 703
imp 781 782
* 352 81
+ 784 1
= 785 17
imp 786 68
all 787
imp 788 68
= 785 5
imp 790 68
all 791
imp 792 68
imp 77 793
imp 789 794
all 795
spec 94 126 136
spec 796 126 797
spec 783 17 798
mp 738 799 774
+ 601 1
= 801 81
imp 802 68
all 803
imp 804 68
= 685 601
imp 806 68
all 807
imp 808 68
+ 124 694
= 699 810
imp 811 68
all 812
imp 813 68
+ 810 1
= 815 5
imp 816 68
all 817
imp 818 68
imp 819 703
imp 814 820
spec 796 127 797
spec 821 17 822
+ 126 81
= 824 127
spec 807 81 136
+ 600 96
= 827 1
* 1 96
+ 512 81
+ 829 830
= 601 1
+ 829 512
+ 81 833
* 5 241
+ 449 835
+ 96 836
= 837 1
+ 81 512
+ 829 839
+ 96 835
+ 449 841
+ 449 1
= 842 843
+ 1 96
= 97 845
spec 15 81 136
spec 846 512 847
refl 840
law 849
subst 844 839 830 848 850
+ 96 843
+ 449 97
= 852 853
+ 124 8
+ 5 151
= 855 856
all 857
spec 34 81 136
spec 858 829 859
spec 854 512 860
subst 838 840 831 851 861
= 601 97
* 486 1
* 488 5
= 865 1
* 96 1
+ 867 511
* 241 5
+ 492 869
= 870 1
+ 829 511
+ 449 869
= 873 843
spec 503 1 504
refl 872
law 876
subst 874 511 512 875 877
+ 1 869
= 870 879
spec 513 1 514
refl 868
law 882
subst 880 867 829 881 883
subst 871 872 833 878 884
spec 522 1 529
subst 866 868 833 885 886
= 600 49
subst 888 125 486 538 773
subst 768 864 833 887 889
subst 863 126 833 890 604
subst 832 834 831 862 891
subst 602 127 831 892 604
+ 833 81
+ 836 1
+ 835 1
+ 449 896
= 895 897
+ 457 5
+ 899 1
+ 457 8
= 900 901
all 902
spec 23 829 136
spec 903 512 904
spec 898 81 905
= 827 845
refl 824
law 908
subst 907 126 833 890 909
subst 828 894 831 906 910
subst 828 831 127 893 911
mp 825 826 912
intro 913
mp 809 823 914
= 127 17
imp 832 819
spec 79 127 136
spec 917 17 918
+ 81 573
= 920 81
+ 81 576
= 922 1
+ 17 0
add0 17
law 925
= 922 82
+ 17 583
refl 928
law 929
subst 927 583 0 593 930
subst 923 924 17 926 931
subst 921 0 5 671 932
subst 832 129 17 933 136
mp 916 919 934
mp 805 915 935
mp 689 800 936
mp 689 777 937
mp 652 684 938
= 17 17
= 81 1
imp 941 234
spec 79 17 136
spec 942 17 943
refl 17
law 945
mp 940 944 946
mp 679 939 947
mp 652 675 948
mp 640 648 949
+ 17 81
= 951 145
spec 634 81 136
= 1 131
spec 846 17 847
subst 954 145 951 955 627
mp 952 953 956
intro 957
mp 636 950 958
mp 135 136 959
intro 960
mp 117 632 961
intro 962
dne 963
intro 964
* 0 5
+ 966 126
+ 81 967
* 0 17
+ 969 600
+ 96 970
= 971 1
+ 128 36
+ 17 973
+ 243 966
+ 81 975
= 976 1
= 976 82
= 975 1
+ 454 0
add0 454
law 981
+ 454 36
+ 458 966
= 984 547
spec 37 1 136
refl 983
law 987
subst 985 36 0 986 988
+ 1 966
= 975 990
refl 973
law 992
subst 991 128 454 540 993
subst 979 983 980 989 994
subst 979 980 454 982 995
refl 974
law 997
subst 978 973 454 996 998
subst 977 455 451 484 999
subst 977 451 129 545 1000
subst 972 974 129 1001 136
= 1 971
= 971 97
= 970 1
+ 0 833
spec 3 833 136
+ 0 126
+ 0 600
= 1009 2
refl 1008
law 1011
subst 1010 126 833 890 1012
+ 1 600
= 970 1014
spec 37 5 136
refl 967
law 1017
subst 1015 966 0 1016 1018
subst 1005 1008 1006 1013 1019
subst 1005 1006 833 1007 1020
refl 968
law 1022
subst 1004 967 833 1021 1023
subst 972 834 831 862 1024
subst 1003 968 831 1025 1023
subst 832 831 968 1026 892
subst 832 968 129 1002 1027
mp 130 965 1028
intro 1029
intro 1030
intro 1031
gen 1032
gen 1033
gen 1034
gen 1035
gen 1036
gen 1037
intro 1038
intro 1039
intro 136
mp 123 1040 1041
intro 1042
* 124 81
+ 1044 1
= 1045 102
imp 1046 68
all 1047
imp 1048 68
* 241 96
+ 1050 1
= 1051 1044
imp 1052 68
all 1053
imp 1054 68
* 5 81
+ 1056 867
+ 1044 1057
= 1058 102
spec 1053 1057 136
* 17 96
+ 1061 49
+ 1050 1062
* 1 81
= 1063 1064
+ 124 5
= 1 124
+ 241 17
= 1 1068
refl 1066
law 1070
subst 1069 1066 96 136 1071
refl 96
law 1073
subst 1067 96 1066 1072 1074
* 1068 5
+ 1061 1076
+ 1050 1077
* 1068 1
= 1078 1079
= 1 81
+ 96 5
= 1 1082
refl 82
law 1084
subst 1083 82 17 136 1085
subst 1081 17 82 1086 946
= 1078 1
* 81 124
+ 1056 1089
+ 512 1090
+ 49 1091
* 1066 82
* 1068 1082
= 1 1094
= 1094 1
+ 5 124
* 1097 467
+ 17 241
+ 5 96
* 1099 1100
= 1101 1
+ 49 1056
+ 512 1089
+ 1103 1104
* 5 17
+ 1106 1061
* 96 241
+ 835 1108
+ 1107 1109
= 1110 1
+ 1056 1104
+ 49 1112
+ 1061 1109
+ 1106 1114
+ 1106 1
= 1115 1116
+ 1061 896
+ 1061 1
+ 835 1119
= 1118 1120
+ 1089 8
+ 1089 1
+ 5 1123
= 1122 1124
all 1125
spec 34 1056 136
spec 1126 512 1127
spec 1121 1089 1128
refl 1113
law 1130
subst 1117 1112 1091 1129 1131
+ 1107 1
+ 1106 1119
= 1133 1134
* 17 81
+ 1136 5
+ 1137 1
+ 1136 8
= 1138 1139
all 1140
spec 23 49 136
spec 1141 1056 1142
spec 1135 1104 1143
subst 1111 1113 1092 1132 1144
* 5 467
* 124 467
+ 1146 1147
* 17 1100
* 241 1100
+ 1149 1150
= 1151 1
+ 1103 1147
+ 1107 1150
= 1154 1133
= 1150 1
+ 511 1044
+ 869 1050
= 1158 1
+ 512 1044
+ 835 1050
= 1161 896
spec 503 81 504
refl 1160
law 1164
subst 1162 1044 1089 1163 1165
+ 1 1050
= 1158 1167
refl 1157
law 1169
subst 1168 511 512 875 1170
subst 1159 1160 1104 1166 1171
* 241 8
+ 869 501
= 1173 1174
* 253 8
* 253 5
* 253 1
+ 1177 1178
= 1176 1179
all 1180
spec 59 124 136
spec 1181 1 1182
spec 1175 81 1183
subst 1156 1157 1104 1172 1184
refl 1153
law 1186
subst 1155 1147 1104 1185 1187
+ 1 1150
= 1151 1189
= 1149 1
+ 44 1056
+ 54 1061
+ 1 1061
= 1193 1194
= 55 532
spec 51 5 136
spec 1196 1 1197
refl 1192
law 1199
subst 1195 44 49 1198 1200
* 81 8
* 81 1
+ 104 1203
= 1202 1204
all 1205
spec 59 5 136
spec 1206 1 1207
spec 57 81 1208
subst 1191 1192 1103 1201 1209
refl 1148
law 1211
subst 1190 1146 1103 1210 1212
subst 1152 1153 1105 1188 1213
* 1099 1
+ 55 501
= 1215 1216
+ 81 5
* 1218 1
+ 1203 44
= 1219 1220
all 1221
spec 65 5 136
spec 1222 124 1223
spec 1217 467 1224
subst 1102 1148 1105 1214 1225
subst 1102 1105 1092 1145 1226
* 1097 82
* 1099 1082
= 1229 1215
spec 846 1 847
refl 1228
law 1232
subst 1230 82 467 1231 1233
* 1 1082
= 1094 1235
spec 536 5 537
refl 1093
law 1238
subst 1236 1066 1097 1237 1239
subst 1096 1228 1098 1234 1240
subst 1096 1098 1092 1227 1241
subst 1095 1093 1092 1242 1239
+ 512 1056
+ 49 1244
+ 1089 1245
+ 835 1061
+ 1106 1247
+ 1108 1248
= 1249 1
+ 1089 1244
+ 49 1251
+ 1108 1247
+ 1106 1253
= 1254 1116
= 1253 1
+ 1089 1056
+ 512 1257
+ 1108 1061
+ 835 1259
= 1260 896
+ 1108 1
+ 1 1108
= 1262 1263
spec 15 1089 136
spec 1264 1056 1265
refl 1258
law 1267
subst 1261 1257 1090 1266 1268
+ 1108 896
+ 835 1262
= 1270 1271
* 124 253
+ 1273 8
+ 1273 1
+ 5 1275
= 1274 1276
all 1277
spec 34 1089 136
spec 1278 512 1279
spec 1272 1056 1280
subst 1256 1258 1091 1269 1281
refl 1252
law 1283
subst 1255 1251 1091 1282 1284
+ 1108 1116
+ 1106 1262
= 1286 1287
spec 1278 49 1279
spec 1288 1244 1289
subst 1250 1252 1092 1285 1290
* 1066 1
+ 1056 1292
+ 1089 1293
+ 1108 1077
= 1295 1262
= 1077 1
+ 49 512
+ 1056 1298
+ 1106 835
+ 1061 1300
= 1301 1
+ 1056 512
+ 49 1303
+ 1061 835
+ 1106 1305
= 1306 1116
= 1119 1194
spec 15 1056 136
spec 1308 512 1309
refl 1304
law 1311
subst 1307 1303 1244 1310 1312
+ 1061 1116
= 1314 1134
spec 1126 49 1127
spec 1315 512 1316
subst 1302 1304 1245 1313 1317
= 1077 1119
= 1076 1
* 1097 1
* 1099 5
= 1322 1
+ 44 511
+ 54 869
= 1325 1
+ 49 511
+ 1106 869
= 1328 1116
refl 1327
law 1330
subst 1329 511 512 875 1331
= 1325 879
refl 1324
law 1334
subst 1333 44 49 1198 1335
subst 1326 1327 1298 1332 1336
spec 1217 1 1224
subst 1323 1324 1298 1337 1338
= 1076 49
refl 1292
law 1341
subst 1340 1066 1097 1237 1342
subst 1320 1321 1298 1339 1343
refl 1293
law 1345
subst 1319 1292 1298 1344 1346
subst 1297 1299 1245 1318 1347
refl 1294
law 1349
subst 1296 1293 1245 1348 1350
+ 1 1077
= 1078 1352
+ 1044 1293
refl 1354
law 1355
subst 1353 1044 1089 1163 1356
subst 1088 1294 1246 1351 1357
subst 1088 1246 1092 1291 1358
subst 1088 1092 1093 1243 1359
subst 1080 82 17 1087 1360
subst 1065 1066 96 1075 1361
mp 1059 1060 1362
intro 1363
mp 1055 136 1364
intro 1365
gen 1366
mp 85 136 1367
intro 1368
dne 1369
mp 1049 136 1370
intro 1371
gen 1372
mp 100 136 1373
intro 1374
dne 1375
intro 1376
intro 1377
gen 1378
gen 1379
gen 1380
gen 1381
mp 114 1043 1382
intro 1383
= 151 81
imp 1385 68
all 1386
imp 1387 68
= 477 17
spec 1386 8 136
+ 124 18
= 1391 1
= 1391 13
= 1 96
+ 124 17
= 1 1395
refl 1082
law 1397
subst 1396 1082 81 136 1398
subst 1394 81 1082 1399 619
+ 1 1100
+ 1082 1
+ 1395 5
= 1 1403
= 1403 1
+ 1100 1
+ 17 124
+ 1407 5
= 1408 1
+ 5 845
+ 81 8
+ 5 82
= 1411 1412
all 1413
spec 34 5 136
spec 1414 1 1415
spec 32 96 1416
+ 17 1066
= 1418 25
+ 1 124
= 151 1420
spec 15 96 136
spec 1421 1 1422
refl 478
law 1424
subst 1419 97 845 1423 1425
+ 1407 1
+ 17 151
= 1427 1428
+ 1218 1
= 1430 1411
all 1431
spec 23 5 136
spec 1432 96 1433
spec 1429 1 1434
subst 1409 478 1410 1426 1435
subst 1409 1410 1401 1417 1436
= 1403 13
spec 1421 5 1422
refl 1402
law 1440
subst 1438 1082 1100 1439 1441
subst 1405 1406 1401 1437 1442
subst 1404 1402 1401 1443 1441
+ 96 13
+ 5 17
+ 124 1446
= 1447 1
+ 1 1082
+ 5 1395
= 1450 8
refl 1449
law 1452
subst 1451 1082 1100 1439 1453
+ 241 8
+ 5 534
= 1455 1456
all 1457
spec 34 96 136
spec 1458 1 1459
spec 857 5 1460
subst 1448 1449 1401 1454 1461
= 1391 151
+ 1 17
= 25 1464
spec 15 5 136
spec 1465 1 1466
refl 477
law 1468
subst 1463 8 13 1467 1469
subst 1392 1445 1401 1462 1470
subst 1392 1401 1402 1444 1471
subst 1393 1082 81 1400 1472
subst 1392 82 17 1087 1473
mp 1389 1390 1474
intro 1475
mp 1388 136 1476
intro 1477
gen 1478
mp 85 136 1479
intro 1480
dne 1481
mp 230 136 1482
intro 1483
gen 1484
mp 85 136 1485
intro 1486
dne 1487
intro 1488
intro 1489
gen 1490
gen 1491
gen 1492
mp 95 1384 1493
intro 1494
+ 5 0
= 1496 1
spec 75 0 136
= 924 1
subst 1499 5 1 136 213
mp 1497 1498 1500
intro 1501
intro 1502
gen 1503
gen 1504
mp 80 1495 1505
intro 1506
+ 1 0
= 1508 1
spec 69 0 136
add0 1
law 1511
mp 1509 1510 1512
intro 1513
gen 1514
mp 72 1507 1515
intro 1516
* 145 5
= 1518 1
* 1 18
* 5 145
= 1521 1
+ 532 49
+ 1056 1106
= 1524 1
+ 55 49
+ 104 1106
+ 104 1
= 1527 1528
spec 51 1 136
spec 50 5 1530
refl 1526
law 1532
subst 1529 49 44 1531 1533
+ 1 1106
= 1524 1535
spec 50 17 1530
refl 1523
law 1538
subst 1536 532 55 1537 1539
subst 1525 1526 62 1534 1540
* 5 82
+ 1056 44
= 1542 1543
spec 59 1 136
spec 58 17 1545
spec 1544 5 1546
subst 1522 1523 62 1541 1547
* 145 1
* 1 145
= 1549 1550
spec 51 18 136
spec 1551 1 1552
subst 1519 1520 62 1548 1553
gen 1554
gen 1555
gen 1556
mp 66 1517 1557
intro 1558
s 1
+ 5 1560
* 17 1561
* 17 1560
+ 54 1563
= 1562 1564
imp 57 1565
all 1566
* 5 1508
* 5 0
+ 44 1569
= 1568 1570
ind 57
* 17 1496
= 1573 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 1577 1578
* 17 0
= 1 1580
mul0 5
law 1582
refl 1569
law 1584
subst 1581 1569 0 1583 1585
refl 1576
law 1587
subst 1579 0 1569 1586 1588
= 1 1577
add0 44
law 1591
subst 1590 1576 44 1592 1588
subst 1575 1576 1570 1589 1593
= 1573 55
refl 1568
law 1596
subst 1595 1508 1 1512 1597
subst 1574 44 1570 1594 1598
mp 1571 1572 1599
+ 17 6
* 81 1601
= 1602 1
* 17 9
s 18
* 81 1605
= 1606 1
+ 53 17
* 81 18
+ 1609 81
= 1610 1
+ 56 17
* 81 17
+ 1613 104
+ 1614 81
= 1615 1
+ 55 17
+ 54 1617
+ 104 81
+ 1613 1619
+ 1613 1
= 1620 1621
* 81 6
= 1 1623
mulS 17 1
law 1625
refl 1563
law 1627
subst 1624 1563 1617 1626 1628
refl 1618
law 1630
subst 1622 1617 1563 1629 1631
+ 1614 1
+ 1613 1528
= 1633 1634
* 96 81
+ 1636 5
+ 1637 1
+ 1636 8
= 1638 1639
all 1640
spec 23 54 136
spec 1641 55 1642
spec 1635 17 1643
subst 1616 1618 1564 1632 1644
= 1610 467
refl 1608
law 1647
subst 1646 53 56 136 1648
subst 1611 1612 1564 1645 1649
mulS 17 8
law 1651
subst 1607 1608 1564 1650 1652
= 1602 1203
addS 5 1
law 1655
refl 1562
law 1657
subst 1654 1561 9 1656 1658
subst 1603 1604 1564 1653 1659
intro 1660
gen 1661
mp 1567 1600 1662
gen 1663
gen 1664
mp 60 1559 1665
intro 1666
* 5 1560
* 1560 5
= 1668 1669
imp 50 1670
all 1671
= 588 36
ind 50
= 1569 1
= 1 966
refl 36
law 1677
subst 1676 36 0 986 1678
mul0 1
law 1680
subst 1675 0 36 1679 1681
mp 1673 1674 1682
* 17 6
= 1684 1
+ 44 5
+ 54 17
= 1687 1
+ 49 5
* 6 17
= 1 1690
spec 47 1 136
spec 46 5 1692
refl 1669
law 1694
subst 1691 1669 1689 1693 1695
= 1687 1464
refl 1686
law 1698
subst 1697 44 49 136 1699
subst 1688 1689 1669 1696 1700
mulS 5 1
law 1702
subst 1685 1686 1669 1701 1703
intro 1704
gen 1705
mp 1672 1683 1706
gen 1707
mp 52 1667 1708
intro 1709
* 6 1560
+ 1668 1560
= 1711 1712
imp 46 1713
all 1714
* 1560 0
+ 588 0
= 1716 1717
ind 46
* 6 0
= 1720 1
= 0 1
+ 1569 0
= 1 1723
add0 588
law 1725
refl 1717
law 1727
subst 1724 1717 588 1726 1728
= 1 1569
refl 588
law 1731
subst 1730 588 0 1681 1732
subst 1722 588 1717 1729 1733
mul0 1560
law 1735
subst 1721 0 1717 1734 1736
mp 1718 1719 1737
s 17
* 1739 6
= 1740 1
+ 43 6
* 1739 5
+ 1743 1739
= 1744 1
+ 45 6
+ 54 5
+ 1747 1739
= 1748 1
+ 45 5
s 1750
+ 1747 17
s 1752
= 1753 1
+ 1686 1
s 1755
+ 1687 5
s 1757
= 1758 1
+ 1686 1560
+ 1687 6
+ 1 6
= 1761 1762
= 1 1684
refl 1668
law 1765
subst 1764 1668 1686 1703 1766
refl 1760
law 1768
subst 1763 1686 1668 1767 1769
= 1 1761
addS 1686 1
law 1772
subst 1771 1760 1756 1773 1769
subst 1759 1760 1712 1770 1774
= 1753 1560
+ 1747 1
+ 1578 5
= 1777 1778
+ 1613 5
+ 1780 1
+ 1621 5
= 1781 1782
all 1783
spec 29 44 136
spec 1784 1 1785
spec 1779 5 1786
refl 1751
law 1788
subst 1776 1750 1755 1787 1789
subst 1754 1756 1712 1775 1790
addS 45 5
law 1792
subst 1749 1751 1712 1791 1793
+ 1 1739
= 1744 1795
refl 1742
law 1797
subst 1796 43 45 136 1798
subst 1745 1746 1712 1794 1799
mulS 6 1
law 1801
subst 1741 1742 1712 1800 1802
intro 1803
gen 1804
mp 1715 1738 1805
gen 1806
mp 48 1710 1807
intro 1808
* 39 1560
= 1810 1560
imp 41 1811
all 1812
* 39 0
= 1814 0
ind 41
mul0 39
law 1817
mp 1815 1816 1818
* 39 6
= 1820 1
+ 40 39
+ 291 39
= 1823 1
+ 40 0
s 1825
+ 291 0
s 1827
= 1828 1
s 40
s 291
= 1831 1560
refl 1830
law 1833
subst 1832 40 1 136 1834
= 1828 1560
add0 40
law 1837
refl 1826
law 1839
subst 1836 1825 40 1838 1840
subst 1829 1830 1560 1835 1841
addS 40 0
law 1843
subst 1824 1826 1560 1842 1844
mulS 39 1
law 1846
subst 1821 1822 1560 1845 1847
intro 1848
gen 1849
mp 1813 1819 1850
mp 42 1809 1851
intro 1852
* 0 1560
= 1854 0
imp 37 1855
all 1856
* 0 0
= 1858 0
ind 37
mul0 0
law 1861
mp 1859 1860 1862
* 0 6
= 1864 1
+ 36 0
+ 966 0
= 1867 1
add0 36
law 1869
subst 1868 36 0 136 1870
mulS 0 1
law 1872
subst 1865 1866 0 1871 1873
intro 1874
gen 1875
mp 1857 1863 1876
mp 38 1853 1877
intro 1878
+ 81 18
= 1880 1
+ 145 5
= 1882 1
+ 1446 1
+ 951 1
+ 17 82
= 1885 1886
spec 1432 17 1433
spec 1887 1 1888
= 1882 13
spec 468 5 469
refl 19
law 1892
subst 1890 18 1446 1891 1893
subst 1883 1884 31 1889 1894
= 1 1882
+ 81 25
= 146 1897
= 1402 477
all 1899
spec 23 17 136
spec 1900 5 1901
spec 1898 1 1902
subst 1896 19 20 1903 1893
subst 1881 19 31 1895 1904
gen 1905
gen 1906
gen 1907
mp 35 1879 1908
intro 1909
+ 17 13
+ 1218 17
= 1 1912
spec 1900 1 1901
spec 1431 5 1914
refl 26
law 1916
subst 1913 26 1911 1915 1917
= 1880 82
refl 20
law 1920
subst 1919 8 13 1467 1921
subst 1881 1911 26 1918 1922
subst 1883 20 26 1923 1903
gen 1924
gen 1925
gen 1926
mp 30 1910 1927
intro 1928
+ 18 1560
+ 17 1561
= 1930 1931
imp 21 1932
all 1933
+ 8 0
+ 5 1508
= 1935 1936
ind 21
+ 18 0
= 1939 1
= 18 25
= 1 1496
refl 1508
law 1943
subst 1942 1508 1 1512 1944
refl 8
law 1946
subst 1941 1 1508 1945 1947
add0 8
law 1949
subst 1940 8 1936 1948 1950
mp 1937 1938 1951
+ 145 6
= 1953 1
s 19
s 1882
= 1956 1
s 20
s 1880
= 1959 1
+ 17 9
+ 81 1605
= 1962 82
= 1 1601
refl 1561
law 1965
subst 1964 1561 9 1656 1966
refl 1961
law 1968
subst 1963 9 1561 1967 1969
= 1 1962
addS 17 8
law 1972
subst 1971 1961 1958 1973 1969
subst 1960 1961 1931 1970 1974
= 1956 1560
refl 1955
law 1977
subst 1976 19 20 136 1978
subst 1957 1958 1931 1975 1979
addS 18 1
law 1981
subst 1954 1955 1931 1980 1982
intro 1983
gen 1984
mp 1934 1952 1985
gen 1986
gen 1987
mp 24 1929 1988
intro 1989
+ 1560 5
= 1561 1991
imp 14 1992
all 1993
= 1508 2
ind 14
+ 0 5
= 1 1997
refl 2
law 1999
subst 1998 2 1 672 2000
subst 1497 1 2 2001 1512
mp 1995 1996 2002
= 1601 1
= 1605 1
s 13
+ 6 17
= 1 2007
spec 11 1 136
spec 10 5 2009
refl 1991
law 2011
subst 2008 1991 2006 2010 2012
= 1605 1560
refl 9
law 2015
subst 2014 8 13 136 2016
subst 2005 2006 1991 2013 2017
subst 2004 9 1991 2018 1656
intro 2019
gen 2020
mp 1994 2003 2021
gen 2022
mp 16 1990 2023
intro 2024
+ 6 1560
s 1561
= 2026 2027
imp 10 2028
all 2029
+ 1560 0
s 1508
= 2031 2032
ind 10
+ 6 0
= 2035 1
= 6 1560
refl 1560
law 2038
subst 2037 1 1508 1945 2039
add0 1560
law 2041
subst 2036 1560 2032 2040 2042
mp 2033 2034 2043
+ 1739 6
= 2045 1
s 7
+ 1739 5
s 2048
= 2049 1
s 9
s 1605
= 2052 1560
refl 2051
law 2054
subst 2053 9 1561 1967 2055
= 2049 1560
refl 2047
law 2058
subst 2057 7 9 136 2059
subst 2050 2051 2027 2056 2060
addS 6 1
law 2062
subst 2046 2047 2027 2061 2063
intro 2064
gen 2065
mp 2030 2044 2066
gen 2067
mp 12 2025 2068
intro 2069
+ 0 1560
= 2071 1560
imp 3 2072
all 2073
+ 0 0
= 2075 0
ind 3
add0 0
law 2078
mp 2076 2077 2079
+ 0 6
= 2081 1
s 2
s 1997
= 2084 1560
refl 2083
law 2086
subst 2085 2 1 136 2087
addS 0 1
law 2089
subst 2082 2083 1560 2088 2090
intro 2091
gen 2092
mp 2074 2080 2093
mp 4 2070 2094"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) = 0) → (((n0 = 0) → False) → (n1 = 0))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n0 + n1)) → False)) → False) → (((n4 * n5) = 0) → (((n2 + ((0 * n4) + ((n0 + n1) * n5))) = (n3 + (((n0 + n1) * n4) + (0 * n5)))) → ((∀ n6 : Nat, ((((n4 + n5) + n6) = (n2 + n3)) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) = 0) → (((n0 = 0) → False) → (n1 = 0))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n0 + n1))) → (((n4 * n5) = 0) → (((n2 + ((0 * n4) + ((n0 + n1) * n5))) = (n3 + (((n0 + n1) * n4) + (0 * n5)))) → (∃ n6 : Nat, (((n4 + n5) + n6) = (n2 + n3))))))))))))) :=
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
