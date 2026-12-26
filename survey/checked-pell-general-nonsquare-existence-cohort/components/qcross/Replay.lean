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
v n3
* 5 5
+ 6 1
v n4
v n2
* 9 9
* 8 10
+ 11 0
= 7 12
v n5
* 14 14
+ 5 9
* 16 0
+ 15 17
v n6
* 8 8
* 19 20
* 16 1
+ 21 22
= 18 23
bot
imp 24 25
all 26
imp 27 25
imp 28 25
all 29
imp 30 25
imp 13 31
imp 4 32
all 33
all 34
all 35
all 36
all 37
+ 15 1
+ 21 0
= 39 40
v n7
+ 42 17
+ 14 22
= 43 44
imp 45 25
all 46
imp 47 25
imp 48 25
all 49
imp 50 25
+ 19 17
+ 8 22
= 52 53
imp 54 25
all 55
imp 56 25
imp 57 25
all 58
imp 59 25
* 42 14
+ 61 17
v n8
* 19 8
* 63 64
+ 65 22
= 62 66
imp 67 25
all 68
imp 69 25
imp 70 25
all 71
imp 72 25
* 42 8
+ 74 17
* 14 19
+ 76 22
= 75 77
imp 78 25
all 79
imp 80 25
imp 81 25
all 82
imp 83 25
imp 84 25
imp 73 85
imp 86 25
imp 60 87
imp 51 88
imp 41 89
imp 4 90
all 91
all 92
all 93
all 94
all 95
all 96
all 97
imp 38 98"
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
* 6 1
* 5 1
+ 40 1
= 39 41
all 42
all 43
* 1 5
= 40 45
all 46
all 47
* 17 8
* 17 5
* 17 1
+ 50 51
= 49 52
all 53
all 54
all 55
* 18 1
+ 51 40
= 57 58
all 59
all 60
all 61
* 50 1
* 17 40
= 63 64
all 65
all 66
all 67
v n4
v n5
* 70 5
+ 69 71
v n3
* 70 1
+ 73 74
= 72 75
bot
imp 76 77
all 78
imp 79 77
imp 80 77
all 81
imp 82 77
+ 73 71
+ 17 74
= 84 85
imp 86 77
all 87
imp 88 77
imp 89 77
all 90
imp 91 77
= 72 85
imp 93 77
all 94
imp 95 77
imp 96 77
all 97
imp 98 77
imp 92 99
imp 83 100
all 101
all 102
all 103
all 104
* 69 17
+ 106 71
* 73 17
+ 108 74
= 107 109
imp 110 77
all 111
imp 112 77
imp 113 77
all 114
imp 115 77
imp 83 116
all 117
all 118
all 119
all 120
* 17 69
+ 122 71
* 17 73
+ 124 74
= 123 125
imp 126 77
all 127
imp 128 77
imp 129 77
all 130
imp 131 77
imp 83 132
all 133
all 134
all 135
all 136
v n6
* 138 5
+ 70 139
* 138 1
+ 69 141
= 140 142
imp 143 77
all 144
imp 145 77
imp 146 77
all 147
imp 148 77
+ 73 139
+ 17 141
= 150 151
imp 152 77
all 153
imp 154 77
imp 155 77
all 156
imp 157 77
* 70 73
+ 159 139
+ 106 141
= 160 161
imp 162 77
all 163
imp 164 77
imp 165 77
all 166
imp 167 77
imp 158 168
imp 149 169
all 170
all 171
all 172
all 173
all 174
* 73 5
+ 17 176
* 73 1
+ 17 178
= 177 179
imp 180 77
all 181
imp 182 77
imp 183 77
all 184
imp 185 77
all 186
all 187
* 69 5
+ 73 189
* 69 1
+ 17 191
= 190 192
imp 193 77
all 194
imp 195 77
imp 196 77
all 197
imp 198 77
+ 17 189
+ 73 191
= 200 201
imp 202 77
all 203
imp 204 77
imp 205 77
all 206
imp 207 77
imp 199 208
all 209
all 210
all 211
= 40 0
* 73 73
+ 214 1
* 17 17
* 69 216
+ 217 5
= 215 218
* 70 70
+ 73 17
* 221 5
+ 220 222
* 69 69
* 138 224
* 221 1
+ 225 226
= 223 227
imp 228 77
all 229
imp 230 77
imp 231 77
all 232
imp 233 77
imp 219 234
imp 213 235
all 236
all 237
all 238
all 239
all 240
imp 241 241
v n7
* 243 69
+ 244 222
* 70 138
+ 246 226
= 245 247
imp 248 77
all 249
imp 250 77
imp 251 77
all 252
imp 253 77
* 243 70
+ 255 222
v n8
* 138 69
* 257 258
+ 259 226
= 256 260
imp 261 77
all 262
imp 263 77
imp 264 77
all 265
imp 266 77
hyp
* 243 243
+ 269 222
= 270 260
imp 271 77
all 272
imp 273 77
imp 274 77
all 275
imp 276 77
+ 269 226
= 256 278
imp 279 77
all 280
imp 281 77
imp 282 77
all 283
imp 284 77
* 257 138
+ 69 73
* 287 5
+ 286 288
* 257 257
* 287 1
+ 290 291
= 289 292
imp 293 77
all 294
imp 295 77
imp 296 77
all 297
imp 298 77
+ 290 288
+ 17 291
= 300 301
imp 302 77
all 303
imp 304 77
imp 305 77
all 306
imp 307 77
= 289 301
imp 309 77
all 310
imp 311 77
imp 312 77
all 313
imp 314 77
imp 308 315
imp 299 316
* 138 106
v n9
* 319 243
+ 70 69
* 321 5
+ 320 322
* 321 1
+ 73 324
= 323 325
imp 326 77
all 327
imp 328 77
imp 329 77
all 330
imp 331 77
+ 73 322
+ 17 324
= 333 334
imp 335 77
all 336
imp 337 77
imp 338 77
all 339
imp 340 77
= 323 334
imp 342 77
all 343
imp 344 77
imp 345 77
all 346
imp 347 77
imp 341 348
imp 332 349
all 350
+ 138 70
* 352 5
+ 69 353
* 352 1
+ 73 355
= 354 356
imp 357 77
all 358
imp 359 77
imp 360 77
all 361
imp 362 77
+ 73 353
+ 17 355
= 364 365
imp 366 77
all 367
imp 368 77
imp 369 77
all 370
imp 371 77
= 354 365
imp 373 77
all 374
imp 375 77
imp 376 77
all 377
imp 378 77
imp 372 379
imp 363 380
all 381
all 382
spec 104 8 268
spec 383 159 384
spec 351 220 385
spec 317 318 386
+ 70 222
+ 243 226
= 388 389
imp 390 77
all 391
imp 392 77
imp 393 77
all 394
imp 395 77
+ 243 222
= 397 389
imp 398 77
all 399
imp 400 77
imp 401 77
all 402
imp 403 77
+ 257 288
+ 257 291
= 405 406
imp 407 77
all 408
imp 409 77
imp 410 77
all 411
imp 412 77
+ 138 288
= 414 301
imp 415 77
all 416
imp 417 77
imp 418 77
all 419
imp 420 77
* 257 17
+ 422 291
= 289 423
imp 424 77
all 425
imp 426 77
imp 427 77
all 428
imp 429 77
imp 421 430
imp 413 431
+ 319 322
+ 319 324
= 433 434
imp 435 77
all 436
imp 437 77
imp 438 77
all 439
imp 440 77
* 319 73
+ 442 322
* 319 17
+ 444 324
= 443 445
imp 446 77
all 447
imp 448 77
imp 449 77
all 450
imp 451 77
imp 341 452
imp 441 453
all 454
v n10
+ 456 353
+ 69 355
= 457 458
imp 459 77
all 460
imp 461 77
imp 462 77
all 463
imp 464 77
* 456 73
+ 466 353
+ 106 355
= 467 468
imp 469 77
all 470
imp 471 77
imp 472 77
all 473
imp 474 77
imp 372 475
imp 465 476
all 477
all 478
+ 243 138
* 480 5
+ 70 481
* 480 1
+ 69 483
= 482 484
imp 485 77
all 486
imp 487 77
imp 488 77
all 489
imp 490 77
+ 73 481
+ 17 483
= 492 493
imp 494 77
all 495
imp 496 77
imp 497 77
all 498
imp 499 77
+ 159 481
+ 106 483
= 501 502
imp 503 77
all 504
imp 505 77
imp 506 77
all 507
imp 508 77
imp 500 509
imp 491 510
all 511
all 512
all 513
spec 174 8 268
spec 514 70 515
spec 479 70 516
spec 455 73 517
spec 432 70 518
+ 17 288
= 520 301
imp 521 77
all 522
imp 523 77
imp 524 77
all 525
imp 526 77
spec 187 8 268
spec 527 70 528
mp 404 519 529
+ 70 226
= 397 531
imp 532 77
all 533
imp 534 77
imp 535 77
all 536
imp 537 77
= 405 301
imp 539 77
all 540
imp 541 77
imp 542 77
all 543
imp 544 77
= 520 406
imp 546 77
all 547
imp 548 77
imp 549 77
all 550
imp 551 77
imp 545 552
+ 17 322
= 554 325
imp 555 77
all 556
imp 557 77
imp 558 77
all 559
imp 560 77
imp 341 561
all 562
spec 211 8 268
spec 563 70 564
spec 553 73 565
mp 538 566 268
mp 396 530 567
mp 285 387 568
* 138 138
* 257 570
+ 571 222
= 572 260
imp 573 77
all 574
imp 575 77
imp 576 77
all 577
imp 578 77
+ 571 226
= 270 580
imp 581 77
all 582
imp 583 77
imp 584 77
all 585
imp 586 77
* 319 269
+ 588 291
= 300 589
imp 590 77
all 591
imp 592 77
imp 593 77
all 594
imp 595 77
+ 588 288
= 597 301
imp 598 77
all 599
imp 600 77
imp 601 77
all 602
imp 603 77
imp 604 308
imp 596 605
* 319 319
+ 607 322
= 608 325
imp 609 77
all 610
imp 611 77
imp 612 77
all 613
imp 614 77
= 608 334
imp 616 77
all 617
imp 618 77
imp 619 77
all 620
imp 621 77
imp 341 622
imp 615 623
all 624
spec 383 220 384
spec 625 225 626
spec 606 318 627
+ 220 1
+ 225 5
= 629 630
= 51 0
+ 570 1
* 243 220
+ 634 17
= 633 635
+ 69 17
* 637 5
+ 290 638
* 637 1
+ 588 640
= 639 641
imp 642 77
all 643
imp 644 77
imp 645 77
all 646
imp 647 77
imp 636 648
imp 632 649
+ 269 1
+ 571 5
= 651 652
+ 607 222
* 456 290
+ 655 226
= 654 656
imp 657 77
all 658
imp 659 77
imp 660 77
all 661
imp 662 77
imp 653 663
imp 213 664
all 665
+ 290 1
* 319 216
+ 668 5
= 667 669
* 456 456
+ 671 222
v n11
* 673 224
+ 674 226
= 672 675
imp 676 77
all 677
imp 678 77
imp 679 77
all 680
imp 681 77
imp 670 682
imp 213 683
all 684
all 685
* 456 216
+ 687 5
= 215 688
v n12
* 690 224
+ 691 226
= 223 692
imp 693 77
all 694
imp 695 77
imp 696 77
all 697
imp 698 77
imp 689 699
imp 213 700
all 701
all 702
all 703
mp 241 268 268
spec 240 138 705
spec 704 70 706
spec 686 69 707
spec 666 5 708
spec 650 1 709
mp 213 710 268
mp 631 711 268
mp 587 628 712
+ 259 222
= 714 580
imp 715 77
all 716
imp 717 77
imp 718 77
all 719
imp 720 77
* 319 255
+ 722 288
= 723 301
imp 724 77
all 725
imp 726 77
imp 727 77
all 728
imp 729 77
+ 722 291
= 520 731
imp 732 77
all 733
imp 734 77
imp 735 77
all 736
imp 737 77
imp 730 738
spec 563 318 564
spec 739 225 740
+ 258 222
+ 570 226
= 742 743
imp 744 77
all 745
imp 746 77
imp 747 77
all 748
imp 749 77
+ 255 288
+ 269 291
= 751 752
imp 753 77
all 754
imp 755 77
imp 756 77
all 757
imp 758 77
* 17 255
+ 760 288
* 17 269
+ 762 291
= 761 763
imp 764 77
all 765
imp 766 77
imp 767 77
all 768
imp 769 77
imp 759 770
+ 286 322
= 772 325
imp 773 77
all 774
imp 775 77
imp 776 77
all 777
imp 778 77
* 17 286
+ 780 322
+ 124 324
= 781 782
imp 783 77
all 784
imp 785 77
imp 786 77
all 787
imp 788 77
imp 779 789
all 790
+ 122 353
+ 124 355
= 792 793
imp 794 77
all 795
imp 796 77
imp 797 77
all 798
imp 799 77
imp 363 800
all 801
all 802
spec 136 8 268
spec 803 106 804
spec 791 224 805
spec 771 138 806
+ 69 222
+ 138 226
= 808 809
imp 810 77
all 811
imp 812 77
imp 813 77
all 814
imp 815 77
+ 138 222
= 817 809
imp 818 77
all 819
imp 820 77
imp 821 77
all 822
imp 823 77
+ 243 288
+ 243 291
= 825 826
imp 827 77
all 828
imp 829 77
imp 830 77
all 831
imp 832 77
+ 70 288
= 834 301
imp 835 77
all 836
imp 837 77
imp 838 77
all 839
imp 840 77
* 243 17
+ 842 291
= 751 843
imp 844 77
all 845
imp 846 77
imp 847 77
all 848
imp 849 77
imp 841 850
imp 833 851
+ 257 322
+ 257 324
= 853 854
imp 855 77
all 856
imp 857 77
imp 858 77
all 859
imp 860 77
* 257 73
+ 862 322
+ 422 324
= 863 864
imp 865 77
all 866
imp 867 77
imp 868 77
all 869
imp 870 77
imp 341 871
imp 861 872
all 873
+ 319 353
= 875 458
imp 876 77
all 877
imp 878 77
imp 879 77
all 880
imp 881 77
+ 442 353
= 883 468
imp 884 77
all 885
imp 886 77
imp 887 77
all 888
imp 889 77
imp 372 890
imp 882 891
all 892
all 893
spec 514 69 515
spec 894 69 895
spec 874 17 896
spec 852 69 897
spec 527 69 528
mp 824 898 899
+ 69 226
= 817 901
imp 902 77
all 903
imp 904 77
imp 905 77
all 906
imp 907 77
= 825 301
imp 909 77
all 910
imp 911 77
imp 912 77
all 913
imp 914 77
= 520 826
imp 916 77
all 917
imp 918 77
imp 919 77
all 920
imp 921 77
imp 915 922
spec 563 69 564
spec 923 17 924
mp 908 925 268
mp 816 900 926
mp 750 807 927
mp 721 741 928
mp 579 713 929
mp 277 569 930
mp 267 268 931
* 243 138
+ 933 222
= 934 247
imp 935 77
all 936
imp 937 77
imp 938 77
all 939
imp 940 77
+ 933 226
= 245 942
imp 943 77
all 944
imp 945 77
imp 946 77
all 947
imp 948 77
* 257 70
+ 950 288
* 257 243
+ 952 291
= 951 953
imp 954 77
all 955
imp 956 77
imp 957 77
all 958
imp 959 77
+ 952 288
= 961 301
imp 962 77
all 963
imp 964 77
imp 965 77
all 966
imp 967 77
= 951 301
imp 969 77
all 970
imp 971 77
imp 972 77
all 973
imp 974 77
imp 968 975
imp 960 976
* 73 69
* 319 138
+ 979 322
= 980 325
imp 981 77
all 982
imp 983 77
imp 984 77
all 985
imp 986 77
= 980 334
imp 988 77
all 989
imp 990 77
imp 991 77
all 992
imp 993 77
imp 341 994
imp 987 995
all 996
* 70 69
* 70 17
spec 383 999 384
spec 997 998 1000
spec 977 978 1001
= 951 423
imp 1003 77
all 1004
imp 1005 77
imp 1006 77
all 1007
imp 1008 77
imp 841 1009
imp 413 1010
spec 455 17 517
spec 1011 69 1012
mp 404 1013 529
mp 816 1014 926
mp 949 1002 1015
+ 138 291
= 405 1017
imp 1018 77
all 1019
imp 1020 77
imp 1021 77
all 1022
imp 1023 77
* 138 17
+ 1025 291
= 961 1026
imp 1027 77
all 1028
imp 1029 77
imp 1030 77
all 1031
imp 1032 77
imp 915 1033
imp 1024 1034
+ 243 324
= 433 1036
imp 1037 77
all 1038
imp 1039 77
imp 1040 77
all 1041
imp 1042 77
+ 842 324
= 443 1044
imp 1045 77
all 1046
imp 1047 77
imp 1048 77
all 1049
imp 1050 77
imp 341 1051
imp 1043 1052
all 1053
spec 479 73 516
spec 1054 69 1055
spec 1035 69 1056
mp 538 1057 268
mp 824 1058 899
mp 941 1016 1059
mp 254 932 1060
intro 1061
intro 1062
intro 1063
intro 1064
intro 1065
gen 1066
gen 1067
gen 1068
gen 1069
gen 1070
gen 1071
gen 1072
intro 1073
intro 1074
intro 268
mp 242 1075 1076
intro 1077
+ 69 74
= 84 1079
imp 1080 77
all 1081
imp 1082 77
imp 1083 77
all 1084
imp 1085 77
+ 69 139
+ 70 141
= 1087 1088
imp 1089 77
all 1090
imp 1091 77
imp 1092 77
all 1093
imp 1094 77
spec 1093 1 268
= 192 190
spec 1081 5 268
+ 69 999
= 1 1099
refl 190
law 1101
subst 1100 190 192 268 1102
mp 1097 1098 1103
intro 1104
mp 1083 1096 1105
intro 1106
mp 1095 268 1107
intro 1108
gen 1109
mp 195 268 1110
intro 1111
dne 1112
mp 1086 268 1113
intro 1114
gen 1115
mp 198 268 1116
intro 1117
dne 1118
intro 1119
gen 1120
gen 1121
gen 1122
mp 212 1078 1123
intro 1124
* 17 0
+ 5 1126
+ 5 51
= 1127 1128
imp 1129 77
all 1130
imp 1131 77
spec 184 0 268
* 5 0
+ 1 1134
= 1135 1135
spec 1130 0 268
refl 1135
law 1138
mp 1136 1137 1139
intro 1140
mp 1132 1133 1141
intro 1142
gen 1143
gen 1144
mp 188 1125 1145
intro 1146
* 69 73
+ 1148 139
= 1149 161
imp 1150 77
all 1151
imp 1152 77
imp 1153 77
all 1154
imp 1155 77
+ 1148 141
= 160 1157
imp 1158 77
all 1159
imp 1160 77
imp 1161 77
all 1162
imp 1163 77
* 243 5
+ 258 1165
* 243 1
+ 998 1167
= 1166 1168
imp 1169 77
all 1170
imp 1171 77
imp 1172 77
all 1173
imp 1174 77
+ 998 1165
+ 17 1167
= 1176 1177
imp 1178 77
all 1179
imp 1180 77
imp 1181 77
all 1182
imp 1183 77
= 1166 1177
imp 1185 77
all 1186
imp 1187 77
imp 1188 77
all 1189
imp 1190 77
imp 1184 1191
imp 1175 1192
* 257 5
+ 255 1194
* 257 1
+ 73 1196
= 1195 1197
imp 1198 77
all 1199
imp 1200 77
imp 1201 77
all 1202
imp 1203 77
+ 73 1194
+ 17 1196
= 1205 1206
imp 1207 77
all 1208
imp 1209 77
imp 1210 77
all 1211
imp 1212 77
= 1195 1206
imp 1214 77
all 1215
imp 1216 77
imp 1217 77
all 1218
imp 1219 77
imp 1213 1220
imp 1204 1221
all 1222
* 319 5
+ 69 1224
* 319 1
+ 73 1226
= 1225 1227
imp 1228 77
all 1229
imp 1230 77
imp 1231 77
all 1232
imp 1233 77
+ 73 1224
+ 17 1226
= 1235 1236
imp 1237 77
all 1238
imp 1239 77
imp 1240 77
all 1241
imp 1242 77
= 1225 1236
imp 1244 77
all 1245
imp 1246 77
imp 1247 77
all 1248
imp 1249 77
imp 1243 1250
imp 1234 1251
all 1252
all 1253
spec 104 69 268
spec 1254 176 1255
spec 1223 50 1256
spec 1193 51 1257
+ 138 1165
+ 70 1167
= 1259 1260
imp 1261 77
all 1262
imp 1263 77
imp 1264 77
all 1265
imp 1266 77
+ 1025 1165
+ 999 1167
= 1268 1269
imp 1270 77
all 1271
imp 1272 77
imp 1273 77
all 1274
imp 1275 77
imp 1267 1276
+ 243 1194
= 1278 1197
imp 1279 77
all 1280
imp 1281 77
imp 1282 77
all 1283
imp 1284 77
+ 842 1194
+ 108 1196
= 1286 1287
imp 1288 77
all 1289
imp 1290 77
imp 1291 77
all 1292
imp 1293 77
imp 1285 1294
all 1295
+ 106 1224
+ 108 1226
= 1297 1298
imp 1299 77
all 1300
imp 1301 77
imp 1302 77
all 1303
imp 1304 77
imp 1234 1305
all 1306
all 1307
spec 120 69 268
spec 1308 73 1309
spec 1296 17 1310
spec 1277 5 1311
mp 149 1312 268
mp 1164 1258 1313
+ 69 1165
+ 73 1167
= 1315 1316
imp 1317 77
all 1318
imp 1319 77
imp 1320 77
all 1321
imp 1322 77
+ 122 1165
+ 124 1167
= 1324 1325
imp 1326 77
all 1327
imp 1328 77
imp 1329 77
all 1330
imp 1331 77
imp 1323 1332
+ 70 1194
= 1334 1197
imp 1335 77
all 1336
imp 1337 77
imp 1338 77
all 1339
imp 1340 77
* 17 70
+ 1342 1194
+ 124 1196
= 1343 1344
imp 1345 77
all 1346
imp 1347 77
imp 1348 77
all 1349
imp 1350 77
imp 1341 1351
all 1352
+ 122 1224
+ 124 1226
= 1354 1355
imp 1356 77
all 1357
imp 1358 77
imp 1359 77
all 1360
imp 1361 77
imp 1234 1362
all 1363
all 1364
spec 136 69 268
spec 1365 5 1366
spec 1353 1 1367
spec 1333 17 1368
mp 158 1369 268
mp 1156 1314 1370
intro 1371
intro 1372
gen 1373
gen 1374
gen 1375
gen 1376
gen 1377
mp 175 1147 1378
intro 1379
* 73 70
+ 1381 139
+ 978 141
= 1382 1383
imp 1384 77
all 1385
imp 1386 77
imp 1387 77
all 1388
imp 1389 77
* 69 138
+ 1391 1165
* 69 70
+ 1393 1167
= 1392 1394
imp 1395 77
all 1396
imp 1397 77
imp 1398 77
all 1399
imp 1400 77
* 138 108
+ 1381 1402
= 1403 1383
imp 1404 77
all 1405
imp 1406 77
spec 1399 50 268
* 70 50
+ 122 1409
* 70 51
+ 124 1411
= 1410 1412
spec 1405 51 268
= 1403 1
* 17 72
+ 70 1025
* 73 1417
= 1418 1
* 17 75
* 73 1087
= 1421 1
* 1 1342
+ 1423 124
* 138 176
+ 978 1425
= 1 1426
= 1426 1
+ 124 1423
+ 978 1
+ 1 978
= 1430 1431
spec 15 124 268
spec 1432 1423 1433
= 1426 1430
= 1425 1
* 1 17
* 70 1437
* 5 73
* 138 1439
= 1440 1
* 1 999
* 138 73
* 5 1443
= 1444 40
* 1 138
= 141 1446
spec 47 70 268
spec 1447 17 1448
refl 1442
law 1450
subst 1445 999 1342 1449 1451
* 1 70
* 1453 17
* 5 138
* 1455 1
* 5 141
= 1456 1457
spec 67 1 268
spec 66 70 1459
spec 1458 17 1460
* 74 17
* 139 73
* 1 73
= 1463 1464
spec 1447 1 1448
refl 1462
law 1467
subst 1465 74 1453 1466 1468
= 1 1463
* 139 1
* 138 40
= 1471 1472
* 1165 1
* 243 40
= 1474 1475
all 1476
spec 67 70 268
spec 1477 1 1478
spec 1473 17 1479
subst 1470 1462 1438 1480 1468
subst 1441 1462 1454 1469 1481
subst 1441 1454 1442 1461 1482
subst 1441 1442 1423 1452 1483
= 1425 141
= 178 1464
spec 47 17 268
spec 1486 1 1487
refl 1411
law 1489
subst 1485 51 1437 1488 1490
subst 1436 1438 1423 1484 1491
refl 1412
law 1493
subst 1435 1411 1423 1492 1494
subst 1428 1429 1424 1434 1495
subst 1427 1412 1424 1496 1494
+ 1453 73
* 17 1498
+ 1455 69
* 73 1500
= 1501 1
* 17 1453
+ 1503 124
* 73 1455
+ 1505 978
= 1506 1431
= 1505 1
* 1437 70
* 1439 1
* 5 178
= 1510 1511
spec 66 17 1459
spec 1512 70 1513
* 51 70
* 176 138
= 1516 1446
refl 1515
law 1518
subst 1517 51 1437 1488 1519
= 1 1516
* 176 1
* 73 40
= 1522 1523
* 189 1
* 69 40
= 1525 1526
all 1527
spec 67 17 268
spec 1528 1 1529
spec 1524 70 1530
subst 1521 1515 1503 1531 1519
subst 1508 1515 1509 1520 1532
subst 1508 1509 1423 1514 1533
refl 1504
law 1535
subst 1507 1503 1423 1534 1536
+ 1455 1
* 73 1538
+ 1505 178
= 1539 1540
* 69 8
+ 189 191
= 1542 1543
all 1544
spec 55 17 268
spec 1545 1453 1546
spec 1541 73 1547
subst 1502 1504 1424 1537 1548
= 1421 178
= 1087 1
+ 73 1453
+ 69 1
+ 1 69
= 1553 1554
spec 15 73 268
spec 1555 1453 1556
= 1087 1553
refl 75
law 1559
subst 1558 74 1453 1466 1560
subst 1551 1552 1498 1557 1561
refl 1420
law 1563
subst 1550 75 1498 1562 1564
subst 1422 1499 1424 1549 1565
subst 1422 1424 1412 1497 1566
= 1418 178
refl 1416
law 1569
subst 1568 72 75 268 1570
subst 1419 1420 1412 1567 1571
* 5 1342
+ 1573 122
= 1 1418
* 5 70
+ 1576 69
* 17 1577
* 17 138
+ 1579 70
* 73 1580
= 1581 1
* 17 1576
+ 1583 122
* 73 1579
+ 1585 1381
+ 1 1381
= 1586 1587
= 1585 1
* 5 17
* 1590 70
* 124 1
* 17 178
= 1592 1593
all 1524
spec 67 5 268
spec 1595 17 1596
spec 1594 70 1597
* 50 70
* 108 138
= 1600 1446
spec 1486 5 1487
refl 1599
law 1603
subst 1601 50 1590 1602 1604
= 1 1600
* 108 1
* 73 51
= 1607 1608
spec 1528 5 1529
spec 1609 70 1610
subst 1606 1599 1583 1611 1604
subst 1589 1599 1591 1605 1612
subst 1589 1591 1573 1598 1613
refl 1584
law 1615
subst 1588 1583 1573 1614 1616
+ 1579 1
* 73 1618
+ 1585 178
= 1619 1620
spec 1545 1576 1546
spec 1621 69 1622
subst 1582 1584 1574 1617 1623
= 1417 1
+ 69 1576
+ 70 1
+ 1 70
= 1627 1628
spec 15 69 268
spec 1629 1576 1630
= 1417 1627
spec 1447 5 1448
refl 72
law 1634
subst 1632 71 1576 1633 1635
subst 1625 1626 1577 1631 1636
subst 1568 72 1577 1637 1570
subst 1419 1578 1574 1624 1638
subst 1575 1416 1574 1639 1570
+ 122 1573
+ 1381 1
= 1642 1587
spec 15 122 268
spec 1643 1573 1644
= 1403 1642
= 1402 1
* 70 1590
* 138 124
= 1649 1
* 5 999
* 17 1443
= 1652 51
refl 1651
law 1654
subst 1653 999 1342 1449 1655
* 1576 17
* 1579 1
* 17 141
= 1658 1659
spec 1595 70 1596
spec 1660 17 1661
* 71 17
* 1025 73
= 1664 1464
refl 1663
law 1666
subst 1665 71 1576 1633 1667
= 1 1664
* 1025 1
* 138 51
= 1670 1671
spec 1477 5 1478
spec 1672 17 1673
subst 1669 1663 1648 1674 1667
subst 1650 1663 1657 1668 1675
subst 1650 1657 1651 1662 1676
subst 1650 1651 1573 1656 1677
= 1402 141
refl 1409
law 1680
subst 1679 50 1590 1602 1681
subst 1647 1648 1573 1678 1682
refl 1410
law 1684
subst 1646 1409 1573 1683 1685
subst 1415 1641 1574 1645 1686
subst 1415 1574 1416 1640 1687
subst 1415 1416 1412 1572 1688
mp 1413 1414 1689
intro 1690
mp 1407 1408 1691
intro 1692
mp 1401 268 1693
intro 1694
gen 1695
mp 79 268 1696
intro 1697
dne 1698
mp 1390 268 1699
intro 1700
gen 1701
mp 82 268 1702
intro 1703
dne 1704
intro 1705
gen 1706
gen 1707
gen 1708
gen 1709
mp 137 1380 1710
intro 1711
+ 159 1402
= 1713 1157
imp 1714 77
all 1715
imp 1716 77
spec 1173 50 268
+ 106 1409
+ 108 1411
= 1719 1720
spec 1715 51 268
= 1713 1
* 72 17
* 1417 73
= 1725 1
* 75 17
* 1087 73
= 1728 1
+ 1148 1425
= 1 1730
= 1730 1
+ 1 1425
= 1730 1733
* 1 69
= 191 1735
spec 47 73 268
spec 1736 17 1737
refl 1720
law 1739
subst 1734 108 124 1738 1740
subst 1732 1412 1429 1495 1741
subst 1732 1429 1424 1434 1742
subst 1731 1720 1424 1743 1740
* 1498 17
* 1500 73
= 1746 1
+ 1454 108
* 1455 73
+ 1749 1148
= 1750 1
+ 1423 108
* 73 138
* 5 1753
+ 1754 1148
+ 1754 1
= 1755 1756
refl 1752
law 1758
subst 1757 108 124 1738 1759
+ 1 1148
= 1750 1761
= 1749 1
subst 1763 1442 1423 1452 1461
refl 1748
law 1765
subst 1762 1454 1423 1764 1766
subst 1751 1752 1424 1760 1767
* 1500 1
+ 1456 191
= 1769 1770
* 17 243
+ 1772 5
* 1773 1
* 1772 1
+ 1775 40
= 1774 1776
all 1777
spec 61 1453 268
spec 1778 73 1779
spec 1771 17 1780
subst 1747 1748 1424 1768 1781
= 1728 1464
refl 1727
law 1784
subst 1783 75 1498 1562 1785
subst 1729 1745 1424 1782 1786
subst 1729 1424 1720 1744 1787
= 1725 1464
refl 1724
law 1790
subst 1789 72 75 268 1791
subst 1726 1727 1720 1788 1792
= 1 1725
* 1577 17
* 1580 73
= 1796 1
+ 1657 106
* 1579 73
+ 1799 159
= 1800 1
+ 1573 106
* 17 1753
+ 1803 159
+ 1803 1
= 1804 1805
= 74 1453
spec 47 69 268
spec 1807 17 1808
refl 1802
law 1810
subst 1806 106 122 1809 1811
+ 1 159
= 1800 1813
= 1799 1
subst 1815 1651 1573 1656 1662
refl 1798
law 1817
subst 1814 1657 1573 1816 1818
subst 1801 1802 1574 1812 1819
* 1580 1
+ 1658 74
= 1821 1822
* 73 243
+ 1824 5
* 1825 1
* 1824 1
+ 1827 40
= 1826 1828
all 1829
spec 61 1576 268
spec 1830 69 1831
spec 1823 17 1832
subst 1797 1798 1574 1820 1833
subst 1789 72 1577 1637 1791
subst 1726 1795 1574 1834 1835
subst 1794 1724 1574 1836 1791
+ 1 1402
= 1713 1838
refl 1719
law 1840
subst 1839 106 122 1809 1841
subst 1723 1410 1641 1686 1842
subst 1723 1641 1574 1645 1843
subst 1723 1574 1724 1837 1844
subst 1723 1724 1720 1793 1845
mp 1721 1722 1846
intro 1847
mp 1717 1718 1848
intro 1849
mp 1175 268 1850
intro 1851
gen 1852
mp 79 268 1853
intro 1854
dne 1855
mp 1164 268 1856
intro 1857
gen 1858
mp 82 268 1859
intro 1860
dne 1861
intro 1862
gen 1863
gen 1864
gen 1865
gen 1866
mp 121 1712 1867
intro 1868
+ 73 141
= 140 1870
imp 1871 77
all 1872
imp 1873 77
imp 1874 77
all 1875
imp 1876 77
+ 69 1167
= 1259 1878
imp 1879 77
all 1880
imp 1881 77
imp 1882 77
all 1883
imp 1884 77
+ 70 1165
= 1886 1878
imp 1887 77
all 1888
imp 1889 77
imp 1890 77
all 1891
+ 70 1196
= 1278 1893
imp 1894 77
all 1895
imp 1896 77
imp 1897 77
all 1898
imp 1899 77
+ 257 1224
+ 138 1226
= 1901 1902
imp 1903 77
all 1904
imp 1905 77
imp 1906 77
all 1907
imp 1908 77
* 257 637
+ 243 1910
= 1911 1893
imp 1912 77
all 1913
imp 1914 77
+ 73 5
spec 1907 1916 268
* 243 1916
+ 138 1918
* 243 25
+ 69 1920
= 1919 1921
spec 1913 25 268
= 1911 1
* 243 73
+ 138 1925
+ 1926 1165
* 257 69
+ 243 1928
+ 1929 422
= 1930 1
+ 70 842
+ 1932 1165
+ 138 862
+ 1934 422
= 1935 1
+ 1886 842
+ 138 422
+ 1938 862
= 1939 1
+ 1878 842
+ 1334 862
= 1942 1
* 1 243
+ 1772 69
+ 1944 1945
* 257 1916
+ 70 1947
= 1 1948
= 1948 1
+ 1944 1772
+ 69 1951
* 5 257
* 73 257
+ 1953 1954
+ 70 1955
= 1956 1
+ 69 1772
+ 1944 1958
+ 70 1954
+ 1953 1960
+ 1953 1
= 1961 1962
spec 1629 1772 1630
refl 1959
law 1965
subst 1963 1958 1945 1964 1966
+ 70 1962
+ 1953 1627
= 1968 1969
+ 138 8
+ 138 1
+ 5 1972
= 1971 1973
all 1974
spec 34 69 268
spec 1975 1944 1976
spec 1970 1772 1977
subst 1957 1959 1946 1967 1978
= 1948 1627
= 1947 1
+ 1 17
* 243 1982
+ 5 73
* 257 1984
= 1985 1
+ 1167 842
+ 1194 862
= 1988 1
+ 1944 842
+ 1953 862
= 1991 1962
* 1 257
= 1196 1993
spec 47 243 268
spec 1994 17 1995
refl 1990
law 1997
subst 1992 842 1772 1996 1998
+ 1 862
= 1988 2000
spec 1994 1 1995
refl 1987
law 2003
subst 2001 1167 1944 2002 2004
subst 1989 1990 1951 1999 2005
* 257 8
+ 1194 1196
= 2007 2008
* 319 8
+ 1224 1226
= 2010 2011
all 2012
spec 55 243 268
spec 2013 1 2014
spec 2009 17 2015
subst 1986 1987 1951 2006 2016
= 1947 1196
+ 73 1
+ 1 73
= 2019 2020
spec 15 17 268
spec 2021 1 2022
refl 1920
law 2024
subst 2018 25 1982 2023 2025
subst 1981 1983 1951 2017 2026
refl 1921
law 2028
subst 1980 1920 1951 2027 2029
subst 1950 1952 1946 1979 2030
subst 1949 1921 1946 2031 2029
+ 1944 69
+ 2033 1772
+ 1953 70
+ 2035 1954
= 2036 1
+ 2035 1
= 2038 1969
* 17 319
+ 2040 5
+ 2041 1
+ 2040 8
= 2042 2043
all 2044
spec 23 1944 268
spec 2045 69 2046
spec 2039 1772 2047
subst 2037 1959 1946 1967 2048
+ 2033 842
+ 2035 862
= 2051 2038
refl 2050
law 2053
subst 2052 842 1772 1996 2054
= 1942 2000
= 1334 1
+ 69 1944
spec 1629 1944 1630
= 1334 1627
refl 1878
law 2061
subst 2060 1167 1944 2002 2062
subst 2057 2058 2033 2059 2063
refl 1941
law 2065
subst 2056 1878 2033 2064 2066
subst 1943 2050 2034 2055 2067
subst 1943 2034 1946 2049 2068
subst 1943 1946 1921 2032 2069
= 1939 2000
refl 1937
law 2072
subst 2071 1886 1878 268 2073
subst 1940 1941 1921 2070 2074
* 5 243
+ 1772 70
+ 2076 2077
= 1 1939
+ 2076 70
+ 2080 1772
* 17 257
+ 2082 138
+ 2083 1954
= 2084 1
+ 70 1772
+ 2076 2086
+ 138 1954
+ 2082 2088
+ 2082 1
= 2089 2090
+ 1 138
= 1972 2092
spec 15 70 268
spec 2093 1772 2094
refl 2087
law 2096
subst 2091 2086 2077 2095 2097
+ 2083 1
+ 2082 1972
= 2099 2100
* 73 319
+ 2102 5
+ 2103 1
+ 2102 8
= 2104 2105
all 2106
spec 23 2076 268
spec 2107 70 2108
spec 2101 1772 2109
subst 2085 2087 2078 2098 2110
+ 2080 842
+ 2083 862
= 2113 2099
refl 2112
law 2115
subst 2114 842 1772 1996 2116
= 1938 1
+ 70 2076
spec 2093 2076 2094
= 1938 1972
spec 1994 5 1995
refl 1886
law 2123
subst 2121 1165 2076 2122 2124
subst 2118 2119 2080 2120 2125
subst 2071 1886 2080 2126 2073
subst 1940 2112 2081 2117 2127
subst 1940 2081 2078 2111 2128
subst 2079 1937 2078 2129 2073
+ 2077 2076
+ 1954 138
+ 2132 2082
= 2133 1
+ 1772 2080
+ 1954 2090
+ 1954 1
+ 2082 2137
= 2136 2138
* 69 319
+ 2140 8
+ 2140 1
+ 5 2142
= 2141 2143
all 2144
spec 34 1772 268
spec 2145 2076 2146
spec 2139 70 2147
+ 1772 2119
+ 138 2082
+ 1954 2150
= 2151 2137
refl 2149
law 2153
subst 2152 2119 2080 2120 2154
+ 2132 1
+ 1954 1972
= 2156 2157
+ 2140 5
+ 2159 1
= 2160 2141
all 2161
spec 23 1772 268
spec 2162 70 2163
spec 2158 2076 2164
subst 2134 2149 2135 2155 2165
subst 2134 2135 2078 2148 2166
+ 2077 1165
+ 2132 422
= 2169 2156
refl 2168
law 2171
subst 2170 1165 2076 2122 2172
+ 1 422
= 1935 2174
= 1934 1
= 1934 1972
refl 1932
law 2178
subst 2177 842 1772 1996 2179
subst 2176 2086 2077 2095 2180
refl 1933
law 2182
subst 2175 1932 2077 2181 2183
subst 1936 2168 2131 2173 2184
subst 1936 2131 2078 2167 2185
subst 1936 2078 1937 2130 2186
subst 1936 1937 1921 2075 2187
= 1930 2174
refl 1927
law 2190
subst 2189 1926 1932 268 2191
subst 1931 1933 1921 2188 2192
+ 1824 138
+ 2076 2194
= 1 1930
+ 2194 2076
* 69 257
+ 2198 243
+ 2199 2082
= 2200 1
+ 2076 138
+ 1824 2202
+ 2198 2090
+ 2198 1
+ 2082 2205
= 2204 2206
* 70 319
+ 2208 8
+ 2208 1
+ 5 2210
= 2209 2211
all 2212
spec 34 1824 268
spec 2213 2076 2214
spec 2207 138 2215
+ 138 2076
+ 1824 2217
+ 243 2082
+ 2198 2219
= 2220 2205
+ 243 1
+ 1 243
= 2222 2223
spec 15 138 268
spec 2224 2076 2225
refl 2218
law 2227
subst 2221 2217 2202 2226 2228
+ 2199 1
+ 2198 2222
= 2230 2231
+ 2208 5
+ 2233 1
= 2234 2209
all 2235
spec 23 1824 268
spec 2236 138 2237
spec 2232 2076 2238
subst 2201 2218 2203 2229 2239
subst 2201 2203 2195 2216 2240
+ 2194 1165
+ 2199 422
= 2243 2230
refl 2242
law 2245
subst 2244 1165 2076 2122 2246
= 1929 1
+ 138 1824
spec 2224 1824 2225
= 1929 2222
spec 1994 73 1995
refl 1926
law 2253
subst 2251 1925 1824 2252 2254
subst 2248 2249 2194 2250 2255
subst 2189 1926 2194 2256 2191
subst 1931 2242 2197 2247 2257
subst 1931 2197 2195 2241 2258
subst 2196 1927 2195 2259 2191
+ 2076 1824
+ 138 2261
+ 2082 2198
+ 243 2263
= 2264 1
+ 2076 2249
+ 243 2198
+ 2082 2267
= 2268 2090
refl 2266
law 2270
subst 2269 2249 2194 2250 2271
+ 243 2090
+ 2082 2222
= 2273 2274
+ 257 8
+ 257 1
+ 5 2277
= 2276 2278
all 2279
spec 34 138 268
spec 2280 2076 2281
spec 2275 1824 2282
subst 2265 2266 2195 2272 2283
= 1911 2222
= 1910 1
* 243 1984
+ 17 69
* 257 2288
= 2289 1
+ 1165 1925
+ 422 1928
= 2292 1
+ 2076 1925
+ 2082 1928
= 2295 2090
refl 2294
law 2297
subst 2296 1925 1824 2252 2298
+ 1 1928
= 2292 2300
refl 2291
law 2302
subst 2301 1165 2076 2122 2303
subst 2293 2294 2261 2299 2304
* 257 25
+ 422 1196
= 2306 2307
spec 2013 5 2014
spec 2308 73 2309
subst 2290 2291 2261 2305 2310
= 1910 1196
spec 1555 5 1556
refl 1918
law 2314
subst 2312 1916 1984 2313 2315
subst 2286 2287 2261 2311 2316
refl 1919
law 2318
subst 2285 1918 2261 2317 2319
subst 1924 2262 2195 2284 2320
subst 1924 2195 1927 2260 2321
subst 1924 1927 1921 2193 2322
mp 1922 1923 2323
intro 2324
mp 1915 1917 2325
intro 2326
mp 1909 268 2327
intro 2328
gen 2329
mp 1889 268 2330
intro 2331
dne 2332
mp 1900 268 2333
intro 2334
gen 2335
mp 1892 268 2336
intro 2337
dne 2338
mp 1885 268 2339
intro 2340
gen 2341
mp 79 268 2342
intro 2343
dne 2344
mp 1877 268 2345
intro 2346
gen 2347
mp 82 268 2348
intro 2349
dne 2350
intro 2351
intro 2352
gen 2353
gen 2354
gen 2355
gen 2356
mp 105 1869 2357
intro 2358
s 1
* 50 2360
* 5 2360
* 17 2362
= 2361 2363
imp 65 2364
all 2365
* 40 0
* 1 0
* 5 2368
= 2367 2369
ind 65
* 50 0
= 2372 1
= 0 1
= 1126 51
= 1 1134
mul0 1
law 2377
refl 2368
law 2379
subst 2376 2368 0 2378 2380
refl 1134
law 2382
subst 2375 0 2368 2381 2383
= 1 1126
mul0 5
law 2386
subst 2385 1134 0 2387 2383
subst 2374 1134 2369 2384 2388
mul0 40
law 2390
subst 2373 0 2369 2389 2391
mp 2370 2371 2392
* 108 6
= 2394 1
+ 63 50
* 108 5
+ 2397 108
= 2398 1
+ 64 50
* 73 50
+ 2401 108
= 2402 1
+ 40 5
* 17 2404
+ 50 17
* 73 2406
= 2407 178
* 17 6
= 1 2409
mulS 5 1
law 2411
refl 2362
law 2413
subst 2410 2362 2404 2412 2414
refl 2405
law 2416
subst 2408 2404 2362 2415 2417
= 1 2407
+ 50 1
* 73 2420
+ 2401 178
= 2421 2422
spec 1545 40 1546
spec 2423 5 2424
subst 2419 2405 2400 2425 2417
subst 2403 2405 2363 2418 2426
+ 1 108
= 2398 2428
refl 2396
law 2430
subst 2429 63 64 268 2431
subst 2399 2400 2363 2427 2432
mulS 50 1
law 2434
subst 2395 2396 2363 2433 2435
intro 2436
gen 2437
mp 2366 2393 2438
gen 2439
gen 2440
mp 68 2359 2441
intro 2442
= 222 1
* 1 18
* 5 221
= 2446 1
+ 1437 45
+ 1439 1590
= 2449 1
+ 51 45
+ 176 1590
+ 176 1
= 2452 2453
spec 47 1 268
spec 46 5 2455
refl 2451
law 2457
subst 2454 45 40 2456 2458
+ 1 1590
= 2449 2460
spec 46 17 2455
refl 2448
law 2463
subst 2461 1437 51 2462 2464
subst 2450 2451 58 2459 2465
* 5 2019
+ 1439 40
= 2467 2468
spec 55 1 268
spec 54 17 2470
spec 2469 5 2471
subst 2447 2448 58 2466 2472
* 1 221
= 226 2474
spec 47 18 268
spec 2475 1 2476
subst 2444 2445 58 2473 2477
gen 2478
gen 2479
gen 2480
mp 62 2443 2481
intro 2482
+ 5 2360
* 17 2484
* 17 2360
+ 50 2486
= 2485 2487
imp 53 2488
all 2489
+ 1 0
* 5 2491
+ 40 1134
= 2492 2493
ind 53
+ 5 0
* 17 2496
= 2497 1
= 50 1
+ 40 0
+ 50 0
= 2501 2420
refl 2500
law 2503
subst 2502 0 1134 2388 2504
= 1 2501
add0 40
law 2507
subst 2506 2500 40 2508 2504
subst 2499 2500 2493 2505 2509
= 2497 51
add0 1
law 2512
refl 2492
law 2514
subst 2511 2491 1 2513 2515
subst 2498 40 2493 2510 2516
mp 2494 2495 2517
+ 17 6
* 73 2519
= 2520 1
* 17 9
s 18
* 73 2523
= 2524 1
+ 49 17
* 73 18
+ 2527 73
= 2528 1
+ 52 17
+ 108 176
+ 2531 73
= 2532 1
+ 51 17
+ 50 2534
+ 176 73
+ 108 2536
+ 108 1
= 2537 2538
* 73 6
= 1 2540
mulS 17 1
law 2542
refl 2486
law 2544
subst 2541 2486 2534 2543 2545
refl 2535
law 2547
subst 2539 2534 2486 2546 2548
+ 2531 1
+ 108 2453
= 2550 2551
+ 1148 5
+ 2553 1
+ 1148 8
= 2554 2555
all 2556
spec 23 50 268
spec 2557 51 2558
spec 2552 17 2559
subst 2533 2535 2487 2549 2560
= 2528 2020
refl 2526
law 2563
subst 2562 49 52 268 2564
subst 2529 2530 2487 2561 2565
mulS 17 8
law 2567
subst 2525 2526 2487 2566 2568
= 2520 178
addS 5 1
law 2571
refl 2485
law 2573
subst 2570 2484 9 2572 2574
subst 2521 2522 2487 2569 2575
intro 2576
gen 2577
mp 2490 2518 2578
gen 2579
gen 2580
mp 56 2483 2581
intro 2582
* 2360 5
= 2362 2584
imp 46 2585
all 2586
= 2368 36
ind 46
= 1134 1
* 0 5
= 1 2591
spec 37 1 268
refl 36
law 2594
subst 2592 36 0 2593 2595
subst 2590 0 36 2596 2378
mp 2588 2589 2597
= 2409 1
= 2406 1
+ 45 5
* 6 17
= 1 2602
spec 43 1 268
spec 42 5 2604
refl 2584
law 2606
subst 2603 2584 2601 2605 2607
= 2406 1982
refl 2404
law 2610
subst 2609 40 45 268 2611
subst 2600 2601 2584 2608 2612
subst 2599 2404 2584 2613 2412
intro 2614
gen 2615
mp 2587 2598 2616
gen 2617
mp 48 2583 2618
intro 2619
* 6 2360
+ 2362 2360
= 2621 2622
imp 42 2623
all 2624
* 2360 0
+ 2368 0
= 2626 2627
ind 42
* 6 0
= 2630 1
+ 1134 0
= 1 2632
add0 2368
law 2634
refl 2627
law 2636
subst 2633 2627 2368 2635 2637
subst 2374 2368 2627 2638 2381
mul0 2360
law 2640
subst 2631 0 2627 2639 2641
mp 2628 2629 2642
s 17
* 2644 6
= 2645 1
+ 39 6
* 2644 5
+ 2648 2644
= 2649 1
+ 41 6
+ 50 5
+ 2652 2644
= 2653 1
+ 41 5
s 2655
+ 2652 17
s 2657
= 2658 1
+ 2404 1
s 2660
+ 2406 5
s 2662
= 2663 1
+ 2404 2360
+ 2406 6
+ 1 6
= 2666 2667
refl 2665
law 2669
subst 2668 2404 2362 2415 2670
= 1 2666
addS 2404 1
law 2673
subst 2672 2665 2661 2674 2670
subst 2664 2665 2622 2671 2675
= 2658 2360
+ 2652 1
+ 2420 5
= 2678 2679
+ 108 5
+ 2681 1
+ 2538 5
= 2682 2683
all 2684
spec 29 40 268
spec 2685 1 2686
spec 2680 5 2687
refl 2656
law 2689
subst 2677 2655 2660 2688 2690
subst 2659 2661 2622 2676 2691
addS 41 5
law 2693
subst 2654 2656 2622 2692 2694
+ 1 2644
= 2649 2696
refl 2647
law 2698
subst 2697 39 41 268 2699
subst 2650 2651 2622 2695 2700
mulS 6 1
law 2702
subst 2646 2647 2622 2701 2703
intro 2704
gen 2705
mp 2625 2643 2706
gen 2707
mp 44 2620 2708
intro 2709
* 0 2360
= 2711 0
imp 37 2712
all 2713
* 0 0
= 2715 0
ind 37
mul0 0
law 2718
mp 2716 2717 2719
* 0 6
= 2721 1
+ 36 0
+ 2591 0
= 2724 1
add0 36
law 2726
subst 2725 36 0 268 2727
mulS 0 1
law 2729
subst 2722 2723 0 2728 2730
intro 2731
gen 2732
mp 2714 2720 2733
mp 38 2710 2734
intro 2735
+ 73 18
= 2737 1
+ 221 5
= 2739 1
+ 5 17
+ 2741 1
+ 17 73
+ 2743 1
+ 17 2019
= 2744 2745
+ 1916 1
+ 73 8
= 2747 2748
all 2749
spec 23 5 268
spec 2750 17 2751
spec 2746 1 2752
= 2739 13
spec 2021 5 2022
refl 19
law 2756
subst 2754 18 2741 2755 2757
subst 2740 2742 31 2753 2758
= 1 2739
+ 221 1
+ 73 25
= 2761 2762
+ 69 5
+ 2764 1
+ 69 8
= 2765 2766
all 2767
spec 23 17 268
spec 2768 5 2769
spec 2763 1 2770
subst 2760 19 20 2771 2757
subst 2738 19 31 2759 2772
gen 2773
gen 2774
gen 2775
mp 35 2736 2776
intro 2777
+ 17 13
+ 1916 17
= 1 2780
spec 2768 1 2769
spec 2749 5 2782
refl 26
law 2784
subst 2781 26 2779 2783 2785
= 2737 2019
= 25 1982
spec 15 5 268
spec 2788 1 2789
refl 20
law 2791
subst 2787 8 13 2790 2792
subst 2738 2779 26 2786 2793
subst 2740 20 26 2794 2771
gen 2795
gen 2796
gen 2797
mp 30 2778 2798
intro 2799
+ 18 2360
+ 17 2484
= 2801 2802
imp 21 2803
all 2804
+ 8 0
+ 5 2491
= 2806 2807
ind 21
+ 18 0
= 2810 1
= 18 25
= 1 2496
refl 2491
law 2814
subst 2813 2491 1 2513 2815
refl 8
law 2817
subst 2812 1 2491 2816 2818
add0 8
law 2820
subst 2811 8 2807 2819 2821
mp 2808 2809 2822
+ 221 6
= 2824 1
s 19
s 2739
= 2827 1
s 20
s 2737
= 2830 1
+ 17 9
+ 73 2523
= 2833 2019
= 1 2519
refl 2484
law 2836
subst 2835 2484 9 2572 2837
refl 2832
law 2839
subst 2834 9 2484 2838 2840
= 1 2833
addS 17 8
law 2843
subst 2842 2832 2829 2844 2840
subst 2831 2832 2802 2841 2845
= 2827 2360
refl 2826
law 2848
subst 2847 19 20 268 2849
subst 2828 2829 2802 2846 2850
addS 18 1
law 2852
subst 2825 2826 2802 2851 2853
intro 2854
gen 2855
mp 2805 2823 2856
gen 2857
gen 2858
mp 24 2800 2859
intro 2860
+ 2360 5
= 2484 2862
imp 14 2863
all 2864
= 2491 2
ind 14
= 2496 1
+ 0 5
= 1 2869
spec 3 1 268
refl 2
law 2872
subst 2870 2 1 2871 2873
subst 2868 1 2 2874 2513
mp 2866 2867 2875
= 2519 1
= 2523 1
s 13
+ 6 17
= 1 2880
spec 11 1 268
spec 10 5 2882
refl 2862
law 2884
subst 2881 2862 2879 2883 2885
= 2523 2360
refl 9
law 2888
subst 2887 8 13 268 2889
subst 2878 2879 2862 2886 2890
subst 2877 9 2862 2891 2572
intro 2892
gen 2893
mp 2865 2876 2894
gen 2895
mp 16 2861 2896
intro 2897
+ 6 2360
s 2484
= 2899 2900
imp 10 2901
all 2902
+ 2360 0
s 2491
= 2904 2905
ind 10
+ 6 0
= 2908 1
= 6 2360
refl 2360
law 2911
subst 2910 1 2491 2816 2912
add0 2360
law 2914
subst 2909 2360 2905 2913 2915
mp 2906 2907 2916
+ 2644 6
= 2918 1
s 7
+ 2644 5
s 2921
= 2922 1
s 9
s 2523
= 2925 2360
refl 2924
law 2927
subst 2926 9 2484 2838 2928
= 2922 2360
refl 2920
law 2931
subst 2930 7 9 268 2932
subst 2923 2924 2900 2929 2933
addS 6 1
law 2935
subst 2919 2920 2900 2934 2936
intro 2937
gen 2938
mp 2903 2917 2939
gen 2940
mp 12 2898 2941
intro 2942
+ 0 2360
= 2944 2360
imp 3 2945
all 2946
+ 0 0
= 2948 0
ind 3
add0 0
law 2951
mp 2949 2950 2952
+ 0 6
= 2954 1
s 2
s 2869
= 2957 2360
refl 2956
law 2959
subst 2958 2 1 268 2960
addS 0 1
law 2962
subst 2955 2956 2360 2961 2963
intro 2964
gen 2965
mp 2947 2953 2966
mp 4 2943 2967"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n3 * n4) = 0) → ((((n1 * n1) + n4) = ((n0 * (n2 * n2)) + n3)) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((n1 * n1) + ((n3 + n4) * n5)) = ((n0 * (n2 * n2)) + ((n3 + n4) * n6))) → False)) → False) → False)) → False)))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n5 * n6) = 0) → ((((n1 * n1) + n6) = ((n0 * (n2 * n2)) + n5)) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n1 + ((n5 + n6) * n7)) = (n3 + ((n5 + n6) * n8))) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n2 + ((n5 + n6) * n7)) = (n4 + ((n5 + n6) * n8))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, ((((n1 * n3) + ((n5 + n6) * n7)) = ((n0 * (n2 * n4)) + ((n5 + n6) * n8))) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, ((((n1 * n4) + ((n5 + n6) * n7)) = ((n3 * n2) + ((n5 + n6) * n8))) → False)) → False) → False)) → False) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n3 * n4) = 0) → ((((n1 * n1) + n4) = ((n0 * (n2 * n2)) + n3)) → (∃ n5 : Nat, (∃ n6 : Nat, (((n1 * n1) + ((n3 + n4) * n5)) = ((n0 * (n2 * n2)) + ((n3 + n4) * n6)))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n5 * n6) = 0) → ((((n1 * n1) + n6) = ((n0 * (n2 * n2)) + n5)) → ((∃ n7 : Nat, (∃ n8 : Nat, ((n1 + ((n5 + n6) * n7)) = (n3 + ((n5 + n6) * n8))))) → ((∃ n7 : Nat, (∃ n8 : Nat, ((n2 + ((n5 + n6) * n7)) = (n4 + ((n5 + n6) * n8))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((n1 * n3) + ((n5 + n6) * n7)) = ((n0 * (n2 * n4)) + ((n5 + n6) * n8))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, (((n1 * n4) + ((n5 + n6) * n7)) = ((n3 * n2) + ((n5 + n6) * n8)))))))))))))))))) :=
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
