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
v n6
v n5
+ 4 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n9
v n7
* 12 13
* 14 14
v n10
v n8
* 17 4
* 16 18
* 19 19
+ 15 20
* 12 4
* 22 22
* 13 17
* 24 24
+ 23 25
* 0 26
* 24 22
* 22 24
+ 28 29
* 16 30
+ 27 31
+ 21 32
+ 33 0
* 19 14
* 14 19
+ 35 36
* 16 26
* 0 30
+ 38 39
+ 37 40
v n4
+ 5 42
* 43 43
+ 41 44
= 34 45
v n3
* 0 47
v n2
* 43 49
+ 48 50
+ 14 51
* 43 47
* 0 49
+ 53 54
+ 19 55
= 52 56
v n1
* 0 58
* 43 2
+ 59 60
+ 22 61
* 43 58
* 0 2
+ 63 64
+ 24 65
= 62 66
* 47 47
* 49 49
+ 68 69
* 58 58
* 2 2
+ 71 72
* 0 73
* 2 58
* 58 2
+ 75 76
* 16 77
+ 74 78
+ 70 79
+ 80 0
* 49 47
* 47 49
+ 82 83
* 16 73
* 0 77
+ 85 86
+ 84 87
+ 88 1
= 81 89
imp 67 90
imp 57 91
imp 46 92
imp 11 93
all 94
all 95
all 96
all 97
all 98
all 99
all 100
all 101
all 102
all 103
all 104"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
v n4
+ 117 1
= 118 102
imp 119 89
all 120
imp 121 89
* 117 17
+ 123 1
* 102 5
= 124 125
imp 126 89
all 127
imp 128 89
imp 98 129
imp 122 130
all 131
all 132
all 133
all 134
s 17
+ 136 1
= 137 6
imp 138 89
all 139
imp 140 89
imp 98 141
all 142
all 143
= 7 5
imp 145 89
all 146
imp 147 89
imp 148 89
all 149
= 137 5
imp 151 89
all 152
imp 153 89
imp 94 89
imp 154 155
all 156
all 157
= 1 0
imp 159 89
s 1
= 5 161
imp 162 89
all 163
imp 164 89
imp 160 165
all 166
imp 98 89
= 8 17
imp 169 89
all 170
imp 171 89
imp 168 172
all 173
all 174
= 8 0
imp 176 159
all 177
all 178
* 17 161
* 5 161
= 180 181
imp 182 37
imp 107 183
all 184
all 185
all 186
all 183
all 188
all 189
v n5
+ 191 17
+ 117 102
= 192 193
= 103 18
+ 191 1
+ 117 5
= 196 197
imp 195 198
imp 194 199
all 200
all 201
all 202
all 203
all 204
all 205
+ 5 17
+ 1 102
= 207 208
imp 195 209
all 210
all 211
all 212
all 213
v n7
+ 215 117
v n6
+ 217 191
= 216 218
+ 215 102
+ 220 118
+ 217 17
+ 191 5
+ 222 223
= 221 224
imp 195 225
imp 219 226
all 227
all 228
all 229
all 230
all 231
all 232
all 233
all 234
* 191 5
* 117 1
+ 236 237
* 102 1
+ 69 239
+ 238 240
* 117 5
* 191 1
+ 242 243
+ 125 70
+ 244 245
= 241 246
imp 194 247
all 248
all 249
all 250
all 251
all 252
all 253
* 215 102
* 217 17
+ 255 256
+ 257 244
* 217 102
* 215 17
+ 259 260
+ 261 238
= 258 262
imp 195 263
imp 219 264
all 265
all 266
all 267
all 268
all 269
all 270
all 271
all 272
= 18 103
imp 195 274
all 275
all 276
all 277
all 278
+ 51 1
= 280 17
imp 281 89
all 282
imp 283 89
= 280 5
imp 285 89
all 286
imp 287 89
= 280 69
imp 289 89
all 290
imp 291 89
imp 288 292
imp 284 293
all 294
all 295
+ 191 117
* 297 297
* 102 102
* 17 17
+ 299 300
* 5 5
* 1 1
+ 302 303
* 0 304
v n10
+ 64 59
* 306 307
+ 305 308
+ 301 309
* 298 310
* 17 102
* 102 17
+ 312 313
* 306 304
* 0 307
+ 315 316
+ 314 317
* 0 318
+ 311 319
+ 320 0
* 0 310
* 298 318
+ 322 323
+ 324 298
= 321 325
* 218 218
= 327 161
imp 328 89
all 329
= 298 0
imp 331 89
hyp
spec 166 298 333
= 0 298
= 280 327
imp 336 89
all 337
imp 338 89
= 0 1
imp 340 89
imp 288 341
spec 157 0 333
spec 342 298 343
= 280 218
imp 345 89
all 346
imp 347 89
+ 215 217
= 280 349
imp 350 89
all 351
imp 352 89
* 349 5
= 280 354
imp 355 89
all 356
imp 357 89
imp 288 358
imp 353 359
spec 295 297 333
spec 360 297 361
mp 348 362 333
mp 348 363 333
mp 339 344 364
= 1 327
refl 298
law 367
subst 366 298 0 333 368
mp 335 365 369
intro 370
mp 332 334 371
* 117 117
+ 373 299
+ 300 302
* 0 375
v n11
* 5 17
+ 378 69
* 377 379
+ 376 380
+ 374 381
+ 382 0
* 102 117
* 117 102
+ 384 385
* 377 375
* 0 379
+ 387 388
+ 386 389
+ 390 51
= 383 391
* 383 161
* 391 161
= 393 394
* 191 191
+ 396 373
* 0 301
v n12
* 399 314
+ 398 400
+ 397 401
+ 402 0
* 403 161
* 117 191
* 191 117
+ 405 406
* 399 301
* 0 314
+ 408 409
+ 407 410
+ 411 51
* 412 161
= 404 413
= 403 412
imp 414 415
* 217 217
+ 417 396
* 0 374
v n13
* 420 386
+ 419 421
+ 418 422
+ 423 0
* 424 161
= 425 181
= 424 5
imp 426 427
all 428
spec 189 383 333
spec 429 391 430
spec 416 1 431
* 403 1
* 412 1
= 433 434
* 349 349
* 403 436
= 437 1
* 327 382
* 0 390
+ 439 440
+ 441 0
* 391 327
* 436 402
* 0 411
+ 444 445
+ 446 0
= 447 1
* 0 382
* 327 390
+ 449 450
+ 451 327
* 0 402
* 436 411
+ 453 454
+ 455 436
= 456 1
* 191 377
* 191 458
* 5 459
* 5 460
* 217 377
* 191 462
* 5 463
* 5 464
* 217 462
* 5 466
* 5 467
* 17 459
* 17 469
* 17 463
* 17 471
* 17 466
* 17 473
* 117 396
* 102 475
* 191 217
* 117 477
* 102 478
* 117 417
* 102 480
+ 477 417
+ 477 482
+ 396 483
+ 481 484
+ 481 485
+ 479 486
+ 479 487
+ 479 488
+ 479 489
+ 476 490
+ 476 491
+ 474 492
+ 472 493
+ 472 494
+ 470 495
+ 468 496
+ 465 497
+ 465 498
+ 461 499
* 412 436
= 1 501
= 501 1
* 5 377
* 5 504
* 17 377
* 17 506
+ 384 384
+ 507 508
+ 505 509
+ 51 510
* 511 484
* 17 399
* 17 513
* 102 399
* 102 515
+ 405 405
+ 516 517
+ 514 518
+ 51 519
* 217 215
* 215 215
+ 521 522
+ 521 523
+ 417 524
* 520 525
= 526 1
+ 481 481
+ 479 528
+ 479 529
+ 479 530
+ 479 531
+ 476 532
+ 476 533
+ 474 534
+ 472 535
+ 472 536
+ 470 537
+ 468 538
+ 465 539
+ 465 540
+ 461 541
+ 484 542
* 217 399
* 217 544
* 17 545
* 17 546
* 215 399
* 217 548
* 17 549
* 17 550
* 215 548
* 17 552
* 17 553
* 102 545
* 102 555
* 102 549
* 102 557
* 102 552
* 102 559
* 191 417
* 117 561
* 191 521
* 117 563
* 191 522
* 117 565
+ 566 566
+ 564 567
+ 564 568
+ 564 569
+ 564 570
+ 562 571
+ 562 572
+ 560 573
+ 558 574
+ 558 575
+ 556 576
+ 554 577
+ 551 578
+ 551 579
+ 547 580
+ 525 581
= 582 1
+ 481 483
+ 481 584
+ 479 585
+ 479 586
+ 479 587
+ 479 588
+ 476 589
+ 476 590
+ 474 591
+ 472 592
+ 472 593
+ 470 594
+ 468 595
+ 465 596
+ 465 597
+ 461 598
+ 396 599
+ 566 524
+ 566 601
+ 564 602
+ 564 603
+ 564 604
+ 564 605
+ 562 606
+ 562 607
+ 560 608
+ 558 609
+ 558 610
+ 556 611
+ 554 612
+ 551 613
+ 551 614
+ 547 615
+ 417 616
= 617 1
+ 396 598
+ 461 619
+ 417 615
+ 547 621
+ 547 1
= 622 623
= 621 1
+ 396 597
+ 465 626
+ 417 614
+ 551 628
+ 551 1
= 629 630
= 628 1
+ 396 596
+ 465 633
+ 417 613
+ 551 635
= 636 630
= 635 1
+ 396 595
+ 468 639
+ 417 612
+ 554 641
+ 554 1
= 642 643
= 641 1
+ 396 594
+ 470 646
+ 417 611
+ 556 648
+ 556 1
= 649 650
= 648 1
+ 396 593
+ 472 653
+ 417 610
+ 558 655
+ 558 1
= 656 657
= 655 1
+ 396 592
+ 472 660
+ 417 609
+ 558 662
= 663 657
= 662 1
+ 396 591
+ 474 666
+ 417 608
+ 560 668
+ 560 1
= 669 670
= 668 1
+ 396 590
+ 476 673
+ 417 607
+ 562 675
+ 562 1
= 676 677
= 675 1
+ 396 589
+ 476 680
+ 417 606
+ 562 682
= 683 677
= 682 1
+ 396 588
+ 479 686
+ 417 605
+ 564 688
+ 564 1
= 689 690
= 688 1
+ 396 587
+ 479 693
+ 417 604
+ 564 695
= 696 690
= 695 1
+ 396 586
+ 479 699
+ 417 603
+ 564 701
= 702 690
= 701 1
+ 396 585
+ 479 705
+ 417 602
+ 564 707
= 708 690
= 707 1
+ 396 584
+ 481 711
+ 417 601
+ 566 713
+ 566 1
= 714 715
+ 417 715
+ 417 1
+ 566 718
= 717 719
+ 522 8
+ 522 1
+ 5 722
= 721 723
all 724
spec 34 396 333
spec 725 481 726
spec 720 483 727
refl 712
law 729
subst 716 711 485 728 730
spec 720 584 727
subst 710 712 486 731 732
refl 706
law 734
subst 709 705 486 733 735
+ 417 690
+ 564 718
= 737 738
spec 725 479 726
spec 739 585 740
subst 704 706 487 736 741
refl 700
law 743
subst 703 699 487 742 744
spec 739 586 740
subst 698 700 488 745 746
refl 694
law 748
subst 697 693 488 747 749
spec 739 587 740
subst 692 694 489 750 751
refl 687
law 753
subst 691 686 489 752 754
spec 739 588 740
subst 685 687 490 755 756
refl 681
law 758
subst 684 680 490 757 759
+ 417 677
+ 562 718
= 761 762
spec 725 476 726
spec 763 589 764
subst 679 681 491 760 765
refl 674
law 767
subst 678 673 491 766 768
spec 763 590 764
subst 672 674 492 769 770
refl 667
law 772
subst 671 666 492 771 773
+ 417 670
+ 560 718
= 775 776
spec 725 474 726
spec 777 591 778
subst 665 667 493 774 779
refl 661
law 781
subst 664 660 493 780 782
+ 417 657
+ 558 718
= 784 785
spec 725 472 726
spec 786 592 787
subst 659 661 494 783 788
refl 654
law 790
subst 658 653 494 789 791
spec 786 593 787
subst 652 654 495 792 793
refl 647
law 795
subst 651 646 495 794 796
+ 417 650
+ 556 718
= 798 799
spec 725 470 726
spec 800 594 801
subst 645 647 496 797 802
refl 640
law 804
subst 644 639 496 803 805
+ 417 643
+ 554 718
= 807 808
spec 725 468 726
spec 809 595 810
subst 638 640 497 806 811
refl 634
law 813
subst 637 633 497 812 814
+ 417 630
+ 551 718
= 816 817
spec 725 465 726
spec 818 596 819
subst 632 634 498 815 820
refl 627
law 822
subst 631 626 498 821 823
spec 818 597 819
subst 625 627 499 824 825
refl 620
law 827
subst 624 619 499 826 828
+ 417 623
+ 547 718
= 830 831
spec 725 461 726
spec 832 598 833
subst 618 620 500 829 834
+ 483 542
+ 396 836
+ 524 581
+ 417 838
= 839 718
= 838 1
+ 481 482
+ 481 842
+ 479 843
+ 479 844
+ 479 845
+ 479 846
+ 476 847
+ 476 848
+ 474 849
+ 472 850
+ 472 851
+ 470 852
+ 468 853
+ 465 854
+ 465 855
+ 461 856
+ 477 857
+ 566 523
+ 566 859
+ 564 860
+ 564 861
+ 564 862
+ 564 863
+ 562 864
+ 562 865
+ 560 866
+ 558 867
+ 558 868
+ 556 869
+ 554 870
+ 551 871
+ 551 872
+ 547 873
+ 521 874
= 875 1
+ 477 856
+ 461 877
+ 521 873
+ 547 879
= 880 623
= 879 1
+ 477 855
+ 465 883
+ 521 872
+ 551 885
= 886 630
= 885 1
+ 477 854
+ 465 889
+ 521 871
+ 551 891
= 892 630
= 891 1
+ 477 853
+ 468 895
+ 521 870
+ 554 897
= 898 643
= 897 1
+ 477 852
+ 470 901
+ 521 869
+ 556 903
= 904 650
= 903 1
+ 477 851
+ 472 907
+ 521 868
+ 558 909
= 910 657
= 909 1
+ 477 850
+ 472 913
+ 521 867
+ 558 915
= 916 657
= 915 1
+ 477 849
+ 474 919
+ 521 866
+ 560 921
= 922 670
= 921 1
+ 477 848
+ 476 925
+ 521 865
+ 562 927
= 928 677
= 927 1
+ 477 847
+ 476 931
+ 521 864
+ 562 933
= 934 677
= 933 1
+ 477 846
+ 479 937
+ 521 863
+ 564 939
= 940 690
= 939 1
+ 477 845
+ 479 943
+ 521 862
+ 564 945
= 946 690
= 945 1
+ 477 844
+ 479 949
+ 521 861
+ 564 951
= 952 690
= 951 1
+ 477 843
+ 479 955
+ 521 860
+ 564 957
= 958 690
= 957 1
+ 477 842
+ 481 961
+ 521 859
+ 566 963
= 964 715
+ 521 715
+ 521 1
+ 566 967
= 966 968
v n8
* 215 970
+ 971 8
+ 971 1
+ 5 973
= 972 974
all 975
spec 34 477 333
spec 976 481 977
spec 969 482 978
refl 962
law 980
subst 965 961 584 979 981
spec 969 842 978
subst 960 962 585 982 983
refl 956
law 985
subst 959 955 585 984 986
+ 521 690
+ 564 967
= 988 989
spec 976 479 977
spec 990 843 991
subst 954 956 586 987 992
refl 950
law 994
subst 953 949 586 993 995
spec 990 844 991
subst 948 950 587 996 997
refl 944
law 999
subst 947 943 587 998 1000
spec 990 845 991
subst 942 944 588 1001 1002
refl 938
law 1004
subst 941 937 588 1003 1005
spec 990 846 991
subst 936 938 589 1006 1007
refl 932
law 1009
subst 935 931 589 1008 1010
+ 521 677
+ 562 967
= 1012 1013
spec 976 476 977
spec 1014 847 1015
subst 930 932 590 1011 1016
refl 926
law 1018
subst 929 925 590 1017 1019
spec 1014 848 1015
subst 924 926 591 1020 1021
refl 920
law 1023
subst 923 919 591 1022 1024
+ 521 670
+ 560 967
= 1026 1027
spec 976 474 977
spec 1028 849 1029
subst 918 920 592 1025 1030
refl 914
law 1032
subst 917 913 592 1031 1033
+ 521 657
+ 558 967
= 1035 1036
spec 976 472 977
spec 1037 850 1038
subst 912 914 593 1034 1039
refl 908
law 1041
subst 911 907 593 1040 1042
spec 1037 851 1038
subst 906 908 594 1043 1044
refl 902
law 1046
subst 905 901 594 1045 1047
+ 521 650
+ 556 967
= 1049 1050
spec 976 470 977
spec 1051 852 1052
subst 900 902 595 1048 1053
refl 896
law 1055
subst 899 895 595 1054 1056
+ 521 643
+ 554 967
= 1058 1059
spec 976 468 977
spec 1060 853 1061
subst 894 896 596 1057 1062
refl 890
law 1064
subst 893 889 596 1063 1065
+ 521 630
+ 551 967
= 1067 1068
spec 976 465 977
spec 1069 854 1070
subst 888 890 597 1066 1071
refl 884
law 1073
subst 887 883 597 1072 1074
spec 1069 855 1070
subst 882 884 598 1075 1076
refl 878
law 1078
subst 881 877 598 1077 1079
+ 521 623
+ 547 967
= 1081 1082
spec 976 461 977
spec 1083 856 1084
subst 876 878 599 1080 1085
+ 482 542
+ 477 1087
+ 523 581
+ 521 1089
= 1090 967
= 1089 1
+ 481 417
+ 481 1093
+ 479 1094
+ 479 1095
+ 479 1096
+ 479 1097
+ 476 1098
+ 476 1099
+ 474 1100
+ 472 1101
+ 472 1102
+ 470 1103
+ 468 1104
+ 465 1105
+ 465 1106
+ 461 1107
+ 477 1108
+ 566 522
+ 566 1110
+ 564 1111
+ 564 1112
+ 564 1113
+ 564 1114
+ 562 1115
+ 562 1116
+ 560 1117
+ 558 1118
+ 558 1119
+ 556 1120
+ 554 1121
+ 551 1122
+ 551 1123
+ 547 1124
+ 521 1125
= 1126 1
+ 477 1107
+ 461 1128
+ 521 1124
+ 547 1130
= 1131 623
= 1130 1
+ 477 1106
+ 465 1134
+ 521 1123
+ 551 1136
= 1137 630
= 1136 1
+ 477 1105
+ 465 1140
+ 521 1122
+ 551 1142
= 1143 630
= 1142 1
+ 477 1104
+ 468 1146
+ 521 1121
+ 554 1148
= 1149 643
= 1148 1
+ 477 1103
+ 470 1152
+ 521 1120
+ 556 1154
= 1155 650
= 1154 1
+ 477 1102
+ 472 1158
+ 521 1119
+ 558 1160
= 1161 657
= 1160 1
+ 477 1101
+ 472 1164
+ 521 1118
+ 558 1166
= 1167 657
= 1166 1
+ 477 1100
+ 474 1170
+ 521 1117
+ 560 1172
= 1173 670
= 1172 1
+ 477 1099
+ 476 1176
+ 521 1116
+ 562 1178
= 1179 677
= 1178 1
+ 477 1098
+ 476 1182
+ 521 1115
+ 562 1184
= 1185 677
= 1184 1
+ 477 1097
+ 479 1188
+ 521 1114
+ 564 1190
= 1191 690
= 1190 1
+ 477 1096
+ 479 1194
+ 521 1113
+ 564 1196
= 1197 690
= 1196 1
+ 477 1095
+ 479 1200
+ 521 1112
+ 564 1202
= 1203 690
= 1202 1
+ 477 1094
+ 479 1206
+ 521 1111
+ 564 1208
= 1209 690
= 1208 1
+ 477 1093
+ 481 1212
+ 521 1110
+ 566 1214
= 1215 715
spec 969 417 978
refl 1213
law 1218
subst 1216 1212 842 1217 1219
spec 969 1093 978
subst 1211 1213 843 1220 1221
refl 1207
law 1223
subst 1210 1206 843 1222 1224
spec 990 1094 991
subst 1205 1207 844 1225 1226
refl 1201
law 1228
subst 1204 1200 844 1227 1229
spec 990 1095 991
subst 1199 1201 845 1230 1231
refl 1195
law 1233
subst 1198 1194 845 1232 1234
spec 990 1096 991
subst 1193 1195 846 1235 1236
refl 1189
law 1238
subst 1192 1188 846 1237 1239
spec 990 1097 991
subst 1187 1189 847 1240 1241
refl 1183
law 1243
subst 1186 1182 847 1242 1244
spec 1014 1098 1015
subst 1181 1183 848 1245 1246
refl 1177
law 1248
subst 1180 1176 848 1247 1249
spec 1014 1099 1015
subst 1175 1177 849 1250 1251
refl 1171
law 1253
subst 1174 1170 849 1252 1254
spec 1028 1100 1029
subst 1169 1171 850 1255 1256
refl 1165
law 1258
subst 1168 1164 850 1257 1259
spec 1037 1101 1038
subst 1163 1165 851 1260 1261
refl 1159
law 1263
subst 1162 1158 851 1262 1264
spec 1037 1102 1038
subst 1157 1159 852 1265 1266
refl 1153
law 1268
subst 1156 1152 852 1267 1269
spec 1051 1103 1052
subst 1151 1153 853 1270 1271
refl 1147
law 1273
subst 1150 1146 853 1272 1274
spec 1060 1104 1061
subst 1145 1147 854 1275 1276
refl 1141
law 1278
subst 1144 1140 854 1277 1279
spec 1069 1105 1070
subst 1139 1141 855 1280 1281
refl 1135
law 1283
subst 1138 1134 855 1282 1284
spec 1069 1106 1070
subst 1133 1135 856 1285 1286
refl 1129
law 1288
subst 1132 1128 856 1287 1289
spec 1083 1107 1084
subst 1127 1129 857 1290 1291
+ 417 542
+ 477 1293
+ 522 581
+ 521 1295
= 1296 967
= 1295 1
+ 417 541
+ 461 1299
+ 522 580
+ 547 1301
= 1302 623
= 1301 1
+ 417 540
+ 465 1305
+ 522 579
+ 551 1307
= 1308 630
= 1307 1
+ 417 539
+ 465 1311
+ 522 578
+ 551 1313
= 1314 630
= 1313 1
+ 417 538
+ 468 1317
+ 522 577
+ 554 1319
= 1320 643
= 1319 1
+ 417 537
+ 470 1323
+ 522 576
+ 556 1325
= 1326 650
= 1325 1
+ 417 536
+ 472 1329
+ 522 575
+ 558 1331
= 1332 657
= 1331 1
+ 417 535
+ 472 1335
+ 522 574
+ 558 1337
= 1338 657
= 1337 1
+ 417 534
+ 474 1341
+ 522 573
+ 560 1343
= 1344 670
= 1343 1
+ 417 533
+ 476 1347
+ 522 572
+ 562 1349
= 1350 677
= 1349 1
+ 417 532
+ 476 1353
+ 522 571
+ 562 1355
= 1356 677
= 1355 1
+ 417 531
+ 479 1359
+ 522 570
+ 564 1361
= 1362 690
= 1361 1
+ 417 530
+ 479 1365
+ 522 569
+ 564 1367
= 1368 690
= 1367 1
+ 417 529
+ 479 1371
+ 522 568
+ 564 1373
= 1374 690
= 1373 1
+ 417 528
+ 479 1377
+ 522 567
+ 564 1379
= 1380 690
= 1379 1
+ 417 481
+ 481 1383
+ 522 566
+ 566 1385
= 1386 715
+ 1 522
= 722 1388
spec 15 417 333
spec 1389 481 1390
refl 1384
law 1392
subst 1387 1383 1093 1391 1393
+ 522 715
+ 566 722
= 1395 1396
* 970 970
+ 1398 8
+ 1398 1
+ 5 1400
= 1399 1401
all 1402
spec 34 417 333
spec 1403 481 1404
spec 1397 481 1405
subst 1382 1384 1094 1394 1406
refl 1378
law 1408
subst 1381 1377 1094 1407 1409
+ 522 690
+ 564 722
= 1411 1412
spec 1403 479 1404
spec 1413 528 1414
subst 1376 1378 1095 1410 1415
refl 1372
law 1417
subst 1375 1371 1095 1416 1418
spec 1413 529 1414
subst 1370 1372 1096 1419 1420
refl 1366
law 1422
subst 1369 1365 1096 1421 1423
spec 1413 530 1414
subst 1364 1366 1097 1424 1425
refl 1360
law 1427
subst 1363 1359 1097 1426 1428
spec 1413 531 1414
subst 1358 1360 1098 1429 1430
refl 1354
law 1432
subst 1357 1353 1098 1431 1433
+ 522 677
+ 562 722
= 1435 1436
spec 1403 476 1404
spec 1437 532 1438
subst 1352 1354 1099 1434 1439
refl 1348
law 1441
subst 1351 1347 1099 1440 1442
spec 1437 533 1438
subst 1346 1348 1100 1443 1444
refl 1342
law 1446
subst 1345 1341 1100 1445 1447
+ 522 670
+ 560 722
= 1449 1450
spec 1403 474 1404
spec 1451 534 1452
subst 1340 1342 1101 1448 1453
refl 1336
law 1455
subst 1339 1335 1101 1454 1456
+ 522 657
+ 558 722
= 1458 1459
spec 1403 472 1404
spec 1460 535 1461
subst 1334 1336 1102 1457 1462
refl 1330
law 1464
subst 1333 1329 1102 1463 1465
spec 1460 536 1461
subst 1328 1330 1103 1466 1467
refl 1324
law 1469
subst 1327 1323 1103 1468 1470
+ 522 650
+ 556 722
= 1472 1473
spec 1403 470 1404
spec 1474 537 1475
subst 1322 1324 1104 1471 1476
refl 1318
law 1478
subst 1321 1317 1104 1477 1479
+ 522 643
+ 554 722
= 1481 1482
spec 1403 468 1404
spec 1483 538 1484
subst 1316 1318 1105 1480 1485
refl 1312
law 1487
subst 1315 1311 1105 1486 1488
+ 522 630
+ 551 722
= 1490 1491
spec 1403 465 1404
spec 1492 539 1493
subst 1310 1312 1106 1489 1494
refl 1306
law 1496
subst 1309 1305 1106 1495 1497
spec 1492 540 1493
subst 1304 1306 1107 1498 1499
refl 1300
law 1501
subst 1303 1299 1107 1500 1502
+ 522 623
+ 547 722
= 1504 1505
spec 1403 461 1404
spec 1506 541 1507
subst 1298 1300 1108 1503 1508
refl 1294
law 1510
subst 1297 1293 1108 1509 1511
+ 523 1
+ 521 722
= 1513 1514
+ 971 5
+ 1516 1
= 1517 972
all 1518
spec 23 477 333
spec 1519 417 1520
spec 1515 542 1521
subst 1092 1294 1109 1512 1522
subst 1092 1109 857 1292 1523
refl 1088
law 1525
subst 1091 1087 857 1524 1526
+ 524 1
+ 521 1513
= 1528 1529
spec 1519 482 1520
spec 1530 542 1531
subst 841 1088 858 1527 1532
subst 841 858 599 1086 1533
refl 837
law 1535
subst 840 836 599 1534 1536
+ 525 1
+ 417 1528
= 1538 1539
+ 522 5
+ 1541 1
= 1542 721
all 1543
spec 23 396 333
spec 1544 483 1545
spec 1540 542 1546
subst 583 837 600 1537 1547
subst 583 600 500 835 1548
* 51 484
* 510 484
+ 1550 1551
* 51 525
* 519 525
+ 1553 1554
= 1555 1
+ 484 1551
+ 525 1554
= 1558 1538
= 1554 1
+ 465 468
+ 465 1561
+ 461 1562
+ 1563 538
+ 551 554
+ 551 1565
+ 547 1566
+ 1567 577
= 1568 1
+ 1562 538
+ 461 1570
+ 1566 577
+ 547 1572
= 1573 623
= 1572 1
+ 1561 538
+ 465 1576
+ 1565 577
+ 551 1578
= 1579 630
+ 1565 1
+ 551 643
= 1581 1582
* 970 420
* 215 1584
* 102 1585
* 102 1586
+ 1587 5
+ 1588 1
+ 1587 8
= 1589 1590
all 1591
spec 23 465 333
spec 1592 468 1593
spec 1583 538 1594
refl 1577
law 1596
subst 1580 1576 540 1595 1597
+ 1566 1
+ 551 1581
= 1599 1600
spec 1592 1561 1593
spec 1601 538 1602
subst 1575 1577 541 1598 1603
refl 1571
law 1605
subst 1574 1570 541 1604 1606
+ 1567 1
+ 547 1599
= 1608 1609
* 215 420
* 215 1611
* 102 1612
* 102 1613
+ 1614 5
+ 1615 1
+ 1614 8
= 1616 1617
all 1618
spec 23 461 333
spec 1619 1562 1620
spec 1610 538 1621
subst 1569 1571 542 1607 1622
* 505 484
* 509 484
+ 1624 1625
* 514 525
* 518 525
+ 1627 1628
= 1629 1
+ 1563 1625
+ 1567 1628
= 1632 1608
= 1628 1
+ 472 474
+ 472 1635
+ 470 1636
+ 1637 534
+ 558 560
+ 558 1639
+ 556 1640
+ 1641 573
= 1642 1
+ 1636 534
+ 470 1644
+ 1640 573
+ 556 1646
= 1647 650
= 1646 1
+ 1635 534
+ 472 1650
+ 1639 573
+ 558 1652
= 1653 657
+ 1639 1
+ 558 670
= 1655 1656
* 117 1585
* 117 1658
+ 1659 5
+ 1660 1
+ 1659 8
= 1661 1662
all 1663
spec 23 472 333
spec 1664 474 1665
spec 1657 534 1666
refl 1651
law 1668
subst 1654 1650 536 1667 1669
+ 1640 1
+ 558 1655
= 1671 1672
spec 1664 1635 1665
spec 1673 534 1674
subst 1649 1651 537 1670 1675
refl 1645
law 1677
subst 1648 1644 537 1676 1678
+ 1641 1
+ 556 1671
= 1680 1681
* 117 1612
* 117 1683
+ 1684 5
+ 1685 1
+ 1684 8
= 1686 1687
all 1688
spec 23 470 333
spec 1689 1636 1690
spec 1682 534 1691
subst 1643 1645 538 1679 1692
* 507 484
* 508 484
+ 1694 1695
* 516 525
* 517 525
+ 1697 1698
= 1699 1
+ 1637 1695
+ 1641 1698
= 1702 1680
= 1698 1
+ 479 481
+ 479 1705
+ 476 1706
+ 1707 1707
+ 564 566
+ 564 1709
+ 562 1710
+ 1711 1711
= 1712 1
+ 1706 1707
+ 476 1714
+ 1710 1711
+ 562 1716
= 1717 677
= 1716 1
+ 476 531
+ 479 1720
+ 564 677
+ 562 690
= 1722 1723
* 217 971
* 191 1725
+ 1726 8
+ 1726 1
+ 5 1728
= 1727 1729
all 1730
spec 34 479 333
spec 1731 476 1732
spec 1724 531 1733
+ 1705 1707
+ 479 1735
+ 1709 1711
+ 564 1737
= 1738 690
= 1737 1
+ 476 530
+ 479 1741
spec 1724 530 1733
+ 481 1707
+ 479 1744
+ 566 1711
+ 564 1746
= 1747 690
= 1746 1
+ 481 1706
+ 476 1750
+ 566 1710
+ 562 1752
= 1753 677
= 1752 1
+ 481 1705
+ 479 1756
+ 566 1709
+ 564 1758
= 1759 690
+ 566 690
+ 564 715
= 1761 1762
* 217 1398
* 191 1764
+ 1765 8
+ 1765 1
+ 5 1767
= 1766 1768
all 1769
spec 34 481 333
spec 1770 479 1771
spec 1763 481 1772
refl 1757
law 1774
subst 1760 1756 529 1773 1775
spec 1763 1705 1772
subst 1755 1757 530 1776 1777
refl 1751
law 1779
subst 1754 1750 530 1778 1780
+ 566 677
+ 562 715
= 1782 1783
spec 1770 476 1771
spec 1784 1706 1785
subst 1749 1751 1741 1781 1786
refl 1745
law 1788
subst 1748 1744 1741 1787 1789
+ 1709 1
= 1791 1762
+ 1726 5
+ 1793 1
= 1794 1727
all 1795
spec 23 479 333
spec 1796 481 1797
spec 1792 1707 1798
subst 1740 1745 1742 1790 1799
subst 1740 1742 1720 1743 1800
refl 1736
law 1802
subst 1739 1735 1720 1801 1803
+ 1710 1
+ 564 1791
= 1805 1806
spec 1796 1705 1797
spec 1807 1707 1808
subst 1719 1736 1721 1804 1809
subst 1719 1721 533 1734 1810
refl 1715
law 1812
subst 1718 1714 533 1811 1813
+ 1711 1
+ 562 1805
= 1815 1816
* 217 522
* 191 1818
+ 1819 5
+ 1820 1
+ 1819 8
= 1821 1822
all 1823
spec 23 476 333
spec 1824 1706 1825
spec 1817 1707 1826
subst 1713 1715 534 1814 1827
* 384 484
+ 1829 1829
* 405 525
+ 1831 1831
= 1832 1
+ 1707 1829
+ 1711 1831
= 1835 1815
= 1831 1
* 384 396
* 384 483
+ 1838 1839
* 405 417
* 405 524
+ 1841 1842
= 1843 1
+ 476 1839
+ 562 1842
= 1846 677
= 1842 1
* 384 477
* 384 482
+ 1849 1850
* 405 521
* 405 523
+ 1852 1853
= 1854 1
+ 479 1850
+ 564 1853
= 1857 690
= 1853 1
* 384 417
+ 1849 1860
* 405 522
+ 1852 1862
= 1863 1
+ 479 1860
+ 564 1862
= 1866 690
* 405 1
* 117 243
= 1868 1869
* 236 1
* 191 59
= 1871 1872
all 1873
spec 86 102 333
spec 1874 117 1875
spec 1870 417 1876
refl 1865
law 1878
subst 1867 1860 481 1877 1879
+ 1 1862
= 1863 1881
spec 1870 477 1876
refl 1861
law 1884
subst 1882 1849 479 1883 1885
subst 1864 1865 1705 1880 1886
* 405 967
+ 1852 1868
= 1888 1889
* 477 8
* 477 5
* 477 1
+ 1892 1893
= 1891 1894
all 1895
spec 74 384 333
spec 1896 477 1897
spec 1890 417 1898
subst 1859 1861 1705 1887 1899
refl 1856
law 1901
subst 1858 1850 1705 1900 1902
+ 1 1853
= 1854 1904
refl 1851
law 1906
subst 1905 1849 479 1883 1907
subst 1855 1856 1706 1903 1908
spec 1890 482 1898
subst 1848 1851 1706 1909 1910
refl 1845
law 1912
subst 1847 1839 1706 1911 1913
+ 1 1842
= 1843 1915
spec 1870 396 1876
refl 1840
law 1918
subst 1916 1838 476 1917 1919
subst 1844 1845 1707 1914 1920
* 405 718
+ 1841 1868
= 1922 1923
spec 1896 396 1897
spec 1924 483 1925
subst 1837 1840 1707 1921 1926
refl 1834
law 1928
subst 1836 1829 1707 1927 1929
+ 1 1831
= 1832 1931
refl 1830
law 1933
subst 1932 1829 1707 1927 1934
subst 1833 1834 1708 1930 1935
* 517 1
+ 1868 1868
= 1937 1938
+ 477 5
* 1940 1
+ 1893 59
= 1941 1942
all 1943
spec 80 384 333
spec 1944 384 1945
spec 1939 484 1946
subst 1704 1830 1708 1936 1947
subst 1704 1708 534 1828 1948
refl 1701
law 1950
subst 1703 1695 534 1949 1951
+ 1 1698
= 1699 1953
= 1697 1
* 507 396
* 507 483
+ 1956 1957
* 516 417
* 516 524
+ 1959 1960
= 1961 1
+ 470 1957
+ 556 1960
= 1964 650
= 1960 1
* 507 477
* 507 482
+ 1967 1968
* 516 521
* 516 523
+ 1970 1971
= 1972 1
+ 472 1968
+ 558 1971
= 1975 657
= 1971 1
* 507 417
+ 1967 1978
* 516 522
+ 1970 1980
= 1981 1
+ 472 1978
+ 558 1980
= 1984 657
= 1980 1
* 506 417
* 17 1987
* 515 522
* 102 1989
= 1990 239
= 1989 1
* 377 417
* 17 1993
* 399 522
* 102 1995
= 1996 239
= 1995 1
* 377 217
* 217 1999
* 399 215
* 215 2001
* 215 1
= 2002 2003
* 399 1
* 1 399
= 2005 2006
spec 66 377 333
spec 2007 217 2008
refl 2000
law 2010
subst 2004 1999 462 2009 2011
* 462 217
* 548 1
* 215 2005
= 2014 2015
* 970 5
* 2017 1
* 970 59
= 2018 2019
all 2020
spec 86 217 333
spec 2021 377 2022
spec 2016 217 2023
* 1999 217
* 2001 215
* 1 215
= 2026 2027
refl 2025
law 2029
subst 2028 1999 462 2009 2030
= 1 2026
* 2001 1
* 399 2003
= 2033 2034
* 420 5
* 2036 1
* 420 59
= 2037 2038
all 2039
spec 86 377 333
spec 2040 217 2041
spec 2035 217 2042
subst 2032 2025 1993 2043 2030
subst 1998 2025 2013 2031 2044
subst 1998 2013 2000 2024 2045
subst 1998 2000 466 2012 2046
refl 1994
law 2048
subst 1997 1993 466 2047 2049
* 515 1
* 102 2005
= 2051 2052
* 242 1
* 117 59
= 2054 2055
all 2056
spec 86 17 333
spec 2057 377 2058
spec 2053 417 2059
subst 1992 1994 473 2050 2060
refl 1988
law 2062
subst 1991 1987 473 2061 2063
* 516 1
* 102 2051
= 2065 2066
spec 2057 506 2058
spec 2067 417 2068
subst 1986 1988 474 2064 2069
refl 1983
law 2071
subst 1985 1978 474 2070 2072
+ 1 1980
= 1981 2074
= 1970 1
* 506 477
* 17 2077
* 515 521
* 102 2079
= 2080 239
= 2079 1
* 377 477
* 17 2083
* 399 521
* 102 2085
= 2086 239
= 2085 1
* 191 1999
* 217 2001
* 217 1
= 2090 2091
refl 2089
law 2093
subst 2092 1999 462 2009 2094
* 458 217
* 544 1
* 217 2005
= 2097 2098
* 215 5
* 2100 1
* 215 59
= 2101 2102
all 2103
spec 86 191 333
spec 2104 377 2105
spec 2099 217 2106
* 377 191
* 2108 217
* 399 217
* 2110 215
= 2111 2027
spec 2007 191 2008
refl 2109
law 2114
subst 2112 2108 458 2113 2115
= 1 2111
* 2110 1
* 399 2091
= 2118 2119
spec 2040 191 2041
spec 2120 217 2121
subst 2117 2109 2083 2122 2115
subst 2088 2109 2096 2116 2123
subst 2088 2096 2089 2107 2124
subst 2088 2089 463 2095 2125
refl 2084
law 2127
subst 2087 2083 463 2126 2128
spec 2053 477 2059
subst 2082 2084 471 2129 2130
refl 2078
law 2132
subst 2081 2077 471 2131 2133
spec 2067 477 2068
subst 2076 2078 472 2134 2135
refl 1979
law 2137
subst 2075 1967 472 2136 2138
subst 1982 1983 1635 2073 2139
* 516 967
+ 1970 2065
= 2141 2142
* 117 420
* 117 2144
* 2145 8
* 2145 5
* 2145 1
+ 2147 2148
= 2146 2149
all 2150
spec 74 507 333
spec 2151 477 2152
spec 2143 417 2153
subst 1977 1979 1635 2140 2154
refl 1974
law 2156
subst 1976 1968 1635 2155 2157
+ 1 1971
= 1972 2159
refl 1969
law 2161
subst 2160 1967 472 2136 2162
subst 1973 1974 1636 2158 2163
spec 2143 482 2153
subst 1966 1969 1636 2164 2165
refl 1963
law 2167
subst 1965 1957 1636 2166 2168
+ 1 1960
= 1961 2170
= 1959 1
* 506 396
* 17 2173
* 515 417
* 102 2175
= 2176 239
= 2175 1
* 377 396
* 17 2179
* 399 417
* 102 2181
= 2182 239
= 2181 1
* 191 2108
* 217 2110
= 2186 2091
refl 2185
law 2188
subst 2187 2108 458 2113 2189
* 458 191
spec 2099 191 2106
* 2108 191
* 2110 217
* 1 217
= 2194 2195
refl 2193
law 2197
subst 2196 2108 458 2113 2198
= 1 2194
spec 2120 191 2121
subst 2200 2193 2179 2201 2198
subst 2184 2193 2191 2199 2202
subst 2184 2191 2185 2192 2203
subst 2184 2185 459 2190 2204
refl 2180
law 2206
subst 2183 2179 459 2205 2207
spec 2053 396 2059
subst 2178 2180 469 2208 2209
refl 2174
law 2211
subst 2177 2173 469 2210 2212
spec 2067 396 2068
subst 2172 2174 470 2213 2214
refl 1958
law 2216
subst 2171 1956 470 2215 2217
subst 1962 1963 1637 2169 2218
* 516 718
+ 1959 2065
= 2220 2221
spec 2151 396 2152
spec 2222 483 2223
subst 1955 1958 1637 2219 2224
refl 1696
law 2226
subst 1954 1694 1637 2225 2227
subst 1700 1701 1638 1952 2228
* 518 1
+ 2065 1937
= 2230 2231
+ 2145 5
* 2233 1
+ 2148 59
= 2234 2235
all 2236
spec 80 507 333
spec 2237 508 2238
spec 2232 484 2239
subst 1634 1696 1638 2229 2240
subst 1634 1638 538 1693 2241
refl 1631
law 2243
subst 1633 1625 538 2242 2244
+ 1 1628
= 1629 2246
= 1627 1
* 505 396
* 505 483
+ 2249 2250
* 514 417
* 514 524
+ 2252 2253
= 2254 1
+ 461 2250
+ 547 2253
= 2257 623
= 2253 1
* 505 477
* 505 482
+ 2260 2261
* 514 521
* 514 523
+ 2263 2264
= 2265 1
+ 465 2261
+ 551 2264
= 2268 630
= 2264 1
* 505 417
+ 2260 2271
* 514 522
+ 2263 2273
= 2274 1
+ 465 2271
+ 551 2273
= 2277 630
= 2273 1
* 504 417
* 5 2280
* 513 522
* 17 2282
= 2283 70
= 2282 1
* 5 1993
* 17 1995
= 2287 70
refl 2286
law 2289
subst 2288 1993 466 2047 2290
* 513 1
* 17 2005
= 2292 2293
* 125 1
* 102 59
= 2295 2296
all 2297
spec 86 5 333
spec 2298 377 2299
spec 2294 417 2300
subst 2285 2286 467 2291 2301
refl 2281
law 2303
subst 2284 2280 467 2302 2304
* 514 1
* 17 2292
= 2306 2307
spec 2298 504 2299
spec 2308 417 2309
subst 2279 2281 468 2305 2310
refl 2276
law 2312
subst 2278 2271 468 2311 2313
+ 1 2273
= 2274 2315
= 2263 1
* 504 477
* 5 2318
* 513 521
* 17 2320
= 2321 70
= 2320 1
* 5 2083
* 17 2085
= 2325 70
refl 2324
law 2327
subst 2326 2083 463 2126 2328
spec 2294 477 2300
subst 2323 2324 464 2329 2330
refl 2319
law 2332
subst 2322 2318 464 2331 2333
spec 2308 477 2309
subst 2317 2319 465 2334 2335
refl 2272
law 2337
subst 2316 2260 465 2336 2338
subst 2275 2276 1561 2314 2339
* 514 967
+ 2263 2306
= 2341 2342
* 102 420
* 102 2344
* 2345 8
* 2345 5
* 2345 1
+ 2347 2348
= 2346 2349
all 2350
spec 74 505 333
spec 2351 477 2352
spec 2343 417 2353
subst 2270 2272 1561 2340 2354
refl 2267
law 2356
subst 2269 2261 1561 2355 2357
+ 1 2264
= 2265 2359
refl 2262
law 2361
subst 2360 2260 465 2336 2362
subst 2266 2267 1562 2358 2363
spec 2343 482 2353
subst 2259 2262 1562 2364 2365
refl 2256
law 2367
subst 2258 2250 1562 2366 2368
+ 1 2253
= 2254 2370
= 2252 1
* 504 396
* 5 2373
* 513 417
* 17 2375
= 2376 70
= 2375 1
* 5 2179
* 17 2181
= 2380 70
refl 2379
law 2382
subst 2381 2179 459 2205 2383
spec 2294 396 2300
subst 2378 2379 460 2384 2385
refl 2374
law 2387
subst 2377 2373 460 2386 2388
spec 2308 396 2309
subst 2372 2374 461 2389 2390
refl 2251
law 2392
subst 2371 2249 461 2391 2393
subst 2255 2256 1563 2369 2394
* 514 718
+ 2252 2306
= 2396 2397
spec 2351 396 2352
spec 2398 483 2399
subst 2248 2251 1563 2395 2400
refl 1626
law 2402
subst 2247 1624 1563 2401 2403
subst 1630 1631 1564 2245 2404
* 519 1
+ 2306 2230
= 2406 2407
+ 2345 5
* 2409 1
+ 2348 59
= 2410 2411
all 2412
spec 80 505 333
spec 2413 509 2414
spec 2408 484 2415
subst 1560 1626 1564 2405 2416
subst 1560 1564 542 1623 2417
refl 1557
law 2419
subst 1559 1551 542 2418 2420
+ 1 1554
= 1555 2422
= 1553 1
* 51 396
* 51 483
+ 2425 2426
* 51 417
* 51 524
+ 2428 2429
= 2430 1
+ 396 2426
+ 417 2429
= 2433 718
= 2429 1
* 51 477
* 51 482
+ 2436 2437
* 51 521
* 51 523
+ 2439 2440
= 2441 1
+ 477 2437
+ 521 2440
= 2444 967
= 2440 1
+ 2436 2428
* 51 522
+ 2439 2448
= 2449 1
+ 477 2428
+ 521 2448
= 2452 967
spec 56 417 333
refl 2451
law 2455
subst 2453 2428 417 2454 2456
+ 1 2448
= 2449 2458
spec 56 477 333
refl 2447
law 2461
subst 2459 2436 477 2460 2462
subst 2450 2451 482 2457 2463
* 51 967
+ 2439 55
= 2465 2466
* 51 8
* 51 5
+ 2469 55
= 2468 2470
all 2471
spec 74 51 333
spec 2472 477 2473
spec 2467 417 2474
subst 2446 2447 482 2464 2475
refl 2443
law 2477
subst 2445 2437 482 2476 2478
+ 1 2440
= 2441 2480
refl 2438
law 2482
subst 2481 2436 477 2460 2483
subst 2442 2443 483 2479 2484
spec 2467 482 2474
subst 2435 2438 483 2485 2486
refl 2432
law 2488
subst 2434 2426 483 2487 2489
+ 1 2429
= 2430 2491
spec 56 396 333
refl 2427
law 2494
subst 2492 2425 396 2493 2495
subst 2431 2432 484 2490 2496
* 51 718
+ 2428 55
= 2498 2499
spec 2472 396 2473
spec 2500 483 2501
subst 2424 2427 484 2497 2502
refl 1552
law 2504
subst 2423 1550 484 2503 2505
subst 1556 1557 543 2421 2506
* 520 1
+ 55 2406
= 2508 2509
+ 51 5
* 2511 1
+ 55 59
= 2512 2513
all 2514
spec 80 51 333
spec 2515 510 2516
spec 2510 484 2517
subst 527 1552 543 2507 2518
subst 527 543 500 1549 2519
* 511 327
* 520 436
= 2522 2508
= 436 1
+ 191 217
* 2525 2525
+ 217 215
* 2527 2527
= 2528 1
+ 396 477
+ 2530 482
+ 417 521
+ 2532 1
+ 417 967
= 2533 2534
spec 1544 477 1545
spec 2535 482 2536
* 191 2525
* 217 2525
+ 2538 2539
* 217 2527
* 215 2527
+ 2541 2542
= 2543 1
+ 2530 2539
+ 2532 2542
= 2546 2533
= 2542 1
* 217 191
+ 2549 417
* 215 217
+ 2551 522
= 2552 1388
= 2003 2027
spec 66 217 333
spec 2554 191 2555
refl 2550
law 2557
subst 2553 2549 477 2556 2558
+ 217 1
* 215 2560
+ 2551 2003
= 2561 2562
* 970 8
* 970 1
+ 2017 2565
= 2564 2566
all 2567
spec 74 217 333
spec 2568 191 2569
spec 2563 217 2570
subst 2548 2550 482 2559 2571
refl 2545
law 2573
subst 2547 2539 482 2572 2574
+ 1 2542
= 2543 2576
* 217 2560
+ 417 2091
= 2578 2579
* 215 8
+ 2100 2003
= 2581 2582
all 2583
spec 74 191 333
spec 2584 191 2585
spec 2580 217 2586
refl 2540
law 2588
subst 2577 2538 2530 2587 2589
subst 2544 2545 2531 2575 2590
* 2527 1
+ 2091 2003
= 2592 2593
+ 215 5
* 2595 1
+ 2003 59
= 2596 2597
all 2598
spec 80 191 333
spec 2599 217 2600
spec 2594 2525 2601
subst 2529 2540 2531 2591 2602
subst 2529 2531 484 2537 2603
* 2525 218
* 2527 349
= 2606 2592
+ 215 1
+ 1 215
= 2608 2609
spec 15 217 333
spec 2610 191 2611
refl 2605
law 2613
subst 2607 218 2525 2612 2614
* 1 349
= 436 2616
refl 327
law 2618
subst 2617 218 2525 2612 2619
subst 2524 2605 2526 2615 2620
subst 2524 2526 484 2604 2621
refl 2521
law 2623
subst 2523 327 484 2622 2624
* 1 436
= 501 2626
= 412 1
+ 510 51
+ 519 51
= 2630 1
+ 51 509
+ 505 2632
+ 514 280
+ 514 1
+ 51 2635
= 2634 2636
+ 2345 8
+ 2345 1
+ 5 2639
= 2638 2640
all 2641
spec 34 505 333
spec 2642 51 2643
spec 2637 509 2644
+ 509 51
+ 505 2646
+ 518 51
+ 514 2648
= 2649 2635
= 2648 1
+ 51 508
+ 507 2652
+ 516 280
+ 516 1
+ 51 2655
= 2654 2656
+ 2145 8
+ 2145 1
+ 5 2659
= 2658 2660
all 2661
spec 34 507 333
spec 2662 51 2663
spec 2657 508 2664
+ 508 51
+ 507 2666
+ 517 51
+ 516 2668
= 2669 2655
= 2668 1
+ 51 384
+ 384 2672
+ 405 280
+ 405 1
+ 51 2675
= 2674 2676
+ 477 8
+ 477 1
+ 5 2679
= 2678 2680
all 2681
spec 34 384 333
spec 2682 51 2683
spec 2677 384 2684
+ 384 51
+ 384 2686
+ 405 51
+ 405 2688
= 2689 2675
+ 1 405
= 2675 2691
spec 15 384 333
spec 2692 51 2693
refl 2687
law 2695
subst 2690 2686 2672 2694 2696
+ 517 1
+ 405 2675
= 2698 2699
+ 1940 1
= 2701 2678
all 2702
spec 23 384 333
spec 2703 384 2704
spec 2700 51 2705
subst 2671 2687 2673 2697 2706
subst 2671 2673 2652 2685 2707
refl 2667
law 2709
subst 2670 2666 2652 2708 2710
+ 518 1
+ 516 2698
= 2712 2713
+ 2233 1
= 2715 2658
all 2716
spec 23 507 333
spec 2717 508 2718
spec 2714 51 2719
subst 2651 2667 2653 2711 2720
subst 2651 2653 2632 2665 2721
refl 2647
law 2723
subst 2650 2646 2632 2722 2724
+ 519 1
+ 514 2712
= 2726 2727
+ 2409 1
= 2729 2638
all 2730
spec 23 505 333
spec 2731 509 2732
spec 2728 51 2733
subst 2631 2647 2633 2725 2734
subst 2631 2633 511 2645 2735
+ 1 51
= 412 2737
= 411 1
+ 505 507
+ 508 2740
+ 514 516
+ 517 2742
= 2743 1
+ 507 384
+ 505 2745
+ 384 2746
+ 516 405
+ 514 2748
+ 405 2749
= 2750 1
+ 384 2745
+ 505 2752
+ 405 2748
+ 514 2754
= 2755 2635
+ 405 2655
+ 516 2675
= 2757 2758
spec 2682 507 2683
spec 2759 384 2760
refl 2753
law 2762
subst 2756 2752 509 2761 2763
+ 405 2635
+ 514 2675
= 2765 2766
spec 2682 505 2683
spec 2767 2745 2768
subst 2751 2753 510 2764 2769
+ 384 2740
+ 384 2771
+ 405 2742
+ 405 2773
= 2774 2675
= 2773 1
+ 384 507
+ 505 2777
+ 405 516
+ 514 2779
= 2780 2635
spec 2692 507 2693
refl 2778
law 2783
subst 2781 2777 2745 2782 2784
spec 2767 507 2768
subst 2776 2778 2746 2785 2786
refl 2772
law 2788
subst 2775 2771 2746 2787 2789
spec 2700 2740 2705
subst 2744 2772 2747 2790 2791
subst 2744 2747 510 2770 2792
+ 508 389
+ 517 410
= 2795 2698
= 410 1
+ 2740 0
add0 2740
law 2799
+ 2740 388
+ 2742 409
+ 2742 1
= 2802 2803
= 409 1
+ 378 378
* 0 2806
spec 49 2806 333
= 409 48
+ 312 1
= 314 2810
* 1 102
= 239 2812
spec 66 17 333
spec 2813 5 2814
refl 379
law 2816
subst 2811 69 378 2815 2817
refl 388
law 2819
subst 2809 379 2806 2818 2820
subst 2805 2807 0 2808 2821
refl 2801
law 2823
subst 2804 388 0 2822 2824
+ 1 409
= 410 2826
= 408 1
+ 302 300
* 377 2829
+ 300 299
* 399 2831
= 2832 1
* 377 302
* 377 300
+ 2834 2835
* 399 300
* 399 299
+ 2837 2838
= 2839 1
+ 505 2835
+ 514 2838
= 2842 2635
= 2838 1
* 377 17
* 17 2845
* 399 102
* 102 2847
= 2848 239
spec 2007 17 2008
refl 2846
law 2851
subst 2849 2845 506 2850 2852
* 506 17
spec 2053 17 2059
* 2845 17
* 2847 102
= 2857 2812
refl 2856
law 2859
subst 2858 2845 506 2850 2860
= 1 2857
* 2847 1
* 399 239
= 2863 2864
spec 2040 17 2041
spec 2865 17 2866
subst 2862 2856 2835 2867 2860
subst 2844 2856 2854 2861 2868
subst 2844 2854 2846 2855 2869
subst 2844 2846 507 2853 2870
refl 2841
law 2872
subst 2843 2835 507 2871 2873
+ 1 2838
= 2839 2875
= 2837 1
* 377 5
* 5 2878
* 399 17
* 17 2880
= 2881 70
spec 2007 5 2008
refl 2879
law 2884
subst 2882 2878 504 2883 2885
* 504 5
spec 2294 5 2300
* 2878 5
* 2880 17
* 1 17
= 2890 2891
refl 2889
law 2893
subst 2892 2878 504 2883 2894
= 1 2890
* 2880 1
* 399 70
= 2897 2898
spec 2040 5 2041
spec 2899 5 2900
subst 2896 2889 2834 2901 2894
subst 2877 2889 2887 2895 2902
subst 2877 2887 2879 2888 2903
subst 2877 2879 505 2886 2904
refl 2836
law 2906
subst 2876 2834 505 2905 2907
subst 2840 2841 2740 2874 2908
+ 300 1
* 399 2910
+ 2837 2005
= 2911 2912
* 420 8
* 420 1
+ 2036 2915
= 2914 2916
all 2917
spec 74 377 333
spec 2918 302 2919
spec 2913 300 2920
subst 2833 2836 2740 2909 2921
= 408 2005
+ 299 1
+ 1 299
= 2924 2925
spec 15 300 333
spec 2926 302 2927
refl 387
law 2929
subst 2923 375 2829 2928 2930
subst 2828 2830 2740 2922 2931
refl 389
law 2933
subst 2827 387 2740 2932 2934
subst 2797 2801 2798 2825 2935
subst 2797 2798 2740 2800 2936
refl 2794
law 2938
subst 2796 389 2740 2937 2939
+ 1 410
= 411 2941
= 407 2675
* 1 191
= 243 2944
spec 66 117 333
spec 2945 102 2946
refl 386
law 2948
subst 2943 385 384 2947 2949
refl 390
law 2951
subst 2942 386 508 2950 2952
subst 2739 2794 2741 2940 2953
subst 2739 2741 510 2793 2954
refl 391
law 2956
subst 2738 390 510 2955 2957
subst 2628 2629 511 2736 2958
refl 443
law 2960
subst 2627 391 511 2959 2961
subst 503 2521 512 2625 2962
subst 503 512 500 2520 2963
subst 502 443 500 2964 2961
+ 542 484
+ 581 525
= 2967 1
+ 541 484
+ 461 2969
+ 580 525
+ 547 2971
= 2972 623
= 2971 1
+ 540 484
+ 465 2975
+ 579 525
+ 551 2977
= 2978 630
= 2977 1
+ 539 484
+ 465 2981
+ 578 525
+ 551 2983
= 2984 630
= 2983 1
+ 538 484
+ 468 2987
+ 577 525
+ 554 2989
= 2990 643
= 2989 1
+ 537 484
+ 470 2993
+ 576 525
+ 556 2995
= 2996 650
= 2995 1
+ 536 484
+ 472 2999
+ 575 525
+ 558 3001
= 3002 657
= 3001 1
+ 535 484
+ 472 3005
+ 574 525
+ 558 3007
= 3008 657
= 3007 1
+ 534 484
+ 474 3011
+ 573 525
+ 560 3013
= 3014 670
= 3013 1
+ 533 484
+ 476 3017
+ 572 525
+ 562 3019
= 3020 677
= 3019 1
+ 532 484
+ 476 3023
+ 571 525
+ 562 3025
= 3026 677
= 3025 1
+ 531 484
+ 479 3029
+ 570 525
+ 564 3031
= 3032 690
= 3031 1
+ 530 484
+ 479 3035
+ 569 525
+ 564 3037
= 3038 690
= 3037 1
+ 529 484
+ 479 3041
+ 568 525
+ 564 3043
= 3044 690
= 3043 1
+ 528 484
+ 479 3047
+ 567 525
+ 564 3049
= 3050 690
+ 567 1
+ 566 715
= 3052 3053
+ 1765 5
+ 3055 1
= 3056 1766
all 3057
spec 23 481 333
spec 3058 481 3059
spec 3054 484 3060
refl 3048
law 3062
subst 3051 3047 486 3061 3063
+ 568 1
+ 564 3052
= 3065 3066
spec 1796 528 1797
spec 3067 484 3068
subst 3046 3048 487 3064 3069
refl 3042
law 3071
subst 3045 3041 487 3070 3072
+ 569 1
+ 564 3065
= 3074 3075
spec 1796 529 1797
spec 3076 484 3077
subst 3040 3042 488 3073 3078
refl 3036
law 3080
subst 3039 3035 488 3079 3081
+ 570 1
+ 564 3074
= 3083 3084
spec 1796 530 1797
spec 3085 484 3086
subst 3034 3036 489 3082 3087
refl 3030
law 3089
subst 3033 3029 489 3088 3090
+ 571 1
+ 564 3083
= 3092 3093
spec 1796 531 1797
spec 3094 484 3095
subst 3028 3030 490 3091 3096
refl 3024
law 3098
subst 3027 3023 490 3097 3099
+ 572 1
+ 562 3092
= 3101 3102
spec 1824 532 1825
spec 3103 484 3104
subst 3022 3024 491 3100 3105
refl 3018
law 3107
subst 3021 3017 491 3106 3108
+ 573 1
+ 562 3101
= 3110 3111
spec 1824 533 1825
spec 3112 484 3113
subst 3016 3018 492 3109 3114
refl 3012
law 3116
subst 3015 3011 492 3115 3117
+ 574 1
+ 560 3110
= 3119 3120
* 970 1584
* 117 3122
* 117 3123
+ 3124 5
+ 3125 1
+ 3124 8
= 3126 3127
all 3128
spec 23 474 333
spec 3129 534 3130
spec 3121 484 3131
subst 3010 3012 493 3118 3132
refl 3006
law 3134
subst 3009 3005 493 3133 3135
+ 575 1
+ 558 3119
= 3137 3138
spec 1664 535 1665
spec 3139 484 3140
subst 3004 3006 494 3136 3141
refl 3000
law 3143
subst 3003 2999 494 3142 3144
+ 576 1
+ 558 3137
= 3146 3147
spec 1664 536 1665
spec 3148 484 3149
subst 2998 3000 495 3145 3150
refl 2994
law 3152
subst 2997 2993 495 3151 3153
+ 577 1
+ 556 3146
= 3155 3156
spec 1689 537 1690
spec 3157 484 3158
subst 2992 2994 496 3154 3159
refl 2988
law 3161
subst 2991 2987 496 3160 3162
+ 578 1
+ 554 3155
= 3164 3165
* 102 3122
* 102 3167
+ 3168 5
+ 3169 1
+ 3168 8
= 3170 3171
all 3172
spec 23 468 333
spec 3173 538 3174
spec 3166 484 3175
subst 2986 2988 497 3163 3176
refl 2982
law 3178
subst 2985 2981 497 3177 3179
+ 579 1
+ 551 3164
= 3181 3182
spec 1592 539 1593
spec 3183 484 3184
subst 2980 2982 498 3180 3185
refl 2976
law 3187
subst 2979 2975 498 3186 3188
+ 580 1
+ 551 3181
= 3190 3191
spec 1592 540 1593
spec 3192 484 3193
subst 2974 2976 499 3189 3194
refl 2970
law 3196
subst 2973 2969 499 3195 3197
+ 581 1
+ 547 3190
= 3199 3200
spec 1619 541 1620
spec 3201 484 3202
subst 2968 2970 500 3198 3203
+ 542 327
+ 581 436
= 3206 3199
refl 3205
law 3208
subst 3207 327 484 2622 3209
+ 1 436
= 456 3211
= 455 1
+ 0 542
spec 3 542 333
+ 0 450
+ 0 454
= 3217 2
= 454 1
* 484 510
* 525 519
= 3221 1
+ 476 476
+ 470 3223
+ 461 3224
+ 474 532
+ 472 3226
+ 472 3227
+ 468 3228
+ 465 3229
+ 465 3230
+ 3225 3231
+ 562 562
+ 556 3233
+ 547 3234
+ 560 571
+ 558 3236
+ 558 3237
+ 554 3238
+ 551 3239
+ 551 3240
+ 3235 3241
= 3242 1
+ 3224 3231
+ 461 3244
+ 3234 3241
+ 547 3246
= 3247 623
= 3246 1
+ 468 537
+ 465 3250
+ 465 3251
+ 470 3252
+ 554 576
+ 551 3254
+ 551 3255
+ 556 3256
= 3257 1
+ 470 3251
+ 465 3259
+ 556 3255
+ 551 3261
= 3262 630
= 3261 1
+ 470 3250
+ 465 3265
+ 556 3254
+ 551 3267
= 3268 630
+ 556 643
+ 554 650
= 3270 3271
+ 1684 1
+ 5 3273
= 1687 3274
all 3275
spec 34 470 333
spec 3276 468 3277
spec 3272 537 3278
refl 3266
law 3280
subst 3269 3265 539 3279 3281
+ 556 630
+ 551 650
= 3283 3284
spec 3276 465 3277
spec 3285 3250 3286
subst 3264 3266 540 3282 3287
refl 3260
law 3289
subst 3263 3259 540 3288 3290
spec 3285 3251 3286
subst 3258 3260 541 3291 3292
+ 3223 3231
+ 470 3294
+ 3233 3241
+ 556 3296
= 3297 650
= 3296 1
+ 474 533
+ 472 3300
+ 472 3301
+ 468 3302
+ 465 3303
+ 465 3304
+ 476 3305
+ 560 572
+ 558 3307
+ 558 3308
+ 554 3309
+ 551 3310
+ 551 3311
+ 562 3312
= 3313 1
+ 476 3304
+ 465 3315
+ 562 3311
+ 551 3317
= 3318 630
= 3317 1
+ 476 3303
+ 465 3321
+ 562 3310
+ 551 3323
= 3324 630
= 3323 1
+ 476 3302
+ 468 3327
+ 562 3309
+ 554 3329
= 3330 643
= 3329 1
+ 476 3301
+ 472 3333
+ 562 3308
+ 558 3335
= 3336 657
= 3335 1
+ 476 3300
+ 472 3339
+ 562 3307
+ 558 3341
= 3342 657
+ 562 670
+ 560 677
= 3344 3345
+ 1819 1
+ 5 3347
= 1822 3348
all 3349
spec 34 476 333
spec 3350 474 3351
spec 3346 533 3352
refl 3340
law 3354
subst 3343 3339 535 3353 3355
+ 562 657
+ 558 677
= 3357 3358
spec 3350 472 3351
spec 3359 3300 3360
subst 3338 3340 536 3356 3361
refl 3334
law 3363
subst 3337 3333 536 3362 3364
spec 3359 3301 3360
subst 3332 3334 537 3365 3366
refl 3328
law 3368
subst 3331 3327 537 3367 3369
+ 562 643
+ 554 677
= 3371 3372
spec 3350 468 3351
spec 3373 3302 3374
subst 3326 3328 3250 3370 3375
refl 3322
law 3377
subst 3325 3321 3250 3376 3378
+ 562 630
+ 551 677
= 3380 3381
spec 3350 465 3351
spec 3382 3303 3383
subst 3320 3322 3251 3379 3384
refl 3316
law 3386
subst 3319 3315 3251 3385 3387
spec 3382 3304 3383
subst 3314 3316 3252 3388 3389
+ 476 3231
+ 476 3391
+ 562 3241
+ 562 3393
= 3394 677
= 3393 1
+ 476 3230
+ 465 3397
+ 562 3240
+ 551 3399
= 3400 630
= 3399 1
+ 476 3229
+ 465 3403
+ 562 3239
+ 551 3405
= 3406 630
= 3405 1
+ 476 3228
+ 468 3409
+ 562 3238
+ 554 3411
= 3412 643
= 3411 1
+ 476 3227
+ 472 3415
+ 562 3237
+ 558 3417
= 3418 657
= 3417 1
+ 476 3226
+ 472 3421
+ 562 3236
+ 558 3423
= 3424 657
spec 3346 532 3352
refl 3422
law 3427
subst 3425 3421 3300 3426 3428
spec 3359 3226 3360
subst 3420 3422 3301 3429 3430
refl 3416
law 3432
subst 3419 3415 3301 3431 3433
spec 3359 3227 3360
subst 3414 3416 3302 3434 3435
refl 3410
law 3437
subst 3413 3409 3302 3436 3438
spec 3373 3228 3374
subst 3408 3410 3303 3439 3440
refl 3404
law 3442
subst 3407 3403 3303 3441 3443
spec 3382 3229 3383
subst 3402 3404 3304 3444 3445
refl 3398
law 3447
subst 3401 3397 3304 3446 3448
spec 3382 3230 3383
subst 3396 3398 3305 3449 3450
refl 3392
law 3452
subst 3395 3391 3305 3451 3453
+ 3233 1
+ 562 677
= 3455 3456
spec 1824 476 1825
spec 3457 3231 3458
subst 3299 3392 3306 3454 3459
subst 3299 3306 3252 3390 3460
refl 3295
law 3462
subst 3298 3294 3252 3461 3463
+ 3234 1
+ 556 3455
= 3465 3466
spec 1689 3223 1690
spec 3467 3231 3468
subst 3249 3295 3253 3464 3469
subst 3249 3253 541 3293 3470
refl 3245
law 3472
subst 3248 3244 541 3471 3473
+ 3235 1
+ 547 3465
= 3475 3476
spec 1619 3224 1620
spec 3477 3231 3478
subst 3243 3245 542 3474 3479
* 396 510
* 483 510
+ 3481 3482
* 417 519
* 524 519
+ 3484 3485
= 3486 1
+ 3225 3482
+ 3235 3485
= 3489 3475
= 3485 1
+ 479 479
+ 472 3492
+ 465 3493
+ 474 530
+ 472 3495
+ 468 3496
+ 465 3497
+ 3494 3498
+ 564 564
+ 558 3500
+ 551 3501
+ 560 569
+ 558 3503
+ 554 3504
+ 551 3505
+ 3502 3506
= 3507 1
+ 3493 3498
+ 465 3509
+ 3501 3506
+ 551 3511
= 3512 630
= 3511 1
+ 468 3227
+ 465 3515
+ 472 3516
+ 554 3237
+ 551 3518
+ 558 3519
= 3520 1
+ 472 3515
+ 465 3522
+ 558 3518
+ 551 3524
= 3525 630
+ 558 643
+ 554 657
= 3527 3528
+ 1659 1
+ 5 3530
= 1662 3531
all 3532
spec 34 472 333
spec 3533 468 3534
spec 3529 3227 3535
refl 3523
law 3537
subst 3526 3522 3229 3536 3538
+ 558 630
+ 551 657
= 3540 3541
spec 3533 465 3534
spec 3542 3515 3543
subst 3521 3523 3230 3539 3544
+ 3492 3498
+ 472 3546
+ 3500 3506
+ 558 3548
= 3549 657
= 3548 1
+ 474 531
+ 472 3552
+ 468 3553
+ 465 3554
+ 479 3555
+ 560 570
+ 558 3557
+ 554 3558
+ 551 3559
+ 564 3560
= 3561 1
+ 479 3554
+ 465 3563
+ 564 3559
+ 551 3565
= 3566 630
= 3565 1
+ 479 3553
+ 468 3569
+ 564 3558
+ 554 3571
= 3572 643
= 3571 1
+ 479 3552
+ 472 3575
+ 564 3557
+ 558 3577
= 3578 657
+ 564 670
+ 560 690
= 3580 3581
spec 1731 474 1732
spec 3582 531 3583
refl 3576
law 3585
subst 3579 3575 3226 3584 3586
+ 564 657
+ 558 690
= 3588 3589
spec 1731 472 1732
spec 3590 3552 3591
subst 3574 3576 3227 3587 3592
refl 3570
law 3594
subst 3573 3569 3227 3593 3595
+ 564 643
+ 554 690
= 3597 3598
spec 1731 468 1732
spec 3599 3553 3600
subst 3568 3570 3515 3596 3601
refl 3564
law 3603
subst 3567 3563 3515 3602 3604
+ 564 630
+ 551 690
= 3606 3607
spec 1731 465 1732
spec 3608 3554 3609
subst 3562 3564 3516 3605 3610
+ 479 3498
+ 479 3612
+ 564 3506
+ 564 3614
= 3615 690
= 3614 1
+ 479 3497
+ 465 3618
+ 564 3505
+ 551 3620
= 3621 630
= 3620 1
+ 479 3496
+ 468 3624
+ 564 3504
+ 554 3626
= 3627 643
= 3626 1
+ 479 3495
+ 472 3630
+ 564 3503
+ 558 3632
= 3633 657
spec 3582 530 3583
refl 3631
law 3636
subst 3634 3630 3552 3635 3637
spec 3590 3495 3591
subst 3629 3631 3553 3638 3639
refl 3625
law 3641
subst 3628 3624 3553 3640 3642
spec 3599 3496 3600
subst 3623 3625 3554 3643 3644
refl 3619
law 3646
subst 3622 3618 3554 3645 3647
spec 3608 3497 3609
subst 3617 3619 3555 3648 3649
refl 3613
law 3651
subst 3616 3612 3555 3650 3652
+ 3500 1
+ 564 690
= 3654 3655
spec 1796 479 1797
spec 3656 3498 3657
subst 3551 3613 3556 3653 3658
subst 3551 3556 3516 3611 3659
refl 3547
law 3661
subst 3550 3546 3516 3660 3662
+ 3501 1
+ 558 3654
= 3664 3665
spec 1664 3492 1665
spec 3666 3498 3667
subst 3514 3547 3517 3663 3668
subst 3514 3517 3230 3545 3669
refl 3510
law 3671
subst 3513 3509 3230 3670 3672
+ 3502 1
+ 551 3664
= 3674 3675
spec 1592 3493 1593
spec 3676 3498 3677
subst 3508 3510 3231 3673 3678
* 477 510
* 482 510
+ 3680 3681
* 521 519
* 523 519
+ 3683 3684
= 3685 1
+ 3494 3681
+ 3502 3684
= 3688 3674
= 3684 1
+ 474 528
+ 468 3691
+ 3494 3692
+ 560 567
+ 554 3694
+ 3502 3695
= 3696 1
+ 3493 3692
+ 465 3698
+ 3501 3695
+ 551 3700
= 3701 630
= 3700 1
+ 468 3495
+ 472 3704
spec 3529 3495 3535
+ 3492 3692
+ 472 3707
+ 3500 3695
+ 558 3709
= 3710 657
= 3709 1
+ 474 529
+ 468 3713
+ 479 3714
+ 560 568
+ 554 3716
+ 564 3717
= 3718 1
+ 479 3713
+ 468 3720
+ 564 3716
+ 554 3722
= 3723 643
spec 3582 529 3583
refl 3721
law 3726
subst 3724 3720 3495 3725 3727
spec 3599 3713 3600
subst 3719 3721 3704 3728 3729
+ 479 3692
+ 479 3731
+ 564 3695
+ 564 3733
= 3734 690
= 3733 1
+ 479 3691
+ 468 3737
+ 564 3694
+ 554 3739
= 3740 643
spec 3582 528 3583
refl 3738
law 3743
subst 3741 3737 3713 3742 3744
spec 3599 3691 3600
subst 3736 3738 3714 3745 3746
refl 3732
law 3748
subst 3735 3731 3714 3747 3749
spec 3656 3692 3657
subst 3712 3732 3715 3750 3751
subst 3712 3715 3704 3730 3752
refl 3708
law 3754
subst 3711 3707 3704 3753 3755
spec 3666 3692 3667
subst 3703 3708 3705 3756 3757
subst 3703 3705 3497 3706 3758
refl 3699
law 3760
subst 3702 3698 3497 3759 3761
spec 3676 3692 3677
subst 3697 3699 3498 3762 3763
* 417 510
+ 3680 3765
* 522 519
+ 3683 3767
= 3768 1
+ 3494 3765
+ 3502 3767
= 3771 3674
= 3767 1
* 417 505
* 417 509
+ 3774 3775
* 522 514
* 522 518
+ 3777 3778
= 3779 1
+ 468 3775
+ 554 3778
= 3782 643
= 3778 1
* 417 507
* 417 508
+ 3785 3786
* 522 516
* 522 517
+ 3788 3789
= 3790 1
+ 474 3786
+ 560 3789
= 3793 670
= 3789 1
* 417 384
+ 3796 3796
* 522 405
+ 3798 3798
= 3799 1
+ 481 3796
+ 566 3798
= 3802 715
= 3798 1
* 117 217
* 102 3805
* 217 3806
* 191 215
* 117 3808
* 215 3809
= 3810 1
* 217 3805
* 102 3812
* 215 3808
* 117 3814
= 3815 237
= 3814 1
* 3805 217
* 3808 1
* 191 2003
= 3819 3820
* 217 5
* 3822 1
* 217 59
= 3823 3824
all 3825
spec 86 117 333
spec 3826 217 3827
spec 3821 217 3828
* 217 117
* 3830 217
* 215 191
* 3832 215
= 3833 2027
spec 2554 117 2555
refl 3831
law 3836
subst 3834 3830 3805 3835 3837
= 1 3833
* 3832 1
* 215 243
= 3840 3841
spec 2021 117 2022
spec 3842 217 3843
subst 3839 3831 3812 3844 3837
subst 3817 3831 3818 3838 3845
subst 3817 3818 480 3829 3846
refl 3813
law 3848
subst 3816 3812 480 3847 3849
* 102 217
* 3851 3805
* 117 215
* 3853 1
* 117 2003
= 3854 3855
spec 1874 217 1875
spec 3856 3805 3857
* 259 3805
* 215 117
* 3860 3808
* 1 3808
= 3861 3862
spec 2554 102 2555
refl 3859
law 3865
subst 3863 259 3851 3864 3866
= 1 3861
* 3860 1
* 215 237
= 3869 3870
spec 2021 102 2022
spec 3871 3805 3872
subst 3868 3859 3807 3873 3866
subst 3811 3859 3852 3867 3874
subst 3811 3852 3813 3858 3875
subst 3811 3813 481 3850 3876
* 217 384
* 217 3878
* 215 405
* 215 3880
= 3881 2003
= 3880 1
* 102 3830
* 117 3832
= 3885 237
refl 3884
law 3887
subst 3886 3830 3805 3835 3888
* 3851 117
spec 3856 117 3857
* 259 117
* 3860 191
= 3893 2944
refl 3892
law 3895
subst 3894 259 3851 3864 3896
= 1 3893
spec 3871 117 3872
subst 3898 3892 3878 3899 3896
subst 3883 3892 3890 3897 3900
subst 3883 3890 3884 3891 3901
subst 3883 3884 3806 3889 3902
refl 3879
law 3904
subst 3882 3878 3806 3903 3905
* 522 1
* 215 2003
= 3907 3908
spec 2021 217 2022
spec 3909 384 3910
subst 3804 3879 3807 3906 3911
subst 3804 3807 481 3877 3912
refl 3801
law 3914
subst 3803 3796 481 3913 3915
+ 1 3798
= 3799 3917
refl 3797
law 3919
subst 3918 3796 481 3913 3920
subst 3800 3801 528 3916 3921
* 522 2675
+ 3798 3907
= 3923 3924
* 1398 8
* 1398 5
* 1398 1
+ 3927 3928
= 3926 3929
all 3930
spec 74 417 333
spec 3931 384 3932
spec 3925 384 3933
subst 3795 3797 528 3922 3934
refl 3792
law 3936
subst 3794 3786 528 3935 3937
+ 1 3789
= 3790 3939
= 3788 1
* 17 462
* 17 3942
* 217 3943
* 102 548
* 102 3945
* 215 3946
= 3947 1
* 217 3942
* 17 3949
* 215 3945
* 102 3951
= 3952 239
= 3951 1
* 17 217
* 3955 462
* 102 215
* 3957 1
* 102 2003
= 3958 3959
spec 2057 217 2058
spec 3960 462 3961
* 256 462
* 255 548
* 1 548
= 3964 3965
spec 2554 17 2555
refl 3963
law 3968
subst 3966 256 3955 3967 3969
= 1 3964
* 255 1
* 215 239
= 3972 3973
spec 2021 17 2022
spec 3974 462 3975
subst 3971 3963 3949 3976 3969
subst 3954 3963 3956 3970 3977
subst 3954 3956 473 3962 3978
refl 3950
law 3980
subst 3953 3949 473 3979 3981
* 3955 3942
spec 3960 3942 3961
* 256 3942
* 255 3945
* 1 3945
= 3986 3987
refl 3985
law 3989
subst 3988 256 3955 3967 3990
= 1 3986
spec 3974 3942 3975
subst 3992 3985 3944 3993 3990
subst 3948 3985 3983 3991 3994
subst 3948 3983 3950 3984 3995
subst 3948 3950 474 3982 3996
* 217 507
* 217 3998
* 215 516
* 215 4000
= 4001 2003
= 4000 1
* 217 506
* 17 4004
* 215 515
* 102 4006
= 4007 239
= 4006 1
* 3955 377
spec 3960 377 3961
* 256 377
* 255 399
= 4013 2006
refl 4012
law 4015
subst 4014 256 3955 3967 4016
= 1 4013
spec 3974 377 3975
subst 4018 4012 4004 4019 4016
subst 4009 4012 4010 4017 4020
subst 4009 4010 3942 4011 4021
refl 4005
law 4023
subst 4008 4004 3942 4022 4024
* 3955 506
spec 3960 506 3961
* 256 506
* 255 515
* 1 515
= 4029 4030
refl 4028
law 4032
subst 4031 256 3955 3967 4033
= 1 4029
spec 3974 506 3975
subst 4035 4028 3998 4036 4033
subst 4003 4028 4026 4034 4037
subst 4003 4026 4005 4027 4038
subst 4003 4005 3943 4025 4039
refl 3999
law 4041
subst 4002 3998 3943 4040 4042
spec 3909 507 3910
subst 3941 3999 3944 4043 4044
subst 3941 3944 474 3997 4045
refl 3787
law 4047
subst 3940 3785 474 4046 4048
subst 3791 3792 3691 3938 4049
* 522 2655
+ 3788 3907
= 4051 4052
spec 3931 507 3932
spec 4053 508 4054
subst 3784 3787 3691 4050 4055
refl 3781
law 4057
subst 3783 3775 3691 4056 4058
+ 1 3778
= 3779 4060
= 3777 1
* 5 462
* 5 4063
* 217 4064
* 17 548
* 17 4066
* 215 4067
= 4068 1
* 217 4063
* 5 4070
* 215 4066
* 17 4072
= 4073 70
= 4072 1
* 5 217
* 4076 462
* 17 215
* 4078 1
* 17 2003
= 4079 4080
spec 2298 217 2299
spec 4081 462 4082
* 3822 462
* 260 548
= 4085 3965
spec 2554 5 2555
refl 4084
law 4088
subst 4086 3822 4076 4087 4089
= 1 4085
* 260 1
* 215 70
= 4092 4093
spec 2021 5 2022
spec 4094 462 4095
subst 4091 4084 4070 4096 4089
subst 4075 4084 4077 4090 4097
subst 4075 4077 467 4083 4098
refl 4071
law 4100
subst 4074 4070 467 4099 4101
* 4076 4063
spec 4081 4063 4082
* 3822 4063
* 260 4066
* 1 4066
= 4106 4107
refl 4105
law 4109
subst 4108 3822 4076 4087 4110
= 1 4106
spec 4094 4063 4095
subst 4112 4105 4065 4113 4110
subst 4069 4105 4103 4111 4114
subst 4069 4103 4071 4104 4115
subst 4069 4071 468 4102 4116
* 217 505
* 217 4118
* 215 514
* 215 4120
= 4121 2003
= 4120 1
* 217 504
* 5 4124
* 215 513
* 17 4126
= 4127 70
= 4126 1
* 4076 377
spec 4081 377 4082
* 3822 377
* 260 399
= 4133 2006
refl 4132
law 4135
subst 4134 3822 4076 4087 4136
= 1 4133
spec 4094 377 4095
subst 4138 4132 4124 4139 4136
subst 4129 4132 4130 4137 4140
subst 4129 4130 4063 4131 4141
refl 4125
law 4143
subst 4128 4124 4063 4142 4144
* 4076 504
spec 4081 504 4082
* 3822 504
* 260 513
* 1 513
= 4149 4150
refl 4148
law 4152
subst 4151 3822 4076 4087 4153
= 1 4149
spec 4094 504 4095
subst 4155 4148 4118 4156 4153
subst 4123 4148 4146 4154 4157
subst 4123 4146 4125 4147 4158
subst 4123 4125 4064 4145 4159
refl 4119
law 4161
subst 4122 4118 4064 4160 4162
spec 3909 505 3910
subst 4062 4119 4065 4163 4164
subst 4062 4065 468 4117 4165
refl 3776
law 4167
subst 4061 3774 468 4166 4168
subst 3780 3781 3692 4059 4169
* 522 2635
+ 3777 3907
= 4171 4172
spec 3931 505 3932
spec 4173 509 4174
subst 3773 3776 3692 4170 4175
refl 3770
law 4177
subst 3772 3765 3692 4176 4178
+ 1 3767
= 3768 4180
= 3683 1
* 477 505
* 477 509
+ 4183 4184
* 521 514
* 521 518
+ 4186 4187
= 4188 1
+ 465 4184
+ 551 4187
= 4191 630
= 4187 1
* 477 507
* 477 508
+ 4194 4195
* 521 516
* 521 517
+ 4197 4198
= 4199 1
+ 472 4195
+ 558 4198
= 4202 657
= 4198 1
* 477 384
+ 4205 4205
* 521 405
+ 4207 4207
= 4208 1
+ 479 4205
+ 564 4207
= 4211 690
= 4207 1
* 191 3806
* 217 3809
= 4215 1
* 191 3805
* 102 4217
* 217 3808
* 117 4219
= 4220 237
= 4219 1
* 405 217
* 191 2091
= 1893 4224
spec 3826 191 3827
spec 4225 217 4226
* 406 217
* 2549 215
= 4229 2027
= 2091 2195
spec 66 191 333
spec 4231 117 4232
refl 4228
law 4234
subst 4230 406 405 4233 4235
= 1 4229
* 2549 1
* 217 243
= 4238 4239
spec 2104 117 2105
spec 4240 217 4241
subst 4237 4228 4217 4242 4235
subst 4222 4228 4223 4236 4243
subst 4222 4223 478 4227 4244
refl 4218
law 4246
subst 4221 4217 478 4245 4247
* 102 191
* 4249 3805
* 3805 1
* 117 2091
= 4251 4252
spec 1874 191 1875
spec 4253 3805 4254
* 191 102
* 4256 3805
* 3830 3808
= 4258 3862
spec 4231 102 4232
refl 4257
law 4261
subst 4259 4256 4249 4260 4262
= 1 4258
* 3830 1
* 217 237
= 4265 4266
spec 2104 102 2105
spec 4267 3805 4268
subst 4264 4257 4214 4269 4262
subst 4216 4257 4250 4263 4270
subst 4216 4250 4218 4255 4271
subst 4216 4218 479 4248 4272
* 191 3878
* 217 3880
= 4275 2091
refl 4274
law 4277
subst 4276 3878 3806 3903 4278
* 521 1
* 217 2003
= 4280 4281
spec 2104 217 2105
spec 4282 384 4283
subst 4213 4274 4214 4279 4284
subst 4213 4214 479 4273 4285
refl 4210
law 4287
subst 4212 4205 479 4286 4288
+ 1 4207
= 4208 4290
refl 4206
law 4292
subst 4291 4205 479 4286 4293
subst 4209 4210 3492 4289 4294
* 521 2675
+ 4207 4280
= 4296 4297
* 971 8
* 971 5
* 971 1
+ 4300 4301
= 4299 4302
all 4303
spec 74 477 333
spec 4304 384 4305
spec 4298 384 4306
subst 4204 4206 3492 4295 4307
refl 4201
law 4309
subst 4203 4195 3492 4308 4310
+ 1 4198
= 4199 4312
= 4197 1
* 191 3943
* 217 3946
= 4316 1
* 191 3942
* 17 4318
* 217 3945
* 102 4320
= 4321 239
= 4320 1
* 17 191
* 4324 462
* 3851 1
* 102 2091
= 4326 4327
spec 2057 191 2058
spec 4328 462 4329
* 191 17
* 4331 462
* 259 548
= 4333 3965
spec 4231 17 4232
refl 4332
law 4336
subst 4334 4331 4324 4335 4337
= 1 4333
* 259 1
* 217 239
= 4340 4341
spec 2104 17 2105
spec 4342 462 4343
subst 4339 4332 4318 4344 4337
subst 4323 4332 4325 4338 4345
subst 4323 4325 471 4330 4346
refl 4319
law 4348
subst 4322 4318 471 4347 4349
* 4324 3942
spec 4328 3942 4329
* 4331 3942
* 259 3945
= 4354 3987
refl 4353
law 4356
subst 4355 4331 4324 4335 4357
= 1 4354
spec 4342 3942 4343
subst 4359 4353 4315 4360 4357
subst 4317 4353 4351 4358 4361
subst 4317 4351 4319 4352 4362
subst 4317 4319 472 4350 4363
* 191 3998
* 217 4000
= 4366 2091
refl 4365
law 4368
subst 4367 3998 3943 4040 4369
spec 4282 507 4283
subst 4314 4365 4315 4370 4371
subst 4314 4315 472 4364 4372
refl 4196
law 4374
subst 4313 4194 472 4373 4375
subst 4200 4201 3493 4311 4376
* 521 2655
+ 4197 4280
= 4378 4379
spec 4304 507 4305
spec 4380 508 4381
subst 4193 4196 3493 4377 4382
refl 4190
law 4384
subst 4192 4184 3493 4383 4385
+ 1 4187
= 4188 4387
= 4186 1
* 191 4064
* 217 4067
= 4391 1
* 191 4063
* 5 4393
* 217 4066
* 17 4395
= 4396 70
= 4395 1
* 5 191
* 4399 462
* 3955 1
* 17 2091
= 4401 4402
spec 2298 191 2299
spec 4403 462 4404
* 236 462
* 256 548
= 4407 3965
spec 4231 5 4232
refl 4406
law 4410
subst 4408 236 4399 4409 4411
= 1 4407
* 256 1
* 217 70
= 4414 4415
spec 2104 5 2105
spec 4416 462 4417
subst 4413 4406 4393 4418 4411
subst 4398 4406 4400 4412 4419
subst 4398 4400 464 4405 4420
refl 4394
law 4422
subst 4397 4393 464 4421 4423
* 4399 4063
spec 4403 4063 4404
* 236 4063
* 256 4066
= 4428 4107
refl 4427
law 4430
subst 4429 236 4399 4409 4431
= 1 4428
spec 4416 4063 4417
subst 4433 4427 4390 4434 4431
subst 4392 4427 4425 4432 4435
subst 4392 4425 4394 4426 4436
subst 4392 4394 465 4424 4437
* 191 4118
* 217 4120
= 4440 2091
refl 4439
law 4442
subst 4441 4118 4064 4160 4443
spec 4282 505 4283
subst 4389 4439 4390 4444 4445
subst 4389 4390 465 4438 4446
refl 4185
law 4448
subst 4388 4183 465 4447 4449
subst 4189 4190 3494 4386 4450
* 521 2635
+ 4186 4280
= 4452 4453
spec 4304 505 4305
spec 4454 509 4455
subst 4182 4185 3494 4451 4456
refl 3766
law 4458
subst 4181 3680 3494 4457 4459
subst 3769 3770 3693 4179 4460
* 523 1
+ 4280 3907
= 4462 4463
* 1516 1
+ 4301 59
= 4465 4466
all 4467
spec 80 477 333
spec 4468 417 4469
spec 4464 510 4470
subst 3690 3766 3693 4461 4471
subst 3690 3693 3498 3764 4472
refl 3687
law 4474
subst 3689 3681 3498 4473 4475
+ 1 3684
= 3685 4477
refl 3682
law 4479
subst 4478 3680 3494 4457 4480
subst 3686 3687 3499 4476 4481
* 524 1
+ 4280 4462
= 4483 4484
spec 4468 482 4469
spec 4485 510 4486
subst 3491 3682 3499 4482 4487
subst 3491 3499 3231 3679 4488
refl 3488
law 4490
subst 3490 3482 3231 4489 4491
+ 1 3485
= 3486 4493
= 3484 1
* 396 505
* 396 509
+ 4496 4497
* 417 514
* 417 518
+ 4499 4500
= 4501 1
+ 461 4497
+ 547 4500
= 4504 623
= 4500 1
* 396 507
* 396 508
+ 4507 4508
* 417 516
* 417 517
+ 4510 4511
= 4512 1
+ 470 4508
+ 556 4511
= 4515 650
= 4511 1
* 396 384
+ 4518 4518
* 417 405
+ 4520 4520
= 4521 1
+ 476 4518
+ 562 4520
= 4524 677
= 4520 1
* 102 405
* 191 4527
* 217 478
= 4529 1
* 191 405
* 102 4531
* 217 477
* 117 4533
= 4534 237
= 4533 1
* 405 191
spec 4225 191 4226
* 406 191
* 2549 217
= 4540 2195
refl 4539
law 4542
subst 4541 406 405 4233 4543
= 1 4540
spec 4240 191 4241
subst 4545 4539 4531 4546 4543
subst 4536 4539 4537 4544 4547
subst 4536 4537 475 4538 4548
refl 4532
law 4550
subst 4535 4531 475 4549 4551
* 4249 405
spec 4253 405 4254
* 4256 405
* 3830 477
* 1 477
= 4556 4557
refl 4555
law 4559
subst 4558 4256 4249 4260 4560
= 1 4556
spec 4267 405 4268
subst 4562 4555 4528 4563 4560
subst 4530 4555 4553 4561 4564
subst 4530 4553 4532 4554 4565
subst 4530 4532 476 4552 4566
* 191 384
* 191 4568
* 217 405
* 217 4570
= 4571 2091
= 4570 1
* 102 406
* 117 2549
= 4575 237
refl 4574
law 4577
subst 4576 406 405 4233 4578
* 4249 117
spec 4253 117 4254
* 4256 117
* 3830 191
= 4583 2944
refl 4582
law 4585
subst 4584 4256 4249 4260 4586
= 1 4583
spec 4267 117 4268
subst 4588 4582 4568 4589 4586
subst 4573 4582 4580 4587 4590
subst 4573 4580 4574 4581 4591
subst 4573 4574 4527 4579 4592
refl 4569
law 4594
subst 4572 4568 4527 4593 4595
* 417 1
* 217 2091
= 4597 4598
spec 2104 191 2105
spec 4599 384 4600
subst 4526 4569 4528 4596 4601
subst 4526 4528 476 4567 4602
refl 4523
law 4604
subst 4525 4518 476 4603 4605
+ 1 4520
= 4521 4607
refl 4519
law 4609
subst 4608 4518 476 4603 4610
subst 4522 4523 3223 4606 4611
* 417 2675
+ 4520 4597
= 4613 4614
* 522 8
* 522 5
+ 4617 3907
= 4616 4618
all 4619
spec 74 396 333
spec 4620 384 4621
spec 4615 384 4622
subst 4517 4519 3223 4612 4623
refl 4514
law 4625
subst 4516 4508 3223 4624 4626
+ 1 4511
= 4512 4628
= 4510 1
* 17 458
* 17 4631
* 191 4632
* 102 544
* 102 4634
* 217 4635
= 4636 1
* 191 4631
* 17 4638
* 217 4634
* 102 4640
= 4641 239
= 4640 1
* 4324 458
spec 4328 458 4329
* 4331 458
* 259 544
* 1 544
= 4647 4648
refl 4646
law 4650
subst 4649 4331 4324 4335 4651
= 1 4647
spec 4342 458 4343
subst 4653 4646 4638 4654 4651
subst 4643 4646 4644 4652 4655
subst 4643 4644 469 4645 4656
refl 4639
law 4658
subst 4642 4638 469 4657 4659
* 4324 4631
spec 4328 4631 4329
* 4331 4631
* 259 4634
* 1 4634
= 4664 4665
refl 4663
law 4667
subst 4666 4331 4324 4335 4668
= 1 4664
spec 4342 4631 4343
subst 4670 4663 4633 4671 4668
subst 4637 4663 4661 4669 4672
subst 4637 4661 4639 4662 4673
subst 4637 4639 470 4660 4674
* 191 507
* 191 4676
* 217 516
* 217 4678
= 4679 2091
= 4678 1
* 191 506
* 17 4682
* 217 515
* 102 4684
= 4685 239
= 4684 1
* 4324 377
spec 4328 377 4329
* 4331 377
* 259 399
= 4691 2006
refl 4690
law 4693
subst 4692 4331 4324 4335 4694
= 1 4691
spec 4342 377 4343
subst 4696 4690 4682 4697 4694
subst 4687 4690 4688 4695 4698
subst 4687 4688 4631 4689 4699
refl 4683
law 4701
subst 4686 4682 4631 4700 4702
* 4324 506
spec 4328 506 4329
* 4331 506
* 259 515
= 4707 4030
refl 4706
law 4709
subst 4708 4331 4324 4335 4710
= 1 4707
spec 4342 506 4343
subst 4712 4706 4676 4713 4710
subst 4681 4706 4704 4711 4714
subst 4681 4704 4683 4705 4715
subst 4681 4683 4632 4703 4716
refl 4677
law 4718
subst 4680 4676 4632 4717 4719
spec 4599 507 4600
subst 4630 4677 4633 4720 4721
subst 4630 4633 470 4675 4722
refl 4509
law 4724
subst 4629 4507 470 4723 4725
subst 4513 4514 3224 4627 4726
* 417 2655
+ 4510 4597
= 4728 4729
spec 4620 507 4621
spec 4730 508 4731
subst 4506 4509 3224 4727 4732
refl 4503
law 4734
subst 4505 4497 3224 4733 4735
+ 1 4500
= 4501 4737
= 4499 1
* 5 458
* 5 4740
* 191 4741
* 17 544
* 17 4743
* 217 4744
= 4745 1
* 191 4740
* 5 4747
* 217 4743
* 17 4749
= 4750 70
= 4749 1
* 4399 458
spec 4403 458 4404
* 236 458
* 256 544
= 4756 4648
refl 4755
law 4758
subst 4757 236 4399 4409 4759
= 1 4756
spec 4416 458 4417
subst 4761 4755 4747 4762 4759
subst 4752 4755 4753 4760 4763
subst 4752 4753 460 4754 4764
refl 4748
law 4766
subst 4751 4747 460 4765 4767
* 4399 4740
spec 4403 4740 4404
* 236 4740
* 256 4743
* 1 4743
= 4772 4773
refl 4771
law 4775
subst 4774 236 4399 4409 4776
= 1 4772
spec 4416 4740 4417
subst 4778 4771 4742 4779 4776
subst 4746 4771 4769 4777 4780
subst 4746 4769 4748 4770 4781
subst 4746 4748 461 4768 4782
* 191 505
* 191 4784
* 217 514
* 217 4786
= 4787 2091
= 4786 1
* 191 504
* 5 4790
* 217 513
* 17 4792
= 4793 70
= 4792 1
* 4399 377
spec 4403 377 4404
* 236 377
* 256 399
= 4799 2006
refl 4798
law 4801
subst 4800 236 4399 4409 4802
= 1 4799
spec 4416 377 4417
subst 4804 4798 4790 4805 4802
subst 4795 4798 4796 4803 4806
subst 4795 4796 4740 4797 4807
refl 4791
law 4809
subst 4794 4790 4740 4808 4810
* 4399 504
spec 4403 504 4404
* 236 504
* 256 513
= 4815 4150
refl 4814
law 4817
subst 4816 236 4399 4409 4818
= 1 4815
spec 4416 504 4417
subst 4820 4814 4784 4821 4818
subst 4789 4814 4812 4819 4822
subst 4789 4812 4791 4813 4823
subst 4789 4791 4741 4811 4824
refl 4785
law 4826
subst 4788 4784 4741 4825 4827
spec 4599 505 4600
subst 4739 4785 4742 4828 4829
subst 4739 4742 461 4783 4830
refl 4498
law 4832
subst 4738 4496 461 4831 4833
subst 4502 4503 3225 4736 4834
* 417 2635
+ 4499 4597
= 4836 4837
spec 4620 505 4621
spec 4838 509 4839
subst 4495 4498 3225 4835 4840
refl 3483
law 4842
subst 4494 3481 3225 4841 4843
subst 3487 3488 3232 4492 4844
* 525 1
+ 4597 4483
= 4846 4847
* 1541 1
+ 3907 59
= 4849 4850
all 4851
spec 80 396 333
spec 4852 483 4853
spec 4848 510 4854
subst 3222 3483 3232 4845 4855
subst 3222 3232 542 3480 4856
* 484 390
* 525 411
= 4859 4846
refl 4858
law 4861
subst 4860 390 510 2955 4862
* 1 411
= 454 4864
refl 450
law 4866
subst 4865 327 484 2622 4867
subst 3219 4858 3220 4863 4868
subst 3219 3220 542 4857 4869
refl 3216
law 4871
subst 3218 450 542 4870 4872
+ 1 454
= 455 4874
= 453 1
* 5 506
+ 299 373
+ 4877 4878
+ 4877 4879
* 0 4880
spec 49 4880 333
= 453 48
= 402 1
+ 4877 4877
+ 4878 4885
+ 373 396
* 17 515
+ 4888 4888
+ 4887 4889
= 4890 1
+ 4877 373
+ 4877 4892
+ 299 4893
+ 4888 396
+ 4888 4895
+ 373 4896
= 4897 1
+ 299 4892
+ 4877 4899
+ 373 4895
+ 4888 4901
+ 4888 1
= 4902 4903
+ 373 4903
+ 373 1
+ 4888 4906
= 4905 4907
+ 396 8
+ 396 1
+ 5 4910
= 4909 4911
all 4912
spec 34 299 333
spec 4913 4877 4914
spec 4908 373 4915
refl 4900
law 4917
subst 4904 4899 4879 4916 4918
spec 4908 4892 4915
subst 4898 4900 4880 4919 4920
+ 373 4885
+ 299 4922
+ 396 4889
+ 373 4924
= 4925 4906
= 4924 1
+ 373 4877
+ 4877 4928
+ 396 4888
+ 4888 4930
= 4931 4903
+ 1 396
= 4910 4933
spec 15 373 333
spec 4934 4877 4935
refl 4929
law 4937
subst 4932 4928 4892 4936 4938
+ 396 4903
+ 4888 4910
= 4940 4941
+ 417 8
+ 5 718
= 4943 4944
all 4945
spec 34 373 333
spec 4946 4877 4947
spec 4942 4877 4948
subst 4927 4929 4893 4939 4949
refl 4923
law 4951
subst 4926 4922 4893 4950 4952
+ 4887 1
+ 373 4910
= 4954 4955
+ 396 5
+ 4957 1
= 4958 4909
all 4959
spec 23 299 333
spec 4960 373 4961
spec 4956 4885 4962
subst 4891 4923 4894 4953 4963
subst 4891 4894 4880 4921 4964
+ 4878 381
+ 4887 401
= 4967 4954
= 401 1
+ 0 4885
spec 3 4885 333
+ 0 380
+ 0 400
= 4973 2
= 400 1
* 377 2806
+ 312 312
* 399 4977
= 4978 1
* 377 378
+ 4980 4980
* 399 312
+ 4982 4982
= 4983 1
+ 4877 4980
+ 4888 4982
= 4986 4903
= 4982 1
* 5 2845
* 17 2847
= 4990 70
refl 4989
law 4992
subst 4991 2845 506 2850 4993
* 504 17
spec 2294 17 2300
* 2878 17
* 2880 102
= 4998 2812
refl 4997
law 5000
subst 4999 2878 504 2883 5001
= 1 4998
spec 2899 17 2900
subst 5003 4997 4980 5004 5001
subst 4988 4997 4995 5002 5005
subst 4988 4995 4989 4996 5006
subst 4988 4989 4877 4994 5007
refl 4985
law 5009
subst 4987 4980 4877 5008 5010
+ 1 4982
= 4983 5012
refl 4981
law 5014
subst 5013 4980 4877 5008 5015
subst 4984 4985 4885 5011 5016
* 399 2810
+ 4982 2005
= 5018 5019
spec 2918 378 2919
spec 5020 378 5021
subst 4979 4981 4885 5017 5022
= 400 2005
refl 380
law 5025
subst 5024 379 2806 2818 5026
subst 4975 4976 4885 5023 5027
refl 4972
law 5029
subst 4974 380 4885 5028 5030
+ 1 400
= 401 5032
= 398 1
* 0 2829
spec 49 2829 333
= 398 48
refl 376
law 5038
subst 5037 375 2829 2928 5039
subst 5034 5035 0 5036 5040
refl 381
law 5042
subst 5033 376 0 5041 5043
subst 4969 4972 4970 5031 5044
subst 4969 4970 4885 4971 5045
refl 4966
law 5047
subst 4968 381 4885 5046 5048
+ 1 401
= 402 5050
spec 4934 299 4935
refl 382
law 5053
subst 5051 374 4878 5052 5054
subst 4884 4966 4886 5049 5055
subst 4884 4886 4880 4965 5056
refl 449
law 5058
subst 4883 382 4880 5057 5059
subst 4876 4881 0 4882 5060
refl 451
law 5062
subst 4875 449 0 5061 5063
subst 3213 3216 3214 4873 5064
subst 3213 3214 542 3215 5065
refl 452
law 5067
subst 3212 451 542 5066 5068
subst 457 3205 2966 3210 5069
subst 457 2966 500 3204 5070
subst 457 500 443 2965 5071
subst 448 452 443 5072 333
* 5 469
* 5 471
* 5 473
* 102 396
* 102 5077
* 102 477
* 102 5079
* 102 417
* 102 5081
* 117 475
* 117 478
* 117 480
+ 5084 5085
+ 5084 5086
+ 5083 5087
+ 5082 5088
+ 5080 5089
+ 5080 5090
+ 5078 5091
+ 5076 5092
+ 5076 5093
+ 5075 5094
+ 5075 5095
+ 5075 5096
+ 5075 5097
+ 5074 5098
+ 5074 5099
= 1 447
+ 5100 0
add0 5100
law 5103
+ 1 0
= 447 5105
= 446 1
+ 5100 440
* 17 555
* 17 557
* 17 559
* 117 521
* 117 5112
* 117 522
* 117 5114
* 191 561
* 191 563
* 191 565
+ 5117 5118
+ 5117 5119
+ 5116 5120
+ 5115 5121
+ 5113 5122
+ 5113 5123
+ 5085 5124
+ 5111 5125
+ 5111 5126
+ 5110 5127
+ 5110 5128
+ 5110 5129
+ 5110 5130
+ 5109 5131
+ 5109 5132
+ 5133 445
+ 5133 1
= 5134 5135
= 445 1
* 0 510
spec 49 510 333
= 445 48
refl 440
law 5141
subst 5140 390 510 2955 5142
subst 5137 5138 0 5139 5143
refl 5108
law 5145
subst 5136 440 0 5144 5146
+ 1 445
= 446 5148
= 444 1
* 484 4880
+ 4888 4887
+ 4888 5152
* 525 5153
= 5154 1
+ 5078 5083
+ 5074 5156
+ 5074 5157
+ 5082 5087
+ 5080 5159
+ 5080 5160
+ 5076 5161
+ 5076 5162
+ 5075 5163
+ 5075 5164
+ 5075 5165
+ 5075 5166
+ 5158 5167
+ 5085 5116
+ 5109 5169
+ 5109 5170
+ 5115 5120
+ 5113 5172
+ 5113 5173
+ 5111 5174
+ 5111 5175
+ 5110 5176
+ 5110 5177
+ 5110 5178
+ 5110 5179
+ 5171 5180
= 5181 1
+ 5157 5167
+ 5074 5183
+ 5170 5180
+ 5109 5185
+ 5109 1
= 5186 5187
= 5185 1
+ 5156 5167
+ 5074 5190
+ 5169 5180
+ 5109 5192
= 5193 5187
= 5192 1
+ 5076 5091
+ 5076 5196
+ 5075 5197
+ 5075 5198
+ 5075 5199
+ 5075 5200
+ 5078 5201
+ 5111 5124
+ 5111 5203
+ 5110 5204
+ 5110 5205
+ 5110 5206
+ 5110 5207
+ 5085 5208
= 5209 1
+ 5078 5200
+ 5075 5211
+ 5085 5207
+ 5110 5213
+ 5110 1
= 5214 5215
= 5213 1
+ 5078 5199
+ 5075 5218
+ 5085 5206
+ 5110 5220
= 5221 5215
= 5220 1
+ 5078 5198
+ 5075 5224
+ 5085 5205
+ 5110 5226
= 5227 5215
= 5226 1
+ 5078 5197
+ 5075 5230
+ 5085 5204
+ 5110 5232
= 5233 5215
= 5232 1
+ 5078 5196
+ 5076 5236
+ 5085 5203
+ 5111 5238
+ 5111 1
= 5239 5240
+ 5085 5240
+ 5085 1
+ 5111 5243
= 5242 5244
+ 5118 8
+ 5118 1
+ 5 5247
= 5246 5248
all 5249
spec 34 5078 333
spec 5250 5076 5251
spec 5245 5091 5252
refl 5237
law 5254
subst 5241 5236 5093 5253 5255
spec 5245 5196 5252
subst 5235 5237 5094 5256 5257
refl 5231
law 5259
subst 5234 5230 5094 5258 5260
+ 5085 5215
+ 5110 5243
= 5262 5263
spec 5250 5075 5251
spec 5264 5197 5265
subst 5229 5231 5095 5261 5266
refl 5225
law 5268
subst 5228 5224 5095 5267 5269
spec 5264 5198 5265
subst 5223 5225 5096 5270 5271
refl 5219
law 5273
subst 5222 5218 5096 5272 5274
spec 5264 5199 5265
subst 5217 5219 5097 5275 5276
refl 5212
law 5278
subst 5216 5211 5097 5277 5279
spec 5264 5200 5265
subst 5210 5212 5098 5280 5281
+ 5083 5167
+ 5078 5283
+ 5116 5180
+ 5085 5285
= 5286 5243
= 5285 1
+ 5083 5166
+ 5075 5289
+ 5116 5179
+ 5110 5291
= 5292 5215
= 5291 1
+ 5083 5165
+ 5075 5295
+ 5116 5178
+ 5110 5297
= 5298 5215
= 5297 1
+ 5083 5164
+ 5075 5301
+ 5116 5177
+ 5110 5303
= 5304 5215
= 5303 1
+ 5083 5163
+ 5075 5307
+ 5116 5176
+ 5110 5309
= 5310 5215
= 5309 1
+ 5083 5162
+ 5076 5313
+ 5116 5175
+ 5111 5315
= 5316 5240
= 5315 1
+ 5083 5161
+ 5076 5319
+ 5116 5174
+ 5111 5321
= 5322 5240
= 5321 1
+ 5083 5160
+ 5080 5325
+ 5116 5173
+ 5113 5327
+ 5113 1
= 5328 5329
= 5327 1
+ 5083 5159
+ 5080 5332
+ 5116 5172
+ 5113 5334
= 5335 5329
+ 5115 1
+ 5116 5337
+ 5116 1
+ 5115 5339
= 5338 5340
* 217 1818
+ 5342 8
+ 5342 1
+ 5 5344
= 5343 5345
all 5346
spec 34 5083 333
spec 5347 5082 5348
spec 5341 5087 5349
refl 5333
law 5351
subst 5336 5332 5089 5350 5352
+ 5116 5329
+ 5113 5339
= 5354 5355
spec 5347 5080 5348
spec 5356 5159 5357
subst 5331 5333 5090 5353 5358
refl 5326
law 5360
subst 5330 5325 5090 5359 5361
spec 5356 5160 5357
subst 5324 5326 5091 5362 5363
refl 5320
law 5365
subst 5323 5319 5091 5364 5366
+ 5116 5240
+ 5111 5339
= 5368 5369
spec 5347 5076 5348
spec 5370 5161 5371
subst 5318 5320 5196 5367 5372
refl 5314
law 5374
subst 5317 5313 5196 5373 5375
spec 5370 5162 5371
subst 5312 5314 5197 5376 5377
refl 5308
law 5379
subst 5311 5307 5197 5378 5380
+ 5116 5215
+ 5110 5339
= 5382 5383
spec 5347 5075 5348
spec 5384 5163 5385
subst 5306 5308 5198 5381 5386
refl 5302
law 5388
subst 5305 5301 5198 5387 5389
spec 5384 5164 5385
subst 5300 5302 5199 5390 5391
refl 5296
law 5393
subst 5299 5295 5199 5392 5394
spec 5384 5165 5385
subst 5294 5296 5200 5395 5396
refl 5290
law 5398
subst 5293 5289 5200 5397 5399
spec 5384 5166 5385
subst 5288 5290 5201 5400 5401
refl 5284
law 5403
subst 5287 5283 5201 5402 5404
+ 5169 1
+ 5085 5339
= 5406 5407
+ 5118 5
+ 5409 1
= 5410 5246
all 5411
spec 23 5078 333
spec 5412 5083 5413
spec 5408 5167 5414
subst 5195 5284 5202 5405 5415
subst 5195 5202 5098 5282 5416
refl 5191
law 5418
subst 5194 5190 5098 5417 5419
+ 5170 1
+ 5109 5406
= 5421 5422
* 102 1683
+ 5424 5
+ 5425 1
+ 5424 8
= 5426 5427
all 5428
spec 23 5074 333
spec 5429 5156 5430
spec 5423 5167 5431
subst 5189 5191 5099 5420 5432
refl 5184
law 5434
subst 5188 5183 5099 5433 5435
+ 5171 1
+ 5109 5421
= 5437 5438
spec 5429 5157 5430
spec 5439 5167 5440
subst 5182 5184 5100 5436 5441
* 396 4880
* 483 4880
+ 5443 5444
* 417 5153
* 524 5153
+ 5446 5447
= 5448 1
+ 5158 5444
+ 5171 5447
= 5451 5437
= 5447 1
+ 5080 5084
+ 5075 5454
+ 5075 5455
+ 5082 5086
+ 5080 5457
+ 5076 5458
+ 5076 5459
+ 5075 5460
+ 5075 5461
+ 5456 5462
+ 5113 5117
+ 5110 5464
+ 5110 5465
+ 5115 5119
+ 5113 5467
+ 5111 5468
+ 5111 5469
+ 5110 5470
+ 5110 5471
+ 5466 5472
= 5473 1
+ 5455 5462
+ 5075 5475
+ 5465 5472
+ 5110 5477
= 5478 5215
= 5477 1
+ 5454 5462
+ 5075 5481
+ 5464 5472
+ 5110 5483
= 5484 5215
= 5483 1
+ 5076 5160
+ 5076 5487
+ 5075 5488
+ 5075 5489
+ 5080 5490
+ 5111 5173
+ 5111 5492
+ 5110 5493
+ 5110 5494
+ 5113 5495
= 5496 1
+ 5080 5489
+ 5075 5498
+ 5113 5494
+ 5110 5500
= 5501 5215
= 5500 1
+ 5080 5488
+ 5075 5504
+ 5113 5493
+ 5110 5506
= 5507 5215
= 5506 1
+ 5080 5487
+ 5076 5510
+ 5113 5492
+ 5111 5512
= 5513 5240
+ 5113 5240
+ 5111 5329
= 5515 5516
* 191 971
* 191 5518
+ 5519 8
+ 5519 1
+ 5 5521
= 5520 5522
all 5523
spec 34 5080 333
spec 5524 5076 5525
spec 5517 5160 5526
refl 5511
law 5528
subst 5514 5510 5162 5527 5529
spec 5517 5487 5526
subst 5509 5511 5163 5530 5531
refl 5505
law 5533
subst 5508 5504 5163 5532 5534
+ 5113 5215
+ 5110 5329
= 5536 5537
spec 5524 5075 5525
spec 5538 5488 5539
subst 5503 5505 5164 5535 5540
refl 5499
law 5542
subst 5502 5498 5164 5541 5543
spec 5538 5489 5539
subst 5497 5499 5165 5544 5545
+ 5084 5462
+ 5080 5547
+ 5117 5472
+ 5113 5549
= 5550 5329
= 5549 1
+ 5084 5461
+ 5075 5553
+ 5117 5471
+ 5110 5555
= 5556 5215
= 5555 1
+ 5084 5460
+ 5075 5559
+ 5117 5470
+ 5110 5561
= 5562 5215
= 5561 1
+ 5084 5459
+ 5076 5565
+ 5117 5469
+ 5111 5567
= 5568 5240
= 5567 1
+ 5084 5458
+ 5076 5571
+ 5117 5468
+ 5111 5573
= 5574 5240
= 5573 1
+ 5084 5457
+ 5080 5577
+ 5117 5467
+ 5113 5579
= 5580 5329
+ 5117 5337
+ 5117 1
+ 5115 5583
= 5582 5584
* 217 1725
+ 5586 8
+ 5586 1
+ 5 5588
= 5587 5589
all 5590
spec 34 5084 333
spec 5591 5082 5592
spec 5585 5086 5593
refl 5578
law 5595
subst 5581 5577 5159 5594 5596
+ 5117 5329
+ 5113 5583
= 5598 5599
spec 5591 5080 5592
spec 5600 5457 5601
subst 5576 5578 5160 5597 5602
refl 5572
law 5604
subst 5575 5571 5160 5603 5605
+ 5117 5240
+ 5111 5583
= 5607 5608
spec 5591 5076 5592
spec 5609 5458 5610
subst 5570 5572 5487 5606 5611
refl 5566
law 5613
subst 5569 5565 5487 5612 5614
spec 5609 5459 5610
subst 5564 5566 5488 5615 5616
refl 5560
law 5618
subst 5563 5559 5488 5617 5619
+ 5117 5215
+ 5110 5583
= 5621 5622
spec 5591 5075 5592
spec 5623 5460 5624
subst 5558 5560 5489 5620 5625
refl 5554
law 5627
subst 5557 5553 5489 5626 5628
spec 5623 5461 5624
subst 5552 5554 5490 5629 5630
refl 5548
law 5632
subst 5551 5547 5490 5631 5633
+ 5464 1
= 5635 5599
+ 5519 5
+ 5637 1
= 5638 5520
all 5639
spec 23 5080 333
spec 5640 5084 5641
spec 5636 5462 5642
subst 5486 5548 5491 5634 5643
subst 5486 5491 5165 5546 5644
refl 5482
law 5646
subst 5485 5481 5165 5645 5647
+ 5465 1
+ 5110 5635
= 5649 5650
* 102 1658
+ 5652 5
+ 5653 1
+ 5652 8
= 5654 5655
all 5656
spec 23 5075 333
spec 5657 5454 5658
spec 5651 5462 5659
subst 5480 5482 5166 5648 5660
refl 5476
law 5662
subst 5479 5475 5166 5661 5663
+ 5466 1
+ 5110 5649
= 5665 5666
spec 5657 5455 5658
spec 5667 5462 5668
subst 5474 5476 5167 5664 5669
* 477 4880
* 482 4880
+ 5671 5672
* 521 5153
* 523 5153
+ 5674 5675
= 5676 1
+ 5456 5672
+ 5466 5675
= 5679 5665
= 5675 1
+ 5082 5085
+ 5076 5682
+ 5076 5683
+ 5456 5684
+ 5115 5118
+ 5111 5686
+ 5111 5687
+ 5466 5688
= 5689 1
+ 5455 5684
+ 5075 5691
+ 5465 5688
+ 5110 5693
= 5694 5215
= 5693 1
+ 5454 5684
+ 5075 5697
+ 5464 5688
+ 5110 5699
= 5700 5215
= 5699 1
+ 5076 5457
+ 5076 5703
+ 5080 5704
+ 5111 5467
+ 5111 5706
+ 5113 5707
= 5708 1
+ 5080 5703
+ 5076 5710
+ 5113 5706
+ 5111 5712
= 5713 5240
spec 5517 5457 5526
refl 5711
law 5716
subst 5714 5710 5459 5715 5717
spec 5517 5703 5526
subst 5709 5711 5460 5718 5719
+ 5084 5684
+ 5080 5721
+ 5117 5688
+ 5113 5723
= 5724 5329
= 5723 1
+ 5084 5683
+ 5076 5727
+ 5117 5687
+ 5111 5729
= 5730 5240
= 5729 1
+ 5084 5682
+ 5076 5733
+ 5117 5686
+ 5111 5735
= 5736 5240
spec 5585 5085 5593
refl 5734
law 5739
subst 5737 5733 5457 5738 5740
spec 5609 5682 5610
subst 5732 5734 5703 5741 5742
refl 5728
law 5744
subst 5731 5727 5703 5743 5745
spec 5609 5683 5610
subst 5726 5728 5704 5746 5747
refl 5722
law 5749
subst 5725 5721 5704 5748 5750
spec 5636 5684 5642
subst 5702 5722 5705 5751 5752
subst 5702 5705 5460 5720 5753
refl 5698
law 5755
subst 5701 5697 5460 5754 5756
spec 5651 5684 5659
subst 5696 5698 5461 5757 5758
refl 5692
law 5760
subst 5695 5691 5461 5759 5761
spec 5667 5684 5668
subst 5690 5692 5462 5762 5763
* 417 4880
+ 5671 5765
* 522 5153
+ 5674 5767
= 5768 1
+ 5456 5765
+ 5466 5767
= 5771 5665
= 5767 1
* 417 4877
* 417 4879
+ 5774 5775
* 522 4888
* 522 5152
+ 5777 5778
= 5779 1
+ 5076 5775
+ 5111 5778
= 5782 5240
= 5778 1
* 417 4878
+ 5774 5785
* 522 4887
+ 5777 5787
= 5788 1
+ 5076 5785
+ 5111 5787
= 5791 5240
= 5787 1
* 417 299
* 417 373
+ 5794 5795
* 522 373
* 522 396
+ 5797 5798
= 5799 1
+ 5082 5795
+ 5115 5798
= 5802 5337
= 5798 1
* 117 3805
* 217 5805
* 191 3808
* 215 5807
= 5808 1
* 117 3812
* 191 3814
= 5811 243
refl 5810
law 5813
subst 5812 3812 480 3847 5814
* 3805 3805
spec 3821 3805 3828
* 3830 3805
* 3832 3808
= 5819 3862
refl 5818
law 5821
subst 5820 3830 3805 3835 5822
= 1 5819
spec 3842 3805 3843
subst 5824 5818 5806 5825 5822
subst 5809 5818 5816 5823 5826
subst 5809 5816 5810 5817 5827
subst 5809 5810 5085 5815 5828
* 217 373
* 217 5830
* 215 396
* 215 5832
= 5833 2003
= 5832 1
* 117 3830
* 191 3832
= 5837 243
refl 5836
law 5839
subst 5838 3830 3805 3835 5840
* 3805 117
spec 3821 117 3828
* 3830 117
* 3832 191
= 5845 2944
refl 5844
law 5847
subst 5846 3830 3805 3835 5848
= 1 5845
spec 3842 117 3843
subst 5850 5844 5830 5851 5848
subst 5835 5844 5842 5849 5852
subst 5835 5842 5836 5843 5853
subst 5835 5836 5805 5841 5854
refl 5831
law 5856
subst 5834 5830 5805 5855 5857
spec 3909 373 3910
subst 5804 5831 5806 5858 5859
subst 5804 5806 5085 5829 5860
refl 5801
law 5862
subst 5803 5795 5085 5861 5863
+ 1 5798
= 5799 5865
= 5797 1
* 102 3851
* 217 5868
* 117 3853
* 215 5870
= 5871 1
* 217 3851
* 102 5873
* 215 3853
* 117 5875
= 5876 237
= 5875 1
* 3851 217
spec 3856 217 3857
* 259 217
* 3860 215
= 5882 2027
refl 5881
law 5884
subst 5883 259 3851 3864 5885
= 1 5882
spec 3871 217 3872
subst 5887 5881 5873 5888 5885
subst 5878 5881 5879 5886 5889
subst 5878 5879 5081 5880 5890
refl 5874
law 5892
subst 5877 5873 5081 5891 5893
* 3851 3851
spec 3856 3851 3857
* 259 3851
* 3860 3853
* 1 3853
= 5898 5899
refl 5897
law 5901
subst 5900 259 3851 3864 5902
= 1 5898
spec 3871 3851 3872
subst 5904 5897 5869 5905 5902
subst 5872 5897 5895 5903 5906
subst 5872 5895 5874 5896 5907
subst 5872 5874 5082 5894 5908
* 217 299
* 217 5910
* 215 373
* 215 5912
= 5913 2003
= 5912 1
* 102 259
* 117 3860
= 5917 237
refl 5916
law 5919
subst 5918 259 3851 3864 5920
* 3851 102
spec 3856 102 3857
* 259 102
* 3860 117
* 1 117
= 5925 5926
refl 5924
law 5928
subst 5927 259 3851 3864 5929
= 1 5925
spec 3871 102 3872
subst 5931 5924 5910 5932 5929
subst 5915 5924 5922 5930 5933
subst 5915 5922 5916 5923 5934
subst 5915 5916 5868 5921 5935
refl 5911
law 5937
subst 5914 5910 5868 5936 5938
spec 3909 299 3910
subst 5867 5911 5869 5939 5940
subst 5867 5869 5082 5909 5941
refl 5796
law 5943
subst 5866 5794 5082 5942 5944
subst 5800 5801 5682 5864 5945
* 522 4906
+ 5797 3907
= 5947 5948
spec 3931 299 3932
spec 5949 373 5950
subst 5793 5796 5682 5946 5951
refl 5790
law 5953
subst 5792 5785 5682 5952 5954
+ 1 5787
= 5788 5956
= 5777 1
* 5 3942
* 217 5959
* 17 3945
* 215 5961
= 5962 1
* 5 3949
* 17 3951
= 5965 70
refl 5964
law 5967
subst 5966 3949 473 3979 5968
* 4076 3942
spec 4081 3942 4082
* 3822 3942
* 260 3945
= 5973 3987
refl 5972
law 5975
subst 5974 3822 4076 4087 5976
= 1 5973
spec 4094 3942 4095
subst 5978 5972 5960 5979 5976
subst 5963 5972 5970 5977 5980
subst 5963 5970 5964 5971 5981
subst 5963 5964 5076 5969 5982
* 217 4877
* 217 5984
* 215 4888
* 215 5986
= 5987 2003
= 5986 1
* 5 4004
* 17 4006
= 5991 70
refl 5990
law 5993
subst 5992 4004 3942 4022 5994
* 4076 506
spec 4081 506 4082
* 3822 506
* 260 515
= 5999 4030
refl 5998
law 6001
subst 6000 3822 4076 4087 6002
= 1 5999
spec 4094 506 4095
subst 6004 5998 5984 6005 6002
subst 5989 5998 5996 6003 6006
subst 5989 5996 5990 5997 6007
subst 5989 5990 5959 5995 6008
refl 5985
law 6010
subst 5988 5984 5959 6009 6011
spec 3909 4877 3910
subst 5958 5985 5960 6012 6013
subst 5958 5960 5076 5983 6014
refl 5786
law 6016
subst 5957 5774 5076 6015 6017
subst 5789 5790 5683 5955 6018
* 522 4903
+ 5777 3907
= 6020 6021
spec 3931 4877 3932
spec 6022 4878 6023
subst 5784 5786 5683 6019 6024
refl 5781
law 6026
subst 5783 5775 5683 6025 6027
+ 1 5778
= 5779 6029
refl 5776
law 6031
subst 6030 5774 5076 6015 6032
subst 5780 5781 5684 6028 6033
spec 6022 4879 6023
subst 5773 5776 5684 6034 6035
refl 5770
law 6037
subst 5772 5765 5684 6036 6038
+ 1 5767
= 5768 6040
= 5674 1
* 477 4877
* 477 4879
+ 6043 6044
* 521 4888
* 521 5152
+ 6046 6047
= 6048 1
+ 5075 6044
+ 5110 6047
= 6051 5215
= 6047 1
* 477 4878
+ 6043 6054
* 521 4887
+ 6046 6056
= 6057 1
+ 5075 6054
+ 5110 6056
= 6060 5215
= 6056 1
* 477 299
* 477 373
+ 6063 6064
* 521 373
* 521 396
+ 6066 6067
= 6068 1
+ 5080 6064
+ 5113 6067
= 6071 5329
= 6067 1
* 191 5805
* 217 5807
= 6075 1
* 117 4217
* 191 4219
= 6078 243
refl 6077
law 6080
subst 6079 4217 478 4245 6081
* 405 3805
spec 4225 3805 4226
* 406 3805
* 2549 3808
= 6086 3862
refl 6085
law 6088
subst 6087 406 405 4233 6089
= 1 6086
spec 4240 3805 4241
subst 6091 6085 6074 6092 6089
subst 6076 6085 6083 6090 6093
subst 6076 6083 6077 6084 6094
subst 6076 6077 5084 6082 6095
* 191 5830
* 217 5832
= 6098 2091
refl 6097
law 6100
subst 6099 5830 5805 5855 6101
spec 4282 373 4283
subst 6073 6097 6074 6102 6103
subst 6073 6074 5084 6096 6104
refl 6070
law 6106
subst 6072 6064 5084 6105 6107
+ 1 6067
= 6068 6109
= 6066 1
* 191 5868
* 217 5870
= 6113 1
* 191 3851
* 102 6115
* 217 3853
* 117 6117
= 6118 237
= 6117 1
* 4249 217
spec 4253 217 4254
* 4256 217
* 3830 215
= 6124 2027
refl 6123
law 6126
subst 6125 4256 4249 4260 6127
= 1 6124
spec 4267 217 4268
subst 6129 6123 6115 6130 6127
subst 6120 6123 6121 6128 6131
subst 6120 6121 5079 6122 6132
refl 6116
law 6134
subst 6119 6115 5079 6133 6135
* 4249 3851
spec 4253 3851 4254
* 4256 3851
* 3830 3853
= 6140 5899
refl 6139
law 6142
subst 6141 4256 4249 4260 6143
= 1 6140
spec 4267 3851 4268
subst 6145 6139 6112 6146 6143
subst 6114 6139 6137 6144 6147
subst 6114 6137 6116 6138 6148
subst 6114 6116 5080 6136 6149
* 191 5910
* 217 5912
= 6152 2091
refl 6151
law 6154
subst 6153 5910 5868 5936 6155
spec 4282 299 4283
subst 6111 6151 6112 6156 6157
subst 6111 6112 5080 6150 6158
refl 6065
law 6160
subst 6110 6063 5080 6159 6161
subst 6069 6070 5454 6108 6162
* 521 4906
+ 6066 4280
= 6164 6165
spec 4304 299 4305
spec 6166 373 6167
subst 6062 6065 5454 6163 6168
refl 6059
law 6170
subst 6061 6054 5454 6169 6171
+ 1 6056
= 6057 6173
= 6046 1
* 191 5959
* 217 5961
= 6177 1
* 5 4318
* 17 4320
= 6180 70
refl 6179
law 6182
subst 6181 4318 471 4347 6183
* 4399 3942
spec 4403 3942 4404
* 236 3942
* 256 3945
= 6188 3987
refl 6187
law 6190
subst 6189 236 4399 4409 6191
= 1 6188
spec 4416 3942 4417
subst 6193 6187 6176 6194 6191
subst 6178 6187 6185 6192 6195
subst 6178 6185 6179 6186 6196
subst 6178 6179 5075 6184 6197
* 191 5984
* 217 5986
= 6200 2091
refl 6199
law 6202
subst 6201 5984 5959 6009 6203
spec 4282 4877 4283
subst 6175 6199 6176 6204 6205
subst 6175 6176 5075 6198 6206
refl 6055
law 6208
subst 6174 6043 5075 6207 6209
subst 6058 6059 5455 6172 6210
* 521 4903
+ 6046 4280
= 6212 6213
spec 4304 4877 4305
spec 6214 4878 6215
subst 6053 6055 5455 6211 6216
refl 6050
law 6218
subst 6052 6044 5455 6217 6219
+ 1 6047
= 6048 6221
refl 6045
law 6223
subst 6222 6043 5075 6207 6224
subst 6049 6050 5456 6220 6225
spec 6214 4879 6215
subst 6042 6045 5456 6226 6227
refl 5766
law 6229
subst 6041 5671 5456 6228 6230
subst 5769 5770 5685 6039 6231
spec 4464 4880 4470
subst 5681 5766 5685 6232 6233
subst 5681 5685 5462 5764 6234
refl 5678
law 6236
subst 5680 5672 5462 6235 6237
+ 1 5675
= 5676 6239
refl 5673
law 6241
subst 6240 5671 5456 6228 6242
subst 5677 5678 5463 6238 6243
spec 4485 4880 4486
subst 5453 5673 5463 6244 6245
subst 5453 5463 5167 5670 6246
refl 5450
law 6248
subst 5452 5444 5167 6247 6249
+ 1 5447
= 5448 6251
= 5446 1
* 396 4877
* 396 4879
+ 6254 6255
* 417 4888
* 417 5152
+ 6257 6258
= 6259 1
+ 5074 6255
+ 5109 6258
= 6262 5187
= 6258 1
* 396 4878
+ 6254 6265
* 417 4887
+ 6257 6267
= 6268 1
+ 5074 6265
+ 5109 6267
= 6271 5187
= 6267 1
* 396 299
* 396 373
+ 6274 6275
* 417 396
+ 5795 6277
= 6278 1
+ 5078 6275
+ 5085 6277
= 6281 5243
= 6277 1
* 117 405
* 191 6284
* 191 477
* 217 6286
= 6287 1
* 117 4531
* 191 4533
= 6290 243
refl 6289
law 6292
subst 6291 4531 475 4549 6293
* 405 405
spec 4225 405 4226
* 406 405
* 2549 477
= 6298 4557
refl 6297
law 6300
subst 6299 406 405 4233 6301
= 1 6298
spec 4240 405 4241
subst 6303 6297 6285 6304 6301
subst 6288 6297 6295 6302 6305
subst 6288 6295 6289 6296 6306
subst 6288 6289 5083 6294 6307
* 191 373
* 191 6309
* 217 396
* 217 6311
= 6312 2091
= 6311 1
* 117 406
* 191 2549
= 6316 243
refl 6315
law 6318
subst 6317 406 405 4233 6319
* 405 117
spec 4225 117 4226
* 406 117
* 2549 191
= 6324 2944
refl 6323
law 6326
subst 6325 406 405 4233 6327
= 1 6324
spec 4240 117 4241
subst 6329 6323 6309 6330 6327
subst 6314 6323 6321 6328 6331
subst 6314 6321 6315 6322 6332
subst 6314 6315 6284 6320 6333
refl 6310
law 6335
subst 6313 6309 6284 6334 6336
spec 4599 373 4600
subst 6283 6310 6285 6337 6338
subst 6283 6285 5083 6308 6339
refl 6280
law 6341
subst 6282 6275 5083 6340 6342
+ 1 6277
= 6278 6344
= 5795 1
* 102 4249
* 191 6347
= 5806 1
* 191 4249
* 102 6350
= 5810 237
= 3812 1
* 4249 191
spec 4253 191 4254
* 4256 191
= 3831 2195
refl 6356
law 6358
subst 6357 4256 4249 4260 6359
= 1 3831
spec 4267 191 4268
subst 6361 6356 6350 6362 6359
subst 6353 6356 6354 6360 6363
subst 6353 6354 5077 6355 6364
refl 6351
law 6366
subst 6352 6350 5077 6365 6367
* 4249 4249
spec 4253 4249 4254
* 4256 4249
* 1 3805
= 5818 6372
refl 6371
law 6374
subst 6373 4256 4249 4260 6375
= 1 5818
spec 4267 4249 4268
subst 6377 6371 6348 6378 6375
subst 6349 6371 6369 6376 6379
subst 6349 6369 6351 6370 6380
subst 6349 6351 5078 6368 6381
* 191 299
* 191 6383
= 5831 2091
= 5830 1
* 102 4256
= 5836 237
refl 6387
law 6389
subst 6388 4256 4249 4260 6390
* 4249 102
spec 4253 102 4254
* 4256 102
= 5844 5926
refl 6394
law 6396
subst 6395 4256 4249 4260 6397
= 1 5844
spec 4267 102 4268
subst 6399 6394 6383 6400 6397
subst 6386 6394 6392 6398 6401
subst 6386 6392 6387 6393 6402
subst 6386 6387 6347 6391 6403
refl 6384
law 6405
subst 6385 6383 6347 6404 6406
spec 4599 299 4600
subst 6346 6384 6348 6407 6408
subst 6346 6348 5078 6382 6409
refl 6276
law 6411
subst 6345 6274 5078 6410 6412
subst 6279 6280 5156 6343 6413
* 417 4906
+ 5795 4597
= 6415 6416
spec 4620 299 4621
spec 6417 373 6418
subst 6273 6276 5156 6414 6419
refl 6270
law 6421
subst 6272 6265 5156 6420 6422
+ 1 6267
= 6268 6424
= 6257 1
* 5 4631
* 191 6427
* 17 4634
* 217 6429
= 6430 1
* 5 4638
* 17 4640
= 6433 70
refl 6432
law 6435
subst 6434 4638 469 4657 6436
* 4399 4631
spec 4403 4631 4404
* 236 4631
* 256 4634
= 6441 4665
refl 6440
law 6443
subst 6442 236 4399 4409 6444
= 1 6441
spec 4416 4631 4417
subst 6446 6440 6428 6447 6444
subst 6431 6440 6438 6445 6448
subst 6431 6438 6432 6439 6449
subst 6431 6432 5074 6437 6450
* 191 4877
* 191 6452
* 217 4888
* 217 6454
= 6455 2091
= 6454 1
* 5 4682
* 17 4684
= 6459 70
refl 6458
law 6461
subst 6460 4682 4631 4700 6462
* 4399 506
spec 4403 506 4404
* 236 506
* 256 515
= 6467 4030
refl 6466
law 6469
subst 6468 236 4399 4409 6470
= 1 6467
spec 4416 506 4417
subst 6472 6466 6452 6473 6470
subst 6457 6466 6464 6471 6474
subst 6457 6464 6458 6465 6475
subst 6457 6458 6427 6463 6476
refl 6453
law 6478
subst 6456 6452 6427 6477 6479
spec 4599 4877 4600
subst 6426 6453 6428 6480 6481
subst 6426 6428 5074 6451 6482
refl 6266
law 6484
subst 6425 6254 5074 6483 6485
subst 6269 6270 5157 6423 6486
* 417 4903
+ 6257 4597
= 6488 6489
spec 4620 4877 4621
spec 6490 4878 6491
subst 6264 6266 5157 6487 6492
refl 6261
law 6494
subst 6263 6255 5157 6493 6495
+ 1 6258
= 6259 6497
refl 6256
law 6499
subst 6498 6254 5074 6483 6500
subst 6260 6261 5158 6496 6501
spec 6490 4879 6491
subst 6253 6256 5158 6502 6503
refl 5445
law 6505
subst 6252 5443 5158 6504 6506
subst 5449 5450 5168 6250 6507
spec 4848 4880 4854
subst 5155 5445 5168 6508 6509
subst 5155 5168 5100 5442 6510
* 484 382
* 525 402
= 6513 4846
refl 6512
law 6515
subst 6514 382 4880 5057 6516
* 1 402
= 444 6518
refl 439
law 6520
subst 6519 327 484 2622 6521
subst 5150 6512 5151 6517 6522
subst 5150 5151 5100 6511 6523
refl 441
law 6525
subst 5149 439 5100 6524 6526
subst 5107 5108 5102 5147 6527
subst 5107 5102 5100 5104 6528
refl 442
law 6530
subst 5106 441 5100 6529 6531
subst 448 5102 5100 5104 6532
subst 5101 442 5100 6533 6531
* 4880 484
* 5153 525
= 6536 1
+ 5075 5076
+ 5075 6538
+ 5074 6539
+ 5075 5093
+ 5075 6541
+ 5074 6542
+ 6540 6543
+ 5110 5111
+ 5110 6545
+ 5109 6546
+ 5110 5126
+ 5110 6548
+ 5109 6549
+ 6547 6550
= 6551 1
+ 6539 6543
+ 5074 6553
+ 6546 6550
+ 5109 6555
= 6556 5187
= 6555 1
+ 5074 5097
+ 5075 6559
+ 5110 5187
+ 5109 5215
= 6561 6562
+ 5652 1
+ 5 6564
= 5655 6565
all 6566
spec 34 5075 333
spec 6567 5074 6568
spec 6563 5097 6569
+ 6538 6543
+ 5075 6571
+ 6545 6550
+ 5110 6573
= 6574 5215
= 6573 1
+ 5074 5096
+ 5075 6577
spec 6563 5096 6569
+ 5076 6543
+ 5075 6580
+ 5111 6550
+ 5110 6582
= 6583 5215
= 6582 1
+ 5076 6542
+ 5074 6586
+ 5111 6549
+ 5109 6588
= 6589 5187
= 6588 1
+ 5076 6541
+ 5075 6592
+ 5111 6548
+ 5110 6594
= 6595 5215
+ 5111 5215
+ 5110 5240
= 6597 6598
* 102 3123
+ 6600 8
+ 6600 1
+ 5 6602
= 6601 6603
all 6604
spec 34 5076 333
spec 6605 5075 6606
spec 6599 5093 6607
refl 6593
law 6609
subst 6596 6592 5095 6608 6610
spec 6599 6541 6607
subst 6591 6593 5096 6611 6612
refl 6587
law 6614
subst 6590 6586 5096 6613 6615
+ 5111 5187
+ 5109 5240
= 6617 6618
spec 6605 5074 6606
spec 6619 6542 6620
subst 6585 6587 6577 6616 6621
refl 6581
law 6623
subst 6584 6580 6577 6622 6624
+ 6545 1
= 6626 6598
spec 5657 5076 5658
spec 6627 6543 6628
subst 6576 6581 6578 6625 6629
subst 6576 6578 6559 6579 6630
refl 6572
law 6632
subst 6575 6571 6559 6631 6633
+ 6546 1
+ 5110 6626
= 6635 6636
spec 5657 6538 5658
spec 6637 6543 6638
subst 6558 6572 6560 6634 6639
subst 6558 6560 5099 6570 6640
refl 6554
law 6642
subst 6557 6553 5099 6641 6643
+ 6547 1
+ 5109 6635
= 6645 6646
spec 5429 6539 5430
spec 6647 6543 6648
subst 6552 6554 5100 6644 6649
* 4877 484
* 4879 484
+ 6651 6652
* 4888 525
* 5152 525
+ 6654 6655
= 6656 1
+ 6540 6652
+ 6547 6655
= 6659 6645
= 6655 1
+ 6540 5092
+ 6547 5125
= 6663 1
+ 6539 5092
+ 5074 6665
+ 6546 5125
+ 5109 6667
= 6668 5187
= 6667 1
+ 6538 5092
+ 5075 6671
+ 6545 5125
+ 5110 6673
= 6674 5215
spec 6627 5092 6628
refl 6672
law 6677
subst 6675 6671 6541 6676 6678
spec 6637 5092 6638
subst 6670 6672 6542 6679 6680
refl 6666
law 6682
subst 6669 6665 6542 6681 6683
spec 6647 5092 6648
subst 6664 6666 6543 6684 6685
* 4878 484
+ 6651 6687
* 4887 525
+ 6654 6689
= 6690 1
+ 6540 6687
+ 6547 6689
= 6693 6645
= 6689 1
+ 5080 5082
+ 5080 6696
+ 5078 6697
+ 6698 5088
+ 5113 5115
+ 5113 6700
+ 5085 6701
+ 6702 5121
= 6703 1
+ 6697 5088
+ 5078 6705
+ 6701 5121
+ 5085 6707
= 6708 5243
= 6707 1
+ 6696 5088
+ 5080 6711
+ 6700 5121
+ 5113 6713
= 6714 5329
+ 6700 1
+ 5113 5337
= 6716 6717
spec 5640 5082 5641
spec 6718 5088 6719
refl 6712
law 6721
subst 6715 6711 5090 6720 6722
+ 6701 1
+ 5113 6716
= 6724 6725
spec 5640 6696 5641
spec 6726 5088 6727
subst 6710 6712 5091 6723 6728
refl 6706
law 6730
subst 6709 6705 5091 6729 6731
+ 6702 1
+ 5085 6724
= 6733 6734
spec 5412 6697 5413
spec 6735 5088 6736
subst 6704 6706 5092 6732 6737
* 299 484
* 373 484
+ 6739 6740
* 373 525
* 396 525
+ 6742 6743
= 6744 1
+ 6698 6740
+ 6702 6743
= 6747 6733
= 6743 1
* 373 396
* 373 483
+ 6750 6751
* 396 417
* 396 524
+ 6753 6754
= 6755 1
+ 5083 6751
+ 5116 6754
= 6758 5339
= 6754 1
* 373 477
* 373 482
+ 6761 6762
* 396 521
* 396 523
+ 6764 6765
= 6766 1
+ 5084 6762
+ 5117 6765
= 6769 5583
= 6765 1
* 373 417
+ 6761 6772
* 396 522
+ 6764 6774
= 6775 1
+ 5084 6772
+ 5117 6774
= 6778 5583
* 396 1
* 191 243
= 6780 6781
spec 3826 117 3827
spec 6782 417 6783
refl 6777
law 6785
subst 6779 6772 5085 6784 6786
+ 1 6774
= 6775 6788
spec 6782 477 6783
refl 6773
law 6791
subst 6789 6761 5084 6790 6792
subst 6776 6777 5086 6787 6793
* 396 967
+ 6764 6780
= 6795 6796
* 417 8
* 417 5
+ 6799 4597
= 6798 6800
all 6801
spec 74 373 333
spec 6802 477 6803
spec 6797 417 6804
subst 6771 6773 5086 6794 6805
refl 6768
law 6807
subst 6770 6762 5086 6806 6808
+ 1 6765
= 6766 6810
refl 6763
law 6812
subst 6811 6761 5084 6790 6813
subst 6767 6768 5087 6809 6814
spec 6797 482 6804
subst 6760 6763 5087 6815 6816
refl 6757
law 6818
subst 6759 6751 5087 6817 6819
+ 1 6754
= 6755 6821
spec 6782 396 6783
refl 6752
law 6824
subst 6822 6750 5083 6823 6825
subst 6756 6757 5088 6820 6826
* 396 718
+ 6753 6780
= 6828 6829
spec 6802 396 6803
spec 6830 483 6831
subst 6749 6752 5088 6827 6832
refl 6746
law 6834
subst 6748 6740 5088 6833 6835
+ 1 6743
= 6744 6837
= 6742 1
* 299 396
* 299 483
+ 6840 6841
* 373 524
+ 6772 6843
= 6844 1
+ 5078 6841
+ 5085 6843
= 6847 5243
= 6843 1
* 299 477
* 299 482
+ 6850 6851
* 373 521
* 373 523
+ 6853 6854
= 6855 1
+ 5080 6851
+ 5113 6854
= 6858 5329
= 6854 1
* 299 417
+ 6850 6861
* 373 522
+ 6853 6863
= 6864 1
+ 5080 6861
+ 5113 6863
= 6867 5329
* 373 1
* 117 237
= 6869 6870
spec 1874 102 1875
spec 6871 417 6872
refl 6866
law 6874
subst 6868 6861 5082 6873 6875
+ 1 6863
= 6864 6877
spec 6871 477 6872
refl 6862
law 6880
subst 6878 6850 5080 6879 6881
subst 6865 6866 6696 6876 6882
* 373 967
+ 6853 6869
= 6884 6885
* 396 8
* 396 5
+ 6888 6780
= 6887 6889
all 6890
spec 74 299 333
spec 6891 477 6892
spec 6886 417 6893
subst 6860 6862 6696 6883 6894
refl 6857
law 6896
subst 6859 6851 6696 6895 6897
+ 1 6854
= 6855 6899
refl 6852
law 6901
subst 6900 6850 5080 6879 6902
subst 6856 6857 6697 6898 6903
spec 6886 482 6893
subst 6849 6852 6697 6904 6905
refl 6846
law 6907
subst 6848 6841 6697 6906 6908
+ 1 6843
= 6844 6910
spec 6871 396 6872
refl 6842
law 6913
subst 6911 6840 5078 6912 6914
subst 6845 6846 6698 6909 6915
* 373 718
+ 6772 6869
= 6917 6918
spec 6891 396 6892
spec 6919 483 6920
subst 6839 6842 6698 6916 6921
refl 6741
law 6923
subst 6838 6739 6698 6922 6924
subst 6745 6746 6699 6836 6925
* 4887 1
+ 6869 6780
= 6927 6928
* 4957 1
+ 6780 59
= 6930 6931
all 6932
spec 80 299 333
spec 6933 373 6934
spec 6929 484 6935
subst 6695 6741 6699 6926 6936
subst 6695 6699 5092 6738 6937
refl 6692
law 6939
subst 6694 6687 5092 6938 6940
+ 1 6689
= 6690 6942
= 6654 1
* 4877 396
* 4877 483
+ 6945 6946
* 4888 417
* 4888 524
+ 6948 6949
= 6950 1
+ 5074 6946
+ 5109 6949
= 6953 5187
= 6949 1
* 4877 477
* 4877 482
+ 6956 6957
* 4888 521
* 4888 523
+ 6959 6960
= 6961 1
+ 5075 6957
+ 5110 6960
= 6964 5215
= 6960 1
* 4877 417
+ 6956 6967
* 4888 522
+ 6959 6969
= 6970 1
+ 5075 6967
+ 5110 6969
= 6973 5215
= 6969 1
* 5 1987
* 17 1989
= 6977 70
refl 6976
law 6979
subst 6978 1987 473 2061 6980
* 4888 1
* 17 2051
= 6982 6983
spec 2298 506 2299
spec 6984 417 6985
subst 6975 6976 5076 6981 6986
refl 6972
law 6988
subst 6974 6967 5076 6987 6989
+ 1 6969
= 6970 6991
= 6959 1
* 5 2077
* 17 2079
= 6995 70
refl 6994
law 6997
subst 6996 2077 471 2131 6998
spec 6984 477 6985
subst 6993 6994 5075 6999 7000
refl 6968
law 7002
subst 6992 6956 5075 7001 7003
subst 6971 6972 6538 6990 7004
* 4888 967
+ 6959 6982
= 7006 7007
* 102 2144
* 7009 8
* 7009 5
* 7009 1
+ 7011 7012
= 7010 7013
all 7014
spec 74 4877 333
spec 7015 477 7016
spec 7008 417 7017
subst 6966 6968 6538 7005 7018
refl 6963
law 7020
subst 6965 6957 6538 7019 7021
+ 1 6960
= 6961 7023
refl 6958
law 7025
subst 7024 6956 5075 7001 7026
subst 6962 6963 6539 7022 7027
spec 7008 482 7017
subst 6955 6958 6539 7028 7029
refl 6952
law 7031
subst 6954 6946 6539 7030 7032
+ 1 6949
= 6950 7034
= 6948 1
* 5 2173
* 17 2175
= 7038 70
refl 7037
law 7040
subst 7039 2173 469 2210 7041
spec 6984 396 6985
subst 7036 7037 5074 7042 7043
refl 6947
law 7045
subst 7035 6945 5074 7044 7046
subst 6951 6952 6540 7033 7047
* 4888 718
+ 6948 6982
= 7049 7050
spec 7015 396 7016
spec 7051 483 7052
subst 6944 6947 6540 7048 7053
refl 6688
law 7055
subst 6943 6651 6540 7054 7056
subst 6691 6692 6662 6941 7057
* 5152 1
+ 6982 6927
= 7059 7060
+ 7009 5
* 7062 1
+ 7012 59
= 7063 7064
all 7065
spec 80 4877 333
spec 7066 4878 7067
spec 7061 484 7068
subst 6661 6688 6662 7058 7069
subst 6661 6662 6543 6686 7070
refl 6658
law 7072
subst 6660 6652 6543 7071 7073
+ 1 6655
= 6656 7075
refl 6653
law 7077
subst 7076 6651 6540 7054 7078
subst 6657 6658 6544 7074 7079
* 5153 1
+ 6982 7059
= 7081 7082
spec 7066 4879 7067
spec 7083 484 7084
subst 6537 6653 6544 7080 7085
subst 6537 6544 5100 6650 7086
* 4880 327
* 5153 436
= 7089 7081
refl 7088
law 7091
subst 7090 327 484 2622 7092
= 437 2626
= 403 1
+ 4880 0
add0 4880
law 7097
= 403 5105
refl 383
law 7100
subst 7099 382 4880 5057 7101
subst 7095 7096 4880 7098 7102
* 383 327
refl 7104
law 7105
subst 7094 383 4880 7103 7106
subst 438 7088 6535 7093 7107
subst 438 6535 5100 7087 7108
subst 438 5100 442 6534 7109
subst 438 442 443 5073 7110
subst 435 327 161 333 7111
mp 395 432 7112
mp 392 333 7113
intro 7114
gen 7115
mp 330 372 7116
intro 7117
dne 7118
intro 7119
v n9
* 7121 215
* 7122 7122
* 970 217
* 306 7124
* 7125 7125
+ 7123 7126
* 7121 217
* 7128 7128
* 971 971
+ 7129 7130
* 0 7131
* 971 7128
* 7128 971
+ 7133 7134
* 306 7135
+ 7132 7136
+ 7127 7137
+ 7138 0
* 7125 7122
* 7122 7125
+ 7140 7141
* 306 7131
* 0 7135
+ 7143 7144
+ 7142 7145
+ 7146 298
= 7139 7147
+ 320 7146
+ 324 7138
= 7149 7150
* 377 7122
* 306 970
* 7152 7153
* 7153 7152
+ 7154 7155
* 306 215
* 7157 7157
* 970 7121
* 7159 7159
+ 7158 7160
* 377 7161
* 7159 7157
* 7157 7159
+ 7163 7164
* 0 7165
+ 7162 7166
+ 7156 7167
+ 441 7168
* 7153 7153
* 7152 7152
+ 7170 7171
* 0 7161
* 377 7165
+ 7173 7174
+ 7172 7175
+ 451 7176
= 7169 7177
+ 7176 1
+ 7168 327
= 7179 7180
+ 441 1
= 7182 452
imp 7181 7183
imp 7178 7184
* 399 7153
* 377 7121
* 7186 7187
* 7187 7186
+ 7188 7189
* 377 970
* 7191 7191
* 7121 306
* 7193 7193
+ 7192 7194
* 399 7195
* 7193 7191
* 7191 7193
+ 7197 7198
* 0 7199
+ 7196 7200
+ 7190 7201
+ 446 7202
* 7187 7187
* 7186 7186
+ 7204 7205
* 0 7195
* 399 7199
+ 7207 7208
+ 7206 7209
+ 455 7210
= 7203 7211
+ 7210 1
+ 7202 5
= 7213 7214
+ 446 1
+ 455 5
= 7216 7217
imp 7215 7218
imp 7212 7219
all 7220
+ 970 215
* 7222 7222
* 7223 423
+ 477 2549
* 420 374
* 0 386
+ 7226 7227
+ 7225 7228
* 0 7229
+ 7224 7230
+ 7231 17
* 0 423
* 7223 7229
+ 7233 7234
* 399 306
* 7236 7236
* 420 7187
* 7238 7238
+ 7237 7239
* 399 7121
* 7241 7241
* 306 377
* 7243 7243
+ 7242 7244
* 0 7245
* 7243 7241
* 7241 7243
+ 7247 7248
* 420 7249
+ 7246 7250
+ 7240 7251
+ 7235 7252
= 7232 7253
+ 7252 1
= 7255 18
+ 7231 1
+ 7235 5
= 7257 7258
imp 7256 7259
imp 7254 7260
all 7261
all 7262
+ 7121 970
* 7264 7264
+ 522 417
* 0 397
v n14
* 7268 407
+ 7267 7269
+ 7266 7270
* 7265 7271
+ 521 2551
* 7268 397
* 0 407
+ 7274 7275
+ 7273 7276
* 0 7277
+ 7272 7278
+ 7279 17
* 0 7271
* 7265 7277
+ 7281 7282
+ 7283 102
= 7280 7284
+ 7279 1
+ 7283 5
= 7286 7287
imp 195 7288
imp 7285 7289
all 7290
all 7291
all 7292
+ 306 7121
* 7294 7294
+ 1398 522
* 0 418
v n15
* 7298 7225
+ 7297 7299
+ 7296 7300
* 7295 7301
* 970 215
+ 971 7303
* 7298 418
* 0 7225
+ 7305 7306
+ 7304 7307
* 0 7308
+ 7302 7309
+ 7310 17
= 7311 193
+ 7310 1
= 7313 197
imp 195 7314
imp 7312 7315
all 7316
all 7317
all 7318
all 7319
spec 205 320 333
spec 7320 324 7321
spec 7293 7138 7322
spec 7263 7146 7323
spec 7221 298 7324
spec 7185 0 7325
* 297 102
* 0 17
+ 7327 7328
* 7329 7329
* 0 102
* 297 17
+ 7331 7332
* 7333 7333
+ 7330 7334
* 297 5
+ 7336 48
* 7337 7337
* 0 5
* 297 1
+ 7339 7340
* 7341 7341
+ 7338 7342
* 0 7343
* 7341 7337
* 7337 7341
+ 7345 7346
* 306 7347
+ 7344 7348
+ 7335 7349
+ 7350 7146
* 7333 7329
* 7329 7333
+ 7352 7353
* 306 7343
* 0 7347
+ 7355 7356
+ 7354 7357
+ 7358 7138
= 7351 7359
+ 320 7358
+ 324 7350
= 7361 7362
* 0 117
* 218 102
+ 7364 7365
* 218 117
+ 7367 7331
* 7366 7368
* 7368 7366
+ 7369 7370
* 218 17
+ 7372 7339
* 7373 7373
* 218 5
+ 7328 7375
* 7376 7376
+ 7374 7377
* 377 7378
* 7376 7373
* 7373 7376
+ 7380 7381
* 0 7382
+ 7379 7383
+ 7371 7384
+ 441 7385
* 7368 7368
* 7366 7366
+ 7387 7388
* 0 7378
* 377 7382
+ 7390 7391
+ 7389 7392
+ 451 7393
= 7386 7394
+ 7393 1
+ 7385 7176
= 7396 7397
= 7182 7177
imp 7398 7399
imp 7395 7400
* 0 191
* 349 117
+ 7402 7403
* 349 191
+ 7405 7364
* 7404 7406
* 7406 7404
+ 7407 7408
* 349 102
+ 7410 7328
* 7411 7411
* 349 17
+ 7331 7413
* 7414 7414
+ 7412 7415
* 399 7416
* 7414 7411
* 7411 7414
+ 7418 7419
* 0 7420
+ 7417 7421
+ 7409 7422
+ 446 7423
* 7406 7406
* 7404 7404
+ 7425 7426
* 0 7416
* 399 7420
+ 7428 7429
+ 7427 7430
+ 455 7431
= 7424 7432
+ 7431 1
+ 7423 5
= 7434 7435
imp 7436 7218
imp 7433 7437
all 7438
* 7222 217
+ 7440 7402
* 7441 7441
* 0 217
* 7222 191
+ 7443 7444
* 7445 7445
+ 7442 7446
* 7222 117
+ 7448 7331
* 7449 7449
* 7222 102
+ 7364 7451
* 7452 7452
+ 7450 7453
* 0 7454
* 7452 7449
* 7449 7452
+ 7456 7457
* 420 7458
+ 7455 7459
+ 7447 7460
+ 7235 7461
= 7232 7462
+ 7461 1
= 7464 18
imp 7465 7259
imp 7463 7466
all 7467
all 7468
spec 7293 7350 7322
spec 7469 7358 7470
spec 7439 7138 7471
spec 7401 7146 7472
= 7386 1
* 117 306
* 117 7475
* 1 7476
* 1 7477
* 191 306
* 117 7479
* 1 7480
* 1 7481
* 191 7479
* 1 7483
* 1 7484
* 5 7476
* 1 7486
* 5 7480
* 1 7488
* 5 7483
* 1 7490
* 5 7486
* 5 7488
* 5 7490
* 17 373
* 17 7495
* 17 405
* 17 7497
* 17 396
* 17 7499
* 102 373
* 17 7501
* 17 4527
* 17 5077
* 102 7501
* 102 4527
+ 7506 5078
+ 7506 7507
+ 7505 7508
+ 7504 7509
+ 7504 7510
+ 7503 7511
+ 7503 7512
+ 7503 7513
+ 7503 7514
+ 7502 7515
+ 7502 7516
+ 7500 7517
+ 7498 7518
+ 7498 7519
+ 7496 7520
+ 7494 7521
+ 7493 7522
+ 7493 7523
+ 7492 7524
+ 7491 7525
+ 7491 7526
+ 7489 7527
+ 7489 7528
+ 7489 7529
+ 7489 7530
+ 7487 7531
+ 7487 7532
+ 7485 7533
+ 7482 7534
+ 7482 7535
+ 7478 7536
= 1 7394
= 7394 1
+ 7504 7504
+ 7503 7540
+ 7503 7541
+ 7503 7542
+ 7503 7543
+ 7502 7544
+ 7502 7545
+ 7494 7546
+ 7493 7547
+ 7493 7548
+ 7492 7549
+ 7485 7550
+ 7482 7551
+ 7482 7552
+ 7478 7553
+ 7500 7509
+ 7498 7555
+ 7498 7556
+ 7496 7557
+ 7491 7558
+ 7491 7559
+ 7489 7560
+ 7489 7561
+ 7489 7562
+ 7489 7563
+ 7487 7564
+ 7487 7565
+ 7554 7566
+ 542 5100
= 7568 1
+ 7553 7566
+ 7478 7570
+ 541 5100
+ 461 7572
+ 461 1
= 7573 7574
= 7572 1
+ 7552 7566
+ 7482 7577
+ 540 5100
+ 465 7579
+ 465 1
= 7580 7581
= 7579 1
+ 7551 7566
+ 7482 7584
+ 539 5100
+ 465 7586
= 7587 7581
= 7586 1
+ 7550 7566
+ 7485 7590
+ 538 5100
+ 468 7592
+ 468 1
= 7593 7594
= 7592 1
+ 7491 7524
+ 7491 7597
+ 7489 7598
+ 7489 7599
+ 7489 7600
+ 7489 7601
+ 7487 7602
+ 7487 7603
+ 7492 7604
+ 481 5088
+ 481 7606
+ 479 7607
+ 479 7608
+ 479 7609
+ 479 7610
+ 476 7611
+ 476 7612
+ 5082 7613
+ 5080 7614
+ 5080 7615
+ 5078 7616
+ 474 7617
+ 472 7618
+ 472 7619
+ 5076 7620
+ 5076 7621
+ 5075 7622
+ 5075 7623
+ 5075 7624
+ 5075 7625
+ 5074 7626
+ 5074 7627
+ 470 7628
= 7629 1
+ 7492 7603
+ 7487 7631
+ 470 7627
+ 5074 7633
+ 5074 1
= 7634 7635
= 7633 1
+ 7492 7602
+ 7487 7638
+ 470 7626
+ 5074 7640
= 7641 7635
= 7640 1
+ 7492 7601
+ 7489 7644
+ 470 7625
+ 5075 7646
+ 5075 1
= 7647 7648
= 7646 1
+ 7492 7600
+ 7489 7651
+ 470 7624
+ 5075 7653
= 7654 7648
= 7653 1
+ 7492 7599
+ 7489 7657
+ 470 7623
+ 5075 7659
= 7660 7648
= 7659 1
+ 7492 7598
+ 7489 7663
+ 470 7622
+ 5075 7665
= 7666 7648
= 7665 1
+ 7492 7597
+ 7491 7669
+ 470 7621
+ 5076 7671
+ 5076 1
= 7672 7673
+ 470 7673
+ 470 1
+ 5076 7676
= 7675 7677
+ 556 8
+ 5 650
= 7679 7680
all 7681
spec 34 7492 333
spec 7682 7491 7683
spec 7678 7524 7684
refl 7670
law 7686
subst 7674 7669 7526 7685 7687
spec 7678 7597 7684
subst 7668 7670 7527 7688 7689
refl 7664
law 7691
subst 7667 7663 7527 7690 7692
+ 470 7648
+ 5075 7676
= 7694 7695
spec 7682 7489 7683
spec 7696 7598 7697
subst 7662 7664 7528 7693 7698
refl 7658
law 7700
subst 7661 7657 7528 7699 7701
spec 7696 7599 7697
subst 7656 7658 7529 7702 7703
refl 7652
law 7705
subst 7655 7651 7529 7704 7706
spec 7696 7600 7697
subst 7650 7652 7530 7707 7708
refl 7645
law 7710
subst 7649 7644 7530 7709 7711
spec 7696 7601 7697
subst 7643 7645 7531 7712 7713
refl 7639
law 7715
subst 7642 7638 7531 7714 7716
+ 470 7635
+ 5074 7676
= 7718 7719
spec 7682 7487 7683
spec 7720 7602 7721
subst 7637 7639 7532 7717 7722
refl 7632
law 7724
subst 7636 7631 7532 7723 7725
spec 7720 7603 7721
subst 7630 7632 7533 7726 7727
+ 7549 7566
+ 7492 7729
+ 537 5100
+ 470 7731
= 7732 7676
= 7731 1
+ 7491 7523
+ 7491 7735
+ 7489 7736
+ 7489 7737
+ 7489 7738
+ 7489 7739
+ 7487 7740
+ 7487 7741
+ 7493 7742
+ 5076 7619
+ 5076 7744
+ 5075 7745
+ 5075 7746
+ 5075 7747
+ 5075 7748
+ 5074 7749
+ 5074 7750
+ 472 7751
= 7752 1
+ 7493 7741
+ 7487 7754
+ 472 7750
+ 5074 7756
= 7757 7635
= 7756 1
+ 7493 7740
+ 7487 7760
+ 472 7749
+ 5074 7762
= 7763 7635
= 7762 1
+ 7493 7739
+ 7489 7766
+ 472 7748
+ 5075 7768
= 7769 7648
= 7768 1
+ 7493 7738
+ 7489 7772
+ 472 7747
+ 5075 7774
= 7775 7648
= 7774 1
+ 7493 7737
+ 7489 7778
+ 472 7746
+ 5075 7780
= 7781 7648
= 7780 1
+ 7493 7736
+ 7489 7784
+ 472 7745
+ 5075 7786
= 7787 7648
= 7786 1
+ 7493 7735
+ 7491 7790
+ 472 7744
+ 5076 7792
= 7793 7673
+ 472 7673
+ 472 1
+ 5076 7796
= 7795 7797
+ 558 8
+ 5 657
= 7799 7800
all 7801
spec 34 7493 333
spec 7802 7491 7803
spec 7798 7523 7804
refl 7791
law 7806
subst 7794 7790 7597 7805 7807
spec 7798 7735 7804
subst 7789 7791 7598 7808 7809
refl 7785
law 7811
subst 7788 7784 7598 7810 7812
+ 472 7648
+ 5075 7796
= 7814 7815
spec 7802 7489 7803
spec 7816 7736 7817
subst 7783 7785 7599 7813 7818
refl 7779
law 7820
subst 7782 7778 7599 7819 7821
spec 7816 7737 7817
subst 7777 7779 7600 7822 7823
refl 7773
law 7825
subst 7776 7772 7600 7824 7826
spec 7816 7738 7817
subst 7771 7773 7601 7827 7828
refl 7767
law 7830
subst 7770 7766 7601 7829 7831
spec 7816 7739 7817
subst 7765 7767 7602 7832 7833
refl 7761
law 7835
subst 7764 7760 7602 7834 7836
+ 472 7635
+ 5074 7796
= 7838 7839
spec 7802 7487 7803
spec 7840 7740 7841
subst 7759 7761 7603 7837 7842
refl 7755
law 7844
subst 7758 7754 7603 7843 7845
spec 7840 7741 7841
subst 7753 7755 7604 7846 7847
+ 7548 7566
+ 7493 7849
+ 536 5100
+ 472 7851
= 7852 7796
= 7851 1
+ 7491 7522
+ 7491 7855
+ 7489 7856
+ 7489 7857
+ 7489 7858
+ 7489 7859
+ 7487 7860
+ 7487 7861
+ 7493 7862
+ 5076 7618
+ 5076 7864
+ 5075 7865
+ 5075 7866
+ 5075 7867
+ 5075 7868
+ 5074 7869
+ 5074 7870
+ 472 7871
= 7872 1
+ 7493 7861
+ 7487 7874
+ 472 7870
+ 5074 7876
= 7877 7635
= 7876 1
+ 7493 7860
+ 7487 7880
+ 472 7869
+ 5074 7882
= 7883 7635
= 7882 1
+ 7493 7859
+ 7489 7886
+ 472 7868
+ 5075 7888
= 7889 7648
= 7888 1
+ 7493 7858
+ 7489 7892
+ 472 7867
+ 5075 7894
= 7895 7648
= 7894 1
+ 7493 7857
+ 7489 7898
+ 472 7866
+ 5075 7900
= 7901 7648
= 7900 1
+ 7493 7856
+ 7489 7904
+ 472 7865
+ 5075 7906
= 7907 7648
= 7906 1
+ 7493 7855
+ 7491 7910
+ 472 7864
+ 5076 7912
= 7913 7673
spec 7798 7522 7804
refl 7911
law 7916
subst 7914 7910 7735 7915 7917
spec 7798 7855 7804
subst 7909 7911 7736 7918 7919
refl 7905
law 7921
subst 7908 7904 7736 7920 7922
spec 7816 7856 7817
subst 7903 7905 7737 7923 7924
refl 7899
law 7926
subst 7902 7898 7737 7925 7927
spec 7816 7857 7817
subst 7897 7899 7738 7928 7929
refl 7893
law 7931
subst 7896 7892 7738 7930 7932
spec 7816 7858 7817
subst 7891 7893 7739 7933 7934
refl 7887
law 7936
subst 7890 7886 7739 7935 7937
spec 7816 7859 7817
subst 7885 7887 7740 7938 7939
refl 7881
law 7941
subst 7884 7880 7740 7940 7942
spec 7840 7860 7841
subst 7879 7881 7741 7943 7944
refl 7875
law 7946
subst 7878 7874 7741 7945 7947
spec 7840 7861 7841
subst 7873 7875 7742 7948 7949
+ 7547 7566
+ 7493 7951
+ 535 5100
+ 472 7953
= 7954 7796
= 7953 1
+ 7491 7521
+ 7491 7957
+ 7489 7958
+ 7489 7959
+ 7489 7960
+ 7489 7961
+ 7487 7962
+ 7487 7963
+ 7494 7964
+ 5076 7617
+ 5076 7966
+ 5075 7967
+ 5075 7968
+ 5075 7969
+ 5075 7970
+ 5074 7971
+ 5074 7972
+ 474 7973
= 7974 1
+ 7494 7963
+ 7487 7976
+ 474 7972
+ 5074 7978
= 7979 7635
= 7978 1
+ 7494 7962
+ 7487 7982
+ 474 7971
+ 5074 7984
= 7985 7635
= 7984 1
+ 7494 7961
+ 7489 7988
+ 474 7970
+ 5075 7990
= 7991 7648
= 7990 1
+ 7494 7960
+ 7489 7994
+ 474 7969
+ 5075 7996
= 7997 7648
= 7996 1
+ 7494 7959
+ 7489 8000
+ 474 7968
+ 5075 8002
= 8003 7648
= 8002 1
+ 7494 7958
+ 7489 8006
+ 474 7967
+ 5075 8008
= 8009 7648
= 8008 1
+ 7494 7957
+ 7491 8012
+ 474 7966
+ 5076 8014
= 8015 7673
+ 474 7673
+ 474 1
+ 5076 8018
= 8017 8019
+ 560 8
+ 5 670
= 8021 8022
all 8023
spec 34 7494 333
spec 8024 7491 8025
spec 8020 7521 8026
refl 8013
law 8028
subst 8016 8012 7855 8027 8029
spec 8020 7957 8026
subst 8011 8013 7856 8030 8031
refl 8007
law 8033
subst 8010 8006 7856 8032 8034
+ 474 7648
+ 5075 8018
= 8036 8037
spec 8024 7489 8025
spec 8038 7958 8039
subst 8005 8007 7857 8035 8040
refl 8001
law 8042
subst 8004 8000 7857 8041 8043
spec 8038 7959 8039
subst 7999 8001 7858 8044 8045
refl 7995
law 8047
subst 7998 7994 7858 8046 8048
spec 8038 7960 8039
subst 7993 7995 7859 8049 8050
refl 7989
law 8052
subst 7992 7988 7859 8051 8053
spec 8038 7961 8039
subst 7987 7989 7860 8054 8055
refl 7983
law 8057
subst 7986 7982 7860 8056 8058
+ 474 7635
+ 5074 8018
= 8060 8061
spec 8024 7487 8025
spec 8062 7962 8063
subst 7981 7983 7861 8059 8064
refl 7977
law 8066
subst 7980 7976 7861 8065 8067
spec 8062 7963 8063
subst 7975 7977 7862 8068 8069
+ 7546 7566
+ 7494 8071
+ 534 5100
+ 474 8073
= 8074 8018
= 8073 1
+ 7500 7516
+ 7498 8077
+ 7498 8078
+ 7496 8079
+ 7491 8080
+ 7491 8081
+ 7489 8082
+ 7489 8083
+ 7489 8084
+ 7489 8085
+ 7487 8086
+ 7487 8087
+ 7502 8088
+ 5082 7612
+ 5080 8090
+ 5080 8091
+ 5078 8092
+ 5076 8093
+ 5076 8094
+ 5075 8095
+ 5075 8096
+ 5075 8097
+ 5075 8098
+ 5074 8099
+ 5074 8100
+ 476 8101
= 8102 1
+ 7502 8087
+ 7487 8104
+ 476 8100
+ 5074 8106
= 8107 7635
= 8106 1
+ 7502 8086
+ 7487 8110
+ 476 8099
+ 5074 8112
= 8113 7635
= 8112 1
+ 7502 8085
+ 7489 8116
+ 476 8098
+ 5075 8118
= 8119 7648
= 8118 1
+ 7502 8084
+ 7489 8122
+ 476 8097
+ 5075 8124
= 8125 7648
= 8124 1
+ 7502 8083
+ 7489 8128
+ 476 8096
+ 5075 8130
= 8131 7648
= 8130 1
+ 7502 8082
+ 7489 8134
+ 476 8095
+ 5075 8136
= 8137 7648
= 8136 1
+ 7502 8081
+ 7491 8140
+ 476 8094
+ 5076 8142
= 8143 7673
= 8142 1
+ 7502 8080
+ 7491 8146
+ 476 8093
+ 5076 8148
= 8149 7673
= 8148 1
+ 7502 8079
+ 7496 8152
+ 476 8092
+ 5078 8154
+ 5078 1
= 8155 8156
= 8154 1
+ 7502 8078
+ 7498 8159
+ 476 8091
+ 5080 8161
+ 5080 1
= 8162 8163
= 8161 1
+ 7502 8077
+ 7498 8166
+ 476 8090
+ 5080 8168
= 8169 8163
+ 5082 1
+ 476 8171
+ 476 1
+ 5082 8173
= 8172 8174
+ 562 8
+ 5 677
= 8176 8177
all 8178
spec 34 7502 333
spec 8179 7500 8180
spec 8175 7516 8181
refl 8167
law 8183
subst 8170 8166 7518 8182 8184
+ 476 8163
+ 5080 8173
= 8186 8187
spec 8179 7498 8180
spec 8188 8077 8189
subst 8165 8167 7519 8185 8190
refl 8160
law 8192
subst 8164 8159 7519 8191 8193
spec 8188 8078 8189
subst 8158 8160 7520 8194 8195
refl 8153
law 8197
subst 8157 8152 7520 8196 8198
+ 476 8156
+ 5078 8173
= 8200 8201
spec 8179 7496 8180
spec 8202 8079 8203
subst 8151 8153 7521 8199 8204
refl 8147
law 8206
subst 8150 8146 7521 8205 8207
+ 476 7673
+ 5076 8173
= 8209 8210
spec 8179 7491 8180
spec 8211 8080 8212
subst 8145 8147 7957 8208 8213
refl 8141
law 8215
subst 8144 8140 7957 8214 8216
spec 8211 8081 8212
subst 8139 8141 7958 8217 8218
refl 8135
law 8220
subst 8138 8134 7958 8219 8221
+ 476 7648
+ 5075 8173
= 8223 8224
spec 8179 7489 8180
spec 8225 8082 8226
subst 8133 8135 7959 8222 8227
refl 8129
law 8229
subst 8132 8128 7959 8228 8230
spec 8225 8083 8226
subst 8127 8129 7960 8231 8232
refl 8123
law 8234
subst 8126 8122 7960 8233 8235
spec 8225 8084 8226
subst 8121 8123 7961 8236 8237
refl 8117
law 8239
subst 8120 8116 7961 8238 8240
spec 8225 8085 8226
subst 8115 8117 7962 8241 8242
refl 8111
law 8244
subst 8114 8110 7962 8243 8245
+ 476 7635
+ 5074 8173
= 8247 8248
spec 8179 7487 8180
spec 8249 8086 8250
subst 8109 8111 7963 8246 8251
refl 8105
law 8253
subst 8108 8104 7963 8252 8254
spec 8249 8087 8250
subst 8103 8105 7964 8255 8256
+ 7545 7566
+ 7502 8258
+ 533 5100
+ 476 8260
= 8261 8173
= 8260 1
+ 7500 7515
+ 7498 8264
+ 7498 8265
+ 7496 8266
+ 7491 8267
+ 7491 8268
+ 7489 8269
+ 7489 8270
+ 7489 8271
+ 7489 8272
+ 7487 8273
+ 7487 8274
+ 7502 8275
+ 5082 7611
+ 5080 8277
+ 5080 8278
+ 5078 8279
+ 5076 8280
+ 5076 8281
+ 5075 8282
+ 5075 8283
+ 5075 8284
+ 5075 8285
+ 5074 8286
+ 5074 8287
+ 476 8288
= 8289 1
+ 7502 8274
+ 7487 8291
+ 476 8287
+ 5074 8293
= 8294 7635
= 8293 1
+ 7502 8273
+ 7487 8297
+ 476 8286
+ 5074 8299
= 8300 7635
= 8299 1
+ 7502 8272
+ 7489 8303
+ 476 8285
+ 5075 8305
= 8306 7648
= 8305 1
+ 7502 8271
+ 7489 8309
+ 476 8284
+ 5075 8311
= 8312 7648
= 8311 1
+ 7502 8270
+ 7489 8315
+ 476 8283
+ 5075 8317
= 8318 7648
= 8317 1
+ 7502 8269
+ 7489 8321
+ 476 8282
+ 5075 8323
= 8324 7648
= 8323 1
+ 7502 8268
+ 7491 8327
+ 476 8281
+ 5076 8329
= 8330 7673
= 8329 1
+ 7502 8267
+ 7491 8333
+ 476 8280
+ 5076 8335
= 8336 7673
= 8335 1
+ 7502 8266
+ 7496 8339
+ 476 8279
+ 5078 8341
= 8342 8156
= 8341 1
+ 7502 8265
+ 7498 8345
+ 476 8278
+ 5080 8347
= 8348 8163
= 8347 1
+ 7502 8264
+ 7498 8351
+ 476 8277
+ 5080 8353
= 8354 8163
spec 8175 7515 8181
refl 8352
law 8357
subst 8355 8351 8077 8356 8358
spec 8188 8264 8189
subst 8350 8352 8078 8359 8360
refl 8346
law 8362
subst 8349 8345 8078 8361 8363
spec 8188 8265 8189
subst 8344 8346 8079 8364 8365
refl 8340
law 8367
subst 8343 8339 8079 8366 8368
spec 8202 8266 8203
subst 8338 8340 8080 8369 8370
refl 8334
law 8372
subst 8337 8333 8080 8371 8373
spec 8211 8267 8212
subst 8332 8334 8081 8374 8375
refl 8328
law 8377
subst 8331 8327 8081 8376 8378
spec 8211 8268 8212
subst 8326 8328 8082 8379 8380
refl 8322
law 8382
subst 8325 8321 8082 8381 8383
spec 8225 8269 8226
subst 8320 8322 8083 8384 8385
refl 8316
law 8387
subst 8319 8315 8083 8386 8388
spec 8225 8270 8226
subst 8314 8316 8084 8389 8390
refl 8310
law 8392
subst 8313 8309 8084 8391 8393
spec 8225 8271 8226
subst 8308 8310 8085 8394 8395
refl 8304
law 8397
subst 8307 8303 8085 8396 8398
spec 8225 8272 8226
subst 8302 8304 8086 8399 8400
refl 8298
law 8402
subst 8301 8297 8086 8401 8403
spec 8249 8273 8250
subst 8296 8298 8087 8404 8405
refl 8292
law 8407
subst 8295 8291 8087 8406 8408
spec 8249 8274 8250
subst 8290 8292 8088 8409 8410
+ 7544 7566
+ 7502 8412
+ 532 5100
+ 476 8414
= 8415 8173
= 8414 1
+ 7500 7514
+ 7498 8418
+ 7498 8419
+ 7496 8420
+ 7491 8421
+ 7491 8422
+ 7489 8423
+ 7489 8424
+ 7489 8425
+ 7489 8426
+ 7487 8427
+ 7487 8428
+ 7503 8429
+ 5082 7610
+ 5080 8431
+ 5080 8432
+ 5078 8433
+ 5076 8434
+ 5076 8435
+ 5075 8436
+ 5075 8437
+ 5075 8438
+ 5075 8439
+ 5074 8440
+ 5074 8441
+ 479 8442
= 8443 1
+ 7503 8428
+ 7487 8445
+ 479 8441
+ 5074 8447
= 8448 7635
= 8447 1
+ 7503 8427
+ 7487 8451
+ 479 8440
+ 5074 8453
= 8454 7635
= 8453 1
+ 7503 8426
+ 7489 8457
+ 479 8439
+ 5075 8459
= 8460 7648
= 8459 1
+ 7503 8425
+ 7489 8463
+ 479 8438
+ 5075 8465
= 8466 7648
= 8465 1
+ 7503 8424
+ 7489 8469
+ 479 8437
+ 5075 8471
= 8472 7648
= 8471 1
+ 7503 8423
+ 7489 8475
+ 479 8436
+ 5075 8477
= 8478 7648
= 8477 1
+ 7503 8422
+ 7491 8481
+ 479 8435
+ 5076 8483
= 8484 7673
= 8483 1
+ 7503 8421
+ 7491 8487
+ 479 8434
+ 5076 8489
= 8490 7673
= 8489 1
+ 7503 8420
+ 7496 8493
+ 479 8433
+ 5078 8495
= 8496 8156
= 8495 1
+ 7503 8419
+ 7498 8499
+ 479 8432
+ 5080 8501
= 8502 8163
= 8501 1
+ 7503 8418
+ 7498 8505
+ 479 8431
+ 5080 8507
= 8508 8163
+ 479 8171
+ 479 1
+ 5082 8511
= 8510 8512
+ 564 8
+ 5 690
= 8514 8515
all 8516
spec 34 7503 333
spec 8517 7500 8518
spec 8513 7514 8519
refl 8506
law 8521
subst 8509 8505 8264 8520 8522
+ 479 8163
+ 5080 8511
= 8524 8525
spec 8517 7498 8518
spec 8526 8418 8527
subst 8504 8506 8265 8523 8528
refl 8500
law 8530
subst 8503 8499 8265 8529 8531
spec 8526 8419 8527
subst 8498 8500 8266 8532 8533
refl 8494
law 8535
subst 8497 8493 8266 8534 8536
+ 479 8156
+ 5078 8511
= 8538 8539
spec 8517 7496 8518
spec 8540 8420 8541
subst 8492 8494 8267 8537 8542
refl 8488
law 8544
subst 8491 8487 8267 8543 8545
+ 479 7673
+ 5076 8511
= 8547 8548
spec 8517 7491 8518
spec 8549 8421 8550
subst 8486 8488 8268 8546 8551
refl 8482
law 8553
subst 8485 8481 8268 8552 8554
spec 8549 8422 8550
subst 8480 8482 8269 8555 8556
refl 8476
law 8558
subst 8479 8475 8269 8557 8559
+ 479 7648
+ 5075 8511
= 8561 8562
spec 8517 7489 8518
spec 8563 8423 8564
subst 8474 8476 8270 8560 8565
refl 8470
law 8567
subst 8473 8469 8270 8566 8568
spec 8563 8424 8564
subst 8468 8470 8271 8569 8570
refl 8464
law 8572
subst 8467 8463 8271 8571 8573
spec 8563 8425 8564
subst 8462 8464 8272 8574 8575
refl 8458
law 8577
subst 8461 8457 8272 8576 8578
spec 8563 8426 8564
subst 8456 8458 8273 8579 8580
refl 8452
law 8582
subst 8455 8451 8273 8581 8583
+ 479 7635
+ 5074 8511
= 8585 8586
spec 8517 7487 8518
spec 8587 8427 8588
subst 8450 8452 8274 8584 8589
refl 8446
law 8591
subst 8449 8445 8274 8590 8592
spec 8587 8428 8588
subst 8444 8446 8275 8593 8594
+ 7543 7566
+ 7503 8596
+ 531 5100
+ 479 8598
= 8599 8511
= 8598 1
+ 7500 7513
+ 7498 8602
+ 7498 8603
+ 7496 8604
+ 7491 8605
+ 7491 8606
+ 7489 8607
+ 7489 8608
+ 7489 8609
+ 7489 8610
+ 7487 8611
+ 7487 8612
+ 7503 8613
+ 5082 7609
+ 5080 8615
+ 5080 8616
+ 5078 8617
+ 5076 8618
+ 5076 8619
+ 5075 8620
+ 5075 8621
+ 5075 8622
+ 5075 8623
+ 5074 8624
+ 5074 8625
+ 479 8626
= 8627 1
+ 7503 8612
+ 7487 8629
+ 479 8625
+ 5074 8631
= 8632 7635
= 8631 1
+ 7503 8611
+ 7487 8635
+ 479 8624
+ 5074 8637
= 8638 7635
= 8637 1
+ 7503 8610
+ 7489 8641
+ 479 8623
+ 5075 8643
= 8644 7648
= 8643 1
+ 7503 8609
+ 7489 8647
+ 479 8622
+ 5075 8649
= 8650 7648
= 8649 1
+ 7503 8608
+ 7489 8653
+ 479 8621
+ 5075 8655
= 8656 7648
= 8655 1
+ 7503 8607
+ 7489 8659
+ 479 8620
+ 5075 8661
= 8662 7648
= 8661 1
+ 7503 8606
+ 7491 8665
+ 479 8619
+ 5076 8667
= 8668 7673
= 8667 1
+ 7503 8605
+ 7491 8671
+ 479 8618
+ 5076 8673
= 8674 7673
= 8673 1
+ 7503 8604
+ 7496 8677
+ 479 8617
+ 5078 8679
= 8680 8156
= 8679 1
+ 7503 8603
+ 7498 8683
+ 479 8616
+ 5080 8685
= 8686 8163
= 8685 1
+ 7503 8602
+ 7498 8689
+ 479 8615
+ 5080 8691
= 8692 8163
spec 8513 7513 8519
refl 8690
law 8695
subst 8693 8689 8418 8694 8696
spec 8526 8602 8527
subst 8688 8690 8419 8697 8698
refl 8684
law 8700
subst 8687 8683 8419 8699 8701
spec 8526 8603 8527
subst 8682 8684 8420 8702 8703
refl 8678
law 8705
subst 8681 8677 8420 8704 8706
spec 8540 8604 8541
subst 8676 8678 8421 8707 8708
refl 8672
law 8710
subst 8675 8671 8421 8709 8711
spec 8549 8605 8550
subst 8670 8672 8422 8712 8713
refl 8666
law 8715
subst 8669 8665 8422 8714 8716
spec 8549 8606 8550
subst 8664 8666 8423 8717 8718
refl 8660
law 8720
subst 8663 8659 8423 8719 8721
spec 8563 8607 8564
subst 8658 8660 8424 8722 8723
refl 8654
law 8725
subst 8657 8653 8424 8724 8726
spec 8563 8608 8564
subst 8652 8654 8425 8727 8728
refl 8648
law 8730
subst 8651 8647 8425 8729 8731
spec 8563 8609 8564
subst 8646 8648 8426 8732 8733
refl 8642
law 8735
subst 8645 8641 8426 8734 8736
spec 8563 8610 8564
subst 8640 8642 8427 8737 8738
refl 8636
law 8740
subst 8639 8635 8427 8739 8741
spec 8587 8611 8588
subst 8634 8636 8428 8742 8743
refl 8630
law 8745
subst 8633 8629 8428 8744 8746
spec 8587 8612 8588
subst 8628 8630 8429 8747 8748
+ 7542 7566
+ 7503 8750
+ 530 5100
+ 479 8752
= 8753 8511
= 8752 1
+ 7500 7512
+ 7498 8756
+ 7498 8757
+ 7496 8758
+ 7491 8759
+ 7491 8760
+ 7489 8761
+ 7489 8762
+ 7489 8763
+ 7489 8764
+ 7487 8765
+ 7487 8766
+ 7503 8767
+ 5082 7608
+ 5080 8769
+ 5080 8770
+ 5078 8771
+ 5076 8772
+ 5076 8773
+ 5075 8774
+ 5075 8775
+ 5075 8776
+ 5075 8777
+ 5074 8778
+ 5074 8779
+ 479 8780
= 8781 1
+ 7503 8766
+ 7487 8783
+ 479 8779
+ 5074 8785
= 8786 7635
= 8785 1
+ 7503 8765
+ 7487 8789
+ 479 8778
+ 5074 8791
= 8792 7635
= 8791 1
+ 7503 8764
+ 7489 8795
+ 479 8777
+ 5075 8797
= 8798 7648
= 8797 1
+ 7503 8763
+ 7489 8801
+ 479 8776
+ 5075 8803
= 8804 7648
= 8803 1
+ 7503 8762
+ 7489 8807
+ 479 8775
+ 5075 8809
= 8810 7648
= 8809 1
+ 7503 8761
+ 7489 8813
+ 479 8774
+ 5075 8815
= 8816 7648
= 8815 1
+ 7503 8760
+ 7491 8819
+ 479 8773
+ 5076 8821
= 8822 7673
= 8821 1
+ 7503 8759
+ 7491 8825
+ 479 8772
+ 5076 8827
= 8828 7673
= 8827 1
+ 7503 8758
+ 7496 8831
+ 479 8771
+ 5078 8833
= 8834 8156
= 8833 1
+ 7503 8757
+ 7498 8837
+ 479 8770
+ 5080 8839
= 8840 8163
= 8839 1
+ 7503 8756
+ 7498 8843
+ 479 8769
+ 5080 8845
= 8846 8163
spec 8513 7512 8519
refl 8844
law 8849
subst 8847 8843 8602 8848 8850
spec 8526 8756 8527
subst 8842 8844 8603 8851 8852
refl 8838
law 8854
subst 8841 8837 8603 8853 8855
spec 8526 8757 8527
subst 8836 8838 8604 8856 8857
refl 8832
law 8859
subst 8835 8831 8604 8858 8860
spec 8540 8758 8541
subst 8830 8832 8605 8861 8862
refl 8826
law 8864
subst 8829 8825 8605 8863 8865
spec 8549 8759 8550
subst 8824 8826 8606 8866 8867
refl 8820
law 8869
subst 8823 8819 8606 8868 8870
spec 8549 8760 8550
subst 8818 8820 8607 8871 8872
refl 8814
law 8874
subst 8817 8813 8607 8873 8875
spec 8563 8761 8564
subst 8812 8814 8608 8876 8877
refl 8808
law 8879
subst 8811 8807 8608 8878 8880
spec 8563 8762 8564
subst 8806 8808 8609 8881 8882
refl 8802
law 8884
subst 8805 8801 8609 8883 8885
spec 8563 8763 8564
subst 8800 8802 8610 8886 8887
refl 8796
law 8889
subst 8799 8795 8610 8888 8890
spec 8563 8764 8564
subst 8794 8796 8611 8891 8892
refl 8790
law 8894
subst 8793 8789 8611 8893 8895
spec 8587 8765 8588
subst 8788 8790 8612 8896 8897
refl 8784
law 8899
subst 8787 8783 8612 8898 8900
spec 8587 8766 8588
subst 8782 8784 8613 8901 8902
+ 7541 7566
+ 7503 8904
+ 529 5100
+ 479 8906
= 8907 8511
= 8906 1
+ 7500 7511
+ 7498 8910
+ 7498 8911
+ 7496 8912
+ 7491 8913
+ 7491 8914
+ 7489 8915
+ 7489 8916
+ 7489 8917
+ 7489 8918
+ 7487 8919
+ 7487 8920
+ 7503 8921
+ 5082 7607
+ 5080 8923
+ 5080 8924
+ 5078 8925
+ 5076 8926
+ 5076 8927
+ 5075 8928
+ 5075 8929
+ 5075 8930
+ 5075 8931
+ 5074 8932
+ 5074 8933
+ 479 8934
= 8935 1
+ 7503 8920
+ 7487 8937
+ 479 8933
+ 5074 8939
= 8940 7635
= 8939 1
+ 7503 8919
+ 7487 8943
+ 479 8932
+ 5074 8945
= 8946 7635
= 8945 1
+ 7503 8918
+ 7489 8949
+ 479 8931
+ 5075 8951
= 8952 7648
= 8951 1
+ 7503 8917
+ 7489 8955
+ 479 8930
+ 5075 8957
= 8958 7648
= 8957 1
+ 7503 8916
+ 7489 8961
+ 479 8929
+ 5075 8963
= 8964 7648
= 8963 1
+ 7503 8915
+ 7489 8967
+ 479 8928
+ 5075 8969
= 8970 7648
= 8969 1
+ 7503 8914
+ 7491 8973
+ 479 8927
+ 5076 8975
= 8976 7673
= 8975 1
+ 7503 8913
+ 7491 8979
+ 479 8926
+ 5076 8981
= 8982 7673
= 8981 1
+ 7503 8912
+ 7496 8985
+ 479 8925
+ 5078 8987
= 8988 8156
= 8987 1
+ 7503 8911
+ 7498 8991
+ 479 8924
+ 5080 8993
= 8994 8163
= 8993 1
+ 7503 8910
+ 7498 8997
+ 479 8923
+ 5080 8999
= 9000 8163
spec 8513 7511 8519
refl 8998
law 9003
subst 9001 8997 8756 9002 9004
spec 8526 8910 8527
subst 8996 8998 8757 9005 9006
refl 8992
law 9008
subst 8995 8991 8757 9007 9009
spec 8526 8911 8527
subst 8990 8992 8758 9010 9011
refl 8986
law 9013
subst 8989 8985 8758 9012 9014
spec 8540 8912 8541
subst 8984 8986 8759 9015 9016
refl 8980
law 9018
subst 8983 8979 8759 9017 9019
spec 8549 8913 8550
subst 8978 8980 8760 9020 9021
refl 8974
law 9023
subst 8977 8973 8760 9022 9024
spec 8549 8914 8550
subst 8972 8974 8761 9025 9026
refl 8968
law 9028
subst 8971 8967 8761 9027 9029
spec 8563 8915 8564
subst 8966 8968 8762 9030 9031
refl 8962
law 9033
subst 8965 8961 8762 9032 9034
spec 8563 8916 8564
subst 8960 8962 8763 9035 9036
refl 8956
law 9038
subst 8959 8955 8763 9037 9039
spec 8563 8917 8564
subst 8954 8956 8764 9040 9041
refl 8950
law 9043
subst 8953 8949 8764 9042 9044
spec 8563 8918 8564
subst 8948 8950 8765 9045 9046
refl 8944
law 9048
subst 8947 8943 8765 9047 9049
spec 8587 8919 8588
subst 8942 8944 8766 9050 9051
refl 8938
law 9053
subst 8941 8937 8766 9052 9054
spec 8587 8920 8588
subst 8936 8938 8767 9055 9056
+ 7540 7566
+ 7503 9058
+ 528 5100
+ 479 9060
= 9061 8511
= 9060 1
+ 7500 7510
+ 7498 9064
+ 7498 9065
+ 7496 9066
+ 7491 9067
+ 7491 9068
+ 7489 9069
+ 7489 9070
+ 7489 9071
+ 7489 9072
+ 7487 9073
+ 7487 9074
+ 7504 9075
+ 5082 7606
+ 5080 9077
+ 5080 9078
+ 5078 9079
+ 5076 9080
+ 5076 9081
+ 5075 9082
+ 5075 9083
+ 5075 9084
+ 5075 9085
+ 5074 9086
+ 5074 9087
+ 481 9088
= 9089 1
+ 7504 9074
+ 7487 9091
+ 481 9087
+ 5074 9093
= 9094 7635
= 9093 1
+ 7504 9073
+ 7487 9097
+ 481 9086
+ 5074 9099
= 9100 7635
= 9099 1
+ 7504 9072
+ 7489 9103
+ 481 9085
+ 5075 9105
= 9106 7648
= 9105 1
+ 7504 9071
+ 7489 9109
+ 481 9084
+ 5075 9111
= 9112 7648
= 9111 1
+ 7504 9070
+ 7489 9115
+ 481 9083
+ 5075 9117
= 9118 7648
= 9117 1
+ 7504 9069
+ 7489 9121
+ 481 9082
+ 5075 9123
= 9124 7648
= 9123 1
+ 7504 9068
+ 7491 9127
+ 481 9081
+ 5076 9129
= 9130 7673
= 9129 1
+ 7504 9067
+ 7491 9133
+ 481 9080
+ 5076 9135
= 9136 7673
= 9135 1
+ 7504 9066
+ 7496 9139
+ 481 9079
+ 5078 9141
= 9142 8156
= 9141 1
+ 7504 9065
+ 7498 9145
+ 481 9078
+ 5080 9147
= 9148 8163
= 9147 1
+ 7504 9064
+ 7498 9151
+ 481 9077
+ 5080 9153
= 9154 8163
+ 481 8171
+ 481 1
+ 5082 9157
= 9156 9158
+ 566 8
+ 5 715
= 9160 9161
all 9162
spec 34 7504 333
spec 9163 7500 9164
spec 9159 7510 9165
refl 9152
law 9167
subst 9155 9151 8910 9166 9168
+ 481 8163
+ 5080 9157
= 9170 9171
spec 9163 7498 9164
spec 9172 9064 9173
subst 9150 9152 8911 9169 9174
refl 9146
law 9176
subst 9149 9145 8911 9175 9177
spec 9172 9065 9173
subst 9144 9146 8912 9178 9179
refl 9140
law 9181
subst 9143 9139 8912 9180 9182
+ 481 8156
+ 5078 9157
= 9184 9185
spec 9163 7496 9164
spec 9186 9066 9187
subst 9138 9140 8913 9183 9188
refl 9134
law 9190
subst 9137 9133 8913 9189 9191
+ 481 7673
+ 5076 9157
= 9193 9194
spec 9163 7491 9164
spec 9195 9067 9196
subst 9132 9134 8914 9192 9197
refl 9128
law 9199
subst 9131 9127 8914 9198 9200
spec 9195 9068 9196
subst 9126 9128 8915 9201 9202
refl 9122
law 9204
subst 9125 9121 8915 9203 9205
+ 481 7648
+ 5075 9157
= 9207 9208
spec 9163 7489 9164
spec 9209 9069 9210
subst 9120 9122 8916 9206 9211
refl 9116
law 9213
subst 9119 9115 8916 9212 9214
spec 9209 9070 9210
subst 9114 9116 8917 9215 9216
refl 9110
law 9218
subst 9113 9109 8917 9217 9219
spec 9209 9071 9210
subst 9108 9110 8918 9220 9221
refl 9104
law 9223
subst 9107 9103 8918 9222 9224
spec 9209 9072 9210
subst 9102 9104 8919 9225 9226
refl 9098
law 9228
subst 9101 9097 8919 9227 9229
+ 481 7635
+ 5074 9157
= 9231 9232
spec 9163 7487 9164
spec 9233 9073 9234
subst 9096 9098 8920 9230 9235
refl 9092
law 9237
subst 9095 9091 8920 9236 9238
spec 9233 9074 9234
subst 9090 9092 8921 9239 9240
+ 7504 7566
+ 7504 9242
+ 481 5100
+ 481 9244
= 9245 9157
= 9244 1
+ 7504 7565
+ 7487 9248
+ 481 5099
+ 5074 9250
= 9251 7635
= 9250 1
+ 7504 7564
+ 7487 9254
+ 481 5098
+ 5074 9256
= 9257 7635
= 9256 1
+ 7504 7563
+ 7489 9260
+ 481 5097
+ 5075 9262
= 9263 7648
= 9262 1
+ 7504 7562
+ 7489 9266
+ 481 5096
+ 5075 9268
= 9269 7648
= 9268 1
+ 7504 7561
+ 7489 9272
+ 481 5095
+ 5075 9274
= 9275 7648
= 9274 1
+ 7504 7560
+ 7489 9278
+ 481 5094
+ 5075 9280
= 9281 7648
= 9280 1
+ 7504 7559
+ 7491 9284
+ 481 5093
+ 5076 9286
= 9287 7673
= 9286 1
+ 7504 7558
+ 7491 9290
+ 481 5092
+ 5076 9292
= 9293 7673
= 9292 1
+ 7504 7557
+ 7496 9296
+ 481 5091
+ 5078 9298
= 9299 8156
= 9298 1
+ 7504 7556
+ 7498 9302
+ 481 5090
+ 5080 9304
= 9305 8163
= 9304 1
+ 7504 7555
+ 7498 9308
+ 481 5089
+ 5080 9310
= 9311 8163
spec 9159 7509 9165
refl 9309
law 9314
subst 9312 9308 9064 9313 9315
spec 9172 7555 9173
subst 9307 9309 9065 9316 9317
refl 9303
law 9319
subst 9306 9302 9065 9318 9320
spec 9172 7556 9173
subst 9301 9303 9066 9321 9322
refl 9297
law 9324
subst 9300 9296 9066 9323 9325
spec 9186 7557 9187
subst 9295 9297 9067 9326 9327
refl 9291
law 9329
subst 9294 9290 9067 9328 9330
spec 9195 7558 9196
subst 9289 9291 9068 9331 9332
refl 9285
law 9334
subst 9288 9284 9068 9333 9335
spec 9195 7559 9196
subst 9283 9285 9069 9336 9337
refl 9279
law 9339
subst 9282 9278 9069 9338 9340
spec 9209 7560 9210
subst 9277 9279 9070 9341 9342
refl 9273
law 9344
subst 9276 9272 9070 9343 9345
spec 9209 7561 9210
subst 9271 9273 9071 9346 9347
refl 9267
law 9349
subst 9270 9266 9071 9348 9350
spec 9209 7562 9210
subst 9265 9267 9072 9351 9352
refl 9261
law 9354
subst 9264 9260 9072 9353 9355
spec 9209 7563 9210
subst 9259 9261 9073 9356 9357
refl 9255
law 9359
subst 9258 9254 9073 9358 9360
spec 9233 7564 9234
subst 9253 9255 9074 9361 9362
refl 9249
law 9364
subst 9252 9248 9074 9363 9365
spec 9233 7565 9234
subst 9247 9249 9075 9366 9367
refl 9243
law 9369
subst 9246 9242 9075 9368 9370
+ 528 1
+ 481 9157
= 9372 9373
+ 566 5
+ 9375 1
= 9376 9160
all 9377
spec 23 7504 333
spec 9378 7504 9379
spec 9374 7566 9380
subst 9063 9243 9076 9371 9381
subst 9063 9076 8921 9241 9382
refl 9059
law 9384
subst 9062 9058 8921 9383 9385
+ 529 1
+ 479 9372
= 9387 9388
+ 564 5
+ 9390 1
= 9391 8514
all 9392
spec 23 7503 333
spec 9393 7540 9394
spec 9389 7566 9395
subst 8909 9059 8922 9386 9396
subst 8909 8922 8767 9057 9397
refl 8905
law 9399
subst 8908 8904 8767 9398 9400
+ 530 1
+ 479 9387
= 9402 9403
spec 9393 7541 9394
spec 9404 7566 9405
subst 8755 8905 8768 9401 9406
subst 8755 8768 8613 8903 9407
refl 8751
law 9409
subst 8754 8750 8613 9408 9410
+ 531 1
+ 479 9402
= 9412 9413
spec 9393 7542 9394
spec 9414 7566 9415
subst 8601 8751 8614 9411 9416
subst 8601 8614 8429 8749 9417
refl 8597
law 9419
subst 8600 8596 8429 9418 9420
+ 532 1
+ 479 9412
= 9422 9423
spec 9393 7543 9394
spec 9424 7566 9425
subst 8417 8597 8430 9421 9426
subst 8417 8430 8275 8595 9427
refl 8413
law 9429
subst 8416 8412 8275 9428 9430
+ 533 1
+ 476 9422
= 9432 9433
+ 562 5
+ 9435 1
= 9436 8176
all 9437
spec 23 7502 333
spec 9438 7544 9439
spec 9434 7566 9440
subst 8263 8413 8276 9431 9441
subst 8263 8276 8088 8411 9442
refl 8259
law 9444
subst 8262 8258 8088 9443 9445
+ 534 1
+ 476 9432
= 9447 9448
spec 9438 7545 9439
spec 9449 7566 9450
subst 8076 8259 8089 9446 9451
subst 8076 8089 7964 8257 9452
refl 8072
law 9454
subst 8075 8071 7964 9453 9455
+ 535 1
+ 474 9447
= 9457 9458
+ 560 5
+ 9460 1
= 9461 8021
all 9462
spec 23 7494 333
spec 9463 7546 9464
spec 9459 7566 9465
subst 7956 8072 7965 9456 9466
subst 7956 7965 7862 8070 9467
refl 7952
law 9469
subst 7955 7951 7862 9468 9470
+ 536 1
+ 472 9457
= 9472 9473
+ 558 5
+ 9475 1
= 9476 7799
all 9477
spec 23 7493 333
spec 9478 7547 9479
spec 9474 7566 9480
subst 7854 7952 7863 9471 9481
subst 7854 7863 7742 7950 9482
refl 7850
law 9484
subst 7853 7849 7742 9483 9485
+ 537 1
+ 472 9472
= 9487 9488
spec 9478 7548 9479
spec 9489 7566 9490
subst 7734 7850 7743 9486 9491
subst 7734 7743 7604 7848 9492
refl 7730
law 9494
subst 7733 7729 7604 9493 9495
+ 538 1
+ 470 9487
= 9497 9498
+ 556 5
+ 9500 1
= 9501 7679
all 9502
spec 23 7492 333
spec 9503 7549 9504
spec 9499 7566 9505
subst 7596 7730 7605 9496 9506
subst 7596 7605 7533 7728 9507
refl 7591
law 9509
subst 7595 7590 7533 9508 9510
+ 539 1
+ 468 9497
= 9512 9513
+ 554 5
+ 9515 1
+ 554 8
= 9516 9517
all 9518
spec 23 7485 333
spec 9519 7550 9520
spec 9514 7566 9521
subst 7589 7591 7534 9511 9522
refl 7585
law 9524
subst 7588 7584 7534 9523 9525
+ 540 1
+ 465 9512
= 9527 9528
+ 551 5
+ 9530 1
+ 551 8
= 9531 9532
all 9533
spec 23 7482 333
spec 9534 7551 9535
spec 9529 7566 9536
subst 7583 7585 7535 9526 9537
refl 7578
law 9539
subst 7582 7577 7535 9538 9540
+ 541 1
+ 465 9527
= 9542 9543
spec 9534 7552 9535
spec 9544 7566 9545
subst 7576 7578 7536 9541 9546
refl 7571
law 9548
subst 7575 7570 7536 9547 9549
+ 542 1
+ 461 9542
= 9551 9552
+ 547 5
+ 9554 1
+ 547 8
= 9555 9556
all 9557
spec 23 7478 333
spec 9558 7553 9559
spec 9553 7566 9560
subst 7569 7571 7537 9550 9561
+ 7554 7350
+ 542 7393
= 9564 9551
= 7393 1
+ 7491 7491
+ 7489 9567
+ 7489 9568
+ 7489 9569
+ 7489 9570
+ 7487 9571
+ 7487 9572
+ 7558 9573
+ 5076 5076
+ 5075 9575
+ 5075 9576
+ 5075 9577
+ 5075 9578
+ 5074 9579
+ 5074 9580
+ 5092 9581
= 9582 1
+ 7491 7557
+ 7491 9584
+ 7489 9585
+ 7489 9586
+ 7489 9587
+ 7489 9588
+ 7487 9589
+ 7487 9590
+ 7496 9591
+ 5074 5201
+ 5074 9593
+ 5078 9594
= 9595 1
+ 7496 9590
+ 7487 9597
+ 5078 9593
+ 5074 9599
= 9600 7635
= 9599 1
+ 7496 9589
+ 7487 9603
+ 5074 5202
= 9605 7635
= 5202 1
+ 7496 9588
+ 7489 9608
= 5212 7648
= 5211 1
+ 7496 9587
+ 7489 9612
= 5219 7648
= 5218 1
+ 7496 9586
+ 7489 9616
= 5225 7648
= 5224 1
+ 7496 9585
+ 7489 9620
= 5231 7648
= 5230 1
+ 7496 9584
+ 7491 9624
= 5237 7673
+ 5078 7673
+ 5076 8156
= 9627 9628
+ 5085 8
+ 5 5243
= 9630 9631
all 9632
spec 34 7496 333
spec 9633 7491 9634
spec 9629 7557 9635
refl 9625
law 9637
subst 9626 9624 7559 9636 9638
spec 9629 9584 9635
subst 9623 9625 7560 9639 9640
refl 9621
law 9642
subst 9622 9620 7560 9641 9643
+ 5078 7648
+ 5075 8156
= 9645 9646
spec 9633 7489 9634
spec 9647 9585 9648
subst 9619 9621 7561 9644 9649
refl 9617
law 9651
subst 9618 9616 7561 9650 9652
spec 9647 9586 9648
subst 9615 9617 7562 9653 9654
refl 9613
law 9656
subst 9614 9612 7562 9655 9657
spec 9647 9587 9648
subst 9611 9613 7563 9658 9659
refl 9609
law 9661
subst 9610 9608 7563 9660 9662
spec 9647 9588 9648
subst 9607 9609 7564 9663 9664
refl 9604
law 9666
subst 9606 9603 7564 9665 9667
+ 5078 7635
+ 5074 8156
= 9669 9670
spec 9633 7487 9634
spec 9671 9589 9672
subst 9602 9604 7565 9668 9673
refl 9598
law 9675
subst 9601 9597 7565 9674 9676
spec 9671 9590 9672
subst 9596 9598 7566 9677 9678
+ 7557 9573
+ 7496 9680
+ 5091 9581
+ 5078 9682
= 9683 8156
= 9682 1
+ 7491 7556
+ 7491 9686
+ 7489 9687
+ 7489 9688
+ 7489 9689
+ 7489 9690
+ 7487 9691
+ 7487 9692
+ 7498 9693
+ 5076 5090
+ 5076 9695
+ 5075 9696
+ 5075 9697
+ 5075 9698
+ 5075 9699
+ 5074 9700
+ 5074 9701
+ 5080 9702
= 9703 1
+ 7498 9692
+ 7487 9705
+ 5080 9701
+ 5074 9707
= 9708 7635
= 9707 1
+ 7498 9691
+ 7487 9711
+ 5080 9700
+ 5074 9713
= 9714 7635
= 9713 1
+ 7498 9690
+ 7489 9717
+ 5080 9699
+ 5075 9719
= 9720 7648
= 9719 1
+ 7498 9689
+ 7489 9723
+ 5080 9698
+ 5075 9725
= 9726 7648
= 9725 1
+ 7498 9688
+ 7489 9729
+ 5080 9697
+ 5075 9731
= 9732 7648
= 9731 1
+ 7498 9687
+ 7489 9735
+ 5080 9696
+ 5075 9737
= 9738 7648
= 9737 1
+ 7498 9686
+ 7491 9741
+ 5080 9695
+ 5076 9743
= 9744 7673
+ 5080 7673
+ 5076 8163
= 9746 9747
+ 5113 8
+ 5 5329
= 9749 9750
all 9751
spec 34 7498 333
spec 9752 7491 9753
spec 9748 7556 9754
refl 9742
law 9756
subst 9745 9741 9584 9755 9757
spec 9748 9686 9754
subst 9740 9742 9585 9758 9759
refl 9736
law 9761
subst 9739 9735 9585 9760 9762
+ 5080 7648
+ 5075 8163
= 9764 9765
spec 9752 7489 9753
spec 9766 9687 9767
subst 9734 9736 9586 9763 9768
refl 9730
law 9770
subst 9733 9729 9586 9769 9771
spec 9766 9688 9767
subst 9728 9730 9587 9772 9773
refl 9724
law 9775
subst 9727 9723 9587 9774 9776
spec 9766 9689 9767
subst 9722 9724 9588 9777 9778
refl 9718
law 9780
subst 9721 9717 9588 9779 9781
spec 9766 9690 9767
subst 9716 9718 9589 9782 9783
refl 9712
law 9785
subst 9715 9711 9589 9784 9786
+ 5080 7635
+ 5074 8163
= 9788 9789
spec 9752 7487 9753
spec 9790 9691 9791
subst 9710 9712 9590 9787 9792
refl 9706
law 9794
subst 9709 9705 9590 9793 9795
spec 9790 9692 9791
subst 9704 9706 9591 9796 9797
+ 7556 9573
+ 7498 9799
+ 5090 9581
+ 5080 9801
= 9802 8163
= 9801 1
+ 7491 7555
+ 7491 9805
+ 7489 9806
+ 7489 9807
+ 7489 9808
+ 7489 9809
+ 7487 9810
+ 7487 9811
+ 7498 9812
+ 5076 5089
+ 5076 9814
+ 5075 9815
+ 5075 9816
+ 5075 9817
+ 5075 9818
+ 5074 9819
+ 5074 9820
+ 5080 9821
= 9822 1
+ 7498 9811
+ 7487 9824
+ 5080 9820
+ 5074 9826
= 9827 7635
= 9826 1
+ 7498 9810
+ 7487 9830
+ 5080 9819
+ 5074 9832
= 9833 7635
= 9832 1
+ 7498 9809
+ 7489 9836
+ 5080 9818
+ 5075 9838
= 9839 7648
= 9838 1
+ 7498 9808
+ 7489 9842
+ 5080 9817
+ 5075 9844
= 9845 7648
= 9844 1
+ 7498 9807
+ 7489 9848
+ 5080 9816
+ 5075 9850
= 9851 7648
= 9850 1
+ 7498 9806
+ 7489 9854
+ 5080 9815
+ 5075 9856
= 9857 7648
= 9856 1
+ 7498 9805
+ 7491 9860
+ 5080 9814
+ 5076 9862
= 9863 7673
spec 9748 7555 9754
refl 9861
law 9866
subst 9864 9860 9686 9865 9867
spec 9748 9805 9754
subst 9859 9861 9687 9868 9869
refl 9855
law 9871
subst 9858 9854 9687 9870 9872
spec 9766 9806 9767
subst 9853 9855 9688 9873 9874
refl 9849
law 9876
subst 9852 9848 9688 9875 9877
spec 9766 9807 9767
subst 9847 9849 9689 9878 9879
refl 9843
law 9881
subst 9846 9842 9689 9880 9882
spec 9766 9808 9767
subst 9841 9843 9690 9883 9884
refl 9837
law 9886
subst 9840 9836 9690 9885 9887
spec 9766 9809 9767
subst 9835 9837 9691 9888 9889
refl 9831
law 9891
subst 9834 9830 9691 9890 9892
spec 9790 9810 9791
subst 9829 9831 9692 9893 9894
refl 9825
law 9896
subst 9828 9824 9692 9895 9897
spec 9790 9811 9791
subst 9823 9825 9693 9898 9899
+ 7555 9573
+ 7498 9901
+ 5089 9581
+ 5080 9903
= 9904 8163
= 9903 1
+ 7491 7509
+ 7491 9907
+ 7489 9908
+ 7489 9909
+ 7489 9910
+ 7489 9911
+ 7487 9912
+ 7487 9913
+ 7500 9914
+ 5076 5088
+ 5076 9916
+ 5075 9917
+ 5075 9918
+ 5075 9919
+ 5075 9920
+ 5074 9921
+ 5074 9922
+ 5082 9923
= 9924 1
+ 7500 9913
+ 7487 9926
+ 5082 9922
+ 5074 9928
= 9929 7635
= 9928 1
+ 7500 9912
+ 7487 9932
+ 5082 9921
+ 5074 9934
= 9935 7635
= 9934 1
+ 7500 9911
+ 7489 9938
+ 5082 9920
+ 5075 9940
= 9941 7648
= 9940 1
+ 7500 9910
+ 7489 9944
+ 5082 9919
+ 5075 9946
= 9947 7648
= 9946 1
+ 7500 9909
+ 7489 9950
+ 5082 9918
+ 5075 9952
= 9953 7648
= 9952 1
+ 7500 9908
+ 7489 9956
+ 5082 9917
+ 5075 9958
= 9959 7648
= 9958 1
+ 7500 9907
+ 7491 9962
+ 5082 9916
+ 5076 9964
= 9965 7673
+ 5082 7673
+ 5076 8171
= 9967 9968
+ 5115 8
+ 5 5337
= 9970 9971
all 9972
spec 34 7500 333
spec 9973 7491 9974
spec 9969 7509 9975
refl 9963
law 9977
subst 9966 9962 9805 9976 9978
spec 9969 9907 9975
subst 9961 9963 9806 9979 9980
refl 9957
law 9982
subst 9960 9956 9806 9981 9983
+ 5082 7648
+ 5075 8171
= 9985 9986
spec 9973 7489 9974
spec 9987 9908 9988
subst 9955 9957 9807 9984 9989
refl 9951
law 9991
subst 9954 9950 9807 9990 9992
spec 9987 9909 9988
subst 9949 9951 9808 9993 9994
refl 9945
law 9996
subst 9948 9944 9808 9995 9997
spec 9987 9910 9988
subst 9943 9945 9809 9998 9999
refl 9939
law 10001
subst 9942 9938 9809 10000 10002
spec 9987 9911 9988
subst 9937 9939 9810 10003 10004
refl 9933
law 10006
subst 9936 9932 9810 10005 10007
+ 5082 7635
+ 5074 8171
= 10009 10010
spec 9973 7487 9974
spec 10011 9912 10012
subst 9931 9933 9811 10008 10013
refl 9927
law 10015
subst 9930 9926 9811 10014 10016
spec 10011 9913 10012
subst 9925 9927 9812 10017 10018
+ 7509 9573
+ 7500 10020
+ 5088 9581
+ 5082 10022
= 10023 8171
= 10022 1
+ 7491 7508
+ 7491 10026
+ 7489 10027
+ 7489 10028
+ 7489 10029
+ 7489 10030
+ 7487 10031
+ 7487 10032
+ 7505 10033
+ 5076 5087
+ 5076 10035
+ 5075 10036
+ 5075 10037
+ 5075 10038
+ 5075 10039
+ 5074 10040
+ 5074 10041
+ 5083 10042
= 10043 1
+ 7505 10032
+ 7487 10045
+ 5083 10041
+ 5074 10047
= 10048 7635
= 10047 1
+ 7505 10031
+ 7487 10051
+ 5083 10040
+ 5074 10053
= 10054 7635
= 10053 1
+ 7505 10030
+ 7489 10057
+ 5083 10039
+ 5075 10059
= 10060 7648
= 10059 1
+ 7505 10029
+ 7489 10063
+ 5083 10038
+ 5075 10065
= 10066 7648
= 10065 1
+ 7505 10028
+ 7489 10069
+ 5083 10037
+ 5075 10071
= 10072 7648
= 10071 1
+ 7505 10027
+ 7489 10075
+ 5083 10036
+ 5075 10077
= 10078 7648
= 10077 1
+ 7505 10026
+ 7491 10081
+ 5083 10035
+ 5076 10083
= 10084 7673
+ 5083 7673
+ 5083 1
+ 5076 10087
= 10086 10088
+ 5116 8
+ 5 5339
= 10090 10091
all 10092
spec 34 7505 333
spec 10093 7491 10094
spec 10089 7508 10095
refl 10082
law 10097
subst 10085 10081 9907 10096 10098
spec 10089 10026 10095
subst 10080 10082 9908 10099 10100
refl 10076
law 10102
subst 10079 10075 9908 10101 10103
+ 5083 7648
+ 5075 10087
= 10105 10106
spec 10093 7489 10094
spec 10107 10027 10108
subst 10074 10076 9909 10104 10109
refl 10070
law 10111
subst 10073 10069 9909 10110 10112
spec 10107 10028 10108
subst 10068 10070 9910 10113 10114
refl 10064
law 10116
subst 10067 10063 9910 10115 10117
spec 10107 10029 10108
subst 10062 10064 9911 10118 10119
refl 10058
law 10121
subst 10061 10057 9911 10120 10122
spec 10107 10030 10108
subst 10056 10058 9912 10123 10124
refl 10052
law 10126
subst 10055 10051 9912 10125 10127
+ 5083 7635
+ 5074 10087
= 10129 10130
spec 10093 7487 10094
spec 10131 10031 10132
subst 10050 10052 9913 10128 10133
refl 10046
law 10135
subst 10049 10045 9913 10134 10136
spec 10131 10032 10132
subst 10044 10046 9914 10137 10138
+ 7508 9573
+ 7505 10140
+ 5087 9581
+ 5083 10142
= 10143 10087
= 10142 1
+ 7491 7507
+ 7491 10146
+ 7489 10147
+ 7489 10148
+ 7489 10149
+ 7489 10150
+ 7487 10151
+ 7487 10152
+ 7506 10153
+ 5076 5086
+ 5076 10155
+ 5075 10156
+ 5075 10157
+ 5075 10158
+ 5075 10159
+ 5074 10160
+ 5074 10161
+ 5084 10162
= 10163 1
+ 7506 10152
+ 7487 10165
+ 5084 10161
+ 5074 10167
= 10168 7635
= 10167 1
+ 7506 10151
+ 7487 10171
+ 5084 10160
+ 5074 10173
= 10174 7635
= 10173 1
+ 7506 10150
+ 7489 10177
+ 5084 10159
+ 5075 10179
= 10180 7648
= 10179 1
+ 7506 10149
+ 7489 10183
+ 5084 10158
+ 5075 10185
= 10186 7648
= 10185 1
+ 7506 10148
+ 7489 10189
+ 5084 10157
+ 5075 10191
= 10192 7648
= 10191 1
+ 7506 10147
+ 7489 10195
+ 5084 10156
+ 5075 10197
= 10198 7648
= 10197 1
+ 7506 10146
+ 7491 10201
+ 5084 10155
+ 5076 10203
= 10204 7673
+ 5084 7673
+ 5084 1
+ 5076 10207
= 10206 10208
+ 5117 8
+ 5 5583
= 10210 10211
all 10212
spec 34 7506 333
spec 10213 7491 10214
spec 10209 7507 10215
refl 10202
law 10217
subst 10205 10201 10026 10216 10218
spec 10209 10146 10215
subst 10200 10202 10027 10219 10220
refl 10196
law 10222
subst 10199 10195 10027 10221 10223
+ 5084 7648
+ 5075 10207
= 10225 10226
spec 10213 7489 10214
spec 10227 10147 10228
subst 10194 10196 10028 10224 10229
refl 10190
law 10231
subst 10193 10189 10028 10230 10232
spec 10227 10148 10228
subst 10188 10190 10029 10233 10234
refl 10184
law 10236
subst 10187 10183 10029 10235 10237
spec 10227 10149 10228
subst 10182 10184 10030 10238 10239
refl 10178
law 10241
subst 10181 10177 10030 10240 10242
spec 10227 10150 10228
subst 10176 10178 10031 10243 10244
refl 10172
law 10246
subst 10175 10171 10031 10245 10247
+ 5084 7635
+ 5074 10207
= 10249 10250
spec 10213 7487 10214
spec 10251 10151 10252
subst 10170 10172 10032 10248 10253
refl 10166
law 10255
subst 10169 10165 10032 10254 10256
spec 10251 10152 10252
subst 10164 10166 10033 10257 10258
+ 7507 9573
+ 7506 10260
+ 5086 9581
+ 5084 10262
= 10263 10207
= 10262 1
+ 7491 5078
+ 7491 10266
+ 7489 10267
+ 7489 10268
+ 7489 10269
+ 7489 10270
+ 7487 10271
+ 7487 10272
+ 7506 10273
+ 5076 5085
+ 5076 10275
+ 5075 10276
+ 5075 10277
+ 5075 10278
+ 5075 10279
+ 5074 10280
+ 5074 10281
+ 5084 10282
= 10283 1
+ 7506 10272
+ 7487 10285
+ 5084 10281
+ 5074 10287
= 10288 7635
= 10287 1
+ 7506 10271
+ 7487 10291
+ 5084 10280
+ 5074 10293
= 10294 7635
= 10293 1
+ 7506 10270
+ 7489 10297
+ 5084 10279
+ 5075 10299
= 10300 7648
= 10299 1
+ 7506 10269
+ 7489 10303
+ 5084 10278
+ 5075 10305
= 10306 7648
= 10305 1
+ 7506 10268
+ 7489 10309
+ 5084 10277
+ 5075 10311
= 10312 7648
= 10311 1
+ 7506 10267
+ 7489 10315
+ 5084 10276
+ 5075 10317
= 10318 7648
= 10317 1
+ 7506 10266
+ 7491 10321
+ 5084 10275
+ 5076 10323
= 10324 7673
spec 10209 5078 10215
refl 10322
law 10327
subst 10325 10321 10146 10326 10328
spec 10209 10266 10215
subst 10320 10322 10147 10329 10330
refl 10316
law 10332
subst 10319 10315 10147 10331 10333
spec 10227 10267 10228
subst 10314 10316 10148 10334 10335
refl 10310
law 10337
subst 10313 10309 10148 10336 10338
spec 10227 10268 10228
subst 10308 10310 10149 10339 10340
refl 10304
law 10342
subst 10307 10303 10149 10341 10343
spec 10227 10269 10228
subst 10302 10304 10150 10344 10345
refl 10298
law 10347
subst 10301 10297 10150 10346 10348
spec 10227 10270 10228
subst 10296 10298 10151 10349 10350
refl 10292
law 10352
subst 10295 10291 10151 10351 10353
spec 10251 10271 10252
subst 10290 10292 10152 10354 10355
refl 10286
law 10357
subst 10289 10285 10152 10356 10358
spec 10251 10272 10252
subst 10284 10286 10153 10359 10360
+ 5078 9573
+ 7506 10362
+ 5085 9581
+ 5084 10364
= 10365 10207
= 10364 1
+ 5078 9572
+ 7487 10368
+ 5085 9580
+ 5074 10370
= 10371 7635
= 10370 1
+ 5078 9571
+ 7487 10374
+ 5085 9579
+ 5074 10376
= 10377 7635
= 10376 1
+ 5078 9570
+ 7489 10380
+ 5085 9578
+ 5075 10382
= 10383 7648
= 10382 1
+ 5078 9569
+ 7489 10386
+ 5085 9577
+ 5075 10388
= 10389 7648
= 10388 1
+ 5078 9568
+ 7489 10392
+ 5085 9576
+ 5075 10394
= 10395 7648
= 10394 1
+ 5078 9567
+ 7489 10398
+ 5085 9575
+ 5075 10400
= 10401 7648
= 10400 1
+ 5078 7491
+ 7491 10404
+ 5085 5076
+ 5076 10406
= 10407 7673
+ 1 5085
= 5243 10409
spec 15 5078 333
spec 10410 7491 10411
refl 10405
law 10413
subst 10408 10404 10266 10412 10414
+ 5085 7673
+ 5076 5243
= 10416 10417
spec 5250 7491 5251
spec 10418 7491 10419
subst 10403 10405 10267 10415 10420
refl 10399
law 10422
subst 10402 10398 10267 10421 10423
+ 5085 7648
+ 5075 5243
= 10425 10426
spec 5250 7489 5251
spec 10427 9567 10428
subst 10397 10399 10268 10424 10429
refl 10393
law 10431
subst 10396 10392 10268 10430 10432
spec 10427 9568 10428
subst 10391 10393 10269 10433 10434
refl 10387
law 10436
subst 10390 10386 10269 10435 10437
spec 10427 9569 10428
subst 10385 10387 10270 10438 10439
refl 10381
law 10441
subst 10384 10380 10270 10440 10442
spec 10427 9570 10428
subst 10379 10381 10271 10443 10444
refl 10375
law 10446
subst 10378 10374 10271 10445 10447
+ 5085 7635
+ 5074 5243
= 10449 10450
spec 5250 7487 5251
spec 10451 9571 10452
subst 10373 10375 10272 10448 10453
refl 10369
law 10455
subst 10372 10368 10272 10454 10456
spec 10451 9572 10452
subst 10367 10369 10273 10457 10458
refl 10363
law 10460
subst 10366 10362 10273 10459 10461
+ 5086 1
+ 5084 5243
= 10463 10464
+ 5117 5
+ 10466 1
= 10467 10210
all 10468
spec 23 7506 333
spec 10469 5078 10470
spec 10465 9573 10471
subst 10265 10363 10274 10462 10472
subst 10265 10274 10153 10361 10473
refl 10261
law 10475
subst 10264 10260 10153 10474 10476
+ 5087 1
+ 5084 10463
= 10478 10479
spec 10469 7507 10470
spec 10480 9573 10481
subst 10145 10261 10154 10477 10482
subst 10145 10154 10033 10259 10483
refl 10141
law 10485
subst 10144 10140 10033 10484 10486
+ 5088 1
+ 5083 10478
= 10488 10489
+ 5116 5
+ 10491 1
= 10492 10090
all 10493
spec 23 7505 333
spec 10494 7508 10495
spec 10490 9573 10496
subst 10025 10141 10034 10487 10497
subst 10025 10034 9914 10139 10498
refl 10021
law 10500
subst 10024 10020 9914 10499 10501
+ 5089 1
+ 5082 10488
= 10503 10504
+ 5115 5
+ 10506 1
= 10507 9970
all 10508
spec 23 7500 333
spec 10509 7509 10510
spec 10505 9573 10511
subst 9906 10021 9915 10502 10512
subst 9906 9915 9812 10019 10513
refl 9902
law 10515
subst 9905 9901 9812 10514 10516
+ 5090 1
+ 5080 10503
= 10518 10519
+ 5113 5
+ 10521 1
= 10522 9749
all 10523
spec 23 7498 333
spec 10524 7555 10525
spec 10520 9573 10526
subst 9804 9902 9813 10517 10527
subst 9804 9813 9693 9900 10528
refl 9800
law 10530
subst 9803 9799 9693 10529 10531
+ 5091 1
+ 5080 10518
= 10533 10534
spec 10524 7556 10525
spec 10535 9573 10536
subst 9685 9800 9694 10532 10537
subst 9685 9694 9591 9798 10538
refl 9681
law 10540
subst 9684 9680 9591 10539 10541
+ 5092 1
+ 5078 10533
= 10543 10544
+ 5085 5
+ 10546 1
= 10547 9630
all 10548
spec 23 7496 333
spec 10549 7557 10550
spec 10545 9573 10551
subst 9583 9681 9592 10542 10552
subst 9583 9592 7566 9679 10553
+ 7558 7349
+ 5092 7392
= 10556 10543
= 7392 1
+ 0 9573
spec 3 9573 333
+ 0 7348
+ 0 7391
= 10562 2
= 7391 1
* 5 373
* 1 10565
* 5 405
* 1 10567
* 5 396
* 1 10569
+ 10570 10570
+ 10568 10571
+ 10568 10572
+ 10568 10573
+ 10568 10574
+ 10566 10575
+ 10566 10576
* 306 10577
* 5 7499
* 17 477
* 5 10580
* 17 417
* 5 10582
+ 10583 10583
+ 10581 10584
+ 10581 10585
+ 10581 10586
+ 10581 10587
+ 10579 10588
+ 10579 10589
* 377 10590
= 10591 1
* 306 10566
* 306 10576
+ 10593 10594
* 377 10579
* 377 10589
+ 10596 10597
= 10598 1
+ 7487 10594
+ 5074 10597
= 10601 7635
= 10597 1
* 306 10575
+ 10593 10604
* 377 10588
+ 10596 10606
= 10607 1
+ 7487 10604
+ 5074 10606
= 10610 7635
= 10606 1
* 306 10568
* 306 10574
+ 10613 10614
* 377 10581
* 377 10587
+ 10616 10617
= 10618 1
+ 7489 10614
+ 5075 10617
= 10621 7648
= 10617 1
* 306 10573
+ 10613 10624
* 377 10586
+ 10616 10626
= 10627 1
+ 7489 10624
+ 5075 10626
= 10630 7648
= 10626 1
* 306 10572
+ 10613 10633
* 377 10585
+ 10616 10635
= 10636 1
+ 7489 10633
+ 5075 10635
= 10639 7648
= 10635 1
* 306 10571
+ 10613 10642
* 377 10584
+ 10616 10644
= 10645 1
+ 7489 10642
+ 5075 10644
= 10648 7648
= 10644 1
* 306 10570
+ 10651 10651
* 377 10583
+ 10653 10653
= 10654 1
+ 7491 10651
+ 5076 10653
= 10657 7673
= 10653 1
* 306 10569
* 1 10660
* 377 10582
* 5 10662
= 10663 59
= 10662 1
* 306 396
* 5 10666
= 1994 70
= 1993 1
* 306 191
* 191 10670
= 2000 2091
* 377 1
* 1 377
= 10673 10674
spec 66 306 333
spec 10675 191 10676
refl 10671
law 10678
subst 10672 10670 7479 10677 10679
* 7479 191
* 462 1
* 217 10673
= 10682 10683
spec 2104 306 2105
spec 10684 191 10685
* 10670 191
= 2025 2195
refl 10687
law 10689
subst 10688 10670 7479 10677 10690
= 1 2025
* 1999 1
* 377 2091
= 10693 10694
* 399 5
* 10696 1
* 399 59
= 10697 10698
all 10699
spec 86 306 333
spec 10700 191 10701
spec 10695 191 10702
subst 10692 10687 10666 10703 10690
subst 10669 10687 10681 10691 10704
subst 10669 10681 10671 10686 10705
subst 10669 10671 7483 10680 10706
refl 10667
law 10708
subst 10668 10666 7483 10707 10709
* 5 306
* 10711 396
* 506 1
* 17 10673
= 10713 10714
spec 2298 306 2299
spec 10715 396 10716
* 306 5
* 10718 396
* 2845 417
* 1 417
= 10720 10721
spec 10675 5 10676
refl 10719
law 10724
subst 10722 10718 10711 10723 10725
= 1 10720
* 2845 1
* 377 70
= 10728 10729
spec 10700 5 10701
spec 10730 396 10731
subst 10727 10719 10660 10732 10725
subst 10665 10719 10712 10726 10733
subst 10665 10712 10667 10717 10734
subst 10665 10667 7490 10710 10735
refl 10661
law 10737
subst 10664 10660 7490 10736 10738
* 1 306
* 10740 10569
* 504 1
* 5 10673
= 10742 10743
spec 86 1 333
spec 85 306 10745
spec 10744 10569 10746
* 306 1
* 10748 10569
* 2878 10582
* 1 10582
= 10750 10751
spec 10675 1 10676
refl 10749
law 10754
subst 10752 10748 10740 10753 10755
= 1 10750
* 2878 1
* 377 59
= 10758 10759
spec 10700 1 10701
spec 10760 10569 10761
subst 10757 10749 10651 10762 10755
subst 10659 10749 10741 10756 10763
subst 10659 10741 10661 10747 10764
subst 10659 10661 7491 10739 10765
refl 10656
law 10767
subst 10658 10651 7491 10766 10768
+ 1 10653
= 10654 10770
refl 10652
law 10772
subst 10771 10651 7491 10766 10773
subst 10655 10656 9567 10769 10774
+ 10583 1
* 377 10776
+ 10653 10673
= 10777 10778
* 399 8
+ 10696 2005
= 10780 10781
all 10782
spec 74 306 333
spec 10783 10570 10784
spec 10779 10570 10785
subst 10650 10652 9567 10775 10786
refl 10647
law 10788
subst 10649 10642 9567 10787 10789
+ 1 10644
= 10645 10791
= 10616 1
* 306 10567
* 1 10794
* 377 10580
* 5 10796
= 10797 59
= 10796 1
* 306 405
* 5 10800
= 2084 70
= 2083 1
* 117 10670
= 2089 243
refl 10804
law 10806
subst 10805 10670 7479 10677 10807
* 7475 191
* 458 1
* 191 10673
= 10810 10811
spec 3826 306 3827
spec 10812 191 10813
* 306 117
* 10815 191
= 2109 2195
spec 10675 117 10676
refl 10816
law 10819
subst 10817 10815 7475 10818 10820
= 1 2109
* 2108 1
* 377 243
= 10823 10824
spec 10700 117 10701
spec 10825 191 10826
subst 10822 10816 10800 10827 10820
subst 10803 10816 10809 10821 10828
subst 10803 10809 10804 10814 10829
subst 10803 10804 7480 10808 10830
refl 10801
law 10832
subst 10802 10800 7480 10831 10833
* 10711 405
spec 10715 405 10716
* 10718 405
* 2845 477
= 10838 4557
refl 10837
law 10840
subst 10839 10718 10711 10723 10841
= 1 10838
spec 10730 405 10731
subst 10843 10837 10794 10844 10841
subst 10799 10837 10835 10842 10845
subst 10799 10835 10801 10836 10846
subst 10799 10801 7488 10834 10847
refl 10795
law 10849
subst 10798 10794 7488 10848 10850
* 10740 10567
spec 10744 10567 10746
* 10748 10567
* 2878 10580
* 1 10580
= 10855 10856
refl 10854
law 10858
subst 10857 10748 10740 10753 10859
= 1 10855
spec 10760 10567 10761
subst 10861 10854 10613 10862 10859
subst 10793 10854 10852 10860 10863
subst 10793 10852 10795 10853 10864
subst 10793 10795 7489 10851 10865
refl 10643
law 10867
subst 10792 10613 7489 10866 10868
subst 10646 10647 9568 10790 10869
+ 10581 1
* 377 10871
+ 10616 10673
= 10872 10873
spec 10783 10568 10784
spec 10874 10571 10875
subst 10641 10643 9568 10870 10876
refl 10638
law 10878
subst 10640 10633 9568 10877 10879
+ 1 10635
= 10636 10881
refl 10634
law 10883
subst 10882 10613 7489 10866 10884
subst 10637 10638 9569 10880 10885
spec 10874 10572 10875
subst 10632 10634 9569 10886 10887
refl 10629
law 10889
subst 10631 10624 9569 10888 10890
+ 1 10626
= 10627 10892
refl 10625
law 10894
subst 10893 10613 7489 10866 10895
subst 10628 10629 9570 10891 10896
spec 10874 10573 10875
subst 10623 10625 9570 10897 10898
refl 10620
law 10900
subst 10622 10614 9570 10899 10901
+ 1 10617
= 10618 10903
refl 10615
law 10905
subst 10904 10613 7489 10866 10906
subst 10619 10620 9571 10902 10907
spec 10874 10574 10875
subst 10612 10615 9571 10908 10909
refl 10609
law 10911
subst 10611 10604 9571 10910 10912
+ 1 10606
= 10607 10914
= 10596 1
* 306 10565
* 1 10917
* 377 7499
* 5 10919
= 10920 59
= 10919 1
* 306 373
* 5 10923
= 2180 70
= 2179 1
* 117 10815
= 2185 243
refl 10927
law 10929
subst 10928 10815 7475 10818 10930
* 7475 117
spec 10812 117 10813
* 10815 117
= 2193 2944
refl 10934
law 10936
subst 10935 10815 7475 10818 10937
= 1 2193
spec 10825 117 10826
subst 10939 10934 10923 10940 10937
subst 10926 10934 10932 10938 10941
subst 10926 10932 10927 10933 10942
subst 10926 10927 7476 10931 10943
refl 10924
law 10945
subst 10925 10923 7476 10944 10946
* 10711 373
spec 10715 373 10716
* 10718 373
* 2845 396
* 1 396
= 10951 10952
refl 10950
law 10954
subst 10953 10718 10711 10723 10955
= 1 10951
spec 10730 373 10731
subst 10957 10950 10917 10958 10955
subst 10922 10950 10948 10956 10959
subst 10922 10948 10924 10949 10960
subst 10922 10924 7486 10947 10961
refl 10918
law 10963
subst 10921 10917 7486 10962 10964
* 10740 10565
spec 10744 10565 10746
* 10748 10565
* 2878 7499
* 1 7499
= 10969 10970
refl 10968
law 10972
subst 10971 10748 10740 10753 10973
= 1 10969
spec 10760 10565 10761
subst 10975 10968 10593 10976 10973
subst 10916 10968 10966 10974 10977
subst 10916 10966 10918 10967 10978
subst 10916 10918 7487 10965 10979
refl 10605
law 10981
subst 10915 10593 7487 10980 10982
subst 10608 10609 9572 10913 10983
+ 10579 1
* 377 10985
+ 10596 10673
= 10986 10987
spec 10783 10566 10784
spec 10988 10575 10989
subst 10603 10605 9572 10984 10990
refl 10600
law 10992
subst 10602 10594 9572 10991 10993
+ 1 10597
= 10598 10995
refl 10595
law 10997
subst 10996 10593 7487 10980 10998
subst 10599 10600 9573 10994 10999
spec 10988 10576 10989
subst 10592 10595 9573 11000 11001
= 7391 10673
= 7382 1
+ 10568 10570
+ 10568 11005
+ 10566 11006
+ 11007 11007
+ 10581 10583
+ 10581 11009
+ 10579 11010
+ 11011 11011
= 11012 1
+ 11006 11007
+ 10566 11014
+ 11010 11011
+ 10579 11016
= 11017 10985
= 11016 1
+ 10566 10574
+ 10568 11020
+ 10581 10985
+ 10579 10871
= 11022 11023
* 102 521
* 17 11025
+ 11026 8
+ 11026 1
+ 5 11028
= 11027 11029
all 11030
spec 34 10568 333
spec 11031 10566 11032
spec 11024 10574 11033
+ 11005 11007
+ 10568 11035
+ 11009 11011
+ 10581 11037
= 11038 10871
= 11037 1
+ 10566 10573
+ 10568 11041
spec 11024 10573 11033
+ 10570 11007
+ 10568 11044
+ 10583 11011
+ 10581 11046
= 11047 10871
= 11046 1
+ 10570 11006
+ 10566 11050
+ 10583 11010
+ 10579 11052
= 11053 10985
= 11052 1
+ 10570 11005
+ 10568 11056
+ 10583 11009
+ 10581 11058
= 11059 10871
+ 10583 10871
+ 10581 10776
= 11061 11062
* 102 522
* 17 11064
+ 11065 8
+ 11065 1
+ 5 11067
= 11066 11068
all 11069
spec 34 10570 333
spec 11070 10568 11071
spec 11063 10570 11072
refl 11057
law 11074
subst 11060 11056 10572 11073 11075
spec 11063 11005 11072
subst 11055 11057 10573 11076 11077
refl 11051
law 11079
subst 11054 11050 10573 11078 11080
+ 10583 10985
+ 10579 10776
= 11082 11083
spec 11070 10566 11071
spec 11084 11006 11085
subst 11049 11051 11041 11081 11086
refl 11045
law 11088
subst 11048 11044 11041 11087 11089
+ 11009 1
= 11091 11062
+ 11026 5
+ 11093 1
= 11094 11027
all 11095
spec 23 10568 333
spec 11096 10570 11097
spec 11092 11007 11098
subst 11040 11045 11042 11090 11099
subst 11040 11042 11020 11043 11100
refl 11036
law 11102
subst 11039 11035 11020 11101 11103
+ 11010 1
+ 10581 11091
= 11105 11106
spec 11096 11005 11097
spec 11107 11007 11108
subst 11019 11036 11021 11104 11109
subst 11019 11021 10576 11034 11110
refl 11015
law 11112
subst 11018 11014 10576 11111 11113
+ 11011 1
+ 10579 11105
= 11115 11116
* 17 5081
+ 11118 5
+ 11119 1
+ 11118 8
= 11120 11121
all 11122
spec 23 10566 333
spec 11123 11006 11124
spec 11117 11007 11125
subst 11013 11015 10577 11114 11126
+ 11007 7346
+ 11011 7381
= 11129 11115
= 7381 1
* 5 117
+ 11132 4399
+ 5926 2944
* 11133 11134
+ 4324 3955
+ 4399 4076
* 11136 11137
= 11138 1
+ 10566 10568
+ 11140 11005
+ 10579 10581
+ 11142 1
= 11143 11023
spec 11123 10568 11124
spec 11144 11005 11145
* 11132 11134
* 4399 11134
+ 11147 11148
* 4324 11137
* 3955 11137
+ 11150 11151
= 11152 1
+ 11140 11148
+ 11142 11151
= 11155 11143
= 11151 1
* 4399 5926
* 4399 2944
+ 11158 11159
* 3955 4399
* 3955 4076
+ 11161 11162
= 11163 1
+ 10568 11159
+ 10581 11162
= 11166 10871
= 11162 1
* 5 10952
* 5 417
* 17 11170
= 11171 1
* 64 396
* 378 1
* 5 70
= 11174 11175
spec 85 5 10745
spec 11176 396 11177
* 59 396
* 69 417
= 11180 10721
= 70 2891
spec 66 5 333
spec 11182 1 11183
refl 11179
law 11185
subst 11181 59 64 11184 11186
= 1 11180
spec 2298 1 2299
spec 84 396 11189
subst 11188 11179 11169 11190 11186
subst 11172 11179 11173 11187 11191
subst 11172 11173 10570 11178 11192
* 191 2944
* 5 11194
* 217 4076
* 17 11196
= 11197 70
= 11196 1
* 2944 191
* 4076 1
* 5 2091
= 11201 11202
spec 85 191 10745
spec 11203 191 11204
* 243 191
* 3822 217
= 11207 2195
spec 4231 1 4232
refl 11206
law 11210
subst 11208 243 2944 11209 11211
= 1 11207
spec 2104 1 2105
spec 3825 191 11214
subst 11213 11206 11194 11215 11211
subst 11199 11206 11200 11212 11216
subst 11199 11200 10952 11205 11217
refl 11195
law 11219
subst 11198 11194 10952 11218 11220
spec 4403 2944 4404
subst 11168 11195 11169 11221 11222
subst 11168 11169 10570 11193 11223
refl 11165
law 11225
subst 11167 11159 10570 11224 11226
+ 1 11162
= 11163 11228
= 11161 1
* 1 405
* 5 11231
* 5 477
* 17 11233
= 11234 1
* 64 405
spec 11176 405 11177
* 59 405
* 69 477
= 11239 4557
refl 11238
law 11241
subst 11240 59 64 11184 11242
= 1 11239
spec 84 405 11189
subst 11244 11238 11232 11245 11242
subst 11235 11238 11236 11243 11246
subst 11235 11236 10568 11237 11247
* 191 5926
* 5 11249
* 217 4399
* 17 11251
= 11252 70
= 11251 1
* 1 406
* 5 2549
= 11256 59
refl 11255
law 11258
subst 11257 406 405 4233 11259
* 2944 117
spec 11203 117 11204
* 243 117
* 3822 191
= 11264 2944
refl 11263
law 11266
subst 11265 243 2944 11209 11267
= 1 11264
spec 3825 117 11214
subst 11269 11263 11249 11270 11267
subst 11254 11263 11261 11268 11271
subst 11254 11261 11255 11262 11272
subst 11254 11255 11231 11260 11273
refl 11250
law 11275
subst 11253 11249 11231 11274 11276
spec 4403 5926 4404
subst 11230 11250 11232 11277 11278
subst 11230 11232 10568 11248 11279
refl 11160
law 11281
subst 11229 11158 10568 11280 11282
subst 11164 11165 11005 11227 11283
+ 4399 1
* 3955 11285
+ 11161 4401
= 11286 11287
* 3957 8
* 3957 5
+ 11290 3958
= 11289 11291
all 11292
spec 74 4399 333
spec 11293 5926 11294
spec 11288 2944 11295
subst 11157 11160 11005 11284 11296
refl 11154
law 11298
subst 11156 11148 11005 11297 11299
+ 1 11151
= 11152 11301
= 11150 1
* 11132 5926
* 11132 2944
+ 11304 11305
* 4324 4399
* 4324 4076
+ 11307 11308
= 11309 1
+ 10566 11305
+ 10579 11308
= 11312 10985
= 11308 1
* 117 2944
* 5 11315
* 191 4076
* 17 11317
= 11318 70
= 11317 1
* 5926 191
* 4399 1
* 5 243
= 11322 11323
spec 85 117 10745
spec 11324 191 11325
* 237 191
* 236 217
= 11328 2195
spec 2945 1 2946
refl 11327
law 11331
subst 11329 237 5926 11330 11332
= 1 11328
spec 3826 1 3827
spec 1873 191 11335
subst 11334 11327 11315 11336 11332
subst 11320 11327 11321 11333 11337
subst 11320 11321 11231 11326 11338
refl 11316
law 11340
subst 11319 11315 11231 11339 11341
* 4324 1
* 17 243
= 11343 11344
spec 2298 117 2299
spec 11345 2944 11346
subst 11314 11316 11232 11342 11347
subst 11314 11232 10568 11248 11348
refl 11311
law 11350
subst 11313 11305 10568 11349 11351
+ 1 11308
= 11309 11353
= 11307 1
* 1 373
* 5 11356
* 17 10569
= 11358 1
* 64 373
spec 11176 373 11177
* 59 373
* 69 396
= 11363 10952
refl 11362
law 11365
subst 11364 59 64 11184 11366
= 1 11363
spec 84 373 11189
subst 11368 11362 11357 11369 11366
subst 11359 11362 11360 11367 11370
subst 11359 11360 10566 11361 11371
* 117 5926
* 5 11373
* 191 4399
* 17 11375
= 11376 70
= 11375 1
* 5926 117
spec 11324 117 11325
* 237 117
* 236 191
= 11382 2944
refl 11381
law 11384
subst 11383 237 5926 11330 11385
= 1 11382
spec 1873 117 11335
subst 11387 11381 11373 11388 11385
subst 11378 11381 11379 11386 11389
subst 11378 11379 11356 11380 11390
refl 11374
law 11392
subst 11377 11373 11356 11391 11393
spec 11345 5926 11346
subst 11355 11374 11357 11394 11395
subst 11355 11357 10566 11372 11396
refl 11306
law 11398
subst 11354 11304 10566 11397 11399
subst 11310 11311 11140 11352 11400
* 4324 11285
+ 11307 11343
= 11402 11403
* 3851 8
* 3851 5
+ 11406 4326
= 11405 11407
all 11408
spec 74 11132 333
spec 11409 5926 11410
spec 11404 2944 11411
subst 11303 11306 11140 11401 11412
refl 11149
law 11414
subst 11302 11147 11140 11413 11415
subst 11153 11154 11141 11300 11416
* 11136 1
+ 11343 4401
= 11418 11419
+ 3851 5
* 11421 1
+ 4326 59
= 11422 11423
all 11424
spec 80 11132 333
spec 11425 4399 11426
spec 11420 11134 11427
subst 11139 11149 11141 11417 11428
subst 11139 11141 11007 11146 11429
* 11133 7341
* 11136 7376
= 11432 11418
= 7376 1
+ 0 11134
spec 3 11134 333
+ 0 7340
+ 0 7375
= 11438 2
= 7375 1
+ 117 191
* 11441 1
* 2525 5
= 11443 1
+ 237 243
+ 236 3822
= 11446 1
+ 5926 243
+ 4399 3822
= 11449 11285
refl 11448
law 11451
subst 11450 243 2944 11209 11452
+ 1 3822
= 11446 11454
refl 11445
law 11456
subst 11455 237 5926 11330 11457
subst 11447 11448 11134 11453 11458
* 2525 1
+ 243 2091
= 11460 11461
+ 217 5
* 11463 1
+ 2091 59
= 11464 11465
all 11466
spec 80 117 333
spec 11467 191 11468
spec 11462 1 11469
subst 11444 11445 11134 11459 11470
= 7375 64
+ 1 217
= 2560 11473
spec 15 191 333
spec 11474 117 11475
refl 7340
law 11477
subst 11472 297 11441 11476 11478
subst 11440 11442 11134 11471 11479
refl 11437
law 11481
subst 11439 7340 11134 11480 11482
+ 1 7375
= 7376 11484
spec 49 5 333
refl 7341
law 11487
subst 11485 7339 0 11486 11488
subst 11434 11437 11435 11483 11489
subst 11434 11435 11134 11436 11490
refl 11431
law 11492
subst 11433 7341 11134 11491 11493
* 1 7376
= 7381 11495
= 7373 1
+ 11133 0
add0 11133
law 11499
+ 11133 48
+ 11136 7339
+ 11136 1
= 11502 11503
spec 49 1 333
refl 11501
law 11506
subst 11504 48 0 11505 11507
+ 1 7339
= 7373 11509
= 7372 1
* 11441 5
* 2525 17
= 11513 1
+ 242 236
+ 4331 256
= 11516 1
+ 11132 236
+ 4324 256
+ 4324 1
= 11519 11520
refl 11518
law 11522
subst 11521 236 4399 4409 11523
+ 1 256
= 11516 11525
spec 2945 5 2946
refl 11515
law 11528
subst 11526 242 11132 11527 11529
subst 11517 11518 11133 11524 11530
spec 11462 5 11469
subst 11514 11515 11133 11531 11532
= 7372 2891
refl 7336
law 11535
subst 11534 297 11441 11476 11536
subst 11511 11512 11133 11533 11537
refl 7337
law 11539
subst 11510 7336 11133 11538 11540
subst 11497 11501 11498 11508 11541
subst 11497 11498 11133 11500 11542
refl 7346
law 11544
subst 11496 7337 11133 11543 11545
subst 11131 11431 11135 11494 11546
subst 11131 11135 11007 11430 11547
refl 11128
law 11549
subst 11130 7346 11007 11548 11550
+ 1 7381
= 7382 11552
= 7380 1
* 11134 11133
* 11137 11136
= 11556 1
* 5926 11133
* 2944 11133
+ 11558 11559
* 4399 11136
* 4076 11136
+ 11561 11562
= 11563 1
+ 11140 11559
+ 11142 11562
= 11566 11143
= 11562 1
* 2944 11132
* 2944 4399
+ 11569 11570
* 4076 4324
* 4076 3955
+ 11572 11573
= 11574 1
+ 10568 11570
+ 10581 11573
= 11577 10871
= 11573 1
* 1 11375
* 217 3955
* 5 11581
= 11582 59
= 11581 1
* 4399 191
spec 4403 191 4404
* 256 217
= 11587 2195
refl 11382
law 11589
subst 11588 236 4399 4409 11590
= 1 11587
spec 4416 191 4417
subst 11592 11382 11375 11593 11590
subst 11584 11382 11585 11591 11594
subst 11584 11585 10569 11586 11595
refl 11580
law 11597
subst 11583 11375 10569 11596 11598
spec 11203 4399 11204
subst 11579 11580 10570 11599 11600
refl 11576
law 11602
subst 11578 11570 10570 11601 11603
+ 1 11573
= 11574 11605
= 11572 1
* 191 11132
* 1 11608
* 217 4324
* 5 11610
= 11611 59
= 11610 1
* 5 406
* 17 2549
= 11615 70
refl 11614
law 11617
subst 11616 406 405 4233 11618
* 4399 117
spec 4403 117 4404
* 236 117
* 256 191
= 11623 2944
refl 11622
law 11625
subst 11624 236 4399 4409 11626
= 1 11623
spec 4416 117 4417
subst 11628 11622 11608 11629 11626
subst 11613 11622 11620 11627 11630
subst 11613 11620 11614 11621 11631
subst 11613 11614 10567 11619 11632
refl 11609
law 11634
subst 11612 11608 10567 11633 11635
spec 11203 11132 11204
subst 11607 11609 10568 11636 11637
refl 11571
law 11639
subst 11606 11569 10568 11638 11640
subst 11575 11576 11005 11604 11641
* 4076 11520
+ 11572 11201
= 11643 11644
* 4078 8
* 4078 5
+ 11647 4079
= 11646 11648
all 11649
spec 74 2944 333
spec 11650 11132 11651
spec 11645 4399 11652
subst 11568 11571 11005 11642 11653
refl 11565
law 11655
subst 11567 11559 11005 11654 11656
+ 1 11562
= 11563 11658
= 11561 1
* 5926 11132
* 5926 4399
+ 11661 11662
* 4399 4324
* 4399 3955
+ 11664 11665
= 11666 1
+ 10566 11662
+ 10579 11665
= 11669 10985
= 11665 1
* 117 4399
* 1 11672
* 191 3955
* 5 11674
= 11675 59
= 11674 1
* 11132 191
spec 11345 191 11346
* 242 191
* 4331 217
= 11681 2195
refl 11680
law 11683
subst 11682 242 11132 11527 11684
= 1 11681
* 4331 1
* 191 70
= 11687 11688
spec 3826 5 3827
spec 11689 191 11690
subst 11686 11680 11672 11691 11684
subst 11677 11680 11678 11685 11692
subst 11677 11678 10567 11679 11693
refl 11673
law 11695
subst 11676 11672 10567 11694 11696
spec 11324 4399 11325
subst 11671 11673 10568 11697 11698
refl 11668
law 11700
subst 11670 11662 10568 11699 11701
+ 1 11665
= 11666 11703
= 11664 1
* 117 11132
* 1 11706
* 191 4324
* 5 11708
= 11709 59
= 11708 1
* 11132 117
spec 11345 117 11346
* 242 117
* 4331 191
= 11715 2944
refl 11714
law 11717
subst 11716 242 11132 11527 11718
= 1 11715
spec 11689 117 11690
subst 11720 11714 11706 11721 11718
subst 11711 11714 11712 11719 11722
subst 11711 11712 10565 11713 11723
refl 11707
law 11725
subst 11710 11706 10565 11724 11726
spec 11324 11132 11325
subst 11705 11707 10566 11727 11728
refl 11663
law 11730
subst 11704 11661 10566 11729 11731
subst 11667 11668 11140 11702 11732
* 4399 11520
+ 11664 11322
= 11734 11735
* 3955 8
* 3955 5
+ 11738 4401
= 11737 11739
all 11740
spec 74 5926 333
spec 11741 11132 11742
spec 11736 4399 11743
subst 11660 11663 11140 11733 11744
refl 11560
law 11746
subst 11659 11558 11140 11745 11747
subst 11564 11565 11141 11657 11748
* 11137 1
+ 11322 11201
= 11750 11751
+ 3955 5
* 11753 1
+ 4401 59
= 11754 11755
all 11756
spec 80 5926 333
spec 11757 2944 11758
spec 11752 11133 11759
subst 11557 11560 11141 11749 11760
subst 11557 11141 11007 11146 11761
* 11134 7337
* 11137 7373
= 11764 11750
refl 11763
law 11766
subst 11765 7337 11133 11543 11767
* 1 7373
= 7380 11769
refl 7345
law 11771
subst 11770 7341 11134 11491 11772
subst 11554 11763 11555 11768 11773
subst 11554 11555 11007 11762 11774
refl 7347
law 11776
subst 11553 7345 11007 11775 11777
subst 11004 11128 11008 11551 11778
subst 11004 11008 10577 11127 11779
refl 7348
law 11781
subst 11003 7347 10577 11780 11782
subst 10564 10578 9573 11002 11783
refl 10561
law 11785
subst 10563 7348 9573 11784 11786
+ 1 7391
= 7392 11788
= 7390 1
* 1 11356
* 1 11231
* 1 10952
* 5 10565
* 5 10567
* 5 10569
+ 11795 11796
+ 11795 11797
+ 11794 11798
+ 11793 11799
+ 11792 11800
+ 11792 11801
+ 11791 11802
* 0 11803
spec 49 11803 333
= 7390 48
= 7378 1
+ 11792 11793
+ 11792 11808
+ 11791 11809
+ 11799 11810
* 17 10580
* 17 10582
+ 11812 11813
+ 11812 11814
+ 7500 11815
* 5 11233
* 5 11170
+ 11817 11818
+ 11817 11819
+ 11796 11820
+ 11816 11821
= 11822 1
+ 11793 11798
+ 11792 11824
+ 11792 11825
+ 11791 11826
+ 11794 11827
+ 11818 11815
+ 11817 11829
+ 11817 11830
+ 11796 11831
+ 7500 11832
= 11833 1
+ 11794 11826
+ 11791 11835
+ 7500 11831
+ 11796 11837
+ 11796 1
= 11838 11839
= 11837 1
+ 11794 11825
+ 11792 11842
+ 7500 11830
+ 11817 11844
+ 11817 1
= 11845 11846
= 11844 1
+ 11794 11824
+ 11792 11849
+ 7500 11829
+ 11817 11851
= 11852 11846
+ 11818 1
+ 7500 11854
+ 7500 1
+ 11818 11856
= 11855 11857
+ 5082 8
+ 5 8171
= 11859 11860
all 11861
spec 34 11794 333
spec 11862 11793 11863
spec 11858 11798 11864
refl 11850
law 11866
subst 11853 11849 11800 11865 11867
+ 7500 11846
+ 11817 11856
= 11869 11870
spec 11862 11792 11863
spec 11871 11824 11872
subst 11848 11850 11801 11868 11873
refl 11843
law 11875
subst 11847 11842 11801 11874 11876
spec 11871 11825 11872
subst 11841 11843 11802 11877 11878
refl 11836
law 11880
subst 11840 11835 11802 11879 11881
+ 7500 11839
+ 11796 11856
= 11883 11884
spec 11862 11791 11863
spec 11885 11826 11886
subst 11834 11836 11803 11882 11887
+ 11798 11810
+ 11794 11889
+ 11815 11821
+ 7500 11891
= 11892 11856
= 11891 1
+ 11793 11797
+ 11792 11895
+ 11792 11896
+ 11791 11897
+ 11795 11898
+ 11818 11814
+ 11817 11900
+ 11817 11901
+ 11796 11902
+ 11812 11903
= 11904 1
+ 11795 11897
+ 11791 11906
+ 11812 11902
+ 11796 11908
= 11909 11839
= 11908 1
+ 11795 11896
+ 11792 11912
+ 11812 11901
+ 11817 11914
= 11915 11846
= 11914 1
+ 11795 11895
+ 11792 11918
+ 11812 11900
+ 11817 11920
= 11921 11846
+ 11812 11854
+ 11812 1
+ 11818 11924
= 11923 11925
* 102 11025
+ 11927 8
+ 11927 1
+ 5 11929
= 11928 11930
all 11931
spec 34 11795 333
spec 11932 11793 11933
spec 11926 11797 11934
refl 11919
law 11936
subst 11922 11918 11824 11935 11937
+ 11812 11846
+ 11817 11924
= 11939 11940
spec 11932 11792 11933
spec 11941 11895 11942
subst 11917 11919 11825 11938 11943
refl 11913
law 11945
subst 11916 11912 11825 11944 11946
spec 11941 11896 11942
subst 11911 11913 11826 11947 11948
refl 11907
law 11950
subst 11910 11906 11826 11949 11951
+ 11812 11839
+ 11796 11924
= 11953 11954
spec 11932 11791 11933
spec 11955 11897 11956
subst 11905 11907 11827 11952 11957
+ 11797 11810
+ 11795 11959
+ 11814 11821
+ 11812 11961
= 11962 11924
= 11961 1
+ 11793 11796
+ 11792 11965
+ 11792 11966
+ 11791 11967
+ 11795 11968
+ 11818 11813
+ 11817 11970
+ 11817 11971
+ 11796 11972
+ 11812 11973
= 11974 1
+ 11795 11967
+ 11791 11976
+ 11812 11972
+ 11796 11978
= 11979 11839
= 11978 1
+ 11795 11966
+ 11792 11982
+ 11812 11971
+ 11817 11984
= 11985 11846
= 11984 1
+ 11795 11965
+ 11792 11988
+ 11812 11970
+ 11817 11990
= 11991 11846
spec 11926 11796 11934
refl 11989
law 11994
subst 11992 11988 11895 11993 11995
spec 11941 11965 11942
subst 11987 11989 11896 11996 11997
refl 11983
law 11999
subst 11986 11982 11896 11998 12000
spec 11941 11966 11942
subst 11981 11983 11897 12001 12002
refl 11977
law 12004
subst 11980 11976 11897 12003 12005
spec 11955 11967 11956
subst 11975 11977 11898 12006 12007
+ 11796 11810
+ 11795 12009
+ 11813 11821
+ 11812 12011
= 12012 11924
= 12011 1
+ 11796 11809
+ 11791 12015
+ 11813 11820
+ 11796 12017
= 12018 11839
= 12017 1
+ 11796 11808
+ 11792 12021
+ 11813 11819
+ 11817 12023
= 12024 11846
= 12023 1
+ 11796 11793
+ 11792 12027
+ 11813 11818
+ 11817 12029
= 12030 11846
+ 11813 1
+ 1 11813
= 12032 12033
spec 15 11796 333
spec 12034 11793 12035
refl 12028
law 12037
subst 12031 12027 11965 12036 12038
+ 11813 11846
+ 11817 12032
= 12040 12041
* 102 11064
+ 12043 8
+ 12043 1
+ 5 12045
= 12044 12046
all 12047
spec 34 11796 333
spec 12048 11792 12049
spec 12042 11793 12050
subst 12026 12028 11966 12039 12051
refl 12022
law 12053
subst 12025 12021 11966 12052 12054
spec 12042 11808 12050
subst 12020 12022 11967 12055 12056
refl 12016
law 12058
subst 12019 12015 11967 12057 12059
+ 11813 11839
+ 11796 12032
= 12061 12062
spec 12048 11791 12049
spec 12063 11809 12064
subst 12014 12016 11968 12060 12065
refl 12010
law 12067
subst 12013 12009 11968 12066 12068
+ 11814 1
+ 11812 12032
= 12070 12071
+ 11927 5
+ 12073 1
= 12074 11928
all 12075
spec 23 11795 333
spec 12076 11796 12077
spec 12072 11810 12078
subst 11964 12010 11969 12069 12079
subst 11964 11969 11898 12008 12080
refl 11960
law 12082
subst 11963 11959 11898 12081 12083
+ 11815 1
+ 11812 12070
= 12085 12086
spec 12076 11797 12077
spec 12087 11810 12088
subst 11894 11960 11899 12084 12089
subst 11894 11899 11827 11958 12090
refl 11890
law 12092
subst 11893 11889 11827 12091 12093
+ 11816 1
+ 7500 12085
= 12095 12096
+ 5082 5
+ 12098 1
= 12099 11859
all 12100
spec 23 11794 333
spec 12101 11798 12102
spec 12097 11810 12103
subst 11823 11890 11828 12094 12104
subst 11823 11828 11803 11888 12105
+ 11799 7342
+ 11816 7377
= 12108 12095
= 7377 1
* 11134 11134
* 11137 11137
= 12112 1
+ 11791 11792
+ 12114 11808
+ 11796 11817
+ 12116 1
+ 11796 11846
= 12117 12118
+ 11813 5
+ 12120 1
+ 11813 8
= 12121 12122
all 12123
spec 23 11791 333
spec 12124 11792 12125
spec 12119 11808 12126
* 5926 11134
* 2944 11134
+ 12128 12129
* 4399 11137
* 4076 11137
+ 12131 12132
= 12133 1
+ 12114 12129
+ 12116 12132
= 12136 12117
= 12132 1
* 2944 5926
* 2944 2944
+ 12139 12140
* 4076 4399
* 4076 4076
+ 12142 12143
= 12144 1
+ 11792 12140
+ 11817 12143
= 12147 11846
= 12143 1
* 1 11194
* 5 11196
= 12151 59
refl 12150
law 12153
subst 12152 11194 10952 11218 12154
spec 11203 2944 11204
subst 12149 12150 11793 12155 12156
refl 12146
law 12158
subst 12148 12140 11793 12157 12159
+ 1 12143
= 12144 12161
= 12142 1
* 1 11249
* 5 11251
= 12165 59
refl 12164
law 12167
subst 12166 11249 11231 11274 12168
spec 11203 5926 11204
subst 12163 12164 11792 12169 12170
refl 12141
law 12172
subst 12162 12139 11792 12171 12173
subst 12145 12146 11808 12160 12174
* 4076 11285
+ 12142 11201
= 12176 12177
spec 11650 5926 11651
spec 12178 2944 12179
subst 12138 12141 11808 12175 12180
refl 12135
law 12182
subst 12137 12129 11808 12181 12183
+ 1 12132
= 12133 12185
= 12131 1
* 5926 5926
* 5926 2944
+ 12188 12189
* 4399 4399
* 4399 4076
+ 12191 12192
= 12193 1
+ 11791 12189
+ 11796 12192
= 12196 11839
= 12192 1
* 1 11315
* 5 11317
= 12200 59
refl 12199
law 12202
subst 12201 11315 11231 11339 12203
spec 11324 2944 11325
subst 12198 12199 11792 12204 12205
refl 12195
law 12207
subst 12197 12189 11792 12206 12208
+ 1 12192
= 12193 12210
= 12191 1
* 1 11373
* 5 11375
= 12214 59
refl 12213
law 12216
subst 12215 11373 11356 11391 12217
spec 11324 5926 11325
subst 12212 12213 11791 12218 12219
refl 12190
law 12221
subst 12211 12188 11791 12220 12222
subst 12194 12195 12114 12209 12223
* 4399 11285
+ 12191 11322
= 12225 12226
spec 11741 5926 11742
spec 12227 2944 12228
subst 12187 12190 12114 12224 12229
refl 12130
law 12231
subst 12186 12128 12114 12230 12232
subst 12134 12135 12115 12184 12233
spec 11752 11134 11759
subst 12113 12130 12115 12234 12235
subst 12113 12115 11810 12127 12236
* 11134 7341
* 11137 7376
= 12239 11750
refl 12238
law 12241
subst 12240 7341 11134 11491 12242
= 7377 11495
refl 7342
law 12245
subst 12244 7341 11134 11491 12246
subst 12110 12238 12111 12243 12247
subst 12110 12111 11810 12237 12248
refl 12107
law 12250
subst 12109 7342 11810 12249 12251
+ 1 7377
= 7378 12253
= 7374 1
* 11133 11133
* 11136 11136
= 12257 1
+ 11794 11795
+ 12259 11797
+ 7500 11812
+ 12261 1
+ 7500 11924
= 12262 12263
spec 12101 11795 12102
spec 12264 11797 12265
* 11132 11133
* 4399 11133
+ 12267 12268
* 4324 11136
* 3955 11136
+ 12270 12271
= 12272 1
+ 12259 12268
+ 12261 12271
= 12275 12262
= 12271 1
* 4399 11132
+ 12278 12191
* 3955 4324
* 3955 3955
+ 12280 12281
= 12282 1
+ 11795 12191
+ 11812 12281
= 12285 11924
= 12281 1
* 17 11581
= 12288 70
refl 12214
law 12290
subst 12289 11375 10569 11596 12291
spec 4403 4399 4404
subst 12287 12214 11796 12292 12293
refl 12284
law 12295
subst 12286 12191 11796 12294 12296
+ 1 12281
= 12282 12298
= 12280 1
* 5 11608
* 17 11610
= 12302 70
refl 12301
law 12304
subst 12303 11608 10567 11633 12305
spec 4403 11132 4404
subst 12300 12301 11795 12306 12307
refl 12279
law 12309
subst 12299 12278 11795 12308 12310
subst 12283 12284 11797 12297 12311
* 3955 11520
+ 12280 4401
= 12313 12314
spec 11293 11132 11294
spec 12315 4399 12316
subst 12277 12279 11797 12312 12317
refl 12274
law 12319
subst 12276 12268 11797 12318 12320
+ 1 12271
= 12272 12322
= 12270 1
* 11132 11132
* 11132 4399
+ 12325 12326
* 4324 4324
* 4324 3955
+ 12328 12329
= 12330 1
+ 11794 12326
+ 7500 12329
= 12333 11856
= 12329 1
* 5 11672
* 17 11674
= 12337 70
refl 12336
law 12339
subst 12338 11672 10567 11694 12340
spec 11345 4399 11346
subst 12335 12336 11795 12341 12342
refl 12332
law 12344
subst 12334 12326 11795 12343 12345
+ 1 12329
= 12330 12347
= 12328 1
* 5 11706
* 17 11708
= 12351 70
refl 12350
law 12353
subst 12352 11706 10565 11724 12354
spec 11345 11132 11346
subst 12349 12350 11794 12355 12356
refl 12327
law 12358
subst 12348 12325 11794 12357 12359
subst 12331 12332 12259 12346 12360
* 4324 11520
+ 12328 11343
= 12362 12363
spec 11409 11132 11410
spec 12364 4399 12365
subst 12324 12327 12259 12361 12366
refl 12269
law 12368
subst 12323 12267 12259 12367 12369
subst 12273 12274 12260 12321 12370
spec 11420 11133 11427
subst 12258 12269 12260 12371 12372
subst 12258 12260 11799 12266 12373
* 11133 7337
* 11136 7373
= 12376 11418
refl 12375
law 12378
subst 12377 7337 11133 11543 12379
= 7374 11769
refl 7338
law 12382
subst 12381 7337 11133 11543 12383
subst 12255 12375 12256 12380 12384
subst 12255 12256 11799 12374 12385
refl 7343
law 12387
subst 12254 7338 11799 12386 12388
subst 11807 12107 11811 12252 12389
subst 11807 11811 11803 12106 12390
refl 7344
law 12392
subst 11806 7343 11803 12391 12393
subst 11790 11804 0 11805 12394
refl 7349
law 12396
subst 11789 7344 0 12395 12397
subst 10558 10561 10559 11787 12398
subst 10558 10559 9573 10560 12399
refl 10555
law 12401
subst 10557 7349 9573 12400 12402
+ 1 7392
= 7393 12404
= 7389 1
+ 7498 7500
+ 7498 12407
+ 7496 12408
+ 7509 12409
+ 5088 6698
= 12411 1
+ 7500 7508
+ 7498 12413
+ 7498 12414
+ 7496 12415
+ 7505 12416
+ 5078 5161
+ 5083 12418
= 12419 1
+ 7505 12415
+ 7496 12421
+ 5078 5319
= 12423 8156
= 5319 1
+ 7505 12414
+ 7498 12426
= 5326 8163
= 5325 1
+ 7505 12413
+ 7498 12430
= 5333 8163
+ 5083 8171
+ 5082 10087
= 12433 12434
spec 10093 7500 10094
spec 12435 7508 12436
refl 12431
law 12438
subst 12432 12430 7555 12437 12439
+ 5083 8163
+ 5080 10087
= 12441 12442
spec 10093 7498 10094
spec 12443 12413 12444
subst 12429 12431 7556 12440 12445
refl 12427
law 12447
subst 12428 12426 7556 12446 12448
spec 12443 12414 12444
subst 12425 12427 7557 12449 12450
refl 12422
law 12452
subst 12424 12421 7557 12451 12453
+ 5083 8156
+ 5078 10087
= 12455 12456
spec 10093 7496 10094
spec 12457 12415 12458
subst 12420 12422 7558 12454 12459
+ 7508 12409
+ 7505 12461
+ 5087 6698
+ 5083 12463
= 12464 10087
= 12463 1
+ 7500 7507
+ 7498 12467
+ 7498 12468
+ 7496 12469
+ 7506 12470
+ 5080 5458
+ 5078 12472
+ 5084 12473
= 12474 1
+ 7506 12469
+ 7496 12476
+ 5084 12472
+ 5078 12478
= 12479 8156
= 12478 1
+ 7506 12468
+ 7498 12482
+ 5080 5571
= 12484 8163
= 5571 1
+ 7506 12467
+ 7498 12487
= 5578 8163
+ 5084 8171
+ 5082 10207
= 12490 12491
spec 10213 7500 10214
spec 12492 7507 12493
refl 12488
law 12495
subst 12489 12487 12413 12494 12496
+ 5084 8163
+ 5080 10207
= 12498 12499
spec 10213 7498 10214
spec 12500 12467 12501
subst 12486 12488 12414 12497 12502
refl 12483
law 12504
subst 12485 12482 12414 12503 12505
spec 12500 12468 12501
subst 12481 12483 12415 12506 12507
refl 12477
law 12509
subst 12480 12476 12415 12508 12510
+ 5084 8156
+ 5078 10207
= 12512 12513
spec 10213 7496 10214
spec 12514 12469 12515
subst 12475 12477 12416 12511 12516
+ 7507 12409
+ 7506 12518
+ 5086 6698
+ 5084 12520
= 12521 10207
= 12520 1
+ 7500 5078
+ 7498 12524
+ 7498 12525
+ 7496 12526
+ 7506 12527
+ 5080 5682
+ 5080 12529
+ 5078 12530
+ 5084 12531
= 12532 1
+ 7506 12526
+ 7496 12534
+ 5084 12530
+ 5078 12536
= 12537 8156
= 12536 1
+ 7506 12525
+ 7498 12540
+ 5084 12529
+ 5080 12542
= 12543 8163
= 12542 1
+ 7506 12524
+ 7498 12546
+ 5080 5733
= 12548 8163
spec 12492 5078 12493
refl 12547
law 12551
subst 12549 12546 12467 12550 12552
spec 12500 12524 12501
subst 12545 12547 12468 12553 12554
refl 12541
law 12556
subst 12544 12540 12468 12555 12557
spec 12500 12525 12501
subst 12539 12541 12469 12558 12559
refl 12535
law 12561
subst 12538 12534 12469 12560 12562
spec 12514 12526 12515
subst 12533 12535 12470 12563 12564
+ 5078 12409
+ 7506 12566
+ 5085 6698
+ 5084 12568
= 12569 10207
= 12568 1
+ 5078 12408
+ 7496 12572
+ 5085 6697
+ 5078 12574
= 12575 8156
= 12574 1
+ 5078 12407
+ 7498 12578
+ 5085 6696
+ 5080 12580
= 12581 8163
= 12580 1
+ 5078 7500
+ 7498 12584
+ 5085 5082
+ 5080 12586
= 12587 8163
spec 10410 7500 10411
refl 12585
law 12590
subst 12588 12584 12524 12589 12591
+ 5085 8163
+ 5080 5243
= 12593 12594
spec 5250 7498 5251
spec 12595 7500 12596
subst 12583 12585 12525 12592 12597
refl 12579
law 12599
subst 12582 12578 12525 12598 12600
spec 12595 12407 12596
subst 12577 12579 12526 12601 12602
refl 12573
law 12604
subst 12576 12572 12526 12603 12605
+ 5085 8156
+ 5078 5243
= 12607 12608
spec 5250 7496 5251
spec 12609 12408 12610
subst 12571 12573 12527 12606 12611
refl 12567
law 12613
subst 12570 12566 12527 12612 12614
spec 10465 12409 10471
subst 12523 12567 12528 12615 12616
subst 12523 12528 12470 12565 12617
refl 12519
law 12619
subst 12522 12518 12470 12618 12620
spec 10480 12409 10481
subst 12466 12519 12471 12621 12622
subst 12466 12471 12416 12517 12623
refl 12462
law 12625
subst 12465 12461 12416 12624 12626
spec 10490 12409 10496
subst 12412 12462 12417 12627 12628
subst 12412 12417 7558 12460 12629
+ 7509 7334
+ 5088 7388
= 12632 10488
= 7388 1
* 17 117
+ 12635 4324
* 12636 12636
+ 4249 3851
* 12638 12638
= 12639 1
+ 7496 7498
+ 12641 12407
+ 5078 5080
+ 12643 1
+ 5078 8163
= 12644 12645
spec 10549 7498 10550
spec 12646 12407 12647
* 12635 12636
* 4324 12636
+ 12649 12650
* 4249 12638
* 3851 12638
+ 12652 12653
= 12654 1
+ 12641 12650
+ 12643 12653
= 12657 12644
= 12653 1
* 4324 12635
+ 12660 12328
* 3851 4249
+ 12662 5895
= 12663 1
+ 7498 12328
+ 5080 5895
= 12666 8163
= 5895 1
= 5874 239
= 5873 1
* 4324 191
spec 4328 191 4329
= 5881 2195
refl 11715
law 12674
subst 12673 4331 4324 4335 12675
= 1 5881
spec 4342 191 4343
subst 12677 11715 11708 12678 12675
subst 12670 11715 12671 12676 12679
subst 12670 12671 7499 12672 12680
refl 12351
law 12682
subst 12669 11708 7499 12681 12683
spec 4328 4324 4329
subst 12668 12351 7500 12684 12685
refl 12665
law 12687
subst 12667 12328 7500 12686 12688
+ 1 5895
= 12663 12690
= 12662 1
* 191 12635
* 17 12693
* 217 4249
* 102 12695
= 12696 239
= 12695 1
* 17 406
* 102 2549
= 12700 239
refl 12699
law 12702
subst 12701 406 405 4233 12703
* 4324 117
spec 4328 117 4329
* 4331 117
* 259 191
= 12708 2944
refl 12707
law 12710
subst 12709 4331 4324 4335 12711
= 1 12708
spec 4342 117 4343
subst 12713 12707 12693 12714 12711
subst 12698 12707 12705 12712 12715
subst 12698 12705 12699 12706 12716
subst 12698 12699 7497 12704 12717
refl 12694
law 12719
subst 12697 12693 7497 12718 12720
spec 4328 12635 4329
subst 12692 12694 7498 12721 12722
refl 12661
law 12724
subst 12691 12660 7498 12723 12725
subst 12664 12665 12407 12689 12726
+ 4249 1
* 3851 12728
+ 12662 4326
= 12729 12730
* 3853 8
* 3853 5
+ 12733 3854
= 12732 12734
all 12735
spec 74 4324 333
spec 12736 12635 12737
spec 12731 4324 12738
subst 12659 12661 12407 12727 12739
refl 12656
law 12741
subst 12658 12650 12407 12740 12742
+ 1 12653
= 12654 12744
= 12652 1
* 12635 12635
* 12635 4324
+ 12747 12748
+ 6369 6137
= 12750 1
+ 7496 12748
+ 5078 6137
= 12753 8156
= 6137 1
* 117 4324
* 17 12756
= 6116 239
= 6115 1
* 12635 191
* 4249 1
* 102 243
= 12761 12762
spec 2057 117 2058
spec 12763 191 12764
* 123 191
= 6123 2195
spec 2945 17 2946
refl 12766
law 12769
subst 12767 123 12635 12768 12770
= 1 6123
* 4256 1
* 191 239
= 12773 12774
spec 3826 17 3827
spec 12775 191 12776
subst 12772 12766 12756 12777 12770
subst 12759 12766 12760 12771 12778
subst 12759 12760 7497 12765 12779
refl 12757
law 12781
subst 12758 12756 7497 12780 12782
spec 12763 4324 12764
subst 12755 12757 7498 12783 12784
refl 12752
law 12786
subst 12754 12748 7498 12785 12787
+ 1 6137
= 12750 12789
= 6369 1
* 117 12635
* 17 12792
= 6351 239
= 6350 1
* 12635 117
spec 12763 117 12764
* 123 117
= 6356 2944
refl 12798
law 12800
subst 12799 123 12635 12768 12801
= 1 6356
spec 12775 117 12776
subst 12803 12798 12792 12804 12801
subst 12795 12798 12796 12802 12805
subst 12795 12796 7495 12797 12806
refl 12793
law 12808
subst 12794 12792 7495 12807 12809
spec 12763 12635 12764
subst 12791 12793 7496 12810 12811
refl 12749
law 12813
subst 12790 12747 7496 12812 12814
subst 12751 12752 12641 12788 12815
* 4249 12728
+ 6369 12761
= 12817 12818
* 3805 8
* 3805 5
+ 12821 4251
= 12820 12822
all 12823
spec 74 12635 333
spec 12824 12635 12825
spec 12819 4324 12826
subst 12746 12749 12641 12816 12827
refl 12651
law 12829
subst 12745 12649 12641 12828 12830
subst 12655 12656 12642 12743 12831
* 12638 1
+ 12761 4326
= 12833 12834
+ 3805 5
* 12836 1
+ 4251 59
= 12837 12838
all 12839
spec 80 12635 333
spec 12840 4324 12841
spec 12835 12636 12842
subst 12640 12651 12642 12832 12843
subst 12640 12642 12409 12648 12844
* 12636 7333
* 12638 7366
= 12847 12833
= 7366 1
+ 0 12636
spec 3 12636 333
+ 0 7332
+ 0 7365
= 12853 2
= 7365 1
* 11441 17
* 2525 102
= 12857 1
+ 123 4331
+ 4256 259
= 12860 1
+ 12635 4331
+ 4249 259
= 12863 12728
refl 12862
law 12865
subst 12864 4331 4324 4335 12866
+ 1 259
= 12860 12868
refl 12859
law 12870
subst 12869 123 12635 12768 12871
subst 12861 12862 12636 12867 12872
spec 11462 17 11469
subst 12858 12859 12636 12873 12874
= 7365 2812
refl 7332
law 12877
subst 12876 297 11441 11476 12878
subst 12855 12856 12636 12875 12879
refl 12852
law 12881
subst 12854 7332 12636 12880 12882
+ 1 7365
= 7366 12884
spec 49 102 333
refl 7333
law 12887
subst 12885 7331 0 12886 12888
subst 12849 12852 12850 12883 12889
subst 12849 12850 12636 12851 12890
refl 12846
law 12892
subst 12848 7333 12636 12891 12893
* 1 7366
= 7388 12895
refl 7334
law 12897
subst 12896 7333 12636 12891 12898
subst 12634 12846 12637 12894 12899
subst 12634 12637 12409 12845 12900
refl 12631
law 12902
subst 12633 7334 12409 12901 12903
+ 1 7388
= 7389 12905
= 7387 1
+ 384 4249
* 12908 12908
+ 405 3805
* 12910 12910
= 12911 1
+ 7505 7506
+ 12913 7507
+ 5083 5084
+ 12915 1
+ 5083 10207
= 12916 12917
spec 10494 7506 10495
spec 12918 7507 12919
* 384 12908
* 4249 12908
+ 12921 12922
* 405 12910
* 3805 12910
+ 12924 12925
= 12926 1
+ 12913 12922
+ 12915 12925
= 12929 12916
= 12925 1
* 4249 384
+ 12932 6369
* 3805 405
+ 12934 5816
= 12935 1
+ 7506 6369
+ 5084 5816
= 12938 10207
= 5816 1
subst 12940 6351 5078 6368 6370
refl 12937
law 12942
subst 12939 6369 5078 12941 12943
+ 1 5816
= 12935 12945
= 12934 1
* 102 4568
* 117 4570
= 12949 237
refl 12948
law 12951
subst 12950 4568 4527 4593 12952
spec 4253 384 4254
subst 12947 12948 7506 12953 12954
refl 12933
law 12956
subst 12946 12932 7506 12955 12957
subst 12936 12937 7507 12944 12958
* 3805 2675
+ 12934 4251
= 12960 12961
* 3808 8
* 3808 5
+ 12964 3819
= 12963 12965
all 12966
spec 74 4249 333
spec 12967 384 12968
spec 12962 4249 12969
subst 12931 12933 7507 12959 12970
refl 12928
law 12972
subst 12930 12922 7507 12971 12973
+ 1 12925
= 12926 12975
= 12924 1
* 384 384
* 384 4249
+ 12978 12979
+ 6295 6083
= 12981 1
+ 7505 12979
+ 5083 6083
= 12984 10087
= 6083 1
* 117 4249
* 102 12987
= 6077 237
= 4217 1
* 384 191
spec 1870 191 1876
* 385 191
= 4228 2195
refl 12993
law 12995
subst 12994 385 384 2947 12996
= 1 4228
* 406 1
* 191 237
= 12999 13000
spec 3826 102 3827
spec 13001 191 13002
subst 12998 12993 12987 13003 12996
subst 12990 12993 12991 12997 13004
subst 12990 12991 4527 12992 13005
refl 12988
law 13007
subst 12989 12987 4527 13006 13008
spec 1870 4249 1876
subst 12986 12988 7506 13009 13010
refl 12983
law 13012
subst 12985 12979 7506 13011 13013
+ 1 6083
= 12981 13015
= 6295 1
* 117 384
* 102 13018
= 6289 237
= 4531 1
* 384 117
spec 1870 117 1876
* 385 117
= 4539 2944
refl 13024
law 13026
subst 13025 385 384 2947 13027
= 1 4539
spec 13001 117 13002
subst 13029 13024 13018 13030 13027
subst 13021 13024 13022 13028 13031
subst 13021 13022 7501 13023 13032
refl 13019
law 13034
subst 13020 13018 7501 13033 13035
spec 1870 384 1876
subst 13017 13019 7505 13036 13037
refl 12980
law 13039
subst 13016 12978 7505 13038 13040
subst 12982 12983 12913 13014 13041
* 405 2675
+ 6295 1868
= 13043 13044
spec 1896 384 1897
spec 13045 4249 13046
subst 12977 12980 12913 13042 13047
refl 12923
law 13049
subst 12976 12921 12913 13048 13050
subst 12927 12928 12914 12974 13051
* 12910 1
+ 1868 4251
= 13053 13054
spec 1944 4249 1945
spec 13055 12908 13056
subst 12912 12923 12914 13052 13057
subst 12912 12914 7509 12920 13058
* 12908 7329
* 12910 7368
= 13061 13053
= 7368 1
+ 12908 0
add0 12908
law 13065
+ 12908 7328
+ 12910 7331
+ 12910 1
= 13068 13069
spec 49 17 333
refl 13067
law 13072
subst 13070 7328 0 13071 13073
+ 1 7331
= 7368 13075
= 7367 1
* 11441 102
* 2525 117
= 13079 1
+ 385 4256
+ 406 3830
= 13082 1
+ 384 4256
+ 405 3830
= 13085 2675
refl 13084
law 13087
subst 13086 4256 4249 4260 13088
+ 1 3830
= 13082 13090
refl 13081
law 13092
subst 13091 385 384 2947 13093
subst 13083 13084 12908 13089 13094
spec 11462 102 11469
subst 13080 13081 12908 13095 13096
= 7367 5926
refl 7327
law 13099
subst 13098 297 11441 11476 13100
subst 13077 13078 12908 13097 13101
refl 7329
law 13103
subst 13076 7327 12908 13102 13104
subst 13063 13067 13064 13074 13105
subst 13063 13064 12908 13066 13106
refl 13060
law 13108
subst 13062 7329 12908 13107 13109
* 1 7368
= 7387 13111
refl 7330
law 13113
subst 13112 7329 12908 13107 13114
subst 12907 13060 12909 13110 13115
subst 12907 12909 7509 13059 13116
refl 7335
law 13118
subst 12906 7330 7509 13117 13119
subst 12406 12631 12410 12904 13120
subst 12406 12410 7558 12630 13121
refl 7350
law 13123
subst 12405 7335 7558 13122 13124
subst 9566 10555 9574 12403 13125
subst 9566 9574 7566 10554 13126
refl 9563
law 13128
subst 9565 7350 7566 13127 13129
+ 1 7393
= 7394 13131
= 451 1
+ 0 7554
spec 3 7554 333
+ 0 323
= 3216 2
= 450 1
+ 405 396
+ 405 13139
+ 373 13140
* 1 10740
* 5 10711
+ 13143 4977
+ 13142 13144
* 13141 13145
= 3220 1
+ 7502 7502
+ 7492 13148
+ 7478 13149
+ 7494 7544
+ 7493 13151
+ 7493 13152
+ 7485 13153
+ 7482 13154
+ 7482 13155
+ 13150 13156
= 3232 1
+ 13149 13156
+ 7478 13159
= 3245 7574
= 3244 1
+ 7485 7549
+ 7482 13163
+ 7482 13164
+ 7492 13165
= 3253 1
+ 7492 13164
+ 7482 13168
= 3260 7581
= 3259 1
+ 7492 13163
+ 7482 13172
= 3266 7581
+ 470 7594
+ 468 7676
= 13175 13176
spec 7682 7485 7683
spec 13177 7549 13178
refl 13173
law 13180
subst 13174 13172 7551 13179 13181
+ 470 7581
+ 465 7676
= 13183 13184
spec 7682 7482 7683
spec 13185 13163 13186
subst 13171 13173 7552 13182 13187
refl 13169
law 13189
subst 13170 13168 7552 13188 13190
spec 13185 13164 13186
subst 13167 13169 7553 13191 13192
+ 13148 13156
+ 7492 13194
= 3295 7676
= 3294 1
+ 7494 7545
+ 7493 13198
+ 7493 13199
+ 7485 13200
+ 7482 13201
+ 7482 13202
+ 7502 13203
= 3306 1
+ 7502 13202
+ 7482 13206
= 3316 7581
= 3315 1
+ 7502 13201
+ 7482 13210
= 3322 7581
= 3321 1
+ 7502 13200
+ 7485 13214
= 3328 7594
= 3327 1
+ 7502 13199
+ 7493 13218
= 3334 7796
= 3333 1
+ 7502 13198
+ 7493 13222
= 3340 7796
+ 476 8018
+ 474 8173
= 13225 13226
spec 8179 7494 8180
spec 13227 7545 13228
refl 13223
law 13230
subst 13224 13222 7547 13229 13231
+ 476 7796
+ 472 8173
= 13233 13234
spec 8179 7493 8180
spec 13235 13198 13236
subst 13221 13223 7548 13232 13237
refl 13219
law 13239
subst 13220 13218 7548 13238 13240
spec 13235 13199 13236
subst 13217 13219 7549 13241 13242
refl 13215
law 13244
subst 13216 13214 7549 13243 13245
+ 476 7594
+ 468 8173
= 13247 13248
spec 8179 7485 8180
spec 13249 13200 13250
subst 13213 13215 13163 13246 13251
refl 13211
law 13253
subst 13212 13210 13163 13252 13254
+ 476 7581
+ 465 8173
= 13256 13257
spec 8179 7482 8180
spec 13258 13201 13259
subst 13209 13211 13164 13255 13260
refl 13207
law 13262
subst 13208 13206 13164 13261 13263
spec 13258 13202 13259
subst 13205 13207 13165 13264 13265
+ 7502 13156
+ 7502 13267
= 3392 8173
= 3391 1
+ 7502 13155
+ 7482 13271
= 3398 7581
= 3397 1
+ 7502 13154
+ 7482 13275
= 3404 7581
= 3403 1
+ 7502 13153
+ 7485 13279
= 3410 7594
= 3409 1
+ 7502 13152
+ 7493 13283
= 3416 7796
= 3415 1
+ 7502 13151
+ 7493 13287
= 3422 7796
spec 13227 7544 13228
refl 13288
law 13291
subst 13289 13287 13198 13290 13292
spec 13235 13151 13236
subst 13286 13288 13199 13293 13294
refl 13284
law 13296
subst 13285 13283 13199 13295 13297
spec 13235 13152 13236
subst 13282 13284 13200 13298 13299
refl 13280
law 13301
subst 13281 13279 13200 13300 13302
spec 13249 13153 13250
subst 13278 13280 13201 13303 13304
refl 13276
law 13306
subst 13277 13275 13201 13305 13307
spec 13258 13154 13259
subst 13274 13276 13202 13308 13309
refl 13272
law 13311
subst 13273 13271 13202 13310 13312
spec 13258 13155 13259
subst 13270 13272 13203 13313 13314
refl 13268
law 13316
subst 13269 13267 13203 13315 13317
+ 3223 1
+ 476 8173
= 13319 13320
spec 9438 7502 9439
spec 13321 13156 13322
subst 13197 13268 13204 13318 13323
subst 13197 13204 13165 13266 13324
refl 13195
law 13326
subst 13196 13194 13165 13325 13327
+ 3224 1
+ 470 13319
= 13329 13330
spec 9503 13148 9504
spec 13331 13156 13332
subst 13162 13195 13166 13328 13333
subst 13162 13166 7553 13193 13334
refl 13160
law 13336
subst 13161 13159 7553 13335 13337
+ 3225 1
+ 461 13329
= 13339 13340
spec 9558 13149 9559
spec 13341 13156 13342
subst 13158 13160 7554 13338 13343
* 373 13145
* 13140 13145
+ 13345 13346
= 3483 1
+ 13150 13346
= 3488 13339
= 3482 1
+ 7503 7503
+ 7493 13352
+ 7482 13353
+ 7494 7542
+ 7493 13355
+ 7485 13356
+ 7482 13357
+ 13354 13358
= 3499 1
+ 13353 13358
+ 7482 13361
= 3510 7581
= 3509 1
+ 7485 13152
+ 7482 13365
+ 7493 13366
= 3517 1
+ 7493 13365
+ 7482 13369
= 3523 7581
+ 472 7594
+ 468 7796
= 13372 13373
spec 7802 7485 7803
spec 13374 13152 13375
refl 13370
law 13377
subst 13371 13369 13154 13376 13378
+ 472 7581
+ 465 7796
= 13380 13381
spec 7802 7482 7803
spec 13382 13365 13383
subst 13368 13370 13155 13379 13384
+ 13352 13358
+ 7493 13386
= 3547 7796
= 3546 1
+ 7494 7543
+ 7493 13390
+ 7485 13391
+ 7482 13392
+ 7503 13393
= 3556 1
+ 7503 13392
+ 7482 13396
= 3564 7581
= 3563 1
+ 7503 13391
+ 7485 13400
= 3570 7594
= 3569 1
+ 7503 13390
+ 7493 13404
= 3576 7796
+ 479 8018
+ 474 8511
= 13407 13408
spec 8517 7494 8518
spec 13409 7543 13410
refl 13405
law 13412
subst 13406 13404 13151 13411 13413
+ 479 7796
+ 472 8511
= 13415 13416
spec 8517 7493 8518
spec 13417 13390 13418
subst 13403 13405 13152 13414 13419
refl 13401
law 13421
subst 13402 13400 13152 13420 13422
+ 479 7594
+ 468 8511
= 13424 13425
spec 8517 7485 8518
spec 13426 13391 13427
subst 13399 13401 13365 13423 13428
refl 13397
law 13430
subst 13398 13396 13365 13429 13431
+ 479 7581
+ 465 8511
= 13433 13434
spec 8517 7482 8518
spec 13435 13392 13436
subst 13395 13397 13366 13432 13437
+ 7503 13358
+ 7503 13439
= 3613 8511
= 3612 1
+ 7503 13357
+ 7482 13443
= 3619 7581
= 3618 1
+ 7503 13356
+ 7485 13447
= 3625 7594
= 3624 1
+ 7503 13355
+ 7493 13451
= 3631 7796
spec 13409 7542 13410
refl 13452
law 13455
subst 13453 13451 13390 13454 13456
spec 13417 13355 13418
subst 13450 13452 13391 13457 13458
refl 13448
law 13460
subst 13449 13447 13391 13459 13461
spec 13426 13356 13427
subst 13446 13448 13392 13462 13463
refl 13444
law 13465
subst 13445 13443 13392 13464 13466
spec 13435 13357 13436
subst 13442 13444 13393 13467 13468
refl 13440
law 13470
subst 13441 13439 13393 13469 13471
+ 3492 1
+ 479 8511
= 13473 13474
spec 9393 7503 9394
spec 13475 13358 13476
subst 13389 13440 13394 13472 13477
subst 13389 13394 13366 13438 13478
refl 13387
law 13480
subst 13388 13386 13366 13479 13481
+ 3493 1
+ 472 13473
= 13483 13484
spec 9478 13352 9479
spec 13485 13358 13486
subst 13364 13387 13367 13482 13487
subst 13364 13367 13155 13385 13488
refl 13362
law 13490
subst 13363 13361 13155 13489 13491
+ 3494 1
+ 465 13483
= 13493 13494
spec 9534 13353 9535
spec 13495 13358 13496
subst 13360 13362 13156 13492 13497
* 405 13145
* 13139 13145
+ 13499 13500
= 3682 1
+ 13354 13500
= 3687 13493
= 3681 1
+ 7494 7540
+ 7485 13506
+ 13354 13507
= 3693 1
+ 13353 13507
+ 7482 13510
= 3699 7581
= 3698 1
+ 7485 13355
+ 7493 13514
spec 13374 13355 13375
+ 13352 13507
+ 7493 13517
= 3708 7796
= 3707 1
+ 7494 7541
+ 7485 13521
+ 7503 13522
= 3715 1
+ 7503 13521
+ 7485 13525
= 3721 7594
spec 13409 7541 13410
refl 13526
law 13529
subst 13527 13525 13355 13528 13530
spec 13426 13521 13427
subst 13524 13526 13514 13531 13532
+ 7503 13507
+ 7503 13534
= 3732 8511
= 3731 1
+ 7503 13506
+ 7485 13538
= 3738 7594
spec 13409 7540 13410
refl 13539
law 13542
subst 13540 13538 13521 13541 13543
spec 13426 13506 13427
subst 13537 13539 13522 13544 13545
refl 13535
law 13547
subst 13536 13534 13522 13546 13548
spec 13475 13507 13476
subst 13520 13535 13523 13549 13550
subst 13520 13523 13514 13533 13551
refl 13518
law 13553
subst 13519 13517 13514 13552 13554
spec 13485 13507 13486
subst 13513 13518 13515 13555 13556
subst 13513 13515 13357 13516 13557
refl 13511
law 13559
subst 13512 13510 13357 13558 13560
spec 13495 13507 13496
subst 13509 13511 13358 13561 13562
* 396 13145
+ 13499 13564
= 3766 1
+ 13354 13564
= 3770 13493
= 3765 1
* 396 13142
* 396 13144
+ 13570 13571
= 3776 1
+ 7485 13571
= 3781 7594
= 3775 1
* 396 13143
* 396 4977
+ 13577 13578
= 3787 1
+ 7494 13578
= 3792 8018
= 3786 1
* 396 312
+ 13584 13584
= 3797 1
+ 7504 13584
= 3801 9157
= 3796 1
* 17 4249
* 191 13590
= 3807 1
* 17 6350
= 3813 239
refl 13593
law 13595
subst 13594 6350 5077 6365 13596
* 4324 4249
spec 4328 4249 4329
* 4331 4249
= 3859 6372
refl 13600
law 13602
subst 13601 4331 4324 4335 13603
= 1 3859
spec 4342 4249 4343
subst 13605 13600 13591 13606 13603
subst 13592 13600 13598 13604 13607
subst 13592 13598 13593 13599 13608
subst 13592 13593 7504 13597 13609
* 191 312
* 191 13611
= 3879 2091
= 3878 1
* 17 4256
= 3884 239
refl 13615
law 13617
subst 13616 4256 4249 4260 13618
* 4324 102
spec 4328 102 4329
* 4331 102
= 3892 5926
refl 13622
law 13624
subst 13623 4331 4324 4335 13625
= 1 3892
spec 4342 102 4343
subst 13627 13622 13611 13628 13625
subst 13614 13622 13620 13626 13629
subst 13614 13620 13615 13621 13630
subst 13614 13615 13590 13619 13631
refl 13612
law 13633
subst 13613 13611 13590 13632 13634
spec 4599 312 4600
subst 13589 13612 13591 13635 13636
subst 13589 13591 7504 13610 13637
refl 13587
law 13639
subst 13588 13584 7504 13638 13640
+ 1 3796
= 3797 13642
refl 13585
law 13644
subst 13643 13584 7504 13638 13645
subst 13586 13587 7540 13641 13646
+ 384 1
* 417 13648
+ 3796 4597
= 13649 13650
spec 4620 312 4621
spec 13651 312 13652
subst 13583 13585 7540 13647 13653
refl 13581
law 13655
subst 13582 13578 7540 13654 13656
+ 1 3786
= 3787 13658
= 3785 1
* 5 7479
* 5 13661
* 191 13662
= 3944 1
* 191 13661
* 5 13665
= 3950 70
= 3949 1
* 4399 7479
spec 4403 7479 4404
* 236 7479
* 1 462
= 3963 13672
refl 13671
law 13674
subst 13673 236 4399 4409 13675
= 1 3963
spec 4416 7479 4417
subst 13677 13671 13665 13678 13675
subst 13668 13671 13669 13676 13679
subst 13668 13669 7490 13670 13680
refl 13666
law 13682
subst 13667 13665 7490 13681 13683
* 4399 13661
spec 4403 13661 4404
* 236 13661
* 1 3942
= 3985 13688
refl 13687
law 13690
subst 13689 236 4399 4409 13691
= 1 3985
spec 4416 13661 4417
subst 13693 13687 13663 13694 13691
subst 13664 13687 13685 13692 13695
subst 13664 13685 13666 13686 13696
subst 13664 13666 7494 13684 13697
* 191 13143
* 191 13699
= 3999 2091
= 3998 1
* 191 10711
* 5 13703
= 4005 70
= 4004 1
* 4399 306
spec 4403 306 4404
* 236 306
= 4012 10674
refl 13709
law 13711
subst 13710 236 4399 4409 13712
= 1 4012
spec 4416 306 4417
subst 13714 13709 13703 13715 13712
subst 13706 13709 13707 13713 13716
subst 13706 13707 13661 13708 13717
refl 13704
law 13719
subst 13705 13703 13661 13718 13720
* 4399 10711
spec 4403 10711 4404
* 236 10711
* 1 506
= 4028 13725
refl 13724
law 13727
subst 13726 236 4399 4409 13728
= 1 4028
spec 4416 10711 4417
subst 13730 13724 13699 13731 13728
subst 13702 13724 13722 13729 13732
subst 13702 13722 13704 13723 13733
subst 13702 13704 13662 13721 13734
refl 13700
law 13736
subst 13701 13699 13662 13735 13737
spec 4599 13143 4600
subst 13660 13700 13663 13738 13739
subst 13660 13663 7494 13698 13740
refl 13579
law 13742
subst 13659 13577 7494 13741 13743
subst 13580 13581 13506 13657 13744
+ 507 1
* 417 13746
+ 3785 4597
= 13747 13748
spec 4620 13143 4621
spec 13749 4977 13750
subst 13576 13579 13506 13745 13751
refl 13574
law 13753
subst 13575 13571 13506 13752 13754
+ 1 3775
= 3776 13756
= 3774 1
* 1 7479
* 1 13759
* 191 13760
= 4065 1
* 191 13759
* 1 13763
= 4071 59
= 4070 1
* 2944 7479
spec 11203 7479 11204
* 243 7479
= 4084 13672
refl 13769
law 13771
subst 13770 243 2944 11209 13772
= 1 4084
spec 3825 7479 11214
subst 13774 13769 13763 13775 13772
subst 13766 13769 13767 13773 13776
subst 13766 13767 7484 13768 13777
refl 13764
law 13779
subst 13765 13763 7484 13778 13780
* 2944 13759
spec 11203 13759 11204
* 243 13759
* 1 4063
= 4105 13785
refl 13784
law 13787
subst 13786 243 2944 11209 13788
= 1 4105
spec 3825 13759 11214
subst 13790 13784 13761 13791 13788
subst 13762 13784 13782 13789 13792
subst 13762 13782 13764 13783 13793
subst 13762 13764 7485 13781 13794
* 191 13142
* 191 13796
= 4119 2091
= 4118 1
* 191 10740
* 1 13800
= 4125 59
= 4124 1
* 2944 306
spec 11203 306 11204
* 243 306
= 4132 10674
refl 13806
law 13808
subst 13807 243 2944 11209 13809
= 1 4132
spec 3825 306 11214
subst 13811 13806 13800 13812 13809
subst 13803 13806 13804 13810 13813
subst 13803 13804 13759 13805 13814
refl 13801
law 13816
subst 13802 13800 13759 13815 13817
* 2944 10740
spec 11203 10740 11204
* 243 10740
* 1 504
= 4148 13822
refl 13821
law 13824
subst 13823 243 2944 11209 13825
= 1 4148
spec 3825 10740 11214
subst 13827 13821 13796 13828 13825
subst 13799 13821 13819 13826 13829
subst 13799 13819 13801 13820 13830
subst 13799 13801 13760 13818 13831
refl 13797
law 13833
subst 13798 13796 13760 13832 13834
spec 4599 13142 4600
subst 13758 13797 13761 13835 13836
subst 13758 13761 7485 13795 13837
refl 13572
law 13839
subst 13757 13570 7485 13838 13840
subst 13573 13574 13507 13755 13841
+ 505 1
* 417 13843
+ 3774 4597
= 13844 13845
spec 4620 13142 4621
spec 13846 13144 13847
subst 13569 13572 13507 13842 13848
refl 13567
law 13850
subst 13568 13564 13507 13849 13851
+ 1 3765
= 3766 13853
= 3680 1
* 405 13142
* 405 13144
+ 13856 13857
= 4185 1
+ 7482 13857
= 4190 7581
= 4184 1
* 405 13143
* 405 4977
+ 13863 13864
= 4196 1
+ 7493 13864
= 4201 7796
= 4195 1
* 405 312
+ 13870 13870
= 4206 1
+ 7503 13870
= 4210 8511
= 4205 1
* 117 13590
= 4214 1
* 17 12987
= 4218 239
refl 13878
law 13880
subst 13879 12987 4527 13006 13881
* 12635 4249
spec 12763 4249 12764
* 123 4249
= 4257 6372
refl 13885
law 13887
subst 13886 123 12635 12768 13888
= 1 4257
spec 12775 4249 12776
subst 13890 13885 13876 13891 13888
subst 13877 13885 13883 13889 13892
subst 13877 13883 13878 13884 13893
subst 13877 13878 7503 13882 13894
* 117 13611
= 4274 243
refl 13896
law 13898
subst 13897 13611 13590 13632 13899
spec 4225 312 4226
subst 13875 13896 13876 13900 13901
subst 13875 13876 7503 13895 13902
refl 13873
law 13904
subst 13874 13870 7503 13903 13905
+ 1 4205
= 4206 13907
refl 13871
law 13909
subst 13908 13870 7503 13903 13910
subst 13872 13873 13352 13906 13911
* 477 13648
+ 4205 1893
= 13913 13914
* 521 8
* 521 5
+ 13917 4280
= 13916 13918
all 13919
spec 74 405 333
spec 13920 312 13921
spec 13915 312 13922
subst 13869 13871 13352 13912 13923
refl 13867
law 13925
subst 13868 13864 13352 13924 13926
+ 1 4195
= 4196 13928
= 4194 1
* 117 13662
= 4315 1
* 117 13661
* 5 13933
= 4319 70
= 4318 1
* 11132 7479
spec 11345 7479 11346
* 242 7479
= 4332 13672
refl 13939
law 13941
subst 13940 242 11132 11527 13942
= 1 4332
spec 11689 7479 11690
subst 13944 13939 13933 13945 13942
subst 13936 13939 13937 13943 13946
subst 13936 13937 7488 13938 13947
refl 13934
law 13949
subst 13935 13933 7488 13948 13950
* 11132 13661
spec 11345 13661 11346
* 242 13661
= 4353 13688
refl 13954
law 13956
subst 13955 242 11132 11527 13957
= 1 4353
spec 11689 13661 11690
subst 13959 13954 13931 13960 13957
subst 13932 13954 13952 13958 13961
subst 13932 13952 13934 13953 13962
subst 13932 13934 7493 13951 13963
* 117 13699
= 4365 243
refl 13965
law 13967
subst 13966 13699 13662 13735 13968
spec 4225 13143 4226
subst 13930 13965 13931 13969 13970
subst 13930 13931 7493 13964 13971
refl 13865
law 13973
subst 13929 13863 7493 13972 13974
subst 13866 13867 13353 13927 13975
* 477 13746
+ 4194 1893
= 13977 13978
spec 13920 13143 13921
spec 13979 4977 13980
subst 13862 13865 13353 13976 13981
refl 13860
law 13983
subst 13861 13857 13353 13982 13984
+ 1 4184
= 4185 13986
= 4183 1
* 117 13760
= 4390 1
* 117 13759
* 1 13991
= 4394 59
= 4393 1
* 5926 7479
spec 11324 7479 11325
* 237 7479
= 4406 13672
refl 13997
law 13999
subst 13998 237 5926 11330 14000
= 1 4406
spec 1873 7479 11335
subst 14002 13997 13991 14003 14000
subst 13994 13997 13995 14001 14004
subst 13994 13995 7481 13996 14005
refl 13992
law 14007
subst 13993 13991 7481 14006 14008
* 5926 13759
spec 11324 13759 11325
* 237 13759
= 4427 13785
refl 14012
law 14014
subst 14013 237 5926 11330 14015
= 1 4427
spec 1873 13759 11335
subst 14017 14012 13989 14018 14015
subst 13990 14012 14010 14016 14019
subst 13990 14010 13992 14011 14020
subst 13990 13992 7482 14009 14021
* 117 13796
= 4439 243
refl 14023
law 14025
subst 14024 13796 13760 13832 14026
spec 4225 13142 4226
subst 13988 14023 13989 14027 14028
subst 13988 13989 7482 14022 14029
refl 13858
law 14031
subst 13987 13856 7482 14030 14032
subst 13859 13860 13354 13985 14033
* 477 13843
+ 4183 1893
= 14035 14036
spec 13920 13142 13921
spec 14037 13144 14038
subst 13855 13858 13354 14034 14039
refl 13565
law 14041
subst 13854 13499 13354 14040 14042
subst 13566 13567 13508 13852 14043
* 482 1
+ 1893 4597
= 14045 14046
+ 521 5
* 14048 1
+ 4280 59
= 14049 14050
all 14051
spec 80 405 333
spec 14052 396 14053
spec 14047 13145 14054
subst 13505 13565 13508 14044 14055
subst 13505 13508 13358 13563 14056
refl 13503
law 14058
subst 13504 13500 13358 14057 14059
+ 1 3681
= 3682 14061
refl 13501
law 14063
subst 14062 13499 13354 14040 14064
subst 13502 13503 13359 14060 14065
* 483 1
+ 1893 14045
= 14067 14068
spec 14052 13139 14053
spec 14069 13145 14070
subst 13351 13501 13359 14066 14071
subst 13351 13359 13156 13498 14072
refl 13349
law 14074
subst 13350 13346 13156 14073 14075
+ 1 3482
= 3483 14077
= 3481 1
* 373 13142
* 373 13144
+ 14080 14081
= 4498 1
+ 7478 14081
= 4503 7574
= 4497 1
* 373 13143
* 373 4977
+ 14087 14088
= 4509 1
+ 7492 14088
= 4514 7676
= 4508 1
* 373 312
+ 14094 14094
= 4519 1
+ 7502 14094
= 4523 8173
= 4518 1
* 17 384
* 117 14100
= 4528 1
* 17 13018
= 4532 239
refl 14103
law 14105
subst 14104 13018 7501 13033 14106
* 12635 384
spec 12763 384 12764
* 123 384
= 4555 11231
refl 14110
law 14112
subst 14111 123 12635 12768 14113
= 1 4555
spec 12775 384 12776
subst 14115 14110 14101 14116 14113
subst 14102 14110 14108 14114 14117
subst 14102 14108 14103 14109 14118
subst 14102 14103 7502 14107 14119
* 117 312
* 117 14121
= 4569 243
= 4568 1
* 17 385
= 4574 239
refl 14125
law 14127
subst 14126 385 384 2947 14128
* 12635 102
spec 12763 102 12764
* 123 102
= 4582 5926
refl 14132
law 14134
subst 14133 123 12635 12768 14135
= 1 4582
spec 12775 102 12776
subst 14137 14132 14121 14138 14135
subst 14124 14132 14130 14136 14139
subst 14124 14130 14125 14131 14140
subst 14124 14125 14100 14129 14141
refl 14122
law 14143
subst 14123 14121 14100 14142 14144
spec 6782 312 6783
subst 14099 14122 14101 14145 14146
subst 14099 14101 7502 14120 14147
refl 14097
law 14149
subst 14098 14094 7502 14148 14150
+ 1 4518
= 4519 14152
refl 14095
law 14154
subst 14153 14094 7502 14148 14155
subst 14096 14097 13148 14151 14156
* 396 13648
+ 4518 6780
= 14158 14159
spec 6802 312 6803
spec 14160 312 14161
subst 14093 14095 13148 14157 14162
refl 14091
law 14164
subst 14092 14088 13148 14163 14165
+ 1 4508
= 4509 14167
= 4507 1
* 5 7475
* 5 14170
* 117 14171
= 4633 1
* 117 14170
* 5 14174
= 4639 70
= 4638 1
* 11132 7475
spec 11345 7475 11346
* 242 7475
* 1 458
= 4646 14181
refl 14180
law 14183
subst 14182 242 11132 11527 14184
= 1 4646
spec 11689 7475 11690
subst 14186 14180 14174 14187 14184
subst 14177 14180 14178 14185 14188
subst 14177 14178 7486 14179 14189
refl 14175
law 14191
subst 14176 14174 7486 14190 14192
* 11132 14170
spec 11345 14170 11346
* 242 14170
* 1 4631
= 4663 14197
refl 14196
law 14199
subst 14198 242 11132 11527 14200
= 1 4663
spec 11689 14170 11690
subst 14202 14196 14172 14203 14200
subst 14173 14196 14194 14201 14204
subst 14173 14194 14175 14195 14205
subst 14173 14175 7492 14193 14206
* 117 13143
* 117 14208
= 4677 243
= 4676 1
* 117 10711
* 5 14212
= 4683 70
= 4682 1
* 11132 306
spec 11345 306 11346
* 242 306
= 4690 10674
refl 14218
law 14220
subst 14219 242 11132 11527 14221
= 1 4690
spec 11689 306 11690
subst 14223 14218 14212 14224 14221
subst 14215 14218 14216 14222 14225
subst 14215 14216 14170 14217 14226
refl 14213
law 14228
subst 14214 14212 14170 14227 14229
* 11132 10711
spec 11345 10711 11346
* 242 10711
= 4706 13725
refl 14233
law 14235
subst 14234 242 11132 11527 14236
= 1 4706
spec 11689 10711 11690
subst 14238 14233 14208 14239 14236
subst 14211 14233 14231 14237 14240
subst 14211 14231 14213 14232 14241
subst 14211 14213 14171 14230 14242
refl 14209
law 14244
subst 14210 14208 14171 14243 14245
spec 6782 13143 6783
subst 14169 14209 14172 14246 14247
subst 14169 14172 7492 14207 14248
refl 14089
law 14250
subst 14168 14087 7492 14249 14251
subst 14090 14091 13149 14166 14252
* 396 13746
+ 4507 6780
= 14254 14255
spec 6802 13143 6803
spec 14256 4977 14257
subst 14086 14089 13149 14253 14258
refl 14084
law 14260
subst 14085 14081 13149 14259 14261
+ 1 4497
= 4498 14263
= 4496 1
* 1 7475
* 1 14266
* 117 14267
= 4742 1
* 117 14266
* 1 14270
= 4748 59
= 4747 1
* 5926 7475
spec 11324 7475 11325
* 237 7475
= 4755 14181
refl 14276
law 14278
subst 14277 237 5926 11330 14279
= 1 4755
spec 1873 7475 11335
subst 14281 14276 14270 14282 14279
subst 14273 14276 14274 14280 14283
subst 14273 14274 7477 14275 14284
refl 14271
law 14286
subst 14272 14270 7477 14285 14287
* 5926 14266
spec 11324 14266 11325
* 237 14266
* 1 4740
= 4771 14292
refl 14291
law 14294
subst 14293 237 5926 11330 14295
= 1 4771
spec 1873 14266 11335
subst 14297 14291 14268 14298 14295
subst 14269 14291 14289 14296 14299
subst 14269 14289 14271 14290 14300
subst 14269 14271 7478 14288 14301
* 117 13142
* 117 14303
= 4785 243
= 4784 1
* 117 10740
* 1 14307
= 4791 59
= 4790 1
* 5926 306
spec 11324 306 11325
* 237 306
= 4798 10674
refl 14313
law 14315
subst 14314 237 5926 11330 14316
= 1 4798
spec 1873 306 11335
subst 14318 14313 14307 14319 14316
subst 14310 14313 14311 14317 14320
subst 14310 14311 14266 14312 14321
refl 14308
law 14323
subst 14309 14307 14266 14322 14324
* 5926 10740
spec 11324 10740 11325
* 237 10740
= 4814 13822
refl 14328
law 14330
subst 14329 237 5926 11330 14331
= 1 4814
spec 1873 10740 11335
subst 14333 14328 14303 14334 14331
subst 14306 14328 14326 14332 14335
subst 14306 14326 14308 14327 14336
subst 14306 14308 14267 14325 14337
refl 14304
law 14339
subst 14305 14303 14267 14338 14340
spec 6782 13142 6783
subst 14265 14304 14268 14341 14342
subst 14265 14268 7478 14302 14343
refl 14082
law 14345
subst 14264 14080 7478 14344 14346
subst 14083 14084 13150 14262 14347
* 396 13843
+ 4496 6780
= 14349 14350
spec 6802 13142 6803
spec 14351 13144 14352
subst 14079 14082 13150 14348 14353
refl 13347
law 14355
subst 14078 13345 13150 14354 14356
subst 13348 13349 13157 14076 14357
* 484 1
+ 6780 14067
= 14359 14360
+ 417 5
* 14362 1
+ 4597 59
= 14363 14364
all 14365
spec 80 373 333
spec 14366 13140 14367
spec 14361 13145 14368
subst 13147 13347 13157 14358 14369
subst 13147 13157 7554 13344 14370
* 13141 318
= 4858 14359
= 390 1
+ 13142 13143
+ 4977 14375
= 2741 1
+ 13143 312
+ 13142 14378
+ 312 14379
= 2747 1
+ 312 14378
+ 13142 14382
= 2753 13843
+ 384 13746
+ 507 13648
= 14385 14386
+ 405 8
+ 5 2675
= 14388 14389
all 14390
spec 34 312 333
spec 14391 13143 14392
spec 14387 312 14393
refl 14383
law 14395
subst 14384 14382 13144 14394 14396
+ 384 13843
+ 505 13648
= 14398 14399
spec 14391 13142 14392
spec 14400 14378 14401
subst 14381 14383 13145 14397 14402
+ 312 14375
+ 312 14404
= 2772 13648
= 2771 1
+ 312 13143
+ 13142 14408
= 2778 13843
+ 1 384
= 13648 14411
spec 15 312 333
spec 14412 13143 14413
refl 14409
law 14415
subst 14410 14408 14378 14414 14416
spec 14400 13143 14401
subst 14407 14409 14379 14417 14418
refl 14405
law 14420
subst 14406 14404 14379 14419 14421
+ 508 1
+ 384 13648
= 14423 14424
+ 405 5
+ 14426 1
= 14427 14388
all 14428
spec 23 312 333
spec 14429 312 14430
spec 14425 14375 14431
subst 14377 14405 14380 14422 14432
subst 14377 14380 13145 14403 14433
+ 4977 317
= 2794 14423
= 389 1
+ 14375 0
add0 14375
law 14439
+ 14375 316
+ 2740 1
= 2801 14442
= 388 1
+ 64 64
* 0 14445
spec 49 14445 333
= 388 48
+ 378 1
= 379 14449
refl 307
law 14451
subst 14450 59 64 11184 14452
refl 316
law 14454
subst 14448 307 14445 14453 14455
subst 14444 14446 0 14447 14456
refl 14441
law 14458
subst 14443 316 0 14457 14459
+ 1 388
= 389 14461
= 387 1
+ 303 302
* 306 14464
= 2830 1
* 306 303
* 306 302
+ 14467 14468
= 2836 1
+ 13142 14468
= 2841 13843
= 2835 1
* 5 10718
= 2846 70
refl 14474
law 14476
subst 14475 10718 10711 10723 14477
* 10711 5
spec 10715 5 10716
* 10718 5
= 2856 2891
refl 14481
law 14483
subst 14482 10718 10711 10723 14484
= 1 2856
spec 10730 5 10731
subst 14486 14481 14468 14487 14484
subst 14473 14481 14479 14485 14488
subst 14473 14479 14474 14480 14489
subst 14473 14474 13143 14478 14490
refl 14471
law 14492
subst 14472 14468 13143 14491 14493
+ 1 2835
= 2836 14495
= 2834 1
* 1 10748
= 2879 59
refl 14498
law 14500
subst 14499 10748 10740 10753 14501
* 10740 1
spec 10744 1 10746
* 10748 1
= 2889 64
refl 14505
law 14507
subst 14506 10748 10740 10753 14508
= 1 2889
spec 10760 1 10761
subst 14510 14505 14467 14511 14508
subst 14497 14505 14503 14509 14512
subst 14497 14503 14498 14504 14513
subst 14497 14498 13142 14502 14514
refl 14469
law 14516
subst 14496 14467 13142 14515 14517
subst 14470 14471 14375 14494 14518
+ 302 1
* 377 14520
+ 2834 10673
= 14521 14522
spec 10783 303 10784
spec 14523 302 14524
subst 14466 14469 14375 14519 14525
= 387 10673
+ 1 300
= 2910 14528
spec 15 302 333
spec 14529 303 14530
refl 315
law 14532
subst 14527 304 14464 14531 14533
subst 14463 14465 14375 14526 14534
refl 317
law 14536
subst 14462 315 14375 14535 14537
subst 14437 14441 14438 14460 14538
subst 14437 14438 14375 14440 14539
refl 14435
law 14541
subst 14436 317 14375 14540 14542
+ 1 389
= 390 14544
= 386 13648
= 237 5926
spec 66 102 333
spec 14547 17 14548
refl 314
law 14550
subst 14546 313 312 14549 14551
refl 318
law 14553
subst 14545 314 4977 14552 14554
subst 14374 14435 14376 14543 14555
subst 14374 14376 13145 14434 14556
refl 14372
law 14558
subst 14373 318 13145 14557 14559
* 1 390
= 450 14561
= 327 1
* 11441 11441
= 2526 1
+ 373 405
+ 14566 13139
+ 2530 1
+ 396 2679
= 14568 14569
+ 14362 1
= 14571 4943
all 14572
spec 23 373 333
spec 14573 405 14574
spec 14570 13139 14575
* 117 11441
* 191 11441
+ 14577 14578
= 2540 1
+ 14566 14578
= 2545 14568
= 2539 1
+ 406 396
+ 1 417
= 2550 14585
refl 14584
law 14587
subst 14586 406 405 4233 14588
* 217 196
+ 2549 2091
= 14590 14591
spec 2584 117 2585
spec 14592 191 14593
subst 14583 14584 13139 14589 14594
refl 14581
law 14596
subst 14582 14578 13139 14595 14597
+ 1 2539
= 2540 14599
* 191 196
+ 396 243
= 14601 14602
* 217 8
+ 3822 2091
= 14604 14605
all 14606
spec 74 117 333
spec 14607 117 14608
spec 14603 191 14609
refl 14579
law 14611
subst 14600 14577 14566 14610 14612
subst 14580 14581 14567 14598 14613
spec 11462 11441 11469
subst 14565 14579 14567 14614 14615
subst 14565 14567 13141 14576 14616
* 11441 297
= 2605 11460
refl 14618
law 14620
subst 14619 297 11441 11476 14621
* 1 218
= 327 14623
subst 14624 297 11441 11476 368
subst 14563 14618 14564 14622 14625
subst 14563 14564 13141 14617 14626
refl 323
law 14628
subst 14562 298 13141 14627 14629
subst 13138 14372 13146 14560 14630
subst 13138 13146 7554 14371 14631
refl 13136
law 14633
subst 13137 323 7554 14632 14634
+ 1 450
= 451 14636
= 449 1
* 1 10711
+ 14639 2831
+ 14639 14640
* 0 14641
spec 49 14641 333
= 449 48
= 382 1
+ 14639 14639
+ 2831 14646
= 4886 1
+ 14639 299
+ 14639 14649
+ 300 14650
= 4894 1
+ 300 14649
+ 14639 14653
+ 4877 1
= 4900 14655
+ 299 14655
+ 4877 2924
= 14657 14658
+ 373 8
+ 5 4906
= 14660 14661
all 14662
spec 34 300 333
spec 14663 14639 14664
spec 14659 299 14665
refl 14654
law 14667
subst 14656 14653 14640 14666 14668
spec 14659 14649 14665
subst 14652 14654 14641 14669 14670
+ 299 14646
+ 300 14672
= 4923 2924
= 4922 1
+ 299 14639
+ 14639 14676
= 4929 14655
+ 1 373
= 4906 14679
spec 15 299 333
spec 14680 14639 14681
refl 14677
law 14683
subst 14678 14676 14649 14682 14684
+ 373 14655
+ 4877 4906
= 14686 14687
spec 4913 14639 4914
spec 14688 14639 14689
subst 14675 14677 14650 14685 14690
refl 14673
law 14692
subst 14674 14672 14650 14691 14693
+ 4878 1
+ 299 4906
= 14695 14696
+ 373 5
+ 14698 1
= 14699 14660
all 14700
spec 23 300 333
spec 14701 299 14702
spec 14697 14646 14703
subst 14648 14673 14651 14694 14704
subst 14648 14651 14641 14671 14705
+ 2831 309
= 4966 14695
= 381 1
+ 0 14646
spec 3 14646 333
+ 0 308
= 4972 2
= 380 1
* 306 14445
= 4976 1
* 306 64
+ 14717 14717
= 4981 1
+ 14639 14717
= 4985 14655
= 4980 1
* 1 10718
= 4989 59
refl 14723
law 14725
subst 14724 10718 10711 10723 14726
* 10740 5
spec 10744 5 10746
* 10748 5
= 4997 2891
refl 14730
law 14732
subst 14731 10748 10740 10753 14733
= 1 4997
spec 10760 5 10761
subst 14735 14730 14717 14736 14733
subst 14722 14730 14728 14734 14737
subst 14722 14728 14723 14729 14738
subst 14722 14723 14639 14727 14739
refl 14720
law 14741
subst 14721 14717 14639 14740 14742
+ 1 4980
= 4981 14744
refl 14718
law 14746
subst 14745 14717 14639 14740 14747
subst 14719 14720 14646 14743 14748
* 377 14449
+ 4980 10673
= 14750 14751
spec 10783 64 10784
spec 14752 64 14753
subst 14716 14718 14646 14749 14754
= 380 10673
refl 308
law 14757
subst 14756 307 14445 14453 14758
subst 14714 14715 14646 14755 14759
refl 14712
law 14761
subst 14713 308 14646 14760 14762
+ 1 380
= 381 14764
= 376 1
* 0 14464
spec 49 14464 333
= 376 48
refl 305
law 14770
subst 14769 304 14464 14531 14771
subst 14766 14767 0 14768 14772
refl 309
law 14774
subst 14765 305 0 14773 14775
subst 14709 14712 14710 14763 14776
subst 14709 14710 14646 14711 14777
refl 14707
law 14779
subst 14708 309 14646 14778 14780
+ 1 381
= 382 14782
spec 14680 300 14681
refl 310
law 14785
subst 14783 301 2831 14784 14786
subst 14645 14707 14647 14781 14787
subst 14645 14647 14641 14706 14788
refl 322
law 14790
subst 14644 310 14641 14789 14791
subst 14638 14642 0 14643 14792
refl 324
law 14794
subst 14637 322 0 14793 14795
subst 13133 13136 13134 14635 14796
subst 13133 13134 7554 13135 14797
refl 7362
law 14799
subst 13132 324 7554 14798 14800
subst 7539 9563 7567 13130 14801
subst 7539 7567 7537 9562 14802
subst 7538 7362 7537 14803 14800
+ 7566 7554
+ 5100 542
= 14806 1
+ 7485 7532
+ 7482 14808
+ 7482 14809
+ 7478 14810
+ 7487 14811
+ 470 7620
+ 5076 14813
+ 5076 14814
+ 5075 14815
+ 5075 14816
+ 5075 14817
+ 5075 14818
+ 5074 14819
+ 468 14820
+ 465 14821
+ 465 14822
+ 461 14823
+ 5074 14824
= 14825 1
+ 7487 14810
+ 7478 14827
+ 5074 14823
+ 461 14829
= 14830 7574
= 14829 1
+ 7487 14809
+ 7482 14833
+ 5074 14822
+ 465 14835
= 14836 7581
= 14835 1
+ 7487 14808
+ 7482 14839
+ 5074 14821
+ 465 14841
= 14842 7581
+ 5074 7594
+ 468 7635
= 14844 14845
+ 5109 8
+ 5 5187
= 14847 14848
all 14849
spec 34 7487 333
spec 14850 7485 14851
spec 14846 7532 14852
refl 14840
law 14854
subst 14843 14839 7534 14853 14855
+ 5074 7581
+ 465 7635
= 14857 14858
spec 14850 7482 14851
spec 14859 14808 14860
subst 14838 14840 7535 14856 14861
refl 14834
law 14863
subst 14837 14833 7535 14862 14864
spec 14859 14809 14860
subst 14832 14834 7536 14865 14866
refl 14828
law 14868
subst 14831 14827 7536 14867 14869
+ 5074 7574
+ 461 7635
= 14871 14872
spec 14850 7478 14851
spec 14873 14810 14874
subst 14826 14828 7537 14870 14875
+ 7565 7554
+ 7487 14877
+ 5099 542
+ 5074 14879
= 14880 7635
= 14879 1
+ 7485 7531
+ 7482 14883
+ 7482 14884
+ 7478 14885
+ 7487 14886
+ 468 14819
+ 465 14888
+ 465 14889
+ 461 14890
+ 5074 14891
= 14892 1
+ 7487 14885
+ 7478 14894
+ 5074 14890
+ 461 14896
= 14897 7574
= 14896 1
+ 7487 14884
+ 7482 14900
+ 5074 14889
+ 465 14902
= 14903 7581
= 14902 1
+ 7487 14883
+ 7482 14906
+ 5074 14888
+ 465 14908
= 14909 7581
spec 14846 7531 14852
refl 14907
law 14912
subst 14910 14906 14808 14911 14913
spec 14859 14883 14860
subst 14905 14907 14809 14914 14915
refl 14901
law 14917
subst 14904 14900 14809 14916 14918
spec 14859 14884 14860
subst 14899 14901 14810 14919 14920
refl 14895
law 14922
subst 14898 14894 14810 14921 14923
spec 14873 14885 14874
subst 14893 14895 14811 14924 14925
+ 7564 7554
+ 7487 14927
+ 5098 542
+ 5074 14929
= 14930 7635
= 14929 1
+ 7485 7530
+ 7482 14933
+ 7482 14934
+ 7478 14935
+ 7489 14936
+ 468 14818
+ 465 14938
+ 465 14939
+ 461 14940
+ 5075 14941
= 14942 1
+ 7489 14935
+ 7478 14944
+ 5075 14940
+ 461 14946
= 14947 7574
= 14946 1
+ 7489 14934
+ 7482 14950
+ 5075 14939
+ 465 14952
= 14953 7581
= 14952 1
+ 7489 14933
+ 7482 14956
+ 5075 14938
+ 465 14958
= 14959 7581
+ 5075 7594
+ 468 7648
= 14961 14962
+ 5110 8
+ 5 5215
= 14964 14965
all 14966
spec 34 7489 333
spec 14967 7485 14968
spec 14963 7530 14969
refl 14957
law 14971
subst 14960 14956 14883 14970 14972
+ 5075 7581
+ 465 7648
= 14974 14975
spec 14967 7482 14968
spec 14976 14933 14977
subst 14955 14957 14884 14973 14978
refl 14951
law 14980
subst 14954 14950 14884 14979 14981
spec 14976 14934 14977
subst 14949 14951 14885 14982 14983
refl 14945
law 14985
subst 14948 14944 14885 14984 14986
+ 5075 7574
+ 461 7648
= 14988 14989
spec 14967 7478 14968
spec 14990 14935 14991
subst 14943 14945 14886 14987 14992
+ 7563 7554
+ 7489 14994
+ 5097 542
+ 5075 14996
= 14997 7648
= 14996 1
+ 7485 7529
+ 7482 15000
+ 7482 15001
+ 7478 15002
+ 7489 15003
+ 468 14817
+ 465 15005
+ 465 15006
+ 461 15007
+ 5075 15008
= 15009 1
+ 7489 15002
+ 7478 15011
+ 5075 15007
+ 461 15013
= 15014 7574
= 15013 1
+ 7489 15001
+ 7482 15017
+ 5075 15006
+ 465 15019
= 15020 7581
= 15019 1
+ 7489 15000
+ 7482 15023
+ 5075 15005
+ 465 15025
= 15026 7581
spec 14963 7529 14969
refl 15024
law 15029
subst 15027 15023 14933 15028 15030
spec 14976 15000 14977
subst 15022 15024 14934 15031 15032
refl 15018
law 15034
subst 15021 15017 14934 15033 15035
spec 14976 15001 14977
subst 15016 15018 14935 15036 15037
refl 15012
law 15039
subst 15015 15011 14935 15038 15040
spec 14990 15002 14991
subst 15010 15012 14936 15041 15042
+ 7562 7554
+ 7489 15044
+ 5096 542
+ 5075 15046
= 15047 7648
= 15046 1
+ 7485 7528
+ 7482 15050
+ 7482 15051
+ 7478 15052
+ 7489 15053
+ 468 14816
+ 465 15055
+ 465 15056
+ 461 15057
+ 5075 15058
= 15059 1
+ 7489 15052
+ 7478 15061
+ 5075 15057
+ 461 15063
= 15064 7574
= 15063 1
+ 7489 15051
+ 7482 15067
+ 5075 15056
+ 465 15069
= 15070 7581
= 15069 1
+ 7489 15050
+ 7482 15073
+ 5075 15055
+ 465 15075
= 15076 7581
spec 14963 7528 14969
refl 15074
law 15079
subst 15077 15073 15000 15078 15080
spec 14976 15050 14977
subst 15072 15074 15001 15081 15082
refl 15068
law 15084
subst 15071 15067 15001 15083 15085
spec 14976 15051 14977
subst 15066 15068 15002 15086 15087
refl 15062
law 15089
subst 15065 15061 15002 15088 15090
spec 14990 15052 14991
subst 15060 15062 15003 15091 15092
+ 7561 7554
+ 7489 15094
+ 5095 542
+ 5075 15096
= 15097 7648
= 15096 1
+ 7485 7527
+ 7482 15100
+ 7482 15101
+ 7478 15102
+ 7489 15103
+ 468 14815
+ 465 15105
+ 465 15106
+ 461 15107
+ 5075 15108
= 15109 1
+ 7489 15102
+ 7478 15111
+ 5075 15107
+ 461 15113
= 15114 7574
= 15113 1
+ 7489 15101
+ 7482 15117
+ 5075 15106
+ 465 15119
= 15120 7581
= 15119 1
+ 7489 15100
+ 7482 15123
+ 5075 15105
+ 465 15125
= 15126 7581
spec 14963 7527 14969
refl 15124
law 15129
subst 15127 15123 15050 15128 15130
spec 14976 15100 14977
subst 15122 15124 15051 15131 15132
refl 15118
law 15134
subst 15121 15117 15051 15133 15135
spec 14976 15101 14977
subst 15116 15118 15052 15136 15137
refl 15112
law 15139
subst 15115 15111 15052 15138 15140
spec 14990 15102 14991
subst 15110 15112 15053 15141 15142
+ 7560 7554
+ 7489 15144
+ 5094 542
+ 5075 15146
= 15147 7648
= 15146 1
+ 7485 7526
+ 7482 15150
+ 7482 15151
+ 7478 15152
+ 7491 15153
+ 468 14814
+ 465 15155
+ 465 15156
+ 461 15157
+ 5076 15158
= 15159 1
+ 7491 15152
+ 7478 15161
+ 5076 15157
+ 461 15163
= 15164 7574
= 15163 1
+ 7491 15151
+ 7482 15167
+ 5076 15156
+ 465 15169
= 15170 7581
= 15169 1
+ 7491 15150
+ 7482 15173
+ 5076 15155
+ 465 15175
= 15176 7581
+ 5076 7594
+ 468 7673
= 15178 15179
+ 5111 8
+ 5 5240
= 15181 15182
all 15183
spec 34 7491 333
spec 15184 7485 15185
spec 15180 7526 15186
refl 15174
law 15188
subst 15177 15173 15100 15187 15189
+ 5076 7581
+ 465 7673
= 15191 15192
spec 15184 7482 15185
spec 15193 15150 15194
subst 15172 15174 15101 15190 15195
refl 15168
law 15197
subst 15171 15167 15101 15196 15198
spec 15193 15151 15194
subst 15166 15168 15102 15199 15200
refl 15162
law 15202
subst 15165 15161 15102 15201 15203
+ 5076 7574
+ 461 7673
= 15205 15206
spec 15184 7478 15185
spec 15207 15152 15208
subst 15160 15162 15103 15204 15209
+ 7559 7554
+ 7491 15211
+ 5093 542
+ 5076 15213
= 15214 7673
= 15213 1
+ 7485 7525
+ 7482 15217
+ 7482 15218
+ 7478 15219
+ 7491 15220
+ 468 14813
+ 465 15222
+ 465 15223
+ 461 15224
+ 5076 15225
= 15226 1
+ 7491 15219
+ 7478 15228
+ 5076 15224
+ 461 15230
= 15231 7574
= 15230 1
+ 7491 15218
+ 7482 15234
+ 5076 15223
+ 465 15236
= 15237 7581
= 15236 1
+ 7491 15217
+ 7482 15240
+ 5076 15222
+ 465 15242
= 15243 7581
spec 15180 7525 15186
refl 15241
law 15246
subst 15244 15240 15150 15245 15247
spec 15193 15217 15194
subst 15239 15241 15151 15248 15249
refl 15235
law 15251
subst 15238 15234 15151 15250 15252
spec 15193 15218 15194
subst 15233 15235 15152 15253 15254
refl 15229
law 15256
subst 15232 15228 15152 15255 15257
spec 15207 15219 15208
subst 15227 15229 15153 15258 15259
+ 7558 7554
+ 7491 15261
+ 5092 542
+ 5076 15263
= 15264 7673
= 15263 1
+ 7494 7520
+ 7493 15267
+ 7493 15268
+ 7492 15269
+ 7485 15270
+ 7482 15271
+ 7482 15272
+ 7478 15273
+ 7496 15274
+ 474 7616
+ 472 15276
+ 472 15277
+ 470 15278
+ 468 15279
+ 465 15280
+ 465 15281
+ 461 15282
+ 5078 15283
= 15284 1
+ 7496 15273
+ 7478 15286
+ 5078 15282
+ 461 15288
= 15289 7574
= 15288 1
+ 7496 15272
+ 7482 15292
+ 5078 15281
+ 465 15294
= 15295 7581
= 15294 1
+ 7496 15271
+ 7482 15298
+ 5078 15280
+ 465 15300
= 15301 7581
= 15300 1
+ 7496 15270
+ 7485 15304
+ 5078 15279
+ 468 15306
= 15307 7594
= 15306 1
+ 7496 15269
+ 7492 15310
+ 5078 15278
+ 470 15312
= 15313 7676
= 15312 1
+ 7496 15268
+ 7493 15316
+ 5078 15277
+ 472 15318
= 15319 7796
= 15318 1
+ 7496 15267
+ 7493 15322
+ 5078 15276
+ 472 15324
= 15325 7796
+ 5078 8018
+ 474 8156
= 15327 15328
spec 9633 7494 9634
spec 15329 7520 15330
refl 15323
law 15332
subst 15326 15322 7522 15331 15333
+ 5078 7796
+ 472 8156
= 15335 15336
spec 9633 7493 9634
spec 15337 15267 15338
subst 15321 15323 7523 15334 15339
refl 15317
law 15341
subst 15320 15316 7523 15340 15342
spec 15337 15268 15338
subst 15315 15317 7524 15343 15344
refl 15311
law 15346
subst 15314 15310 7524 15345 15347
+ 5078 7676
+ 470 8156
= 15349 15350
spec 9633 7492 9634
spec 15351 15269 15352
subst 15309 15311 7525 15348 15353
refl 15305
law 15355
subst 15308 15304 7525 15354 15356
+ 5078 7594
+ 468 8156
= 15358 15359
spec 9633 7485 9634
spec 15360 15270 15361
subst 15303 15305 15217 15357 15362
refl 15299
law 15364
subst 15302 15298 15217 15363 15365
+ 5078 7581
+ 465 8156
= 15367 15368
spec 9633 7482 9634
spec 15369 15271 15370
subst 15297 15299 15218 15366 15371
refl 15293
law 15373
subst 15296 15292 15218 15372 15374
spec 15369 15272 15370
subst 15291 15293 15219 15375 15376
refl 15287
law 15378
subst 15290 15286 15219 15377 15379
+ 5078 7574
+ 461 8156
= 15381 15382
spec 9633 7478 9634
spec 15383 15273 15384
subst 15285 15287 15220 15380 15385
+ 7557 7554
+ 7496 15387
+ 5091 542
+ 5078 15389
= 15390 8156
= 15389 1
+ 7494 7519
+ 7493 15393
+ 7493 15394
+ 7492 15395
+ 7485 15396
+ 7482 15397
+ 7482 15398
+ 7478 15399
+ 7498 15400
+ 474 7615
+ 472 15402
+ 472 15403
+ 470 15404
+ 468 15405
+ 465 15406
+ 465 15407
+ 461 15408
+ 5080 15409
= 15410 1
+ 7498 15399
+ 7478 15412
+ 5080 15408
+ 461 15414
= 15415 7574
= 15414 1
+ 7498 15398
+ 7482 15418
+ 5080 15407
+ 465 15420
= 15421 7581
= 15420 1
+ 7498 15397
+ 7482 15424
+ 5080 15406
+ 465 15426
= 15427 7581
= 15426 1
+ 7498 15396
+ 7485 15430
+ 5080 15405
+ 468 15432
= 15433 7594
= 15432 1
+ 7498 15395
+ 7492 15436
+ 5080 15404
+ 470 15438
= 15439 7676
= 15438 1
+ 7498 15394
+ 7493 15442
+ 5080 15403
+ 472 15444
= 15445 7796
= 15444 1
+ 7498 15393
+ 7493 15448
+ 5080 15402
+ 472 15450
= 15451 7796
+ 5080 8018
+ 474 8163
= 15453 15454
spec 9752 7494 9753
spec 15455 7519 15456
refl 15449
law 15458
subst 15452 15448 15267 15457 15459
+ 5080 7796
+ 472 8163
= 15461 15462
spec 9752 7493 9753
spec 15463 15393 15464
subst 15447 15449 15268 15460 15465
refl 15443
law 15467
subst 15446 15442 15268 15466 15468
spec 15463 15394 15464
subst 15441 15443 15269 15469 15470
refl 15437
law 15472
subst 15440 15436 15269 15471 15473
+ 5080 7676
+ 470 8163
= 15475 15476
spec 9752 7492 9753
spec 15477 15395 15478
subst 15435 15437 15270 15474 15479
refl 15431
law 15481
subst 15434 15430 15270 15480 15482
+ 5080 7594
+ 468 8163
= 15484 15485
spec 9752 7485 9753
spec 15486 15396 15487
subst 15429 15431 15271 15483 15488
refl 15425
law 15490
subst 15428 15424 15271 15489 15491
+ 5080 7581
+ 465 8163
= 15493 15494
spec 9752 7482 9753
spec 15495 15397 15496
subst 15423 15425 15272 15492 15497
refl 15419
law 15499
subst 15422 15418 15272 15498 15500
spec 15495 15398 15496
subst 15417 15419 15273 15501 15502
refl 15413
law 15504
subst 15416 15412 15273 15503 15505
+ 5080 7574
+ 461 8163
= 15507 15508
spec 9752 7478 9753
spec 15509 15399 15510
subst 15411 15413 15274 15506 15511
+ 7556 7554
+ 7498 15513
+ 5090 542
+ 5080 15515
= 15516 8163
= 15515 1
+ 7494 7518
+ 7493 15519
+ 7493 15520
+ 7492 15521
+ 7485 15522
+ 7482 15523
+ 7482 15524
+ 7478 15525
+ 7498 15526
+ 474 7614
+ 472 15528
+ 472 15529
+ 470 15530
+ 468 15531
+ 465 15532
+ 465 15533
+ 461 15534
+ 5080 15535
= 15536 1
+ 7498 15525
+ 7478 15538
+ 5080 15534
+ 461 15540
= 15541 7574
= 15540 1
+ 7498 15524
+ 7482 15544
+ 5080 15533
+ 465 15546
= 15547 7581
= 15546 1
+ 7498 15523
+ 7482 15550
+ 5080 15532
+ 465 15552
= 15553 7581
= 15552 1
+ 7498 15522
+ 7485 15556
+ 5080 15531
+ 468 15558
= 15559 7594
= 15558 1
+ 7498 15521
+ 7492 15562
+ 5080 15530
+ 470 15564
= 15565 7676
= 15564 1
+ 7498 15520
+ 7493 15568
+ 5080 15529
+ 472 15570
= 15571 7796
= 15570 1
+ 7498 15519
+ 7493 15574
+ 5080 15528
+ 472 15576
= 15577 7796
spec 15455 7518 15456
refl 15575
law 15580
subst 15578 15574 15393 15579 15581
spec 15463 15519 15464
subst 15573 15575 15394 15582 15583
refl 15569
law 15585
subst 15572 15568 15394 15584 15586
spec 15463 15520 15464
subst 15567 15569 15395 15587 15588
refl 15563
law 15590
subst 15566 15562 15395 15589 15591
spec 15477 15521 15478
subst 15561 15563 15396 15592 15593
refl 15557
law 15595
subst 15560 15556 15396 15594 15596
spec 15486 15522 15487
subst 15555 15557 15397 15597 15598
refl 15551
law 15600
subst 15554 15550 15397 15599 15601
spec 15495 15523 15496
subst 15549 15551 15398 15602 15603
refl 15545
law 15605
subst 15548 15544 15398 15604 15606
spec 15495 15524 15496
subst 15543 15545 15399 15607 15608
refl 15539
law 15610
subst 15542 15538 15399 15609 15611
spec 15509 15525 15510
subst 15537 15539 15400 15612 15613
+ 7555 7554
+ 7498 15615
+ 5089 542
+ 5080 15617
= 15618 8163
= 15617 1
+ 7494 7517
+ 7493 15621
+ 7493 15622
+ 7492 15623
+ 7485 15624
+ 7482 15625
+ 7482 15626
+ 7478 15627
+ 7500 15628
+ 474 7613
+ 472 15630
+ 472 15631
+ 470 15632
+ 468 15633
+ 465 15634
+ 465 15635
+ 461 15636
+ 5082 15637
= 15638 1
+ 7500 15627
+ 7478 15640
+ 5082 15636
+ 461 15642
= 15643 7574
= 15642 1
+ 7500 15626
+ 7482 15646
+ 5082 15635
+ 465 15648
= 15649 7581
= 15648 1
+ 7500 15625
+ 7482 15652
+ 5082 15634
+ 465 15654
= 15655 7581
= 15654 1
+ 7500 15624
+ 7485 15658
+ 5082 15633
+ 468 15660
= 15661 7594
= 15660 1
+ 7500 15623
+ 7492 15664
+ 5082 15632
+ 470 15666
= 15667 7676
= 15666 1
+ 7500 15622
+ 7493 15670
+ 5082 15631
+ 472 15672
= 15673 7796
= 15672 1
+ 7500 15621
+ 7493 15676
+ 5082 15630
+ 472 15678
= 15679 7796
+ 5082 8018
+ 474 8171
= 15681 15682
spec 9973 7494 9974
spec 15683 7517 15684
refl 15677
law 15686
subst 15680 15676 15519 15685 15687
+ 5082 7796
+ 472 8171
= 15689 15690
spec 9973 7493 9974
spec 15691 15621 15692
subst 15675 15677 15520 15688 15693
refl 15671
law 15695
subst 15674 15670 15520 15694 15696
spec 15691 15622 15692
subst 15669 15671 15521 15697 15698
refl 15665
law 15700
subst 15668 15664 15521 15699 15701
+ 5082 7676
+ 470 8171
= 15703 15704
spec 9973 7492 9974
spec 15705 15623 15706
subst 15663 15665 15522 15702 15707
refl 15659
law 15709
subst 15662 15658 15522 15708 15710
+ 5082 7594
+ 468 8171
= 15712 15713
spec 9973 7485 9974
spec 15714 15624 15715
subst 15657 15659 15523 15711 15716
refl 15653
law 15718
subst 15656 15652 15523 15717 15719
+ 5082 7581
+ 465 8171
= 15721 15722
spec 9973 7482 9974
spec 15723 15625 15724
subst 15651 15653 15524 15720 15725
refl 15647
law 15727
subst 15650 15646 15524 15726 15728
spec 15723 15626 15724
subst 15645 15647 15525 15729 15730
refl 15641
law 15732
subst 15644 15640 15525 15731 15733
+ 5082 7574
+ 461 8171
= 15735 15736
spec 9973 7478 9974
spec 15737 15627 15738
subst 15639 15641 15526 15734 15739
+ 7509 7554
+ 7500 15741
+ 5088 542
+ 5082 15743
= 15744 8171
= 15743 1
+ 7504 7508
+ 7504 15747
+ 7503 15748
+ 7503 15749
+ 7503 15750
+ 7503 15751
+ 7502 15752
+ 7502 15753
+ 7494 15754
+ 7493 15755
+ 7493 15756
+ 7492 15757
+ 7485 15758
+ 7482 15759
+ 7482 15760
+ 7478 15761
+ 7505 15762
+ 481 5087
+ 481 15764
+ 479 15765
+ 479 15766
+ 479 15767
+ 479 15768
+ 476 15769
+ 476 15770
+ 474 15771
+ 472 15772
+ 472 15773
+ 470 15774
+ 468 15775
+ 465 15776
+ 465 15777
+ 461 15778
+ 5083 15779
= 15780 1
+ 7505 15761
+ 7478 15782
+ 5083 15778
+ 461 15784
= 15785 7574
= 15784 1
+ 7505 15760
+ 7482 15788
+ 5083 15777
+ 465 15790
= 15791 7581
= 15790 1
+ 7505 15759
+ 7482 15794
+ 5083 15776
+ 465 15796
= 15797 7581
= 15796 1
+ 7505 15758
+ 7485 15800
+ 5083 15775
+ 468 15802
= 15803 7594
= 15802 1
+ 7505 15757
+ 7492 15806
+ 5083 15774
+ 470 15808
= 15809 7676
= 15808 1
+ 7505 15756
+ 7493 15812
+ 5083 15773
+ 472 15814
= 15815 7796
= 15814 1
+ 7505 15755
+ 7493 15818
+ 5083 15772
+ 472 15820
= 15821 7796
= 15820 1
+ 7505 15754
+ 7494 15824
+ 5083 15771
+ 474 15826
= 15827 8018
= 15826 1
+ 7505 15753
+ 7502 15830
+ 5083 15770
+ 476 15832
= 15833 8173
= 15832 1
+ 7505 15752
+ 7502 15836
+ 5083 15769
+ 476 15838
= 15839 8173
= 15838 1
+ 7505 15751
+ 7503 15842
+ 5083 15768
+ 479 15844
= 15845 8511
= 15844 1
+ 7505 15750
+ 7503 15848
+ 5083 15767
+ 479 15850
= 15851 8511
= 15850 1
+ 7505 15749
+ 7503 15854
+ 5083 15766
+ 479 15856
= 15857 8511
= 15856 1
+ 7505 15748
+ 7503 15860
+ 5083 15765
+ 479 15862
= 15863 8511
= 15862 1
+ 7505 15747
+ 7504 15866
+ 5083 15764
+ 481 15868
= 15869 9157
+ 5083 9157
+ 481 10087
= 15871 15872
spec 10093 7504 10094
spec 15873 7508 15874
refl 15867
law 15876
subst 15870 15866 7510 15875 15877
spec 15873 15747 15874
subst 15865 15867 7511 15878 15879
refl 15861
law 15881
subst 15864 15860 7511 15880 15882
+ 5083 8511
+ 479 10087
= 15884 15885
spec 10093 7503 10094
spec 15886 15748 15887
subst 15859 15861 7512 15883 15888
refl 15855
law 15890
subst 15858 15854 7512 15889 15891
spec 15886 15749 15887
subst 15853 15855 7513 15892 15893
refl 15849
law 15895
subst 15852 15848 7513 15894 15896
spec 15886 15750 15887
subst 15847 15849 7514 15897 15898
refl 15843
law 15900
subst 15846 15842 7514 15899 15901
spec 15886 15751 15887
subst 15841 15843 7515 15902 15903
refl 15837
law 15905
subst 15840 15836 7515 15904 15906
+ 5083 8173
+ 476 10087
= 15908 15909
spec 10093 7502 10094
spec 15910 15752 15911
subst 15835 15837 7516 15907 15912
refl 15831
law 15914
subst 15834 15830 7516 15913 15915
spec 15910 15753 15911
subst 15829 15831 7517 15916 15917
refl 15825
law 15919
subst 15828 15824 7517 15918 15920
+ 5083 8018
+ 474 10087
= 15922 15923
spec 10093 7494 10094
spec 15924 15754 15925
subst 15823 15825 15621 15921 15926
refl 15819
law 15928
subst 15822 15818 15621 15927 15929
+ 5083 7796
+ 472 10087
= 15931 15932
spec 10093 7493 10094
spec 15933 15755 15934
subst 15817 15819 15622 15930 15935
refl 15813
law 15937
subst 15816 15812 15622 15936 15938
spec 15933 15756 15934
subst 15811 15813 15623 15939 15940
refl 15807
law 15942
subst 15810 15806 15623 15941 15943
+ 5083 7676
+ 470 10087
= 15945 15946
spec 10093 7492 10094
spec 15947 15757 15948
subst 15805 15807 15624 15944 15949
refl 15801
law 15951
subst 15804 15800 15624 15950 15952
+ 5083 7594
+ 468 10087
= 15954 15955
spec 10093 7485 10094
spec 15956 15758 15957
subst 15799 15801 15625 15953 15958
refl 15795
law 15960
subst 15798 15794 15625 15959 15961
+ 5083 7581
+ 465 10087
= 15963 15964
spec 10093 7482 10094
spec 15965 15759 15966
subst 15793 15795 15626 15962 15967
refl 15789
law 15969
subst 15792 15788 15626 15968 15970
spec 15965 15760 15966
subst 15787 15789 15627 15971 15972
refl 15783
law 15974
subst 15786 15782 15627 15973 15975
+ 5083 7574
+ 461 10087
= 15977 15978
spec 10093 7478 10094
spec 15979 15761 15980
subst 15781 15783 15628 15976 15981
+ 7508 7554
+ 7505 15983
+ 5087 542
+ 5083 15985
= 15986 10087
= 15985 1
+ 7504 7507
+ 7504 15989
+ 7503 15990
+ 7503 15991
+ 7503 15992
+ 7503 15993
+ 7502 15994
+ 7502 15995
+ 7494 15996
+ 7493 15997
+ 7493 15998
+ 7492 15999
+ 7485 16000
+ 7482 16001
+ 7482 16002
+ 7478 16003
+ 7506 16004
+ 481 5086
+ 481 16006
+ 479 16007
+ 479 16008
+ 479 16009
+ 479 16010
+ 476 16011
+ 476 16012
+ 474 16013
+ 472 16014
+ 472 16015
+ 470 16016
+ 468 16017
+ 465 16018
+ 465 16019
+ 461 16020
+ 5084 16021
= 16022 1
+ 7506 16003
+ 7478 16024
+ 5084 16020
+ 461 16026
= 16027 7574
= 16026 1
+ 7506 16002
+ 7482 16030
+ 5084 16019
+ 465 16032
= 16033 7581
= 16032 1
+ 7506 16001
+ 7482 16036
+ 5084 16018
+ 465 16038
= 16039 7581
= 16038 1
+ 7506 16000
+ 7485 16042
+ 5084 16017
+ 468 16044
= 16045 7594
= 16044 1
+ 7506 15999
+ 7492 16048
+ 5084 16016
+ 470 16050
= 16051 7676
= 16050 1
+ 7506 15998
+ 7493 16054
+ 5084 16015
+ 472 16056
= 16057 7796
= 16056 1
+ 7506 15997
+ 7493 16060
+ 5084 16014
+ 472 16062
= 16063 7796
= 16062 1
+ 7506 15996
+ 7494 16066
+ 5084 16013
+ 474 16068
= 16069 8018
= 16068 1
+ 7506 15995
+ 7502 16072
+ 5084 16012
+ 476 16074
= 16075 8173
= 16074 1
+ 7506 15994
+ 7502 16078
+ 5084 16011
+ 476 16080
= 16081 8173
= 16080 1
+ 7506 15993
+ 7503 16084
+ 5084 16010
+ 479 16086
= 16087 8511
= 16086 1
+ 7506 15992
+ 7503 16090
+ 5084 16009
+ 479 16092
= 16093 8511
= 16092 1
+ 7506 15991
+ 7503 16096
+ 5084 16008
+ 479 16098
= 16099 8511
= 16098 1
+ 7506 15990
+ 7503 16102
+ 5084 16007
+ 479 16104
= 16105 8511
= 16104 1
+ 7506 15989
+ 7504 16108
+ 5084 16006
+ 481 16110
= 16111 9157
+ 5084 9157
+ 481 10207
= 16113 16114
spec 10213 7504 10214
spec 16115 7507 16116
refl 16109
law 16118
subst 16112 16108 15747 16117 16119
spec 16115 15989 16116
subst 16107 16109 15748 16120 16121
refl 16103
law 16123
subst 16106 16102 15748 16122 16124
+ 5084 8511
+ 479 10207
= 16126 16127
spec 10213 7503 10214
spec 16128 15990 16129
subst 16101 16103 15749 16125 16130
refl 16097
law 16132
subst 16100 16096 15749 16131 16133
spec 16128 15991 16129
subst 16095 16097 15750 16134 16135
refl 16091
law 16137
subst 16094 16090 15750 16136 16138
spec 16128 15992 16129
subst 16089 16091 15751 16139 16140
refl 16085
law 16142
subst 16088 16084 15751 16141 16143
spec 16128 15993 16129
subst 16083 16085 15752 16144 16145
refl 16079
law 16147
subst 16082 16078 15752 16146 16148
+ 5084 8173
+ 476 10207
= 16150 16151
spec 10213 7502 10214
spec 16152 15994 16153
subst 16077 16079 15753 16149 16154
refl 16073
law 16156
subst 16076 16072 15753 16155 16157
spec 16152 15995 16153
subst 16071 16073 15754 16158 16159
refl 16067
law 16161
subst 16070 16066 15754 16160 16162
+ 5084 8018
+ 474 10207
= 16164 16165
spec 10213 7494 10214
spec 16166 15996 16167
subst 16065 16067 15755 16163 16168
refl 16061
law 16170
subst 16064 16060 15755 16169 16171
+ 5084 7796
+ 472 10207
= 16173 16174
spec 10213 7493 10214
spec 16175 15997 16176
subst 16059 16061 15756 16172 16177
refl 16055
law 16179
subst 16058 16054 15756 16178 16180
spec 16175 15998 16176
subst 16053 16055 15757 16181 16182
refl 16049
law 16184
subst 16052 16048 15757 16183 16185
+ 5084 7676
+ 470 10207
= 16187 16188
spec 10213 7492 10214
spec 16189 15999 16190
subst 16047 16049 15758 16186 16191
refl 16043
law 16193
subst 16046 16042 15758 16192 16194
+ 5084 7594
+ 468 10207
= 16196 16197
spec 10213 7485 10214
spec 16198 16000 16199
subst 16041 16043 15759 16195 16200
refl 16037
law 16202
subst 16040 16036 15759 16201 16203
+ 5084 7581
+ 465 10207
= 16205 16206
spec 10213 7482 10214
spec 16207 16001 16208
subst 16035 16037 15760 16204 16209
refl 16031
law 16211
subst 16034 16030 15760 16210 16212
spec 16207 16002 16208
subst 16029 16031 15761 16213 16214
refl 16025
law 16216
subst 16028 16024 15761 16215 16217
+ 5084 7574
+ 461 10207
= 16219 16220
spec 10213 7478 10214
spec 16221 16003 16222
subst 16023 16025 15762 16218 16223
+ 7507 7554
+ 7506 16225
+ 5086 542
+ 5084 16227
= 16228 10207
= 16227 1
+ 7504 5078
+ 7504 16231
+ 7503 16232
+ 7503 16233
+ 7503 16234
+ 7503 16235
+ 7502 16236
+ 7502 16237
+ 7494 16238
+ 7493 16239
+ 7493 16240
+ 7492 16241
+ 7485 16242
+ 7482 16243
+ 7482 16244
+ 7478 16245
+ 7506 16246
+ 481 5085
+ 481 16248
+ 479 16249
+ 479 16250
+ 479 16251
+ 479 16252
+ 476 16253
+ 476 16254
+ 474 16255
+ 472 16256
+ 472 16257
+ 470 16258
+ 468 16259
+ 465 16260
+ 465 16261
+ 461 16262
+ 5084 16263
= 16264 1
+ 7506 16245
+ 7478 16266
+ 5084 16262
+ 461 16268
= 16269 7574
= 16268 1
+ 7506 16244
+ 7482 16272
+ 5084 16261
+ 465 16274
= 16275 7581
= 16274 1
+ 7506 16243
+ 7482 16278
+ 5084 16260
+ 465 16280
= 16281 7581
= 16280 1
+ 7506 16242
+ 7485 16284
+ 5084 16259
+ 468 16286
= 16287 7594
= 16286 1
+ 7506 16241
+ 7492 16290
+ 5084 16258
+ 470 16292
= 16293 7676
= 16292 1
+ 7506 16240
+ 7493 16296
+ 5084 16257
+ 472 16298
= 16299 7796
= 16298 1
+ 7506 16239
+ 7493 16302
+ 5084 16256
+ 472 16304
= 16305 7796
= 16304 1
+ 7506 16238
+ 7494 16308
+ 5084 16255
+ 474 16310
= 16311 8018
= 16310 1
+ 7506 16237
+ 7502 16314
+ 5084 16254
+ 476 16316
= 16317 8173
= 16316 1
+ 7506 16236
+ 7502 16320
+ 5084 16253
+ 476 16322
= 16323 8173
= 16322 1
+ 7506 16235
+ 7503 16326
+ 5084 16252
+ 479 16328
= 16329 8511
= 16328 1
+ 7506 16234
+ 7503 16332
+ 5084 16251
+ 479 16334
= 16335 8511
= 16334 1
+ 7506 16233
+ 7503 16338
+ 5084 16250
+ 479 16340
= 16341 8511
= 16340 1
+ 7506 16232
+ 7503 16344
+ 5084 16249
+ 479 16346
= 16347 8511
= 16346 1
+ 7506 16231
+ 7504 16350
+ 5084 16248
+ 481 16352
= 16353 9157
spec 16115 5078 16116
refl 16351
law 16356
subst 16354 16350 15989 16355 16357
spec 16115 16231 16116
subst 16349 16351 15990 16358 16359
refl 16345
law 16361
subst 16348 16344 15990 16360 16362
spec 16128 16232 16129
subst 16343 16345 15991 16363 16364
refl 16339
law 16366
subst 16342 16338 15991 16365 16367
spec 16128 16233 16129
subst 16337 16339 15992 16368 16369
refl 16333
law 16371
subst 16336 16332 15992 16370 16372
spec 16128 16234 16129
subst 16331 16333 15993 16373 16374
refl 16327
law 16376
subst 16330 16326 15993 16375 16377
spec 16128 16235 16129
subst 16325 16327 15994 16378 16379
refl 16321
law 16381
subst 16324 16320 15994 16380 16382
spec 16152 16236 16153
subst 16319 16321 15995 16383 16384
refl 16315
law 16386
subst 16318 16314 15995 16385 16387
spec 16152 16237 16153
subst 16313 16315 15996 16388 16389
refl 16309
law 16391
subst 16312 16308 15996 16390 16392
spec 16166 16238 16167
subst 16307 16309 15997 16393 16394
refl 16303
law 16396
subst 16306 16302 15997 16395 16397
spec 16175 16239 16176
subst 16301 16303 15998 16398 16399
refl 16297
law 16401
subst 16300 16296 15998 16400 16402
spec 16175 16240 16176
subst 16295 16297 15999 16403 16404
refl 16291
law 16406
subst 16294 16290 15999 16405 16407
spec 16189 16241 16190
subst 16289 16291 16000 16408 16409
refl 16285
law 16411
subst 16288 16284 16000 16410 16412
spec 16198 16242 16199
subst 16283 16285 16001 16413 16414
refl 16279
law 16416
subst 16282 16278 16001 16415 16417
spec 16207 16243 16208
subst 16277 16279 16002 16418 16419
refl 16273
law 16421
subst 16276 16272 16002 16420 16422
spec 16207 16244 16208
subst 16271 16273 16003 16423 16424
refl 16267
law 16426
subst 16270 16266 16003 16425 16427
spec 16221 16245 16222
subst 16265 16267 16004 16428 16429
+ 5078 7554
+ 7506 16431
+ 5085 542
+ 5084 16433
= 16434 10207
= 16433 1
+ 5078 7553
+ 7478 16437
+ 5085 541
+ 461 16439
= 16440 7574
= 16439 1
+ 5078 7552
+ 7482 16443
+ 5085 540
+ 465 16445
= 16446 7581
= 16445 1
+ 5078 7551
+ 7482 16449
+ 5085 539
+ 465 16451
= 16452 7581
= 16451 1
+ 5078 7550
+ 7485 16455
+ 5085 538
+ 468 16457
= 16458 7594
= 16457 1
+ 5078 7549
+ 7492 16461
+ 5085 537
+ 470 16463
= 16464 7676
= 16463 1
+ 5078 7548
+ 7493 16467
+ 5085 536
+ 472 16469
= 16470 7796
= 16469 1
+ 5078 7547
+ 7493 16473
+ 5085 535
+ 472 16475
= 16476 7796
= 16475 1
+ 5078 7546
+ 7494 16479
+ 5085 534
+ 474 16481
= 16482 8018
= 16481 1
+ 5078 7545
+ 7502 16485
+ 5085 533
+ 476 16487
= 16488 8173
= 16487 1
+ 5078 7544
+ 7502 16491
+ 5085 532
+ 476 16493
= 16494 8173
= 16493 1
+ 5078 7543
+ 7503 16497
+ 5085 531
+ 479 16499
= 16500 8511
= 16499 1
+ 5078 7542
+ 7503 16503
+ 5085 530
+ 479 16505
= 16506 8511
= 16505 1
+ 5078 7541
+ 7503 16509
+ 5085 529
+ 479 16511
= 16512 8511
= 16511 1
+ 5078 7540
+ 7503 16515
+ 5085 528
+ 479 16517
= 16518 8511
= 16517 1
+ 5078 7504
+ 7504 16521
+ 5085 481
+ 481 16523
= 16524 9157
spec 10410 7504 10411
refl 16522
law 16527
subst 16525 16521 16231 16526 16528
+ 5085 9157
+ 481 5243
= 16530 16531
spec 5250 7504 5251
spec 16532 7504 16533
subst 16520 16522 16232 16529 16534
refl 16516
law 16536
subst 16519 16515 16232 16535 16537
+ 5085 8511
+ 479 5243
= 16539 16540
spec 5250 7503 5251
spec 16541 7540 16542
subst 16514 16516 16233 16538 16543
refl 16510
law 16545
subst 16513 16509 16233 16544 16546
spec 16541 7541 16542
subst 16508 16510 16234 16547 16548
refl 16504
law 16550
subst 16507 16503 16234 16549 16551
spec 16541 7542 16542
subst 16502 16504 16235 16552 16553
refl 16498
law 16555
subst 16501 16497 16235 16554 16556
spec 16541 7543 16542
subst 16496 16498 16236 16557 16558
refl 16492
law 16560
subst 16495 16491 16236 16559 16561
+ 5085 8173
+ 476 5243
= 16563 16564
spec 5250 7502 5251
spec 16565 7544 16566
subst 16490 16492 16237 16562 16567
refl 16486
law 16569
subst 16489 16485 16237 16568 16570
spec 16565 7545 16566
subst 16484 16486 16238 16571 16572
refl 16480
law 16574
subst 16483 16479 16238 16573 16575
+ 5085 8018
+ 474 5243
= 16577 16578
spec 5250 7494 5251
spec 16579 7546 16580
subst 16478 16480 16239 16576 16581
refl 16474
law 16583
subst 16477 16473 16239 16582 16584
+ 5085 7796
+ 472 5243
= 16586 16587
spec 5250 7493 5251
spec 16588 7547 16589
subst 16472 16474 16240 16585 16590
refl 16468
law 16592
subst 16471 16467 16240 16591 16593
spec 16588 7548 16589
subst 16466 16468 16241 16594 16595
refl 16462
law 16597
subst 16465 16461 16241 16596 16598
+ 5085 7676
+ 470 5243
= 16600 16601
spec 5250 7492 5251
spec 16602 7549 16603
subst 16460 16462 16242 16599 16604
refl 16456
law 16606
subst 16459 16455 16242 16605 16607
+ 5085 7594
+ 468 5243
= 16609 16610
spec 5250 7485 5251
spec 16611 7550 16612
subst 16454 16456 16243 16608 16613
refl 16450
law 16615
subst 16453 16449 16243 16614 16616
+ 5085 7581
+ 465 5243
= 16618 16619
spec 5250 7482 5251
spec 16620 7551 16621
subst 16448 16450 16244 16617 16622
refl 16444
law 16624
subst 16447 16443 16244 16623 16625
spec 16620 7552 16621
subst 16442 16444 16245 16626 16627
refl 16438
law 16629
subst 16441 16437 16245 16628 16630
+ 5085 7574
+ 461 5243
= 16632 16633
spec 5250 7478 5251
spec 16634 7553 16635
subst 16436 16438 16246 16631 16636
refl 16432
law 16638
subst 16435 16431 16246 16637 16639
spec 10465 7554 10471
subst 16230 16432 16247 16640 16641
subst 16230 16247 16004 16430 16642
refl 16226
law 16644
subst 16229 16225 16004 16643 16645
spec 10480 7554 10481
subst 15988 16226 16005 16646 16647
subst 15988 16005 15762 16224 16648
refl 15984
law 16650
subst 15987 15983 15762 16649 16651
spec 10490 7554 10496
subst 15746 15984 15763 16652 16653
subst 15746 15763 15628 15982 16654
refl 15742
law 16656
subst 15745 15741 15628 16655 16657
spec 10505 7554 10511
subst 15620 15742 15629 16658 16659
subst 15620 15629 15526 15740 16660
refl 15616
law 16662
subst 15619 15615 15526 16661 16663
spec 10520 7554 10526
subst 15518 15616 15527 16664 16665
subst 15518 15527 15400 15614 16666
refl 15514
law 16668
subst 15517 15513 15400 16667 16669
spec 10535 7554 10536
subst 15392 15514 15401 16670 16671
subst 15392 15401 15274 15512 16672
refl 15388
law 16674
subst 15391 15387 15274 16673 16675
spec 10545 7554 10551
subst 15266 15388 15275 16676 16677
subst 15266 15275 15220 15386 16678
refl 15262
law 16680
subst 15265 15261 15220 16679 16681
+ 5093 1
+ 5076 10543
= 16683 16684
+ 5111 5
+ 16686 1
= 16687 15181
all 16688
spec 23 7491 333
spec 16689 7558 16690
spec 16685 7554 16691
subst 15216 15262 15221 16682 16692
subst 15216 15221 15153 15260 16693
refl 15212
law 16695
subst 15215 15211 15153 16694 16696
+ 5094 1
+ 5076 16683
= 16698 16699
spec 16689 7559 16690
spec 16700 7554 16701
subst 15149 15212 15154 16697 16702
subst 15149 15154 15103 15210 16703
refl 15145
law 16705
subst 15148 15144 15103 16704 16706
+ 5095 1
+ 5075 16698
= 16708 16709
+ 5110 5
+ 16711 1
= 16712 14964
all 16713
spec 23 7489 333
spec 16714 7560 16715
spec 16710 7554 16716
subst 15099 15145 15104 16707 16717
subst 15099 15104 15053 15143 16718
refl 15095
law 16720
subst 15098 15094 15053 16719 16721
+ 5096 1
+ 5075 16708
= 16723 16724
spec 16714 7561 16715
spec 16725 7554 16726
subst 15049 15095 15054 16722 16727
subst 15049 15054 15003 15093 16728
refl 15045
law 16730
subst 15048 15044 15003 16729 16731
+ 5097 1
+ 5075 16723
= 16733 16734
spec 16714 7562 16715
spec 16735 7554 16736
subst 14999 15045 15004 16732 16737
subst 14999 15004 14936 15043 16738
refl 14995
law 16740
subst 14998 14994 14936 16739 16741
+ 5098 1
+ 5075 16733
= 16743 16744
spec 16714 7563 16715
spec 16745 7554 16746
subst 14932 14995 14937 16742 16747
subst 14932 14937 14886 14993 16748
refl 14928
law 16750
subst 14931 14927 14886 16749 16751
+ 5099 1
+ 5074 16743
= 16753 16754
+ 5109 5
+ 16756 1
= 16757 14847
all 16758
spec 23 7487 333
spec 16759 7564 16760
spec 16755 7554 16761
subst 14882 14928 14887 16752 16762
subst 14882 14887 14811 14926 16763
refl 14878
law 16765
subst 14881 14877 14811 16764 16766
+ 5100 1
+ 5074 16753
= 16768 16769
spec 16759 7565 16760
spec 16770 7554 16771
subst 14807 14878 14812 16767 16772
subst 14807 14812 7537 14876 16773
+ 7566 7358
+ 5100 7385
= 16776 16768
= 7385 1
+ 7493 7494
+ 7493 16779
+ 7492 16780
+ 7485 16781
+ 7482 16782
+ 7482 16783
+ 7478 16784
+ 7546 16785
+ 468 1637
+ 465 16787
+ 465 16788
+ 461 16789
+ 534 16790
= 16791 1
+ 7492 13200
+ 7485 16793
+ 7482 16794
+ 7482 16795
+ 7478 16796
+ 7502 16797
+ 470 3302
+ 468 16799
+ 465 16800
+ 465 16801
+ 461 16802
+ 476 16803
= 16804 1
+ 7502 16796
+ 7478 16806
+ 476 16802
+ 461 16808
= 16809 7574
= 16808 1
+ 7502 16795
+ 7482 16812
+ 476 16801
+ 465 16814
= 16815 7581
= 16814 1
+ 7502 16794
+ 7482 16818
+ 476 16800
+ 465 16820
= 16821 7581
= 16820 1
+ 7502 16793
+ 7485 16824
+ 476 16799
+ 468 16826
= 16827 7594
= 16826 1
+ 7492 13214
+ 470 3327
= 16831 7676
refl 16830
law 16833
subst 16832 13214 7549 13243 16834
+ 476 7676
+ 470 8173
= 16836 16837
spec 8179 7492 8180
spec 16838 13200 16839
subst 16829 16830 7550 16835 16840
refl 16825
law 16842
subst 16828 16824 7550 16841 16843
spec 13249 16793 13250
subst 16823 16825 7551 16844 16845
refl 16819
law 16847
subst 16822 16818 7551 16846 16848
spec 13258 16794 13259
subst 16817 16819 7552 16849 16850
refl 16813
law 16852
subst 16816 16812 7552 16851 16853
spec 13258 16795 13259
subst 16811 16813 7553 16854 16855
refl 16807
law 16857
subst 16810 16806 7553 16856 16858
+ 476 7574
+ 461 8173
= 16860 16861
spec 8179 7478 8180
spec 16862 16796 16863
subst 16805 16807 7554 16859 16864
+ 7545 16785
+ 7502 16866
+ 533 16790
+ 476 16868
= 16869 8173
= 16868 1
+ 7492 13153
+ 7485 16872
+ 7482 16873
+ 7482 16874
+ 7478 16875
+ 7502 16876
+ 470 3228
+ 468 16878
+ 465 16879
+ 465 16880
+ 461 16881
+ 476 16882
= 16883 1
+ 7502 16875
+ 7478 16885
+ 476 16881
+ 461 16887
= 16888 7574
= 16887 1
+ 7502 16874
+ 7482 16891
+ 476 16880
+ 465 16893
= 16894 7581
= 16893 1
+ 7502 16873
+ 7482 16897
+ 476 16879
+ 465 16899
= 16900 7581
= 16899 1
+ 7502 16872
+ 7485 16903
+ 476 16878
+ 468 16905
= 16906 7594
= 16905 1
+ 7492 13279
+ 470 3409
= 16910 7676
refl 16909
law 16912
subst 16911 13279 13200 13300 16913
spec 16838 13153 16839
subst 16908 16909 16793 16914 16915
refl 16904
law 16917
subst 16907 16903 16793 16916 16918
spec 13249 16872 13250
subst 16902 16904 16794 16919 16920
refl 16898
law 16922
subst 16901 16897 16794 16921 16923
spec 13258 16873 13259
subst 16896 16898 16795 16924 16925
refl 16892
law 16927
subst 16895 16891 16795 16926 16928
spec 13258 16874 13259
subst 16890 16892 16796 16929 16930
refl 16886
law 16932
subst 16889 16885 16796 16931 16933
spec 16862 16875 16863
subst 16884 16886 16797 16934 16935
+ 7544 16785
+ 7502 16937
+ 532 16790
+ 476 16939
= 16940 8173
= 16939 1
+ 7493 13391
+ 7492 16943
+ 7485 16944
+ 7482 16945
+ 7482 16946
+ 7478 16947
+ 7503 16948
+ 472 3553
+ 470 16950
+ 468 16951
+ 465 16952
+ 465 16953
+ 461 16954
+ 479 16955
= 16956 1
+ 7503 16947
+ 7478 16958
+ 479 16954
+ 461 16960
= 16961 7574
= 16960 1
+ 7503 16946
+ 7482 16964
+ 479 16953
+ 465 16966
= 16967 7581
= 16966 1
+ 7503 16945
+ 7482 16970
+ 479 16952
+ 465 16972
= 16973 7581
= 16972 1
+ 7503 16944
+ 7485 16976
+ 479 16951
+ 468 16978
= 16979 7594
= 16978 1
+ 7503 16943
+ 7492 16982
+ 479 16950
+ 470 16984
= 16985 7676
= 16984 1
+ 7493 13400
+ 472 3569
= 16989 7796
refl 16988
law 16991
subst 16990 13400 13152 13420 16992
spec 13417 13391 13418
subst 16987 16988 13153 16993 16994
refl 16983
law 16996
subst 16986 16982 13153 16995 16997
+ 479 7676
+ 470 8511
= 16999 17000
spec 8517 7492 8518
spec 17001 16943 17002
subst 16981 16983 16872 16998 17003
refl 16977
law 17005
subst 16980 16976 16872 17004 17006
spec 13426 16944 13427
subst 16975 16977 16873 17007 17008
refl 16971
law 17010
subst 16974 16970 16873 17009 17011
spec 13435 16945 13436
subst 16969 16971 16874 17012 17013
refl 16965
law 17015
subst 16968 16964 16874 17014 17016
spec 13435 16946 13436
subst 16963 16965 16875 17017 17018
refl 16959
law 17020
subst 16962 16958 16875 17019 17021
+ 479 7574
+ 461 8511
= 17023 17024
spec 8517 7478 8518
spec 17025 16947 17026
subst 16957 16959 16876 17022 17027
+ 7543 16785
+ 7503 17029
+ 531 16790
+ 479 17031
= 17032 8511
= 17031 1
+ 7493 13356
+ 7492 17035
+ 7485 17036
+ 7482 17037
+ 7482 17038
+ 7478 17039
+ 7503 17040
+ 472 3496
+ 470 17042
+ 468 17043
+ 465 17044
+ 465 17045
+ 461 17046
+ 479 17047
= 17048 1
+ 7503 17039
+ 7478 17050
+ 479 17046
+ 461 17052
= 17053 7574
= 17052 1
+ 7503 17038
+ 7482 17056
+ 479 17045
+ 465 17058
= 17059 7581
= 17058 1
+ 7503 17037
+ 7482 17062
+ 479 17044
+ 465 17064
= 17065 7581
= 17064 1
+ 7503 17036
+ 7485 17068
+ 479 17043
+ 468 17070
= 17071 7594
= 17070 1
+ 7503 17035
+ 7492 17074
+ 479 17042
+ 470 17076
= 17077 7676
= 17076 1
+ 7493 13447
+ 472 3624
= 17081 7796
refl 17080
law 17083
subst 17082 13447 13391 13459 17084
spec 13417 13356 13418
subst 17079 17080 16943 17085 17086
refl 17075
law 17088
subst 17078 17074 16943 17087 17089
spec 17001 17035 17002
subst 17073 17075 16944 17090 17091
refl 17069
law 17093
subst 17072 17068 16944 17092 17094
spec 13426 17036 13427
subst 17067 17069 16945 17095 17096
refl 17063
law 17098
subst 17066 17062 16945 17097 17099
spec 13435 17037 13436
subst 17061 17063 16946 17100 17101
refl 17057
law 17103
subst 17060 17056 16946 17102 17104
spec 13435 17038 13436
subst 17055 17057 16947 17105 17106
refl 17051
law 17108
subst 17054 17050 16947 17107 17109
spec 17025 17039 17026
subst 17049 17051 16948 17110 17111
+ 7542 16785
+ 7503 17113
+ 530 16790
+ 479 17115
= 17116 8511
= 17115 1
+ 7493 13521
+ 7493 17119
+ 7492 17120
+ 7485 17121
+ 7482 17122
+ 7482 17123
+ 7478 17124
+ 7503 17125
+ 472 3713
+ 472 17127
+ 470 17128
+ 468 17129
+ 465 17130
+ 465 17131
+ 461 17132
+ 479 17133
= 17134 1
+ 7503 17124
+ 7478 17136
+ 479 17132
+ 461 17138
= 17139 7574
= 17138 1
+ 7503 17123
+ 7482 17142
+ 479 17131
+ 465 17144
= 17145 7581
= 17144 1
+ 7503 17122
+ 7482 17148
+ 479 17130
+ 465 17150
= 17151 7581
= 17150 1
+ 7503 17121
+ 7485 17154
+ 479 17129
+ 468 17156
= 17157 7594
= 17156 1
+ 7503 17120
+ 7492 17160
+ 479 17128
+ 470 17162
= 17163 7676
= 17162 1
+ 7503 17119
+ 7493 17166
+ 479 17127
+ 472 17168
= 17169 7796
= 17168 1
+ 7493 13525
+ 472 3720
= 17173 7796
refl 17172
law 17175
subst 17174 13525 13355 13528 17176
spec 13417 13521 13418
subst 17171 17172 13356 17177 17178
refl 17167
law 17180
subst 17170 17166 13356 17179 17181
spec 13417 17119 13418
subst 17165 17167 17035 17182 17183
refl 17161
law 17185
subst 17164 17160 17035 17184 17186
spec 17001 17120 17002
subst 17159 17161 17036 17187 17188
refl 17155
law 17190
subst 17158 17154 17036 17189 17191
spec 13426 17121 13427
subst 17153 17155 17037 17192 17193
refl 17149
law 17195
subst 17152 17148 17037 17194 17196
spec 13435 17122 13436
subst 17147 17149 17038 17197 17198
refl 17143
law 17200
subst 17146 17142 17038 17199 17201
spec 13435 17123 13436
subst 17141 17143 17039 17202 17203
refl 17137
law 17205
subst 17140 17136 17039 17204 17206
spec 17025 17124 17026
subst 17135 17137 17040 17207 17208
+ 7541 16785
+ 7503 17210
+ 529 16790
+ 479 17212
= 17213 8511
= 17212 1
+ 7493 13506
+ 7493 17216
+ 7492 17217
+ 7485 17218
+ 7482 17219
+ 7482 17220
+ 7478 17221
+ 7503 17222
+ 472 3691
+ 472 17224
+ 470 17225
+ 468 17226
+ 465 17227
+ 465 17228
+ 461 17229
+ 479 17230
= 17231 1
+ 7503 17221
+ 7478 17233
+ 479 17229
+ 461 17235
= 17236 7574
= 17235 1
+ 7503 17220
+ 7482 17239
+ 479 17228
+ 465 17241
= 17242 7581
= 17241 1
+ 7503 17219
+ 7482 17245
+ 479 17227
+ 465 17247
= 17248 7581
= 17247 1
+ 7503 17218
+ 7485 17251
+ 479 17226
+ 468 17253
= 17254 7594
= 17253 1
+ 7503 17217
+ 7492 17257
+ 479 17225
+ 470 17259
= 17260 7676
= 17259 1
+ 7503 17216
+ 7493 17263
+ 479 17224
+ 472 17265
= 17266 7796
= 17265 1
+ 7493 13538
+ 472 3737
= 17270 7796
refl 17269
law 17272
subst 17271 13538 13521 13541 17273
spec 13417 13506 13418
subst 17268 17269 17119 17274 17275
refl 17264
law 17277
subst 17267 17263 17119 17276 17278
spec 13417 17216 13418
subst 17262 17264 17120 17279 17280
refl 17258
law 17282
subst 17261 17257 17120 17281 17283
spec 17001 17217 17002
subst 17256 17258 17121 17284 17285
refl 17252
law 17287
subst 17255 17251 17121 17286 17288
spec 13426 17218 13427
subst 17250 17252 17122 17289 17290
refl 17246
law 17292
subst 17249 17245 17122 17291 17293
spec 13435 17219 13436
subst 17244 17246 17123 17294 17295
refl 17240
law 17297
subst 17243 17239 17123 17296 17298
spec 13435 17220 13436
subst 17238 17240 17124 17299 17300
refl 17234
law 17302
subst 17237 17233 17124 17301 17303
spec 17025 17221 17026
subst 17232 17234 17125 17304 17305
+ 7540 16785
+ 7503 17307
+ 528 16790
+ 479 17309
= 17310 8511
= 17309 1
+ 7494 7504
+ 7493 17313
+ 7493 17314
+ 7492 17315
+ 7485 17316
+ 7482 17317
+ 7482 17318
+ 7478 17319
+ 7504 17320
+ 474 481
+ 472 17322
+ 472 17323
+ 470 17324
+ 468 17325
+ 465 17326
+ 465 17327
+ 461 17328
+ 481 17329
= 17330 1
+ 7504 17319
+ 7478 17332
+ 481 17328
+ 461 17334
= 17335 7574
= 17334 1
+ 7504 17318
+ 7482 17338
+ 481 17327
+ 465 17340
= 17341 7581
= 17340 1
+ 7504 17317
+ 7482 17344
+ 481 17326
+ 465 17346
= 17347 7581
= 17346 1
+ 7504 17316
+ 7485 17350
+ 481 17325
+ 468 17352
= 17353 7594
= 17352 1
+ 7504 17315
+ 7492 17356
+ 481 17324
+ 470 17358
= 17359 7676
= 17358 1
+ 7504 17314
+ 7493 17362
+ 481 17323
+ 472 17364
= 17365 7796
= 17364 1
+ 7504 17313
+ 7493 17368
+ 481 17322
+ 472 17370
= 17371 7796
+ 481 8018
+ 474 9157
= 17373 17374
spec 9163 7494 9164
spec 17375 7504 17376
refl 17369
law 17378
subst 17372 17368 13506 17377 17379
+ 481 7796
+ 472 9157
= 17381 17382
spec 9163 7493 9164
spec 17383 17313 17384
subst 17367 17369 17216 17380 17385
refl 17363
law 17387
subst 17366 17362 17216 17386 17388
spec 17383 17314 17384
subst 17361 17363 17217 17389 17390
refl 17357
law 17392
subst 17360 17356 17217 17391 17393
+ 481 7676
+ 470 9157
= 17395 17396
spec 9163 7492 9164
spec 17397 17315 17398
subst 17355 17357 17218 17394 17399
refl 17351
law 17401
subst 17354 17350 17218 17400 17402
+ 481 7594
+ 468 9157
= 17404 17405
spec 9163 7485 9164
spec 17406 17316 17407
subst 17349 17351 17219 17403 17408
refl 17345
law 17410
subst 17348 17344 17219 17409 17411
+ 481 7581
+ 465 9157
= 17413 17414
spec 9163 7482 9164
spec 17415 17317 17416
subst 17343 17345 17220 17412 17417
refl 17339
law 17419
subst 17342 17338 17220 17418 17420
spec 17415 17318 17416
subst 17337 17339 17221 17421 17422
refl 17333
law 17424
subst 17336 17332 17221 17423 17425
+ 481 7574
+ 461 9157
= 17427 17428
spec 9163 7478 9164
spec 17429 17319 17430
subst 17331 17333 17222 17426 17431
+ 7504 16785
+ 7504 17433
+ 481 16790
+ 481 17435
= 17436 9157
= 17435 1
+ 7504 16784
+ 7478 17439
+ 481 16789
+ 461 17441
= 17442 7574
= 17441 1
+ 7504 16783
+ 7482 17445
+ 481 16788
+ 465 17447
= 17448 7581
= 17447 1
+ 7504 16782
+ 7482 17451
+ 481 16787
+ 465 17453
= 17454 7581
= 17453 1
+ 7504 16781
+ 7485 17457
+ 481 1637
+ 468 17459
= 17460 7594
= 17459 1
+ 7504 16780
+ 7492 17463
+ 481 1636
+ 470 17465
= 17466 7676
= 17465 1
+ 7504 16779
+ 7493 17469
+ 481 1635
+ 472 17471
= 17472 7796
= 17471 1
+ 7504 7494
+ 7493 17475
+ 481 474
+ 472 17477
= 17478 7796
+ 1 481
= 9157 17480
spec 15 7504 333
spec 17481 7494 17482
refl 17476
law 17484
subst 17479 17475 17313 17483 17485
spec 17383 7494 17384
subst 17474 17476 17314 17486 17487
refl 17470
law 17489
subst 17473 17469 17314 17488 17490
spec 17383 16779 17384
subst 17468 17470 17315 17491 17492
refl 17464
law 17494
subst 17467 17463 17315 17493 17495
spec 17397 16780 17398
subst 17462 17464 17316 17496 17497
refl 17458
law 17499
subst 17461 17457 17316 17498 17500
spec 17406 16781 17407
subst 17456 17458 17317 17501 17502
refl 17452
law 17504
subst 17455 17451 17317 17503 17505
spec 17415 16782 17416
subst 17450 17452 17318 17506 17507
refl 17446
law 17509
subst 17449 17445 17318 17508 17510
spec 17415 16783 17416
subst 17444 17446 17319 17511 17512
refl 17440
law 17514
subst 17443 17439 17319 17513 17515
spec 17429 16784 17430
subst 17438 17440 17320 17516 17517
refl 17434
law 17519
subst 17437 17433 17320 17518 17520
spec 9374 16785 9380
subst 17312 17434 17321 17521 17522
subst 17312 17321 17222 17432 17523
refl 17308
law 17525
subst 17311 17307 17222 17524 17526
spec 9389 16785 9395
subst 17215 17308 17223 17527 17528
subst 17215 17223 17125 17306 17529
refl 17211
law 17531
subst 17214 17210 17125 17530 17532
spec 9404 16785 9405
subst 17118 17211 17126 17533 17534
subst 17118 17126 17040 17209 17535
refl 17114
law 17537
subst 17117 17113 17040 17536 17538
spec 9414 16785 9415
subst 17034 17114 17041 17539 17540
subst 17034 17041 16948 17112 17541
refl 17030
law 17543
subst 17033 17029 16948 17542 17544
spec 9424 16785 9425
subst 16942 17030 16949 17545 17546
subst 16942 16949 16876 17028 17547
refl 16938
law 17549
subst 16941 16937 16876 17548 17550
spec 9434 16785 9440
subst 16871 16938 16877 17551 17552
subst 16871 16877 16797 16936 17553
refl 16867
law 17555
subst 16870 16866 16797 17554 17556
spec 9449 16785 9450
subst 16792 16867 16798 17557 17558
subst 16792 16798 7554 16865 17559
+ 7546 7357
+ 534 7384
= 17562 9447
= 7384 1
+ 16785 0
add0 16785
law 17566
+ 16785 7356
+ 16790 7383
+ 16790 1
= 17569 17570
= 7383 1
* 0 10577
spec 49 10577 333
= 7383 48
refl 7356
law 17576
subst 17575 7347 10577 11780 17577
subst 17572 17573 0 17574 17578
refl 17568
law 17580
subst 17571 7356 0 17579 17581
+ 1 7383
= 7384 17583
= 7379 1
* 306 11803
+ 11818 11816
+ 11817 17587
+ 11817 17588
+ 11796 17589
* 377 17590
= 17591 1
* 306 11791
* 306 11802
+ 17593 17594
* 377 11796
* 377 17589
+ 17596 17597
= 17598 1
+ 7478 17594
+ 461 17597
= 17601 7574
= 17597 1
* 306 11792
* 306 11801
+ 17604 17605
* 377 11817
* 377 17588
+ 17607 17608
= 17609 1
+ 7482 17605
+ 465 17608
= 17612 7581
= 17608 1
* 306 11800
+ 17604 17615
* 377 17587
+ 17607 17617
= 17618 1
+ 7482 17615
+ 465 17617
= 17621 7581
= 17617 1
* 306 11793
* 306 11799
+ 17624 17625
* 377 11818
* 377 11816
+ 17627 17628
= 17629 1
+ 7485 17625
+ 468 17628
= 17632 7594
= 17628 1
* 306 11794
* 306 11798
+ 17635 17636
* 377 7500
* 377 11815
+ 17638 17639
= 17640 1
+ 7492 17636
+ 470 17639
= 17643 7676
= 17639 1
* 306 11795
* 306 11797
+ 17646 17647
* 377 11812
* 377 11814
+ 17649 17650
= 17651 1
+ 7493 17647
+ 472 17650
= 17654 7796
= 17650 1
* 306 11796
+ 17646 17657
* 377 11813
+ 17649 17659
= 17660 1
+ 7493 17657
+ 472 17659
= 17663 7796
= 17659 1
* 5 10660
* 17 10662
= 17667 70
refl 17666
law 17669
subst 17668 10660 7490 10736 17670
* 10711 10569
spec 10715 10569 10716
* 10718 10569
* 2845 10582
= 17675 10751
refl 17674
law 17677
subst 17676 10718 10711 10723 17678
= 1 17675
spec 10730 10569 10731
subst 17680 17674 17657 17681 17678
subst 17665 17674 17672 17679 17682
subst 17665 17672 17666 17673 17683
subst 17665 17666 7494 17671 17684
refl 17662
law 17686
subst 17664 17657 7494 17685 17687
+ 1 17659
= 17660 17689
= 17649 1
* 5 10794
* 17 10796
= 17693 70
refl 17692
law 17695
subst 17694 10794 7488 10848 17696
* 10711 10567
spec 10715 10567 10716
* 10718 10567
* 2845 10580
= 17701 10856
refl 17700
law 17703
subst 17702 10718 10711 10723 17704
= 1 17701
spec 10730 10567 10731
subst 17706 17700 17646 17707 17704
subst 17691 17700 17698 17705 17708
subst 17691 17698 17692 17699 17709
subst 17691 17692 7493 17697 17710
refl 17658
law 17712
subst 17690 17646 7493 17711 17713
subst 17661 17662 16779 17688 17714
* 377 11924
+ 17649 10673
= 17716 17717
spec 10783 11795 10784
spec 17718 11796 17719
subst 17656 17658 16779 17715 17720
refl 17653
law 17722
subst 17655 17647 16779 17721 17723
+ 1 17650
= 17651 17725
refl 17648
law 17727
subst 17726 17646 7493 17711 17728
subst 17652 17653 16780 17724 17729
spec 17718 11797 17719
subst 17645 17648 16780 17730 17731
refl 17642
law 17733
subst 17644 17636 16780 17732 17734
+ 1 17639
= 17640 17736
= 17638 1
* 5 10917
* 17 10919
= 17740 70
refl 17739
law 17742
subst 17741 10917 7486 10962 17743
* 10711 10565
spec 10715 10565 10716
* 10718 10565
* 2845 7499
= 17748 10970
refl 17747
law 17750
subst 17749 10718 10711 10723 17751
= 1 17748
spec 10730 10565 10731
subst 17753 17747 17635 17754 17751
subst 17738 17747 17745 17752 17755
subst 17738 17745 17739 17746 17756
subst 17738 17739 7492 17744 17757
refl 17637
law 17759
subst 17737 17635 7492 17758 17760
subst 17641 17642 16781 17735 17761
* 377 11856
+ 17638 10673
= 17763 17764
spec 10783 11794 10784
spec 17765 11798 17766
subst 17634 17637 16781 17762 17767
refl 17631
law 17769
subst 17633 17625 16781 17768 17770
+ 1 17628
= 17629 17772
= 17627 1
* 306 10952
* 1 17775
* 377 11170
* 5 17777
= 17778 59
= 17777 1
* 1 10666
= 2286 59
refl 17781
law 17783
subst 17782 10666 7483 10707 17784
* 10740 396
spec 10744 396 10746
* 10748 396
* 2878 417
= 17789 10721
refl 17788
law 17791
subst 17790 10748 10740 10753 17792
= 1 17789
spec 10760 396 10761
subst 17794 17788 17775 17795 17792
subst 17780 17788 17786 17793 17796
subst 17780 17786 17781 17787 17797
subst 17780 17781 7484 17785 17798
refl 17776
law 17800
subst 17779 17775 7484 17799 17801
* 10740 10952
spec 10744 10952 10746
* 10748 10952
* 2878 11170
* 1 11170
= 17806 17807
refl 17805
law 17809
subst 17808 10748 10740 10753 17810
= 1 17806
spec 10760 10952 10761
subst 17812 17805 17624 17813 17810
subst 17774 17805 17803 17811 17814
subst 17774 17803 17776 17804 17815
subst 17774 17776 7485 17802 17816
refl 17626
law 17818
subst 17773 17624 7485 17817 17819
subst 17630 17631 16782 17771 17820
* 377 11854
+ 17627 10673
= 17822 17823
spec 10783 11793 10784
spec 17824 11799 17825
subst 17623 17626 16782 17821 17826
refl 17620
law 17828
subst 17622 17615 16782 17827 17829
+ 1 17617
= 17618 17831
= 17607 1
* 306 11231
* 1 17834
* 377 11233
* 5 17836
= 17837 59
= 17836 1
* 1 10800
= 2324 59
refl 17840
law 17842
subst 17841 10800 7480 10831 17843
* 10740 405
spec 10744 405 10746
* 10748 405
* 2878 477
= 17848 4557
refl 17847
law 17850
subst 17849 10748 10740 10753 17851
= 1 17848
spec 10760 405 10761
subst 17853 17847 17834 17854 17851
subst 17839 17847 17845 17852 17855
subst 17839 17845 17840 17846 17856
subst 17839 17840 7481 17844 17857
refl 17835
law 17859
subst 17838 17834 7481 17858 17860
* 10740 11231
spec 10744 11231 10746
* 10748 11231
* 2878 11233
* 1 11233
= 17865 17866
refl 17864
law 17868
subst 17867 10748 10740 10753 17869
= 1 17865
spec 10760 11231 10761
subst 17871 17864 17604 17872 17869
subst 17833 17864 17862 17870 17873
subst 17833 17862 17835 17863 17874
subst 17833 17835 7482 17861 17875
refl 17616
law 17877
subst 17832 17604 7482 17876 17878
subst 17619 17620 16783 17830 17879
* 377 11846
+ 17607 10673
= 17881 17882
spec 10783 11792 10784
spec 17883 11800 17884
subst 17614 17616 16783 17880 17885
refl 17611
law 17887
subst 17613 17605 16783 17886 17888
+ 1 17608
= 17609 17890
refl 17606
law 17892
subst 17891 17604 7482 17876 17893
subst 17610 17611 16784 17889 17894
spec 17883 11801 17884
subst 17603 17606 16784 17895 17896
refl 17600
law 17898
subst 17602 17594 16784 17897 17899
+ 1 17597
= 17598 17901
= 17596 1
* 306 11356
* 1 17904
* 377 10569
* 5 17906
= 17907 59
= 17906 1
* 1 10923
= 2379 59
refl 17910
law 17912
subst 17911 10923 7476 10944 17913
* 10740 373
spec 10744 373 10746
* 10748 373
* 2878 396
= 17918 10952
refl 17917
law 17920
subst 17919 10748 10740 10753 17921
= 1 17918
spec 10760 373 10761
subst 17923 17917 17904 17924 17921
subst 17909 17917 17915 17922 17925
subst 17909 17915 17910 17916 17926
subst 17909 17910 7477 17914 17927
refl 17905
law 17929
subst 17908 17904 7477 17928 17930
* 10740 11356
spec 10744 11356 10746
* 10748 11356
* 2878 10569
= 17935 10570
refl 17934
law 17937
subst 17936 10748 10740 10753 17938
= 1 17935
spec 10760 11356 10761
subst 17940 17934 17593 17941 17938
subst 17903 17934 17932 17939 17942
subst 17903 17932 17905 17933 17943
subst 17903 17905 7478 17931 17944
refl 17595
law 17946
subst 17902 17593 7478 17945 17947
subst 17599 17600 16785 17900 17948
* 377 11839
+ 17596 10673
= 17950 17951
spec 10783 11791 10784
spec 17952 11802 17953
subst 17592 17595 16785 17949 17954
= 7379 10673
refl 7355
law 17957
subst 17956 7343 11803 12391 17958
subst 17585 17586 16785 17955 17959
refl 7357
law 17961
subst 17584 7355 16785 17960 17962
subst 17564 17568 17565 17582 17963
subst 17564 17565 16785 17567 17964
refl 17561
law 17966
subst 17563 7357 16785 17965 17967
+ 1 7384
= 7385 17969
= 7371 1
+ 7503 7504
+ 7503 17972
+ 7502 17973
+ 17974 17974
= 1708 1
+ 17973 17974
+ 7502 17977
= 1715 8173
= 1714 1
+ 7502 7543
+ 7503 17981
+ 479 8173
+ 476 8511
= 17983 17984
spec 8517 7502 8518
spec 17985 7543 17986
+ 17972 17974
+ 7503 17988
= 1736 8511
= 1735 1
+ 7502 7542
+ 7503 17992
spec 17985 7542 17986
+ 7504 17974
+ 7503 17995
= 1745 8511
= 1744 1
+ 7504 17973
+ 7502 17999
= 1751 8173
= 1750 1
+ 7504 17972
+ 7503 18003
= 1757 8511
+ 481 8511
+ 479 9157
= 18006 18007
spec 9163 7503 9164
spec 18008 7504 18009
refl 18004
law 18011
subst 18005 18003 7541 18010 18012
spec 18008 17972 18009
subst 18002 18004 7542 18013 18014
refl 18000
law 18016
subst 18001 17999 7542 18015 18017
+ 481 8173
+ 476 9157
= 18019 18020
spec 9163 7502 9164
spec 18021 17973 18022
subst 17998 18000 17992 18018 18023
refl 17996
law 18025
subst 17997 17995 17992 18024 18026
+ 1705 1
= 18028 18007
spec 9393 7504 9394
spec 18029 17974 18030
subst 17991 17996 17993 18027 18031
subst 17991 17993 17981 17994 18032
refl 17989
law 18034
subst 17990 17988 17981 18033 18035
+ 1706 1
+ 479 18028
= 18037 18038
spec 9393 17972 9394
spec 18039 17974 18040
subst 17980 17989 17982 18036 18041
subst 17980 17982 7545 17987 18042
refl 17978
law 18044
subst 17979 17977 7545 18043 18045
+ 1707 1
+ 476 18037
= 18047 18048
spec 9438 17973 9439
spec 18049 17974 18050
subst 17976 17978 7546 18046 18051
+ 17974 7353
+ 1707 7370
= 18054 18047
= 7370 1
* 12908 12636
* 12910 12638
= 18058 1
+ 7502 7503
+ 18060 17972
+ 476 479
+ 18062 1
= 18063 17984
spec 9438 7503 9439
spec 18064 17972 18065
* 384 12636
* 4249 12636
+ 18067 18068
* 405 12638
* 3805 12638
+ 18070 18071
= 18072 1
+ 18060 18068
+ 18062 18071
= 18075 18063
= 18071 1
* 4249 12635
* 4249 4324
+ 18078 18079
* 3805 4249
* 3805 3851
+ 18081 18082
= 18083 1
+ 7503 18079
+ 479 18082
= 18086 8511
= 18082 1
* 102 7499
* 117 5081
= 18090 1
* 312 396
* 384 1
* 102 237
= 18093 18094
spec 2057 102 2058
spec 18095 396 18096
* 313 396
* 385 417
= 18099 10721
refl 18098
law 18101
subst 18100 313 312 14549 18102
= 1 18099
* 385 1
* 117 239
= 18105 18106
spec 1874 17 1875
spec 18107 396 18108
subst 18104 18098 18089 18109 18102
subst 18091 18098 18092 18103 18110
subst 18091 18092 7504 18097 18111
* 102 11708
* 117 5873
= 18114 237
refl 18113
law 18116
subst 18115 11708 7499 12681 18117
spec 4253 4324 4254
subst 18088 18113 18089 18118 18119
subst 18088 18089 7504 18112 18120
refl 18085
law 18122
subst 18087 18079 7504 18121 18123
+ 1 18082
= 18083 18125
= 18081 1
* 102 7497
* 117 5079
= 18129 1
* 312 405
spec 18095 405 18096
* 313 405
* 385 477
= 18134 4557
refl 18133
law 18136
subst 18135 313 312 14549 18137
= 1 18134
spec 18107 405 18108
subst 18139 18133 18128 18140 18137
subst 18130 18133 18131 18138 18141
subst 18130 18131 7503 18132 18142
* 102 12693
* 117 12695
= 18145 237
refl 18144
law 18147
subst 18146 12693 7497 12718 18148
spec 4253 12635 4254
subst 18127 18144 18128 18149 18150
subst 18127 18128 7503 18143 18151
refl 18080
law 18153
subst 18126 18078 7503 18152 18154
subst 18084 18085 17972 18124 18155
* 3805 12728
+ 18081 4251
= 18157 18158
spec 12967 12635 12968
spec 18159 4324 18160
subst 18077 18080 17972 18156 18161
refl 18074
law 18163
subst 18076 18068 17972 18162 18164
+ 1 18071
= 18072 18166
= 18070 1
* 384 12635
* 384 4324
+ 18169 18170
* 405 4249
* 405 3851
+ 18172 18173
= 18174 1
+ 7502 18170
+ 476 18173
= 18177 8173
= 18173 1
* 102 12756
* 117 6115
= 18181 237
refl 18180
law 18183
subst 18182 12756 7497 12780 18184
spec 1870 4324 1876
subst 18179 18180 18128 18185 18186
subst 18179 18128 7503 18143 18187
refl 18176
law 18189
subst 18178 18170 7503 18188 18190
+ 1 18173
= 18174 18192
= 18172 1
* 102 7495
* 117 5077
= 18196 1
* 312 373
spec 18095 373 18096
* 313 373
* 385 396
= 18201 10952
refl 18200
law 18203
subst 18202 313 312 14549 18204
= 1 18201
spec 18107 373 18108
subst 18206 18200 18195 18207 18204
subst 18197 18200 18198 18205 18208
subst 18197 18198 7502 18199 18209
* 102 12792
* 117 6350
= 18212 237
refl 18211
law 18214
subst 18213 12792 7495 12807 18215
spec 1870 12635 1876
subst 18194 18211 18195 18216 18217
subst 18194 18195 7502 18210 18218
refl 18171
law 18220
subst 18193 18169 7502 18219 18221
subst 18175 18176 18060 18191 18222
* 405 12728
+ 18172 1868
= 18224 18225
spec 1896 12635 1897
spec 18226 4324 18227
subst 18168 18171 18060 18223 18228
refl 18069
law 18230
subst 18167 18067 18060 18229 18231
subst 18073 18074 18061 18165 18232
spec 13055 12636 13056
subst 18059 18069 18061 18233 18234
subst 18059 18061 17974 18066 18235
* 12908 7333
* 12910 7366
= 18238 13053
refl 18237
law 18240
subst 18239 7333 12636 12891 18241
= 7370 12895
refl 7353
law 18244
subst 18243 7329 12908 13107 18245
subst 18056 18237 18057 18242 18246
subst 18056 18057 17974 18236 18247
refl 18053
law 18249
subst 18055 7353 17974 18248 18250
+ 1 7370
= 7371 18252
= 7369 1
* 12636 12908
* 12638 12910
= 18256 1
* 12635 12908
* 4324 12908
+ 18258 18259
* 4249 12910
* 3851 12910
+ 18261 18262
= 18263 1
+ 18060 18259
+ 18062 18262
= 18266 18063
= 18262 1
* 4324 384
+ 18269 13598
* 3851 405
+ 18271 3852
= 18272 1
+ 7503 13598
+ 479 3852
= 18275 8511
= 3852 1
subst 18277 13593 7504 13597 13599
refl 18274
law 18279
subst 18276 13598 7504 18278 18280
+ 1 3852
= 18272 18282
= 18271 1
* 17 4568
* 102 4570
= 18286 239
refl 18285
law 18288
subst 18287 4568 4527 4593 18289
spec 4328 384 4329
subst 18284 18285 7503 18290 18291
refl 18270
law 18293
subst 18283 18269 7503 18292 18294
subst 18273 18274 17972 18281 18295
* 3851 2675
+ 18271 4326
= 18297 18298
spec 12736 384 12737
spec 18299 4249 18300
subst 18268 18270 17972 18296 18301
refl 18265
law 18303
subst 18267 18259 17972 18302 18304
+ 1 18262
= 18263 18306
= 18261 1
+ 14108 13883
+ 4553 4250
= 18310 1
+ 7502 13883
+ 476 4250
= 18313 8173
= 4250 1
subst 18315 13878 7503 13882 13884
refl 18312
law 18317
subst 18314 13883 7503 18316 18318
+ 1 4250
= 18310 18320
= 4553 1
subst 18322 14103 7502 14107 14109
refl 18309
law 18324
subst 18321 14108 7502 18323 18325
subst 18311 18312 18060 18319 18326
* 4249 2675
+ 4553 12761
= 18328 18329
spec 12824 384 12825
spec 18330 4249 18331
subst 18308 18309 18060 18327 18332
refl 18260
law 18334
subst 18307 18258 18060 18333 18335
subst 18264 18265 18061 18305 18336
spec 12835 12908 12842
subst 18257 18260 18061 18337 18338
subst 18257 18061 17974 18066 18339
* 12636 7329
* 12638 7368
= 18342 12833
refl 18341
law 18344
subst 18343 7329 12908 13107 18345
= 7369 13111
refl 7352
law 18348
subst 18347 7333 12636 12891 18349
subst 18254 18341 18255 18346 18350
subst 18254 18255 17974 18340 18351
refl 7354
law 18353
subst 18253 7352 17974 18352 18354
subst 17971 18053 17975 18251 18355
subst 17971 17975 7546 18052 18356
refl 7358
law 18358
subst 17970 7354 7546 18357 18359
subst 16778 17561 16786 17968 18360
subst 16778 16786 7554 17560 18361
refl 16775
law 18363
subst 16777 7358 7554 18362 18364
+ 1 7385
= 7386 18366
= 441 1
+ 7566 0
add0 7566
law 18370
+ 7566 319
= 5108 16768
= 440 1
* 0 13145
spec 49 13145 333
= 440 48
refl 319
law 18378
subst 18377 318 13145 14557 18379
subst 18374 18375 0 18376 18380
refl 18372
law 18382
subst 18373 319 0 18381 18383
+ 1 440
= 441 18385
= 439 1
* 13141 14641
= 5151 1
+ 7496 7505
+ 7487 18390
+ 7487 18391
+ 7491 12415
+ 7491 18393
+ 7489 18394
+ 7489 18395
+ 7489 18396
+ 7489 18397
+ 18392 18398
= 5168 1
+ 18391 18398
+ 7487 18401
= 5184 7635
= 5183 1
+ 18390 18398
+ 7487 18405
= 5191 7635
= 5190 1
+ 7505 18398
+ 7496 18409
= 5284 8156
= 5283 1
+ 7505 18397
+ 7489 18413
= 5290 7648
= 5289 1
+ 7505 18396
+ 7489 18417
= 5296 7648
= 5295 1
+ 7505 18395
+ 7489 18421
= 5302 7648
= 5301 1
+ 7505 18394
+ 7489 18425
= 5308 7648
= 5307 1
+ 7505 18393
+ 7491 18429
= 5314 7673
= 5313 1
+ 7491 12421
= 5320 7673
refl 18433
law 18435
subst 18434 12421 7557 12451 18436
spec 10089 12415 10095
subst 18432 18433 9584 18437 18438
refl 18430
law 18440
subst 18431 18429 9584 18439 18441
spec 10089 18393 10095
subst 18428 18430 9585 18442 18443
refl 18426
law 18445
subst 18427 18425 9585 18444 18446
spec 10107 18394 10108
subst 18424 18426 9586 18447 18448
refl 18422
law 18450
subst 18423 18421 9586 18449 18451
spec 10107 18395 10108
subst 18420 18422 9587 18452 18453
refl 18418
law 18455
subst 18419 18417 9587 18454 18456
spec 10107 18396 10108
subst 18416 18418 9588 18457 18458
refl 18414
law 18460
subst 18415 18413 9588 18459 18461
spec 10107 18397 10108
subst 18412 18414 9589 18462 18463
refl 18410
law 18465
subst 18411 18409 9589 18464 18466
+ 5156 1
= 18468 12456
spec 10549 7505 10550
spec 18469 18398 18470
subst 18408 18410 9603 18467 18471
subst 18408 9603 7564 9665 18472
refl 18406
law 18474
subst 18407 18405 7564 18473 18475
+ 5157 1
+ 5074 18468
= 18477 18478
spec 16759 18390 16760
spec 18479 18398 18480
subst 18404 18406 7565 18476 18481
refl 18402
law 18483
subst 18403 18401 7565 18482 18484
+ 5158 1
+ 5074 18477
= 18486 18487
spec 16759 18391 16760
spec 18488 18398 18489
subst 18400 18402 7566 18485 18490
* 373 14641
* 13140 14641
+ 18492 18493
= 5445 1
+ 18392 18493
= 5450 18486
= 5444 1
+ 7498 7506
+ 7489 18499
+ 7489 18500
+ 7491 12468
+ 7491 18502
+ 7489 18503
+ 7489 18504
+ 18501 18505
= 5463 1
+ 18500 18505
+ 7489 18508
= 5476 7648
= 5475 1
+ 18499 18505
+ 7489 18512
= 5482 7648
= 5481 1
+ 7491 12414
+ 7491 18516
+ 7489 18517
+ 7489 18518
+ 7498 18519
= 5491 1
+ 7498 18518
+ 7489 18522
= 5499 7648
= 5498 1
+ 7498 18517
+ 7489 18526
= 5505 7648
= 5504 1
+ 7498 18516
+ 7491 18530
= 5511 7673
spec 9748 12414 9754
refl 18531
law 18534
subst 18532 18530 18393 18533 18535
spec 9748 18516 9754
subst 18529 18531 18394 18536 18537
refl 18527
law 18539
subst 18528 18526 18394 18538 18540
spec 9766 18517 9767
subst 18525 18527 18395 18541 18542
refl 18523
law 18544
subst 18524 18522 18395 18543 18545
spec 9766 18518 9767
subst 18521 18523 18396 18546 18547
+ 7506 18505
+ 7498 18549
= 5548 8163
= 5547 1
+ 7506 18504
+ 7489 18553
= 5554 7648
= 5553 1
+ 7506 18503
+ 7489 18557
= 5560 7648
= 5559 1
+ 7506 18502
+ 7491 18561
= 5566 7673
= 5565 1
+ 7491 12482
= 5572 7673
refl 18565
law 18567
subst 18566 12482 12414 12503 18568
spec 10209 12468 10215
subst 18564 18565 18516 18569 18570
refl 18562
law 18572
subst 18563 18561 18516 18571 18573
spec 10209 18502 10215
subst 18560 18562 18517 18574 18575
refl 18558
law 18577
subst 18559 18557 18517 18576 18578
spec 10227 18503 10228
subst 18556 18558 18518 18579 18580
refl 18554
law 18582
subst 18555 18553 18518 18581 18583
spec 10227 18504 10228
subst 18552 18554 18519 18584 18585
refl 18550
law 18587
subst 18551 18549 18519 18586 18588
+ 5454 1
= 18590 12499
spec 10524 7506 10525
spec 18591 18505 18592
subst 18515 18550 18520 18589 18593
subst 18515 18520 18396 18548 18594
refl 18513
law 18596
subst 18514 18512 18396 18595 18597
+ 5455 1
+ 5075 18590
= 18599 18600
spec 16714 18499 16715
spec 18601 18505 18602
subst 18511 18513 18397 18598 18603
refl 18509
law 18605
subst 18510 18508 18397 18604 18606
+ 5456 1
+ 5075 18599
= 18608 18609
spec 16714 18500 16715
spec 18610 18505 18611
subst 18507 18509 18398 18607 18612
* 405 14641
* 13139 14641
+ 18614 18615
= 5673 1
+ 18501 18615
= 5678 18608
= 5672 1
+ 7491 12524
+ 7491 18621
+ 18501 18622
= 5685 1
+ 18500 18622
+ 7489 18625
= 5692 7648
= 5691 1
+ 18499 18622
+ 7489 18629
= 5698 7648
= 5697 1
+ 7491 12467
+ 7491 18633
+ 7498 18634
= 5705 1
+ 7498 18633
+ 7491 18637
= 5711 7673
spec 9748 12467 9754
refl 18638
law 18641
subst 18639 18637 18502 18640 18642
spec 9748 18633 9754
subst 18636 18638 18503 18643 18644
+ 7506 18622
+ 7498 18646
= 5722 8163
= 5721 1
+ 7506 18621
+ 7491 18650
= 5728 7673
= 5727 1
+ 7491 12546
= 5734 7673
refl 18654
law 18656
subst 18655 12546 12467 12550 18657
spec 10209 12524 10215
subst 18653 18654 18633 18658 18659
refl 18651
law 18661
subst 18652 18650 18633 18660 18662
spec 10209 18621 10215
subst 18649 18651 18634 18663 18664
refl 18647
law 18666
subst 18648 18646 18634 18665 18667
spec 18591 18622 18592
subst 18632 18647 18635 18668 18669
subst 18632 18635 18503 18645 18670
refl 18630
law 18672
subst 18631 18629 18503 18671 18673
spec 18601 18622 18602
subst 18628 18630 18504 18674 18675
refl 18626
law 18677
subst 18627 18625 18504 18676 18678
spec 18610 18622 18611
subst 18624 18626 18505 18679 18680
* 396 14641
+ 18614 18682
= 5766 1
+ 18501 18682
= 5770 18608
= 5765 1
* 396 14639
* 396 14640
+ 18688 18689
= 5776 1
+ 7491 18689
= 5781 7673
= 5775 1
* 396 2831
+ 18688 18695
= 5786 1
+ 7491 18695
= 5790 7673
= 5785 1
* 396 300
+ 18701 6274
= 5796 1
+ 7500 6274
= 5801 8171
refl 18704
law 18706
subst 18705 6274 5078 6410 18707
+ 1 5795
= 5796 18709
= 5794 1
* 17 4324
* 191 18712
= 5869 1
* 4331 4324
* 1 3851
= 5897 18716
refl 18715
law 18718
subst 18717 4331 4324 4335 18719
= 1 5897
spec 4342 4324 4343
subst 18721 18715 18713 18722 18719
subst 18714 18715 12328 18720 18723
subst 18714 12328 12351 12685 18724
subst 18714 12351 7500 12684 18725
* 191 300
* 191 18727
= 5911 2091
= 5910 1
* 17 4331
= 5916 239
refl 18731
law 18733
subst 18732 4331 4324 4335 18734
* 4324 17
spec 4328 17 4329
* 4331 17
= 5924 2812
refl 18738
law 18740
subst 18739 4331 4324 4335 18741
= 1 5924
spec 4342 17 4343
subst 18743 18738 18727 18744 18741
subst 18730 18738 18736 18742 18745
subst 18730 18736 18731 18737 18746
subst 18730 18731 18712 18735 18747
refl 18728
law 18749
subst 18729 18727 18712 18748 18750
spec 4599 300 4600
subst 18711 18728 18713 18751 18752
subst 18711 18713 7500 18726 18753
refl 18702
law 18755
subst 18710 18701 7500 18754 18756
subst 18703 18704 12524 18708 18757
* 417 2924
+ 5794 4597
= 18759 18760
spec 4620 300 4621
spec 18761 299 18762
subst 18700 18702 12524 18758 18763
refl 18698
law 18765
subst 18699 18695 12524 18764 18766
+ 1 5785
= 5786 18768
= 5774 1
* 1 13661
* 191 18771
= 5960 1
* 1 13665
= 5964 59
refl 18774
law 18776
subst 18775 13665 7490 13681 18777
* 2944 13661
spec 11203 13661 11204
* 243 13661
= 5972 13688
refl 18781
law 18783
subst 18782 243 2944 11209 18784
= 1 5972
spec 3825 13661 11214
subst 18786 18781 18772 18787 18784
subst 18773 18781 18779 18785 18788
subst 18773 18779 18774 18780 18789
subst 18773 18774 7491 18778 18790
* 191 14639
* 191 18792
= 5985 2091
= 5984 1
* 1 13703
= 5990 59
refl 18796
law 18798
subst 18797 13703 13661 13718 18799
* 2944 10711
spec 11203 10711 11204
* 243 10711
= 5998 13725
refl 18803
law 18805
subst 18804 243 2944 11209 18806
= 1 5998
spec 3825 10711 11214
subst 18808 18803 18792 18809 18806
subst 18795 18803 18801 18807 18810
subst 18795 18801 18796 18802 18811
subst 18795 18796 18771 18800 18812
refl 18793
law 18814
subst 18794 18792 18771 18813 18815
spec 4599 14639 4600
subst 18770 18793 18772 18816 18817
subst 18770 18772 7491 18791 18818
refl 18696
law 18820
subst 18769 18688 7491 18819 18821
subst 18697 18698 18621 18767 18822
* 417 14655
+ 5774 4597
= 18824 18825
spec 4620 14639 4621
spec 18826 2831 18827
subst 18694 18696 18621 18823 18828
refl 18692
law 18830
subst 18693 18689 18621 18829 18831
+ 1 5775
= 5776 18833
refl 18690
law 18835
subst 18834 18688 7491 18819 18836
subst 18691 18692 18622 18832 18837
spec 18826 14640 18827
subst 18687 18690 18622 18838 18839
refl 18685
law 18841
subst 18686 18682 18622 18840 18842
+ 1 5765
= 5766 18844
= 5671 1
* 405 14639
* 405 14640
+ 18847 18848
= 6045 1
+ 7489 18848
= 6050 7648
= 6044 1
* 405 2831
+ 18847 18854
= 6055 1
+ 7489 18854
= 6059 7648
= 6054 1
* 405 300
* 405 299
+ 18860 18861
= 6065 1
+ 7498 18861
= 6070 8163
= 6064 1
* 117 6347
= 6074 1
* 385 4249
= 6085 6372
refl 18869
law 18871
subst 18870 385 384 2947 18872
= 1 6085
spec 13001 4249 13002
subst 18874 18869 18867 18875 18872
subst 18868 18869 12979 18873 18876
subst 18868 12979 12988 13010 18877
subst 18868 12988 7506 13009 18878
* 117 6383
= 6097 243
refl 18880
law 18882
subst 18881 6383 6347 6404 18883
spec 4225 299 4226
subst 18866 18880 18867 18884 18885
subst 18866 18867 7506 18879 18886
refl 18864
law 18888
subst 18865 18861 7506 18887 18889
+ 1 6064
= 6065 18891
= 6063 1
* 117 18712
= 6112 1
* 123 4324
= 6139 18716
refl 18896
law 18898
subst 18897 123 12635 12768 18899
= 1 6139
spec 12775 4324 12776
subst 18901 18896 18894 18902 18899
subst 18895 18896 12748 18900 18903
subst 18895 12748 12757 12784 18904
subst 18895 12757 7498 12783 18905
* 117 18727
= 6151 243
refl 18907
law 18909
subst 18908 18727 18712 18748 18910
spec 4225 300 4226
subst 18893 18907 18894 18911 18912
subst 18893 18894 7498 18906 18913
refl 18862
law 18915
subst 18892 18860 7498 18914 18916
subst 18863 18864 18499 18890 18917
* 477 2924
+ 6063 1893
= 18919 18920
spec 13920 300 13921
spec 18921 299 18922
subst 18859 18862 18499 18918 18923
refl 18857
law 18925
subst 18858 18854 18499 18924 18926
+ 1 6054
= 6055 18928
= 6043 1
* 117 18771
= 6176 1
* 1 13933
= 6179 59
refl 18933
law 18935
subst 18934 13933 7488 13948 18936
* 5926 13661
spec 11324 13661 11325
* 237 13661
= 6187 13688
refl 18940
law 18942
subst 18941 237 5926 11330 18943
= 1 6187
spec 1873 13661 11335
subst 18945 18940 18931 18946 18943
subst 18932 18940 18938 18944 18947
subst 18932 18938 18933 18939 18948
subst 18932 18933 7489 18937 18949
* 117 18792
= 6199 243
refl 18951
law 18953
subst 18952 18792 18771 18813 18954
spec 4225 14639 4226
subst 18930 18951 18931 18955 18956
subst 18930 18931 7489 18950 18957
refl 18855
law 18959
subst 18929 18847 7489 18958 18960
subst 18856 18857 18500 18927 18961
* 477 14655
+ 6043 1893
= 18963 18964
spec 13920 14639 13921
spec 18965 2831 18966
subst 18853 18855 18500 18962 18967
refl 18851
law 18969
subst 18852 18848 18500 18968 18970
+ 1 6044
= 6045 18972
refl 18849
law 18974
subst 18973 18847 7489 18958 18975
subst 18850 18851 18501 18971 18976
spec 18965 14640 18966
subst 18846 18849 18501 18977 18978
refl 18683
law 18980
subst 18845 18614 18501 18979 18981
subst 18684 18685 18623 18843 18982
spec 14047 14641 14054
subst 18620 18683 18623 18983 18984
subst 18620 18623 18505 18681 18985
refl 18618
law 18987
subst 18619 18615 18505 18986 18988
+ 1 5672
= 5673 18990
refl 18616
law 18992
subst 18991 18614 18501 18979 18993
subst 18617 18618 18506 18989 18994
spec 14069 14641 14070
subst 18498 18616 18506 18995 18996
subst 18498 18506 18398 18613 18997
refl 18496
law 18999
subst 18497 18493 18398 18998 19000
+ 1 5444
= 5445 19002
= 5443 1
* 373 14639
* 373 14640
+ 19005 19006
= 6256 1
+ 7487 19006
= 6261 7635
= 6255 1
* 373 2831
+ 19005 19012
= 6266 1
+ 7487 19012
= 6270 7635
= 6265 1
* 373 300
* 373 299
+ 19018 19019
= 6276 1
+ 7496 19019
= 6280 8156
= 6275 1
* 102 384
* 117 19025
= 6285 1
* 385 384
= 6297 11231
refl 19028
law 19030
subst 19029 385 384 2947 19031
= 1 6297
spec 13001 384 13002
subst 19033 19028 19026 19034 19031
subst 19027 19028 12978 19032 19035
subst 19027 12978 13019 13037 19036
subst 19027 13019 7505 13036 19037
* 117 299
* 117 19039
= 6310 243
= 6309 1
* 102 385
= 6315 237
refl 19043
law 19045
subst 19044 385 384 2947 19046
* 384 102
spec 1870 102 1876
* 385 102
= 6323 5926
refl 19050
law 19052
subst 19051 385 384 2947 19053
= 1 6323
spec 13001 102 13002
subst 19055 19050 19039 19056 19053
subst 19042 19050 19048 19054 19057
subst 19042 19048 19043 19049 19058
subst 19042 19043 19025 19047 19059
refl 19040
law 19061
subst 19041 19039 19025 19060 19062
spec 6782 299 6783
subst 19024 19040 19026 19063 19064
subst 19024 19026 7505 19038 19065
refl 19022
law 19067
subst 19023 19019 7505 19066 19068
+ 1 6275
= 6276 19070
= 6274 1
* 17 12635
* 117 19073
= 6348 1
* 123 12635
* 1 4249
= 6371 19077
refl 19076
law 19079
subst 19078 123 12635 12768 19080
= 1 6371
spec 12775 12635 12776
subst 19082 19076 19074 19083 19080
subst 19075 19076 12747 19081 19084
subst 19075 12747 12793 12811 19085
subst 19075 12793 7496 12810 19086
* 117 300
* 117 19088
= 6384 243
= 6383 1
* 17 123
= 6387 239
refl 19092
law 19094
subst 19093 123 12635 12768 19095
* 12635 17
spec 12763 17 12764
* 123 17
= 6394 2812
refl 19099
law 19101
subst 19100 123 12635 12768 19102
= 1 6394
spec 12775 17 12776
subst 19104 19099 19088 19105 19102
subst 19091 19099 19097 19103 19106
subst 19091 19097 19092 19098 19107
subst 19091 19092 19073 19096 19108
refl 19089
law 19110
subst 19090 19088 19073 19109 19111
spec 6782 300 6783
subst 19072 19089 19074 19112 19113
subst 19072 19074 7496 19087 19114
refl 19020
law 19116
subst 19071 19018 7496 19115 19117
subst 19021 19022 18390 19069 19118
* 396 2924
+ 6274 6780
= 19120 19121
spec 6802 300 6803
spec 19122 299 19123
subst 19017 19020 18390 19119 19124
refl 19015
law 19126
subst 19016 19012 18390 19125 19127
+ 1 6265
= 6266 19129
= 6254 1
* 1 14170
* 117 19132
= 6428 1
* 1 14174
= 6432 59
refl 19135
law 19137
subst 19136 14174 7486 14190 19138
* 5926 14170
spec 11324 14170 11325
* 237 14170
= 6440 14197
refl 19142
law 19144
subst 19143 237 5926 11330 19145
= 1 6440
spec 1873 14170 11335
subst 19147 19142 19133 19148 19145
subst 19134 19142 19140 19146 19149
subst 19134 19140 19135 19141 19150
subst 19134 19135 7487 19139 19151
* 117 14639
* 117 19153
= 6453 243
= 6452 1
* 1 14212
= 6458 59
refl 19157
law 19159
subst 19158 14212 14170 14227 19160
* 5926 10711
spec 11324 10711 11325
* 237 10711
= 6466 13725
refl 19164
law 19166
subst 19165 237 5926 11330 19167
= 1 6466
spec 1873 10711 11335
subst 19169 19164 19153 19170 19167
subst 19156 19164 19162 19168 19171
subst 19156 19162 19157 19163 19172
subst 19156 19157 19132 19161 19173
refl 19154
law 19175
subst 19155 19153 19132 19174 19176
spec 6782 14639 6783
subst 19131 19154 19133 19177 19178
subst 19131 19133 7487 19152 19179
refl 19013
law 19181
subst 19130 19005 7487 19180 19182
subst 19014 19015 18391 19128 19183
* 396 14655
+ 6254 6780
= 19185 19186
spec 6802 14639 6803
spec 19187 2831 19188
subst 19011 19013 18391 19184 19189
refl 19009
law 19191
subst 19010 19006 18391 19190 19192
+ 1 6255
= 6256 19194
refl 19007
law 19196
subst 19195 19005 7487 19180 19197
subst 19008 19009 18392 19193 19198
spec 19187 14640 19188
subst 19004 19007 18392 19199 19200
refl 18494
law 19202
subst 19003 18492 18392 19201 19203
subst 18495 18496 18399 19001 19204
spec 14361 14641 14368
subst 18389 18494 18399 19205 19206
subst 18389 18399 7566 18491 19207
* 13141 310
= 6512 14359
refl 19209
law 19211
subst 19210 310 14641 14789 19212
* 1 382
= 439 19214
refl 311
law 19216
subst 19215 298 13141 14627 19217
subst 18387 19209 18388 19213 19218
subst 18387 18388 7566 19208 19219
refl 320
law 19221
subst 18386 311 7566 19220 19222
subst 18368 18372 18369 18384 19223
subst 18368 18369 7566 18371 19224
refl 7361
law 19226
subst 18367 320 7566 19225 19227
subst 7474 16775 14805 18365 19228
subst 7474 14805 7537 16774 19229
subst 7474 7537 7362 14804 19230
mp 7363 7473 19231
+ 7138 7358
+ 7146 7350
= 19233 19234
+ 7168 7393
= 7179 19236
+ 7393 7168
+ 1 7176
= 19238 19239
imp 19237 19240
+ 5 7202
+ 1 7210
= 19242 19243
imp 7215 19244
all 19245
+ 1 7252
= 207 19247
imp 7256 19248
all 19249
all 19250
spec 213 7138 333
spec 19251 7146 19252
spec 19246 7350 19253
spec 19241 7358 19254
+ 7137 7357
+ 7145 7349
= 19256 19257
+ 7127 7354
+ 7142 7335
= 19259 19260
+ 7172 7371
+ 7156 7389
= 19262 19263
+ 7175 1
+ 7167 7392
= 19265 19266
+ 7371 1
+ 7176 19268
= 19269 19236
imp 19267 19270
imp 19264 19271
+ 7206 7409
+ 7190 7427
= 19273 19274
+ 7209 1
+ 7201 5
= 19276 19277
+ 7409 1
+ 7210 19279
+ 7427 5
+ 7202 19281
= 19280 19282
imp 19278 19283
imp 19275 19284
all 19285
* 7445 7441
* 7441 7445
+ 19287 19288
+ 7240 19289
* 7238 7236
* 7236 7238
+ 19291 19292
+ 19293 7447
= 19290 19294
+ 7251 1
= 19296 18
+ 19289 1
+ 7252 19298
+ 19293 17
+ 7447 5
+ 19300 19301
= 19299 19302
imp 19297 19303
imp 19295 19304
all 19305
all 19306
* 420 377
* 19308 19308
* 7268 7236
* 19310 19310
+ 19309 19311
* 0 215
* 7264 217
+ 19313 19314
* 7264 215
+ 19316 7443
* 19315 19317
* 19317 19315
+ 19318 19319
+ 19312 19320
* 19310 19308
* 19308 19310
+ 19322 19323
* 19317 19317
* 19315 19315
+ 19325 19326
+ 19324 19327
= 19321 19328
+ 19312 102
+ 19320 1
+ 19330 19331
+ 19324 17
+ 19327 5
+ 19333 19334
= 19332 19335
imp 195 19336
imp 19329 19337
all 19338
all 19339
all 19340
* 7268 399
* 19342 19342
* 7298 19308
* 19344 19344
+ 19343 19345
+ 19346 117
* 19344 19342
* 19342 19344
+ 19348 19349
* 7294 970
+ 19351 19313
* 19352 19352
* 0 970
* 7294 215
+ 19354 19355
* 19356 19356
+ 19353 19357
+ 19350 19358
= 19347 19359
+ 19346 102
+ 19361 118
+ 19350 17
+ 19358 5
+ 19363 19364
= 19362 19365
imp 195 19366
imp 19360 19367
all 19368
all 19369
all 19370
all 19371
* 7298 420
* 19373 19373
v n16
* 19375 19342
* 19376 19376
+ 19374 19377
+ 19378 117
* 19376 19373
* 19373 19376
+ 19380 19381
+ 19382 191
= 19379 19383
+ 19378 102
+ 19385 118
+ 19382 17
+ 19387 223
= 19386 19388
imp 195 19389
imp 19384 19390
all 19391
all 19392
all 19393
all 19394
all 19395
* 19375 7268
* 19397 19397
v n17
* 19399 19373
* 19400 19400
+ 19398 19401
+ 19402 117
= 19403 218
+ 19402 102
+ 19405 118
= 19406 224
imp 195 19407
imp 19404 19408
all 19409
all 19410
all 19411
all 19412
all 19413
all 19414
spec 234 7127 333
spec 19415 7142 19416
spec 19396 7335 19417
spec 19372 7354 19418
spec 19341 7137 19419
spec 19307 7145 19420
spec 19286 7349 19421
spec 19272 7357 19422
+ 7122 7333
+ 7125 7329
= 19424 19425
+ 7153 7366
+ 7152 7368
= 19427 19428
+ 7153 1
= 19430 19428
* 7368 1
+ 7369 19432
+ 7172 19433
* 7366 1
+ 7387 19435
+ 7156 19436
= 19434 19437
imp 19431 19438
imp 19429 19439
+ 7187 7404
+ 7186 7406
= 19441 19442
+ 7187 1
+ 7186 5
= 19444 19445
* 7404 5
* 7406 1
+ 19447 19448
+ 7206 19449
* 7406 5
* 7404 1
+ 19451 19452
+ 7190 19453
= 19450 19454
imp 19446 19455
imp 19443 19456
all 19457
+ 7236 7445
+ 7238 7441
= 19459 19460
+ 7236 1
= 19462 18
* 7238 17
+ 7237 19464
* 7445 5
* 7441 1
+ 19466 19467
+ 19465 19468
* 7236 17
+ 19291 19470
* 7441 5
* 7445 1
+ 19472 19473
+ 19471 19474
= 19469 19475
imp 19463 19476
imp 19461 19477
all 19478
all 19479
+ 19308 19315
+ 19310 19317
= 19481 19482
* 19308 102
* 19310 17
+ 19484 19485
* 19315 5
* 19317 1
+ 19487 19488
+ 19486 19489
* 19310 102
* 19308 17
+ 19491 19492
* 19317 5
* 19315 1
+ 19494 19495
+ 19493 19496
= 19490 19497
imp 195 19498
imp 19483 19499
all 19500
all 19501
all 19502
+ 19342 117
+ 19344 19352
= 19504 19505
* 19342 102
* 19344 17
+ 19507 19508
* 19352 1
+ 242 19510
+ 19509 19511
* 19344 102
* 19342 17
+ 19513 19514
* 19352 5
+ 19516 237
+ 19515 19517
= 19512 19518
imp 195 19519
imp 19506 19520
all 19521
all 19522
all 19523
all 19524
+ 19373 117
+ 19376 191
= 19526 19527
* 19373 102
* 19376 17
+ 19529 19530
+ 19531 244
* 19376 102
* 19373 17
+ 19533 19534
+ 19535 238
= 19532 19536
imp 195 19537
imp 19528 19538
all 19539
all 19540
all 19541
all 19542
all 19543
+ 19397 117
= 19545 218
* 19397 102
+ 19547 256
+ 19548 244
* 19397 17
+ 259 19550
+ 19551 238
= 19549 19552
imp 195 19553
imp 19546 19554
all 19555
all 19556
all 19557
all 19558
all 19559
all 19560
spec 272 7122 333
spec 19561 7125 19562
spec 19544 7329 19563
spec 19525 7333 19564
spec 19503 7122 19565
spec 19480 7125 19566
spec 19458 7329 19567
spec 19440 7333 19568
mp 19426 19569 333
mp 19426 19570 333
mp 19261 19423 19571
= 19257 19256
+ 7167 1
+ 7175 7384
= 19574 19575
= 19575 19574
imp 19576 19577
+ 7201 1
+ 7209 5
= 19579 19580
= 19580 19579
imp 19581 19582
all 19583
* 420 7245
* 0 7249
+ 19585 19586
+ 19587 1
= 19588 18
= 18 19588
imp 19589 19590
all 19591
all 19592
spec 278 7145 333
spec 19593 7137 19594
spec 19584 7357 19595
spec 19578 7349 19596
+ 7131 7347
+ 7135 7343
= 19598 19599
+ 306 0
+ 0 306
= 19601 19602
+ 377 0
+ 0 377
= 19604 19605
+ 7161 1
+ 7165 7378
= 19607 19608
+ 7390 10673
+ 7167 19610
+ 7379 48
+ 7175 19612
= 19611 19613
imp 19609 19614
imp 19606 19615
+ 399 0
+ 0 399
= 19617 19618
+ 7195 1
+ 7199 5
= 19620 19621
+ 7339 2005
+ 7201 19623
+ 10696 48
+ 7209 19625
= 19624 19626
imp 19622 19627
imp 19619 19628
all 19629
+ 420 0
+ 0 420
= 19631 19632
+ 7245 1
= 19634 18
+ 19585 7328
+ 7339 2915
+ 19636 19637
* 420 17
+ 7246 19639
+ 2036 48
+ 19640 19641
= 19638 19642
imp 19635 19643
imp 19633 19644
all 19645
all 19646
+ 7268 0
+ 0 7268
= 19648 19649
* 7268 102
+ 19651 7328
* 7268 1
+ 7339 19653
+ 19652 19654
* 7268 17
+ 7331 19656
* 7268 5
+ 19658 48
+ 19657 19659
= 19655 19660
imp 195 19661
imp 19650 19662
all 19663
all 19664
all 19665
+ 7298 117
+ 0 7298
= 19667 19668
* 7298 102
+ 19670 7328
* 7298 1
+ 242 19672
+ 19671 19673
* 7298 17
+ 7331 19675
* 7298 5
+ 19677 237
+ 19676 19678
= 19674 19679
imp 195 19680
imp 19669 19681
all 19682
all 19683
all 19684
all 19685
+ 19375 117
+ 0 191
= 19687 19688
* 19375 102
+ 19690 7328
+ 19691 244
* 19375 17
+ 7331 19693
+ 19694 238
= 19692 19695
imp 195 19696
imp 19689 19697
all 19698
all 19699
all 19700
all 19701
all 19702
+ 19399 117
= 19704 218
* 19399 102
+ 19706 256
+ 19707 244
* 19399 17
+ 259 19709
+ 19710 238
= 19708 19711
imp 195 19712
imp 19705 19713
all 19714
all 19715
all 19716
all 19717
all 19718
all 19719
spec 272 306 333
spec 19720 0 19721
spec 19703 306 19722
spec 19686 0 19723
spec 19666 7131 19724
spec 19647 7135 19725
spec 19630 7343 19726
spec 19616 7347 19727
= 19604 1
= 1 19605
spec 3 306 333
refl 19602
law 19732
subst 19730 19602 306 19731 19733
add0 306
law 19735
subst 19729 306 19602 19734 19736
mp 19603 19728 19737
+ 7128 7341
+ 971 7337
= 19739 19740
+ 7157 7376
+ 7159 7373
= 19742 19743
+ 7157 1
= 19745 19743
* 7373 1
+ 7380 19747
+ 7161 19748
* 7376 1
+ 7374 19750
+ 7165 19751
= 19749 19752
imp 19746 19753
imp 19744 19754
+ 7191 7414
+ 7193 7411
= 19756 19757
+ 7191 1
+ 7193 5
= 19759 19760
* 7414 5
* 7411 1
+ 19762 19763
+ 7195 19764
* 7411 5
* 7414 1
+ 19766 19767
+ 7199 19768
= 19765 19769
imp 19761 19770
imp 19758 19771
all 19772
+ 7241 7452
+ 7243 7449
= 19774 19775
+ 7241 1
= 19777 18
* 7243 17
+ 7242 19779
* 7452 5
* 7449 1
+ 19781 19782
+ 19780 19783
* 7241 17
+ 7247 19785
* 7449 5
* 7452 1
+ 19787 19788
+ 19786 19789
= 19784 19790
imp 19778 19791
imp 19776 19792
all 19793
all 19794
* 420 306
* 7264 117
+ 7402 19797
+ 19796 19798
* 377 399
* 7264 191
+ 19801 7364
+ 19800 19802
= 19799 19803
* 19796 102
* 19800 17
+ 19805 19806
* 19798 5
* 19802 1
+ 19808 19809
+ 19807 19810
* 19800 102
* 19796 17
+ 19812 19813
* 19802 5
* 19798 1
+ 19815 19816
+ 19814 19817
= 19811 19818
imp 195 19819
imp 19804 19820
all 19821
all 19822
all 19823
* 7268 377
+ 19825 117
* 399 420
* 7294 217
+ 19828 7402
+ 19827 19829
= 19826 19830
* 19825 102
* 19827 17
+ 19832 19833
* 19829 1
+ 242 19835
+ 19834 19836
* 19827 102
* 19825 17
+ 19838 19839
* 19829 5
+ 19841 237
+ 19840 19842
= 19837 19843
imp 195 19844
imp 19831 19845
all 19846
all 19847
all 19848
all 19849
* 7298 399
+ 19851 117
* 420 7268
+ 19853 191
= 19852 19854
* 19851 102
* 19853 17
+ 19856 19857
+ 19858 244
* 19853 102
* 19851 17
+ 19860 19861
+ 19862 238
= 19859 19863
imp 195 19864
imp 19855 19865
all 19866
all 19867
all 19868
all 19869
all 19870
* 19375 420
+ 19872 117
= 19873 218
* 19872 102
+ 19875 256
+ 19876 244
* 19872 17
+ 259 19878
+ 19879 238
= 19877 19880
imp 195 19881
imp 19874 19882
all 19883
all 19884
all 19885
all 19886
all 19887
all 19888
spec 272 7128 333
spec 19889 971 19890
spec 19871 7337 19891
spec 19850 7341 19892
spec 19824 7128 19893
spec 19795 971 19894
spec 19773 7337 19895
spec 19755 7341 19896
mp 19741 19897 333
mp 19741 19898 333
mp 19600 19738 19899
mp 19573 19597 19900
mp 19258 19572 19901
mp 19235 19255 19902
mp 7360 19232 19903
mp 7151 7326 19904
mp 7148 19905 333
mp 326 7120 19906
intro 19907
intro 19908
intro 19909
intro 19910
gen 19911
gen 19912
gen 19913
gen 19914
gen 19915
gen 19916
gen 19917
gen 19918
gen 19919
gen 19920
gen 19921
intro 19922
* 51 51
+ 19924 1
= 19925 69
imp 19926 89
all 19927
imp 19928 89
= 280 19924
imp 19930 89
all 19931
imp 19932 89
= 19925 5
imp 19934 89
all 19935
imp 19936 89
imp 19937 288
imp 19933 19938
imp 98 288
imp 284 19940
all 19941
spec 115 51 333
spec 19942 19924 19943
spec 19939 59 19944
= 51 19924
= 51 1
imp 19947 288
spec 100 51 333
spec 19948 19924 19949
= 1 19924
spec 56 51 333
refl 19924
law 19953
subst 19951 19924 51 19952 19954
mp 19946 19950 19955
mp 19933 19945 19956
= 280 102
imp 19958 89
all 19959
imp 19960 89
= 19925 125
imp 19962 89
all 19963
imp 19964 89
imp 288 19965
imp 19961 19966
= 280 117
imp 19968 89
all 19969
imp 19970 89
* 51 17
+ 19972 1
= 19973 242
imp 19974 89
all 19975
imp 19976 89
imp 98 19977
imp 19971 19978
all 19979
= 19973 125
imp 19981 89
all 19982
imp 19983 89
imp 98 19984
imp 19961 19985
all 19986
all 19987
spec 134 51 333
spec 19988 5 19989
spec 19980 51 19990
spec 19967 1 19991
mp 284 19992 333
mp 288 19993 333
mp 19929 19957 19994
intro 19995
intro 19996
gen 19997
gen 19998
mp 296 19923 19999
intro 20000
+ 102 17
= 20002 1
refl 103
law 20004
= 1 197
subst 20006 103 18 333 20005
subst 20003 103 103 20005 20007
refl 18
law 20009
subst 20003 18 103 20008 20010
intro 20011
gen 20012
gen 20013
gen 20014
gen 20015
mp 279 20001 20016
intro 20017
+ 4256 123
+ 20019 244
+ 385 4331
+ 20021 238
= 20020 20022
+ 257 20021
+ 261 20019
= 20024 20025
* 970 117
+ 20027 255
+ 406 259
+ 20028 20029
* 970 102
+ 3860 20031
+ 3830 4256
+ 20032 20033
= 20030 20034
+ 20033 1
+ 256 236
+ 20029 20037
= 20036 20038
+ 20028 1
+ 20032 20037
= 20040 20041
imp 20039 20042
imp 20035 20043
* 7121 191
+ 20045 20027
+ 2549 3860
+ 20046 20047
* 970 191
* 7121 117
+ 20049 20050
+ 3832 3830
+ 20051 20052
= 20048 20053
+ 20052 1
+ 20047 5
= 20055 20056
+ 20046 1
+ 20051 5
= 20058 20059
imp 20057 20060
imp 20054 20061
all 20062
* 306 217
+ 20064 20045
+ 20065 17
+ 7128 10670
+ 7124 3832
+ 20067 20068
= 20066 20069
+ 20068 1
= 20071 18
+ 20065 1
+ 20067 5
= 20073 20074
imp 20072 20075
imp 20070 20076
all 20077
all 20078
* 377 215
+ 20080 20064
+ 20081 17
+ 7157 1999
+ 20083 102
= 20082 20084
+ 20081 1
+ 20083 5
= 20086 20087
imp 195 20088
imp 20085 20089
all 20090
all 20091
all 20092
* 399 970
+ 20094 20080
+ 20095 17
= 20096 193
+ 20095 1
= 20098 197
imp 195 20099
imp 20097 20100
all 20101
all 20102
all 20103
all 20104
spec 205 257 333
spec 20105 261 20106
spec 20093 20019 20107
spec 20079 20021 20108
spec 20063 238 20109
spec 20044 244 20110
+ 970 191
= 20112 349
+ 20027 2003
+ 406 2091
+ 20114 20115
+ 3860 2565
+ 3830 243
+ 20117 20118
= 20116 20119
imp 20113 20120
+ 7121 217
= 20122 7222
* 7121 5
+ 20124 2565
+ 3822 2003
+ 20125 20126
* 7121 1
+ 2017 20128
+ 2100 2091
+ 20129 20130
= 20127 20131
imp 20123 20132
all 20133
+ 306 17
= 20135 7264
+ 10718 20128
+ 69 2565
+ 20137 20138
+ 20124 10748
+ 2017 70
+ 20140 20141
= 20139 20142
imp 20136 20143
all 20144
all 20145
+ 377 17
+ 306 102
= 20147 20148
+ 2878 10748
+ 20150 240
+ 10718 10673
+ 20152 245
= 20151 20153
imp 20149 20154
all 20155
all 20156
all 20157
+ 399 17
= 20159 193
+ 10696 237
+ 20161 240
+ 242 2005
+ 20163 245
= 20162 20164
imp 20160 20165
all 20166
all 20167
all 20168
all 20169
spec 253 215 333
spec 20170 217 20171
spec 20158 191 20172
spec 20146 117 20173
spec 20134 102 20174
spec 20121 17 20175
mp 219 20176 333
mp 20026 20111 20177
+ 4249 12635
+ 20179 244
+ 4324 384
+ 20181 238
= 20180 20182
+ 20019 20181
+ 20021 20179
= 20184 20185
+ 3851 405
+ 20033 20187
+ 3805 4249
+ 20029 20189
= 20188 20190
+ 20189 1
+ 20187 20037
= 20192 20193
imp 20194 20039
imp 20191 20195
+ 3853 477
+ 20052 20197
+ 3808 3805
+ 20047 20199
= 20198 20200
+ 20199 1
+ 20197 5
= 20202 20203
imp 20204 20057
imp 20201 20205
all 20206
+ 20068 17
+ 2551 20049
* 217 970
+ 20210 3808
+ 20209 20211
= 20208 20212
+ 20211 1
= 20214 18
+ 20209 5
= 20071 20216
imp 20215 20217
imp 20213 20218
all 20219
all 20220
+ 7122 7124
+ 20222 17
+ 7303 7128
+ 20224 102
= 20223 20225
+ 20222 1
+ 20224 5
= 20227 20228
imp 195 20229
imp 20226 20230
all 20231
all 20232
all 20233
+ 7153 7122
+ 20235 17
= 20236 193
+ 20235 1
= 20238 197
imp 195 20239
imp 20237 20240
all 20241
all 20242
all 20243
all 20244
spec 205 20019 333
spec 20245 20021 20246
spec 20234 20179 20247
spec 20221 20181 20248
spec 20207 238 20249
spec 20196 244 20250
= 20188 1
+ 4324 12908
+ 12635 20253
= 1 20190
= 20190 1
+ 12635 4249
+ 20181 20257
+ 4249 3805
+ 20187 20259
= 20260 1
+ 12635 12908
+ 4324 20262
+ 3851 12728
+ 3851 1
+ 4249 20265
= 20264 20266
+ 3853 8
+ 3853 1
+ 5 20269
= 20268 20270
all 20271
spec 34 4324 333
spec 20272 12635 20273
spec 20267 12908 20274
+ 384 20257
+ 4324 20276
+ 405 20259
+ 3851 20278
= 20279 20265
+ 405 12728
+ 4249 2675
= 20281 20282
spec 2682 12635 2683
spec 20283 4249 20284
refl 20277
law 20286
subst 20280 20276 20262 20285 20287
+ 20187 1
+ 3851 2675
= 20289 20290
+ 3853 5
+ 20292 1
= 20293 20268
all 20294
spec 23 4324 333
spec 20295 384 20296
spec 20291 20257 20297
subst 20261 20277 20263 20288 20298
subst 20261 20263 20254 20275 20299
+ 20181 20179
+ 20187 20189
= 20302 20289
+ 3805 1
+ 1 3805
= 20304 20305
spec 15 4249 333
spec 20306 12635 20307
refl 20301
law 20309
subst 20303 20179 20257 20308 20310
+ 1 20189
= 20190 20312
= 20029 1
+ 384 4324
spec 2692 4324 2693
+ 384 4331
+ 405 259
= 20318 2675
refl 20317
law 20320
subst 20319 4331 4324 4335 20321
= 20029 12868
refl 20021
law 20324
subst 20323 385 384 2947 20325
subst 20314 20317 20315 20322 20326
subst 20314 20315 20181 20316 20327
refl 20185
law 20329
subst 20313 20021 20181 20328 20330
subst 20256 20301 20258 20311 20331
subst 20256 20258 20254 20300 20332
subst 20255 20185 20254 20333 20330
+ 20257 20181
+ 20259 20187
= 20336 1
+ 4249 20181
+ 12635 20338
+ 3805 20187
+ 4249 20340
= 20341 12728
= 20340 1
+ 4249 384
+ 4324 20344
+ 3805 405
+ 3851 20346
= 20347 20265
spec 20306 384 20307
refl 20345
law 20350
subst 20348 20344 12908 20349 20351
+ 3805 20265
+ 3851 20304
= 20353 20354
+ 3808 8
+ 3808 1
+ 5 20357
= 20356 20358
all 20359
spec 34 4249 333
spec 20360 4324 20361
spec 20355 384 20362
subst 20343 20345 20253 20352 20363
refl 20339
law 20365
subst 20342 20338 20253 20364 20366
+ 20259 1
+ 4249 20304
= 20368 20369
+ 12836 1
+ 3805 8
= 20371 20372
all 20373
spec 23 12635 333
spec 20374 4249 20375
spec 20370 20181 20376
subst 20337 20339 20254 20367 20377
+ 1 20187
= 20188 20379
= 20033 1
+ 4249 123
+ 3805 4256
= 20383 20304
refl 20382
law 20385
subst 20384 123 12635 12768 20386
+ 1 4256
= 20033 20388
refl 20019
law 20390
subst 20389 4256 4249 4260 20391
subst 20381 20382 20179 20387 20392
subst 20381 20179 20257 20308 20393
refl 20184
law 20395
subst 20380 20019 20257 20394 20396
subst 20252 20335 20254 20378 20397
subst 20252 20254 20185 20334 20398
mp 20186 20251 20399
+ 4399 5926
+ 20401 244
+ 2944 11132
+ 20403 238
= 20402 20404
+ 20179 20403
+ 20181 20401
= 20406 20407
+ 4076 4324
+ 20189 20409
+ 3955 4399
+ 20187 20411
= 20410 20412
+ 20411 1
+ 20409 20037
= 20414 20415
imp 20416 20194
imp 20413 20417
+ 4078 3851
+ 20199 20419
+ 3957 3955
+ 20197 20421
= 20420 20422
+ 20421 1
+ 20419 5
= 20424 20425
imp 20426 20204
imp 20423 20427
all 20428
+ 20211 17
* 191 970
+ 20431 521
* 117 970
+ 20433 3957
+ 20432 20434
= 20430 20435
+ 20434 1
= 20437 18
+ 20432 5
= 20214 20439
imp 20438 20440
imp 20436 20441
all 20442
all 20443
* 215 7121
+ 20445 20210
+ 20446 17
* 217 7121
+ 20448 971
+ 20449 102
= 20447 20450
+ 20446 1
+ 20449 5
= 20452 20453
imp 195 20454
imp 20451 20455
all 20456
all 20457
all 20458
* 970 306
+ 20460 20445
+ 20461 17
= 20462 193
+ 20461 1
= 20464 197
imp 195 20465
imp 20463 20466
all 20467
all 20468
all 20469
all 20470
spec 205 20179 333
spec 20471 20181 20472
spec 20459 20401 20473
spec 20444 20403 20474
spec 20429 238 20475
spec 20418 244 20476
= 197 20002
+ 3805 239
+ 4076 70
+ 20479 20480
+ 3851 237
+ 3955 59
+ 20482 20483
= 20481 20484
imp 20478 20485
= 222 297
+ 3822 243
+ 69 237
+ 20488 20489
+ 236 2091
+ 242 70
+ 20491 20492
= 20490 20493
imp 20487 20494
all 20495
all 20496
+ 215 17
+ 217 102
= 20498 20499
+ 20130 240
+ 20126 245
= 20501 20502
imp 20500 20503
all 20504
all 20505
all 20506
+ 970 17
= 20508 193
+ 2017 237
+ 20510 240
+ 242 2565
+ 20512 245
= 20511 20513
imp 20509 20514
all 20515
all 20516
all 20517
all 20518
spec 253 102 333
spec 20519 17 20520
spec 20507 5 20521
spec 20497 1 20522
spec 249 191 20523
spec 20486 117 20524
mp 195 20525 333
mp 20408 20477 20526
+ 4331 3822
+ 20411 20528
= 20529 1
+ 2944 11133
+ 5926 20531
= 1 20415
= 20415 1
+ 5926 4399
+ 20403 20535
+ 4399 3955
+ 20409 20537
= 20538 1
+ 5926 11133
+ 2944 20540
+ 4076 11285
+ 4076 1
+ 4399 20543
= 20542 20544
+ 4078 8
+ 4078 1
+ 5 20547
= 20546 20548
all 20549
spec 34 2944 333
spec 20550 5926 20551
spec 20545 11133 20552
+ 11132 20535
+ 2944 20554
+ 4324 20537
+ 4076 20556
= 20557 20543
+ 4324 11285
+ 4399 11520
= 20559 20560
+ 3851 8
+ 5 20265
= 20562 20563
all 20564
spec 34 11132 333
spec 20565 5926 20566
spec 20561 4399 20567
refl 20555
law 20569
subst 20558 20554 20540 20568 20570
+ 20409 1
+ 4076 11520
= 20572 20573
+ 4078 5
+ 20575 1
= 20576 20546
all 20577
spec 23 2944 333
spec 20578 11132 20579
spec 20574 20535 20580
subst 20539 20555 20541 20571 20581
subst 20539 20541 20532 20553 20582
= 20415 20572
= 20037 1
+ 3955 1
+ 1 3955
= 20586 20587
spec 15 4399 333
spec 20588 5926 20589
+ 4399 237
+ 3955 236
= 20592 20586
refl 20591
law 20594
subst 20593 237 5926 11330 20595
+ 1 236
= 20037 20597
refl 238
law 20599
subst 20598 236 4399 4409 20600
subst 20585 20591 20401 20596 20601
subst 20585 20401 20535 20590 20602
refl 20404
law 20604
subst 20584 238 20535 20603 20605
subst 20534 20536 20532 20583 20606
subst 20533 20404 20532 20607 20605
+ 20535 20403
+ 20537 20409
= 20610 1
+ 4399 20403
+ 5926 20612
+ 3955 20409
+ 4399 20614
= 20615 11285
= 20614 1
+ 4399 11132
+ 2944 20618
+ 3955 4324
+ 4076 20620
= 20621 20543
spec 20588 11132 20589
refl 20619
law 20624
subst 20622 20618 11133 20623 20625
+ 3955 20543
+ 4076 20586
= 20627 20628
+ 3957 8
+ 3957 1
+ 5 20631
= 20630 20632
all 20633
spec 34 4399 333
spec 20634 2944 20635
spec 20629 11132 20636
subst 20617 20619 20531 20626 20637
refl 20613
law 20639
subst 20616 20612 20531 20638 20640
+ 20537 1
+ 4399 20586
= 20642 20643
+ 11753 1
+ 3955 8
= 20645 20646
all 20647
spec 23 5926 333
spec 20648 4399 20649
spec 20644 20403 20650
subst 20611 20613 20532 20641 20651
+ 20535 244
+ 20537 20528
= 20654 20642
= 20528 1
+ 11132 2944
+ 1 4324
= 11520 20658
spec 15 11132 333
spec 20659 2944 20660
+ 11132 243
+ 4324 3822
= 20663 11520
refl 20662
law 20665
subst 20664 243 2944 11209 20666
= 20528 11454
refl 244
law 20669
subst 20668 242 11132 11527 20670
subst 20656 20662 20657 20667 20671
subst 20656 20657 20403 20661 20672
refl 20653
law 20674
subst 20655 244 20403 20673 20675
+ 1 20528
= 20529 20677
refl 20402
law 20679
subst 20678 20401 20535 20590 20680
subst 20530 20653 20609 20676 20681
subst 20530 20609 20532 20652 20682
subst 20530 20532 20404 20608 20683
mp 20405 20527 20684
mp 20183 20400 20685
mp 20023 20178 20686
intro 20687
intro 20688
gen 20689
gen 20690
gen 20691
gen 20692
gen 20693
gen 20694
gen 20695
gen 20696
mp 273 20018 20697
intro 20698
+ 313 242
+ 20037 20700
= 20701 1
* 192 5
* 193 1
+ 20703 20704
* 20499 17
+ 20706 7336
= 20707 1
* 193 5
+ 20709 20704
+ 7332 7336
= 20711 1
* 192 1
+ 20709 20713
* 20499 5
+ 7332 20715
= 20716 1
* 5 102
+ 20718 11132
+ 2944 20719
+ 2891 20720
+ 123 125
+ 20528 20722
= 1 20723
= 20723 1
+ 2891 20718
+ 20403 20726
+ 20718 12635
+ 20409 20728
= 20729 1
+ 2891 20719
+ 2944 20731
+ 20718 1
+ 4076 20733
+ 20718 20543
= 20734 20735
spec 20550 2891 20551
spec 20736 20719 20737
+ 11132 20726
+ 2944 20739
+ 4324 20728
+ 4076 20741
= 20742 20543
= 20741 1
+ 11132 20718
+ 2891 20745
+ 4324 12635
+ 20718 20747
= 20748 20733
spec 20659 20718 20660
refl 20746
law 20751
subst 20749 20745 20719 20750 20752
+ 4324 20733
+ 20718 11520
= 20754 20755
spec 20565 2891 20566
spec 20756 20718 20757
subst 20744 20746 20731 20753 20758
refl 20740
law 20760
subst 20743 20739 20731 20759 20761
spec 20574 20726 20580
subst 20730 20740 20732 20762 20763
subst 20730 20732 20721 20738 20764
+ 20403 245
+ 20409 20722
= 20767 20572
= 20722 1
+ 20718 2891
+ 12635 1
+ 1 12635
= 20771 20772
spec 15 20718 333
spec 20773 2891 20774
+ 20718 70
+ 12635 125
= 20777 20771
spec 2813 1 2814
refl 20776
law 20780
subst 20778 70 2891 20779 20781
+ 1 125
= 20722 20783
spec 14547 5 14548
refl 245
law 20786
subst 20784 125 20718 20785 20787
subst 20769 20776 20770 20782 20788
subst 20769 20770 20726 20775 20789
refl 20766
law 20791
subst 20768 245 20726 20790 20792
+ 1 20722
= 20723 20794
refl 246
law 20796
subst 20795 244 20403 20673 20797
subst 20725 20766 20727 20793 20798
subst 20725 20727 20721 20765 20799
subst 20724 246 20721 20800 20797
+ 2891 2944
+ 20719 20802
+ 20718 4076
+ 12636 20804
= 20805 1
+ 2891 20403
+ 20718 20807
+ 20718 20409
+ 12635 20809
= 20810 1
+ 20718 20403
+ 2891 20812
+ 12635 20409
+ 20718 20814
= 20815 20733
+ 12635 20543
+ 4076 20771
= 20817 20818
+ 4249 8
+ 5 12728
= 20820 20821
all 20822
spec 34 20718 333
spec 20823 2944 20824
spec 20819 11132 20825
refl 20813
law 20827
subst 20816 20812 20720 20826 20828
+ 12635 20733
+ 20718 20771
= 20830 20831
spec 20823 2891 20824
spec 20832 20403 20833
subst 20811 20813 20721 20829 20834
+ 11132 20802
+ 20718 20836
+ 4324 20804
+ 12635 20838
= 20839 20771
= 20838 1
+ 2891 20657
+ 4324 4076
+ 20718 20843
= 20844 20733
refl 20842
law 20846
subst 20845 20657 20403 20661 20847
spec 20756 2944 20757
subst 20841 20842 20807 20848 20849
refl 20837
law 20851
subst 20840 20836 20807 20850 20852
+ 12636 1
+ 12635 11520
= 20854 20855
+ 4249 5
+ 20857 1
= 20858 20820
all 20859
spec 23 20718 333
spec 20860 11132 20861
spec 20856 20802 20862
subst 20806 20837 20808 20853 20863
subst 20806 20808 20721 20835 20864
+ 20719 20713
+ 12636 20715
= 20867 20854
= 20715 1
+ 17 191
* 20870 1
+ 102 217
* 20872 5
= 20873 1
+ 70 243
+ 125 3822
= 20876 1
+ 2891 243
+ 20718 3822
= 20879 20733
refl 20878
law 20881
subst 20880 243 2944 11209 20882
= 20876 11454
refl 20875
law 20885
subst 20884 70 2891 20779 20886
subst 20877 20878 20802 20883 20887
* 20872 1
+ 239 2091
= 20889 20890
* 197 1
+ 237 59
= 20892 20893
all 20894
spec 80 17 333
spec 20895 191 20896
spec 20891 1 20897
subst 20874 20875 20802 20888 20898
= 20715 64
spec 11474 17 11475
refl 20713
law 20902
subst 20900 192 20870 20901 20903
subst 20869 20871 20802 20899 20904
refl 20866
law 20906
subst 20868 20713 20802 20905 20907
+ 1 20715
= 20716 20909
= 7332 1
+ 102 117
* 20912 5
= 12856 1
+ 125 242
= 12859 1
+ 20718 242
= 12862 20771
refl 20917
law 20919
subst 20918 242 11132 11527 20920
+ 1 4331
= 12859 20922
refl 20915
law 20924
subst 20923 125 20718 20785 20925
subst 20916 20917 20719 20921 20926
= 11442 11445
* 223 1
+ 243 59
= 20929 20930
all 20931
spec 80 102 333
spec 20932 117 20933
spec 20928 5 20934
subst 20914 20915 20719 20927 20935
= 7332 2891
+ 1 191
= 196 20938
spec 15 117 333
spec 20939 102 20940
refl 20709
law 20942
subst 20937 193 20912 20941 20943
subst 20911 20913 20719 20936 20944
refl 20714
law 20946
subst 20910 20709 20719 20945 20947
subst 20717 20866 20803 20908 20948
subst 20717 20803 20721 20865 20949
subst 20717 20721 246 20801 20950
+ 7332 64
= 20711 20952
= 1 20499
refl 192
law 20955
subst 20954 192 193 333 20956
refl 20710
law 20958
subst 20953 193 192 20957 20959
subst 20712 20714 246 20951 20960
+ 2891 7336
= 20707 20962
refl 20705
law 20964
subst 20963 192 193 333 20965
subst 20708 20710 246 20961 20966
+ 378 4399
+ 5926 20968
+ 2812 20969
= 1 20707
+ 2812 5926
+ 20968 20972
+ 312 3955
+ 20974 11133
= 20975 1
+ 2812 20535
+ 378 20977
+ 11132 20537
+ 312 20979
= 20980 1
+ 378 20535
+ 2812 20982
+ 312 20537
+ 11132 20984
+ 11132 1
= 20985 20986
+ 312 11285
+ 4399 2810
= 20988 20989
+ 384 8
+ 5 13648
= 20991 20992
all 20993
spec 34 378 333
spec 20994 5926 20995
spec 20990 4399 20996
refl 20983
law 20998
subst 20987 20982 20969 20997 20999
+ 312 20986
+ 11132 2810
= 21001 21002
spec 20994 2812 20995
spec 21003 20535 21004
subst 20981 20983 20970 21000 21005
+ 4399 20972
+ 378 21007
+ 3955 11133
+ 312 21009
= 21010 2810
= 21009 1
+ 2812 20401
+ 11132 20411
= 21014 20986
refl 21013
law 21016
subst 21015 20401 20535 20590 21017
+ 3955 20986
+ 11132 20586
= 21019 21020
spec 20634 2812 20635
spec 21021 5926 21022
subst 21012 21013 20977 21018 21023
refl 21008
law 21025
subst 21011 21007 20977 21024 21026
+ 20974 1
+ 312 20586
= 21028 21029
+ 384 5
+ 21031 1
= 21032 20991
all 21033
spec 23 378 333
spec 21034 4399 21035
spec 21030 20972 21036
subst 20976 21008 20978 21027 21037
subst 20976 20978 20970 21006 21038
+ 20968 20704
+ 20974 7336
= 21041 21028
= 7336 1
* 20912 1
= 11512 1
+ 239 237
= 11515 1
+ 2812 237
= 11518 20986
refl 21048
law 21050
subst 21049 237 5926 11330 21051
= 11515 20597
spec 14547 1 14548
refl 21046
law 21055
subst 21053 239 2812 21054 21056
subst 21047 21048 20972 21052 21057
spec 20928 1 20934
subst 21045 21046 20972 21058 21059
= 7336 64
refl 20704
law 21062
subst 21061 193 20912 20941 21063
subst 21043 21044 20972 21060 21064
refl 21040
law 21066
subst 21042 20704 20972 21065 21067
+ 1 7336
= 20707 21069
= 20706 1
* 20870 5
* 20872 17
= 21073 1
+ 69 236
+ 313 256
= 21076 1
+ 378 236
+ 312 256
= 21079 2810
refl 21078
law 21081
subst 21080 236 4399 4409 21082
= 21076 11525
refl 21075
law 21085
subst 21084 69 378 2815 21086
subst 21077 21078 20968 21083 21087
spec 20891 5 20897
subst 21074 21075 20968 21088 21089
= 20706 2891
refl 20703
law 21092
subst 21091 192 20870 20901 21093
subst 21071 21072 20968 21090 21094
subst 21070 20703 20968 21095 20965
subst 20708 21040 20973 21068 21096
subst 20708 20973 20970 21039 21097
subst 20971 20705 20970 21098 20965
+ 2812 378
+ 20535 21100
+ 11132 312
+ 20537 21102
= 21103 1
+ 2812 20968
+ 5926 21105
+ 4399 20986
+ 11132 11285
= 21107 21108
+ 5 20586
= 20646 21110
all 21111
spec 34 5926 333
spec 21112 2812 21113
spec 21109 20968 21114
+ 4399 21100
+ 5926 21116
+ 3955 21102
+ 4399 21118
= 21119 11285
= 21118 1
+ 4399 378
+ 2812 21122
+ 3955 312
+ 11132 21124
= 21125 20986
spec 20588 378 20589
refl 21123
law 21128
subst 21126 21122 20968 21127 21129
spec 21021 378 21022
subst 21121 21123 21105 21130 21131
refl 21117
law 21133
subst 21120 21116 21105 21132 21134
spec 20644 21100 20650
subst 21104 21117 21106 21135 21136
subst 21104 21106 20970 21115 21137
+ 20535 240
+ 20537 20700
= 21140 20642
= 20700 1
+ 378 2812
+ 1 312
= 2810 21144
spec 15 378 333
spec 21145 2812 21146
+ 378 239
+ 312 242
= 21149 2810
refl 21148
law 21151
subst 21150 239 2812 21054 21152
+ 1 242
= 20700 21154
refl 240
law 21156
subst 21155 69 378 2815 21157
subst 21142 21148 21143 21153 21158
subst 21142 21143 21100 21147 21159
refl 21139
law 21161
subst 21141 240 21100 21160 21162
+ 1 20700
= 20701 21164
refl 241
law 21166
subst 21165 238 20535 20603 21167
subst 20702 21139 21101 21163 21168
subst 20702 21101 20970 21138 21169
subst 20702 20970 20705 21099 21170
subst 20702 20705 246 20967 21171
intro 21172
gen 21173
gen 21174
gen 21175
gen 21176
gen 21177
gen 21178
mp 254 20699 21179
intro 21180
+ 970 117
+ 21182 223
= 21183 1
+ 216 103
+ 20112 197
= 21186 1
+ 218 103
+ 349 197
= 21189 1
+ 218 18
+ 349 20002
= 21192 1
+ 17 2525
+ 5 21194
+ 220 222
= 1 21196
= 21196 1
+ 17 217
+ 5 191
+ 21199 21200
+ 102 215
+ 21202 21199
= 21203 1
+ 5 2525
+ 17 21205
+ 102 25
+ 17 103
= 21207 21208
+ 117 8
+ 5 118
= 21210 21211
all 21212
spec 34 17 333
spec 21213 5 21214
spec 21209 2525 21215
+ 217 21200
+ 17 21217
+ 215 21199
+ 102 21219
= 21220 103
= 21219 1
+ 5 218
+ 17 349
= 21224 25
refl 21223
law 21226
subst 21225 218 2525 2612 21227
+ 215 25
+ 17 2608
= 21229 21230
+ 970 8
+ 970 1
+ 5 21233
= 21232 21234
all 21235
spec 34 217 333
spec 21236 5 21237
spec 21231 191 21238
subst 21222 21223 21205 21228 21239
refl 21218
law 21241
subst 21221 21217 21205 21240 21242
+ 21202 1
+ 102 2608
= 21244 21245
+ 197 1
= 21247 21210
all 21248
spec 23 17 333
spec 21249 217 21250
spec 21246 21200 21251
subst 21204 21218 21206 21243 21252
subst 21204 21206 21195 21216 21253
+ 21199 223
+ 21202 222
= 21256 21244
spec 11474 5 11475
refl 21255
law 21259
subst 21257 223 21200 21258 21260
+ 1 222
= 21196 21262
spec 2610 17 2611
refl 224
law 21265
subst 21263 222 21199 21264 21266
subst 21198 21255 21201 21261 21267
subst 21198 21201 21195 21254 21268
subst 21197 224 21195 21269 21266
+ 2525 207
+ 17 102
+ 2527 21272
= 21273 1
+ 5 21199
+ 191 21275
+ 17 21202
+ 217 21277
= 21278 1
+ 191 21199
+ 5 21280
+ 217 21202
+ 17 21282
= 21283 25
+ 217 103
+ 102 2560
= 21285 21286
+ 215 8
+ 5 2608
= 21288 21289
all 21290
spec 34 191 333
spec 21291 17 21292
spec 21287 217 21293
refl 21281
law 21295
subst 21284 21280 21194 21294 21296
+ 217 25
+ 17 2560
= 21298 21299
spec 21291 5 21292
spec 21300 21199 21301
subst 21279 21281 21195 21297 21302
+ 217 207
+ 191 21304
+ 215 21272
+ 217 21306
= 21307 2560
= 21306 1
+ 5 222
+ 17 220
= 21311 25
refl 21310
law 21313
subst 21312 222 21199 21264 21314
spec 21231 17 21238
subst 21309 21310 21275 21315 21316
refl 21305
law 21318
subst 21308 21304 21275 21317 21319
+ 2527 1
+ 217 2608
= 21321 21322
+ 2595 1
= 21324 21288
all 21325
spec 23 191 333
spec 21326 217 21327
spec 21323 207 21328
subst 21274 21305 21276 21320 21329
subst 21274 21276 21195 21303 21330
+ 2525 18
+ 2527 20002
= 21333 21321
= 103 208
spec 15 17 333
spec 21335 5 21336
refl 21332
law 21338
subst 21334 18 207 21337 21339
+ 1 20002
= 21192 21341
refl 21191
law 21343
subst 21342 218 2525 2612 21344
subst 21193 21332 21271 21340 21345
subst 21193 21271 21195 21331 21346
subst 21193 21195 224 21270 21347
+ 349 1
= 21349 21192
subst 21350 18 103 20007 21344
subst 21190 21191 224 21348 21351
+ 1 197
= 21353 21189
= 1 20112
refl 216
law 21356
subst 21355 216 218 333 21357
refl 21188
law 21359
subst 21354 218 216 21358 21360
subst 21187 21188 224 21352 21361
+ 117 215
+ 102 21363
+ 1 21364
= 1 21186
+ 21363 208
+ 191 970
+ 5 117
+ 21368 21369
= 21370 1
+ 1 21202
+ 117 21372
+ 117 970
+ 5 21374
+ 191 21375
= 21376 1
+ 117 21202
+ 1 21378
+ 191 21374
+ 5 21380
= 21381 8
+ 191 118
+ 117 196
= 21383 21384
+ 217 8
+ 5 2560
= 21386 21387
all 21388
spec 34 117 333
spec 21389 102 21390
spec 21385 215 21391
refl 21379
law 21393
subst 21382 21378 21364 21392 21394
+ 191 8
+ 5 196
= 21396 21397
spec 21389 1 21390
spec 21398 21202 21399
subst 21377 21379 21365 21395 21400
+ 215 208
+ 117 21402
+ 970 21369
+ 191 21404
= 21405 196
= 21404 1
+ 1 220
+ 5 21182
= 21409 8
+ 1 970
= 21233 21411
spec 15 215 333
spec 21412 102 21413
refl 21408
law 21415
subst 21410 220 21202 21414 21416
+ 7121 8
+ 7121 1
+ 5 21419
= 21418 21420
all 21421
spec 34 215 333
spec 21422 1 21423
spec 21235 102 21424
subst 21407 21408 21372 21417 21425
refl 21403
law 21427
subst 21406 21402 21372 21426 21428
+ 21368 1
+ 191 21233
= 21430 21431
+ 11463 1
= 21433 21386
all 21434
spec 23 117 333
spec 21435 215 21436
spec 21432 208 21437
subst 21371 21403 21373 21429 21438
subst 21371 21373 21365 21401 21439
+ 21363 103
+ 21368 197
= 21442 21430
+ 1 117
= 118 21444
spec 15 102 333
spec 21445 1 21446
refl 21441
law 21448
subst 21443 103 208 21447 21449
= 21186 21353
spec 21412 117 21413
refl 21185
law 21453
subst 21451 216 21363 21452 21454
subst 21187 21441 21367 21450 21455
subst 21187 21367 21365 21440 21456
subst 21366 21185 21365 21457 21454
+ 21202 21444
+ 21374 21200
= 21460 1
+ 1 21363
+ 102 21462
all 21398
spec 34 102 333
spec 21464 1 21465
spec 21212 21363 21466
+ 215 21444
+ 102 21468
+ 970 21200
+ 117 21470
= 21471 118
= 21470 1
+ 1 216
+ 5 20112
= 21475 8
refl 21474
law 21477
subst 21476 216 21363 21452 21478
spec 21235 117 21424
subst 21473 21474 21462 21479 21480
refl 21469
law 21482
subst 21472 21468 21462 21481 21483
+ 21374 1
+ 117 21233
= 21485 21486
+ 223 1
= 21488 21396
all 21489
spec 23 102 333
spec 21490 215 21491
spec 21487 21444 21492
subst 21461 21469 21463 21484 21493
subst 21461 21463 21365 21467 21494
+ 21202 118
+ 21374 223
= 21497 21485
spec 20939 1 20940
refl 21496
law 21500
subst 21498 118 21444 21499 21501
+ 1 223
= 21183 21503
refl 221
law 21505
subst 21504 220 21202 21414 21506
subst 21184 21496 21459 21502 21507
subst 21184 21459 21365 21495 21508
subst 21184 21365 21185 21458 21509
subst 21184 21185 224 21362 21510
intro 21511
intro 21512
gen 21513
gen 21514
gen 21515
gen 21516
gen 21517
gen 21518
gen 21519
gen 21520
mp 235 21181 21521
intro 21522
= 21272 1
subst 20003 103 208 21447 20007
= 1 20002
subst 21526 18 207 21337 20010
subst 21524 18 208 21525 21527
intro 21528
gen 21529
gen 21530
gen 21531
gen 21532
mp 214 21523 21533
intro 21534
+ 196 20002
+ 197 20002
= 21536 21537
+ 192 1
= 21433 21539
= 11463 192
imp 21540 21541
+ 20498 1
= 21543 8
= 20498 5
imp 21544 21545
all 21546
spec 40 196 333
spec 21547 197 21548
spec 21542 20002 21549
mp 21538 21550 333
intro 21551
+ 11463 193
= 21553 1
+ 192 103
+ 20499 197
= 21556 1
+ 193 18
+ 297 20002
= 21559 1
+ 17 20912
+ 5 21561
+ 192 193
= 1 21563
= 21563 1
+ 21369 21272
+ 20870 20912
= 21567 1
+ 117 21272
+ 5 21569
+ 191 20912
+ 17 21571
= 21572 25
= 21571 1
+ 17 193
+ 102 297
= 21576 103
refl 21575
law 21578
subst 21577 193 20912 20941 21579
+ 191 103
+ 102 196
= 21581 21582
spec 21389 17 21390
spec 21583 102 21584
subst 21574 21575 21561 21580 21585
refl 21570
law 21587
subst 21573 21569 21561 21586 21588
+ 20870 1
+ 17 196
= 21590 21591
+ 102 5
+ 21593 1
+ 102 8
= 21594 21595
all 21596
spec 23 5 333
spec 21597 117 21598
spec 21592 21272 21599
subst 21568 21570 21562 21589 21600
+ 21369 20002
+ 20870 193
= 21603 21590
spec 21445 17 21446
refl 21602
law 21606
subst 21604 20002 21272 21605 21607
+ 1 193
= 21563 21609
spec 20939 5 20940
refl 21537
law 21612
subst 21610 197 21369 21611 21613
subst 21565 21602 21566 21608 21614
subst 21565 21566 21562 21601 21615
subst 21564 21537 21562 21616 21613
+ 20912 207
+ 11441 21272
= 21619 1
+ 17 117
+ 5 21621
+ 102 21622
+ 102 191
+ 17 21624
+ 117 21625
= 21626 1
+ 102 21621
+ 5 21628
+ 117 21624
+ 17 21630
= 21631 25
+ 117 103
+ 102 118
= 21633 21634
spec 21464 17 21465
spec 21635 117 21636
refl 21629
law 21638
subst 21632 21628 21561 21637 21639
+ 117 25
+ 17 118
= 21641 21642
spec 21464 5 21465
spec 21643 21621 21644
subst 21627 21629 21562 21640 21645
+ 117 207
+ 102 21647
+ 191 21272
+ 117 21649
= 21650 118
= 21649 1
+ 117 17
+ 5 21653
+ 191 102
+ 17 21655
= 21656 25
spec 20939 17 20940
refl 21654
law 21659
subst 21657 21653 21621 21658 21660
+ 191 25
= 21662 21591
spec 21389 5 21390
spec 21663 17 21664
subst 21652 21654 21622 21661 21665
refl 21648
law 21667
subst 21651 21647 21622 21666 21668
+ 11441 1
= 21670 21384
spec 21490 117 21491
spec 21671 207 21672
subst 21620 21648 21623 21669 21673
subst 21620 21623 21562 21646 21674
+ 20912 18
+ 11441 20002
= 21677 21670
refl 21676
law 21679
subst 21678 18 207 21337 21680
= 21559 21341
refl 21558
law 21683
subst 21682 193 20912 20941 21684
subst 21560 21676 21618 21681 21685
subst 21560 21618 21562 21675 21686
subst 21560 21562 21537 21617 21687
= 21353 21559
+ 297 1
= 21690 21559
subst 21691 18 103 20007 21684
subst 21689 193 192 20957 21692
subst 21557 21558 21537 21688 21693
+ 1 21625
= 1 21556
+ 20870 208
+ 20872 21369
= 21698 1
+ 1 21624
+ 17 21700
+ 5 103
= 21595 21702
spec 21213 1 21214
spec 21703 21624 21704
+ 191 208
+ 17 21706
+ 217 21369
+ 102 21708
= 21709 103
= 21708 1
+ 1 21655
+ 217 117
+ 5 21713
= 21714 8
spec 11474 102 11475
refl 21712
law 21717
subst 21715 21655 21624 21716 21718
spec 21291 1 21292
spec 21388 102 21720
subst 21711 21712 21700 21719 21721
refl 21707
law 21723
subst 21710 21706 21700 21722 21724
+ 20872 1
= 21726 21286
spec 21249 191 21250
spec 21727 208 21728
subst 21699 21707 21701 21725 21729
subst 21699 21701 21695 21705 21730
+ 20870 103
+ 20872 197
= 21733 21726
refl 21732
law 21735
subst 21734 103 208 21447 21736
= 21556 21353
refl 21555
law 21739
subst 21738 192 20870 20901 21740
subst 21557 21732 21697 21737 21741
subst 21557 21697 21695 21731 21742
subst 21696 21555 21695 21743 21740
+ 20938 21272
+ 5 217
+ 21746 20912
= 21747 1
+ 1 21649
+ 217 20912
+ 5 21750
= 21751 8
= 21750 1
+ 102 21713
= 21754 103
refl 21656
law 21756
subst 21755 21655 21624 21716 21757
spec 21287 102 21293
subst 21753 21656 21625 21758 21759
refl 21749
law 21761
subst 21752 21649 21625 21760 21762
+ 21746 1
= 21764 21387
spec 23 1 333
spec 22 191 21766
spec 21765 21272 21767
subst 21748 21749 21695 21763 21768
+ 20938 20002
+ 21746 193
= 21771 21764
refl 21770
law 21773
subst 21772 20002 21272 21605 21774
= 21553 21609
spec 11474 1 11475
refl 21536
law 21778
subst 21776 196 20938 21777 21779
subst 21554 21770 21745 21775 21780
subst 21554 21745 21695 21769 21781
subst 21554 21695 21555 21744 21782
subst 21554 21555 21537 21694 21783
mp 21538 21552 21784
intro 21785
intro 21786
gen 21787
gen 21788
gen 21789
gen 21790
gen 21791
gen 21792
mp 206 21535 21793
intro 21794
imp 107 89
= 1 17
= 181 180
= 25 102
imp 21799 89
all 21800
imp 21801 89
= 103 117
imp 21803 89
all 21804
imp 21805 89
* 102 161
= 180 21807
= 17 102
imp 21808 21809
imp 21806 21810
= 118 17
imp 21812 89
all 21813
imp 21814 89
= 21807 181
= 102 5
imp 21816 21817
imp 21815 21818
all 21819
spec 186 5 333
spec 21820 17 21821
spec 21811 1 21822
= 118 5
imp 21824 89
all 21825
imp 21826 89
imp 21827 89
= 8 117
imp 21829 89
all 21830
imp 21831 89
imp 21828 21832
spec 174 17 333
spec 21833 5 21834
mp 21796 21835 333
mp 21802 21823 21836
* 102 6
= 1 21838
refl 180
law 21840
subst 21839 180 181 333 21841
mp 21798 21837 21842
refl 5
law 21844
subst 21797 5 17 21843 21845
mp 37 333 21846
intro 21847
= 21807 180
= 102 17
imp 21849 21850
imp 122 21851
= 196 17
imp 21853 89
all 21854
imp 21855 89
* 117 161
= 21857 181
= 117 5
imp 21858 21859
imp 21856 21860
all 21861
spec 186 17 333
spec 21862 5 21863
spec 21852 1 21864
mp 107 21865 333
mp 182 21866 333
mp 37 333 21867
intro 21868
mp 21796 21848 21869
intro 21870
dne 21871
intro 21872
gen 21873
gen 21874
gen 21875
mp 190 21795 21876
intro 21877
* 1 6
= 21879 0
= 117 1
= 117 118
= 1 5
refl 1
law 21884
subst 21883 1 0 333 21885
+ 117 0
= 1 21887
+ 102 0
add0 102
law 21890
refl 21889
law 21892
subst 21888 21889 102 21891 21893
subst 21882 0 1 21886 21894
subst 21881 103 17 333 21895
intro 21896
+ 64 1
= 21898 0
= 14449 0
imp 21900 159
spec 178 64 333
spec 21901 1 21902
+ 378 5
= 21904 1
* 5 136
= 1 21906
mulS 1 5
law 21908
refl 21879
law 21910
subst 21907 21879 21898 21909 21911
subst 21905 21879 0 333 21912
mp 21899 21903 21913
mp 159 21897 21914
intro 21915
+ 21838 21879
+ 21838 0
= 21917 21918
+ 1 21906
= 21920 5105
= 21906 0
imp 21921 21922
s 102
* 17 21924
+ 1 21925
= 21926 13
= 21925 5
imp 21927 21928
all 21929
spec 46 21879 333
spec 21930 0 21931
spec 21923 21838 21932
* 117 136
+ 21934 21906
= 21935 1
* 103 6
* 197 136
= 21938 1
* 17 6
* 102 136
= 21941 1
+ 21934 0
= 1 21943
add0 21838
law 21945
refl 21918
law 21947
subst 21944 21918 21838 21946 21948
= 1 21934
refl 21838
law 21951
subst 21950 21838 21940 333 21952
subst 21942 21838 21918 21949 21953
* 1 136
= 21938 21955
refl 21937
law 21957
subst 21956 103 17 333 21958
subst 21939 21940 21918 21954 21959
+ 20718 102
+ 64 21961
+ 1 21962
= 1 21938
* 208 2511
+ 51 17
* 21369 21966
= 21967 1
+ 1 64
+ 21969 21961
+ 5 378
+ 21971 1
+ 5 14449
= 21972 21973
spec 22 64 21766
spec 21974 21961 21975
* 1 2511
* 102 2511
+ 21977 21978
* 5 21966
* 117 21966
+ 21980 21981
= 21982 1
+ 21969 21978
+ 21971 21981
= 21985 21972
= 21981 1
+ 102 20718
spec 21445 20718 21446
* 102 51
+ 21990 125
* 117 51
+ 21992 123
= 21993 1
+ 102 125
+ 117 123
= 21996 118
refl 21995
law 21998
subst 21997 125 20718 20785 21999
+ 1 123
= 21993 22001
spec 53 102 333
refl 21991
law 22004
subst 22002 21990 102 22003 22005
subst 21994 21995 21988 22000 22006
* 117 280
+ 21992 237
= 22008 22009
* 191 8
+ 236 243
= 22011 22012
all 22013
spec 74 102 333
spec 22014 51 22015
spec 22010 5 22016
subst 21987 21991 21988 22007 22017
subst 21987 21988 21961 21989 22018
refl 21984
law 22020
subst 21986 21978 21961 22019 22021
+ 1 21981
= 21982 22023
= 21980 1
+ 52 64
* 5 51
+ 22027 378
+ 1 378
= 22028 22029
spec 53 1 333
refl 22026
law 22032
subst 22030 52 1 22031 22033
* 5 280
+ 22027 59
= 22035 22036
spec 74 1 333
spec 73 51 22038
spec 22037 5 22039
subst 22025 22026 21969 22034 22040
refl 21979
law 22042
subst 22024 21977 21969 22041 22043
subst 21983 21984 21970 22022 22044
* 21369 1
+ 59 237
= 22046 22047
spec 80 1 333
spec 79 102 22049
spec 22048 2511 22050
subst 21968 21979 21970 22045 22051
subst 21968 21970 21963 21976 22052
* 208 6
* 21369 136
= 22055 22046
= 136 1
+ 5 51
= 25 42
spec 15 5 333
spec 22059 51 22060
+ 17 51
= 1 22062
= 22062 1
+ 5 0
s 22065
+ 17 0
s 22067
= 22068 161
add0 5
law 22070
refl 22066
law 22072
subst 22069 22065 5 22071 22073
addS 5 0
law 22075
subst 22064 22066 6 22074 22076
refl 22058
law 22078
subst 22063 22058 6 22077 22079
subst 22057 22058 2511 22061 22080
refl 22054
law 22082
subst 22056 6 2511 22081 22083
subst 21956 103 208 21447 21958
subst 21939 22054 21965 22084 22085
subst 21939 21965 21963 22053 22086
subst 21964 21937 21963 22087 21958
+ 21961 21969
+ 12635 117
+ 22090 21971
= 22091 1
+ 64 102
+ 1 22093
+ 20718 22094
+ 378 117
+ 5 22096
+ 12635 22097
= 22098 1
+ 20718 22093
+ 1 22100
+ 12635 22096
+ 5 22102
= 22103 8
+ 12635 14449
+ 378 20771
= 22105 22106
spec 20823 64 20824
spec 22107 102 22108
refl 22101
law 22110
subst 22104 22100 21962 22109 22111
+ 12635 8
+ 5 20771
= 22113 22114
spec 20823 1 20824
spec 22115 22093 22116
subst 22099 22101 21963 22112 22117
+ 102 21969
+ 20718 22119
+ 117 21971
+ 12635 22121
= 22122 20771
= 22121 1
+ 102 64
+ 1 22125
+ 117 378
+ 5 22127
= 22128 8
spec 21445 64 21446
refl 22126
law 22131
subst 22129 22125 22093 22130 22132
spec 21212 64 21466
subst 22124 22126 22094 22133 22134
refl 22120
law 22136
subst 22123 22119 22094 22135 22137
+ 22090 1
+ 12635 118
= 22139 22140
spec 20860 102 20861
spec 22141 21969 22142
subst 22092 22120 22095 22138 22143
subst 22092 22095 21963 22118 22144
+ 21961 21879
+ 22090 21906
= 22147 22139
= 21906 1
= 21906 59
subst 22150 6 2511 22081 21911
subst 22149 21977 21969 22041 22151
refl 22146
law 22153
subst 22148 21879 21969 22152 22154
= 21935 21920
= 21934 1
= 21934 237
subst 22158 6 2511 22081 21952
subst 22157 21978 21961 22019 22159
refl 21917
law 22161
subst 22156 21838 21961 22160 22162
subst 21936 22146 22089 22155 22163
subst 21936 22089 21963 22145 22164
subst 21936 21963 21937 22088 22165
subst 21936 21937 21918 21960 22166
mp 21919 21933 22167
mp 21880 21916 22168
mp 21850 333 22169
intro 22170
gen 22171
mp 106 333 22172
intro 22173
dne 22174
intro 22175
intro 22176
gen 22177
gen 22178
gen 22179
mp 187 21878 22180
intro 22181
+ 5 161
= 22183 0
= 161 0
imp 22184 22185
imp 177 22186
all 22187
= 5105 0
= 0 0
imp 22189 22190
ind 177
refl 0
law 22193
intro 22194
mp 22191 22192 22195
= 9 0
nz 8
law 22198
s 18
= 22200 1
+ 17 6
= 1 22202
addS 5 1
law 22204
refl 22183
law 22206
subst 22203 22183 9 22205 22207
subst 22201 22183 0 333 22208
mp 22197 22199 22209
intro 22210
dne 22211
intro 22212
intro 22213
gen 22214
mp 22188 22196 22215
gen 22216
mp 179 22182 22217
intro 22218
imp 154 89
= 8 136
imp 22221 89
all 22222
imp 22223 89
imp 22220 22224
all 22225
imp 174 22226
all 22227
imp 92 89
imp 176 89
all 22230
imp 22231 89
imp 22229 22232
all 22233
ind 174
spec 92 1 333
mp 92 333 22236
intro 22237
dne 22238
intro 22239
gen 22240
mp 22234 22235 22241
spec 166 1 333
mp 160 22243 333
= 25 21924
imp 22245 89
all 22246
imp 22247 89
s 117
= 8 22249
imp 22250 89
all 22251
imp 22252 89
subst 21797 5 161 333 21845
= 8 102
imp 22255 89
all 22256
imp 22257 89
spec 143 1 333
spec 142 17 22259
imp 111 89
spec 21833 1 333
+ 21924 1
= 22263 17
imp 22264 89
all 22265
imp 22266 89
+ 22249 1
= 22268 5
imp 22269 89
all 22270
imp 22271 89
= 22268 6
imp 22273 89
all 22274
imp 22275 89
imp 21827 22276
spec 143 17 333
spec 22277 1 22278
mp 111 22279 333
subst 22272 161 5 22254 22280
mp 22267 333 22281
intro 22282
mp 22261 22262 22283
mp 22258 22260 22284
subst 22253 161 5 22254 22285
mp 22248 333 22286
intro 22287
gen 22288
mp 164 22244 22289
intro 22290
dne 22291
mp 22224 333 22292
intro 22293
= 8 21924
imp 22295 89
all 22296
imp 22297 89
spec 92 6 333
subst 22298 0 1 21886 22299
mp 22224 333 22300
intro 22301
mp 160 22294 22302
intro 22303
dne 22304
intro 22305
gen 22306
intro 22307
gen 22308
mp 22228 22242 22309
mp 175 22219 22310
intro 22311
imp 22185 89
= 6 161
imp 22314 89
all 22315
imp 22316 89
imp 22313 22317
imp 166 22318
all 22319
imp 22190 89
= 0 161
imp 22322 89
all 22323
imp 22324 89
imp 22321 22325
ind 166
mp 22190 333 22194
intro 22328
dne 22329
intro 22330
mp 22326 22327 22331
= 161 161
spec 22315 1 333
refl 161
law 22335
mp 22333 22334 22336
intro 22337
intro 22338
intro 22339
gen 22340
mp 22320 22332 22341
mp 167 22312 22342
intro 22343
= 137 17
imp 22345 89
all 22346
imp 22347 89
spec 149 5 333
= 22263 5
imp 22350 89
all 22351
imp 22352 89
imp 98 22353
imp 22267 22354
= 22268 17
imp 22356 89
all 22357
imp 22358 89
imp 98 22272
imp 22359 22360
all 22361
spec 115 6 333
spec 22362 1 22363
spec 22355 5 22364
mp 154 22365 333
spec 100 1 333
spec 99 5 22367
subst 21797 5 1 333 21845
mp 21883 22368 22369
mp 172 22366 22370
mp 22348 22349 22371
intro 22372
intro 22373
gen 22374
gen 22375
mp 158 22344 22376
intro 22377
nz 1
law 22379
= 22183 22065
+ 1 6
= 22382 5105
= 6 0
imp 22383 22384
+ 1 136
= 22386 13
= 136 5
imp 22387 22388
all 22389
spec 46 161 333
spec 22390 0 22391
spec 22385 5 22392
= 22202 1
+ 136 5
= 22395 1
= 1 22067
refl 22065
law 22398
subst 22397 22065 5 22071 22399
subst 22396 5 22065 22400 333
+ 51 13
= 1 22395
+ 2511 1
+ 21966 5
= 22405 1
+ 51 8
+ 51 18
= 22408 280
spec 22059 1 22060
refl 22407
law 22411
subst 22409 8 13 22410 22412
+ 21966 1
+ 51 25
= 22414 22415
= 22404 22407
all 22417
spec 23 51 333
spec 22418 5 22419
spec 22416 1 22420
subst 22406 22407 22402 22413 22421
= 22395 13
refl 7
law 22424
subst 22423 6 2511 22081 22425
subst 22396 22404 22402 22422 22426
subst 22403 7 22402 22427 22425
+ 5 280
+ 17 2511
= 22430 1
+ 17 280
= 22432 22415
all 21703
spec 34 5 333
spec 22434 51 22435
spec 22433 1 22436
subst 22431 22407 22402 22413 22437
= 22202 25
= 6 1
spec 15 1 333
spec 14 51 22441
= 1 22058
= 22058 1
s 5105
= 22066 161
add0 1
law 22447
refl 22445
law 22449
subst 22446 5105 1 22448 22450
addS 1 0
law 22452
subst 22444 22445 161 22451 22453
refl 2737
law 22455
subst 22443 2737 161 22454 22456
subst 22440 2737 280 22442 22457
subst 22439 161 280 22458 22207
subst 22394 22429 22402 22438 22459
subst 22394 22402 7 22428 22460
subst 22394 7 22065 22401 22461
mp 22381 22393 22462
mp 22185 22380 22463
mp 89 333 22464
intro 22465
gen 22466
mp 147 333 22467
intro 22468
dne 22469
intro 22470
gen 22471
mp 150 22378 22472
intro 22473
= 22263 136
imp 22475 89
all 22476
imp 22477 89
spec 22476 1 333
+ 21924 5
= 22480 161
= 1 21593
refl 25
law 22483
subst 22482 25 5 333 22484
subst 21797 5 25 22485 21845
= 22480 1
+ 51 42
s 25
s 21593
= 1 22490
= 22490 1
+ 42 51
+ 5 102
+ 22494 51
= 22495 1
+ 1 21966
= 22429 22407
spec 34 1 333
spec 33 51 22499
spec 22498 17 22500
+ 1 22062
+ 102 51
+ 5 22503
= 22504 8
spec 21335 51 21336
refl 22502
law 22507
subst 22505 22062 21966 22506 22508
+ 22494 1
= 22510 21702
spec 22 17 21766
spec 22511 51 22512
subst 22496 22502 22497 22509 22513
subst 22496 22497 22488 22501 22514
s 42
= 1 22495
+ 42 0
s 22518
+ 22494 0
s 22520
= 22521 161
add0 42
law 22523
refl 22519
law 22525
subst 22522 22518 42 22524 22526
addS 42 0
law 22528
subst 22496 22519 22516 22527 22529
refl 22493
law 22531
subst 22517 22493 22516 22530 22532
= 22490 161
spec 21335 1 21336
refl 22489
law 22536
subst 22534 25 42 22535 22537
subst 22492 22516 22493 22533 22538
subst 22492 22493 22488 22515 22539
subst 22491 22489 22488 22540 22537
+ 51 102
+ 22542 5
= 22543 1
+ 51 21593
= 22545 280
refl 22415
law 22547
subst 22546 25 42 22535 22548
+ 22542 1
+ 51 103
= 22550 22551
spec 22418 17 22419
spec 22552 1 22553
subst 22544 22415 22488 22549 22554
= 22480 13
= 21924 1
= 1 22503
= 22503 1
s 21889
= 22560 161
add0 17
law 22562
refl 22068
law 22564
subst 22561 22067 17 22563 22565
addS 17 0
law 22567
subst 22559 22068 136 22566 22568
refl 22062
law 22570
subst 22558 22062 136 22569 22571
subst 22557 22062 21966 22506 22572
refl 137
law 22574
subst 22556 136 21966 22573 22575
subst 22487 22414 22488 22555 22576
subst 22487 22488 22489 22541 22577
subst 22481 25 5 22486 22578
mp 138 22479 22579
intro 22580
mp 22478 333 22581
intro 22582
gen 22583
mp 97 333 22584
intro 22585
dne 22586
intro 22587
gen 22588
gen 22589
mp 144 22474 22590
intro 22591
+ 4256 1
= 22593 123
imp 22594 89
all 22595
imp 22596 89
+ 3830 1
= 22598 4256
imp 22599 89
all 22600
imp 22601 89
+ 20718 237
+ 4256 22603
= 22604 123
spec 22600 22603 333
+ 12635 64
+ 3830 22607
= 22608 2812
= 1 191
= 1 222
refl 223
law 22612
subst 22611 223 117 333 22613
refl 117
law 22615
subst 22610 117 223 22614 22616
* 222 5
+ 12635 22618
+ 3830 22619
* 222 1
= 22620 22621
= 1 102
subst 20006 103 17 333 20005
refl 17
law 22625
subst 22623 17 103 22624 22626
= 22620 1
+ 20718 4249
+ 2944 22629
+ 64 22630
* 223 103
* 222 197
= 1 22633
= 22633 1
* 21200 208
* 21199 21369
= 22637 1
+ 64 20718
+ 2944 4249
+ 22639 22640
+ 378 12635
+ 4076 3805
+ 22642 22643
= 22644 1
+ 20718 22640
+ 64 22646
+ 12635 22643
+ 378 22648
= 22649 14449
spec 20819 4249 20825
refl 22647
law 22652
subst 22650 22646 22630 22651 22653
+ 22642 1
= 22655 22106
+ 312 5
+ 22657 1
+ 312 8
= 22658 22659
all 22660
spec 23 64 333
spec 22661 20718 22662
spec 22656 22640 22663
subst 22645 22647 22631 22654 22664
* 5 208
* 191 208
+ 22666 22667
* 17 21369
* 217 21369
+ 22669 22670
= 22671 1
+ 22639 22667
+ 22642 22670
= 22674 22655
= 22670 1
+ 243 4256
+ 3822 3830
= 22678 1
+ 2944 4256
+ 4076 3830
= 22681 20543
refl 22680
law 22683
subst 22682 4256 4249 4260 22684
= 22678 13090
refl 22677
law 22687
subst 22686 243 2944 11209 22688
subst 22679 22680 22640 22685 22689
spec 2584 1 2585
spec 14606 102 22691
subst 22676 22677 22640 22690 22692
refl 22673
law 22694
subst 22675 22667 22640 22693 22695
+ 1 22670
= 22671 22697
= 22669 1
+ 59 20718
+ 69 12635
= 22701 20772
refl 22700
law 22703
subst 22702 59 64 11184 22704
* 102 8
+ 125 239
= 22706 22707
all 22708
spec 74 5 333
spec 22709 1 22710
spec 72 102 22711
subst 22699 22700 22639 22705 22712
refl 22668
law 22714
subst 22698 22666 22639 22713 22715
subst 22672 22673 22641 22696 22716
* 21199 1
+ 70 2091
= 22718 22719
* 21593 1
+ 239 59
= 22721 22722
all 22723
spec 80 5 333
spec 22724 191 22725
spec 22720 208 22726
subst 22638 22668 22641 22717 22727
subst 22638 22641 22631 22665 22728
* 21200 103
* 21199 197
= 22731 22718
refl 22730
law 22733
subst 22732 103 208 21447 22734
* 1 197
= 22633 22736
refl 22632
law 22738
subst 22737 223 21200 21258 22739
subst 22635 22730 22636 22735 22740
subst 22635 22636 22631 22729 22741
subst 22634 22632 22631 22742 22739
+ 2944 20718
+ 64 22744
+ 4249 22745
+ 4076 12635
+ 378 22747
+ 3805 22748
= 22749 1
+ 4249 22744
+ 64 22751
+ 3805 22747
+ 378 22753
= 22754 14449
= 22753 1
+ 4249 20718
+ 2944 22757
+ 3805 12635
+ 4076 22759
= 22760 20543
spec 20306 20718 20307
refl 22758
law 22763
subst 22761 22757 22629 22762 22764
+ 3805 20543
+ 4076 20304
= 22766 22767
spec 20360 2944 20361
spec 22768 20718 22769
subst 22756 22758 22630 22765 22770
refl 22752
law 22772
subst 22755 22751 22630 22771 22773
+ 3805 14449
+ 378 20304
= 22775 22776
spec 20360 64 20361
spec 22777 22744 22778
subst 22750 22752 22631 22774 22779
+ 20718 20929
+ 4249 22781
+ 3805 22619
= 22783 20304
= 22619 1
+ 64 2944
+ 20718 22786
+ 378 4076
+ 12635 22788
= 22789 1
+ 20718 2944
+ 64 22791
+ 12635 4076
+ 378 22793
= 22794 14449
spec 20773 2944 20774
refl 22792
law 22797
subst 22795 22791 22744 22796 22798
spec 22107 2944 22108
subst 22790 22792 22745 22799 22800
= 22619 20771
= 22618 1
* 21200 1
* 21199 5
= 22805 1
+ 59 243
+ 69 3822
= 22808 1
+ 64 243
+ 378 3822
= 22811 14449
refl 22810
law 22813
subst 22812 243 2944 11209 22814
= 22808 11454
refl 22807
law 22817
subst 22816 59 64 11184 22818
subst 22809 22810 22786 22815 22819
spec 22720 1 22726
subst 22806 22807 22786 22820 22821
= 22618 64
refl 20929
law 22824
subst 22823 223 21200 21258 22825
subst 22803 22804 22786 22822 22826
refl 22781
law 22828
subst 22802 20929 22786 22827 22829
subst 22785 22787 22745 22801 22830
refl 22782
law 22832
subst 22784 22781 22745 22831 22833
+ 1 22619
= 22620 22835
+ 4256 22781
refl 22837
law 22838
subst 22836 4256 4249 4260 22839
subst 22628 22782 22746 22834 22840
subst 22628 22746 22631 22780 22841
subst 22628 22631 22632 22743 22842
subst 22622 103 17 22627 22843
subst 22609 223 117 22617 22844
mp 22605 22606 22845
intro 22846
mp 22602 333 22847
intro 22848
gen 22849
mp 106 333 22850
intro 22851
dne 22852
mp 22597 333 22853
intro 22854
gen 22855
mp 121 333 22856
intro 22857
dne 22858
intro 22859
intro 22860
gen 22861
gen 22862
gen 22863
gen 22864
mp 135 22592 22865
intro 22866
= 196 102
imp 22868 89
all 22869
imp 22870 89
= 21210 17
spec 22869 8 333
+ 191 18
= 22874 1
= 22874 13
= 1 117
= 1 192
refl 197
law 22879
subst 22878 197 102 333 22880
refl 102
law 22882
subst 22877 102 197 22881 22883
+ 1 21369
+ 192 5
= 1 22886
= 22886 1
+ 21369 1
+ 20870 5
= 22890 1
+ 5 21444
spec 22434 1 22435
spec 32 117 22893
+ 17 223
= 22895 25
refl 21211
law 22897
subst 22896 118 21444 21499 22898
spec 21592 1 21599
subst 22891 21211 22892 22899 22900
subst 22891 22892 22885 22894 22901
= 22886 13
refl 21247
law 22904
subst 22903 197 21369 21611 22905
subst 22888 22889 22885 22902 22906
subst 22887 21247 22885 22907 22905
+ 117 13
+ 191 207
= 22910 1
+ 5 192
= 22912 8
refl 21353
law 22914
subst 22913 197 21369 21611 22915
spec 21398 5 21399
subst 22911 21353 22885 22916 22917
= 22874 196
refl 21210
law 22920
subst 22919 8 13 22410 22921
subst 22875 22909 22885 22918 22922
subst 22875 22885 21247 22908 22923
subst 22876 197 102 22884 22924
subst 22875 103 17 22627 22925
mp 22872 22873 22926
intro 22927
mp 22871 333 22928
intro 22929
gen 22930
mp 106 333 22931
intro 22932
dne 22933
mp 21815 333 22934
intro 22935
gen 22936
mp 106 333 22937
intro 22938
dne 22939
intro 22940
intro 22941
gen 22942
gen 22943
gen 22944
mp 116 22867 22945
intro 22946
= 22065 1
spec 96 0 333
= 22067 1
subst 22950 5 1 333 22071
mp 22948 22949 22951
intro 22952
intro 22953
gen 22954
gen 22955
mp 101 22947 22956
intro 22957
spec 90 1 333
spec 3 1 333
mp 3 22959 22960
intro 22961
gen 22962
mp 93 22958 22963
intro 22964
* 69 161
* 17 181
= 22966 22967
imp 84 22968
all 22969
* 59 0
* 1 0
* 5 22972
= 22971 22973
ind 84
* 69 0
= 22976 1
* 5 0
* 17 0
= 22979 70
= 1 22978
mul0 1
law 22982
refl 22972
law 22984
subst 22981 22972 0 22983 22985
refl 22978
law 22987
subst 22980 0 22972 22986 22988
= 1 22979
mul0 5
law 22991
subst 22990 22978 0 22992 22988
subst 340 22978 22973 22989 22993
mul0 59
law 22995
subst 22977 0 22973 22994 22996
mp 22974 22975 22997
* 313 6
= 22999 1
+ 82 69
* 313 5
+ 23002 313
= 23003 1
+ 83 69
* 102 69
+ 23006 313
= 23007 1
+ 59 5
* 17 23009
+ 69 17
* 102 23011
= 23012 239
= 1 21940
mulS 5 1
law 23015
refl 181
law 23017
subst 23014 181 23009 23016 23018
refl 23010
law 23020
subst 23013 23009 181 23019 23021
= 1 23012
+ 69 1
* 102 23024
+ 23006 239
= 23025 23026
* 117 8
+ 242 237
= 23028 23029
all 23030
spec 74 17 333
spec 23031 59 23032
spec 23027 5 23033
subst 23023 23010 23005 23034 23021
subst 23008 23010 22967 23022 23035
+ 1 313
= 23003 23037
refl 23001
law 23039
subst 23038 82 83 333 23040
subst 23004 23005 22967 23036 23041
mulS 69 1
law 23043
subst 23000 23001 22967 23042 23044
intro 23045
gen 23046
mp 22970 22998 23047
gen 23048
gen 23049
mp 87 22965 23050
intro 23051
* 20002 5
= 23053 1
* 1 18
* 5 20002
= 23056 1
+ 2891 64
+ 20718 378
= 23059 1
+ 70 64
+ 125 378
+ 125 1
= 23062 23063
spec 66 1 333
spec 65 5 23065
refl 23061
law 23067
subst 23064 64 59 23066 23068
= 23059 22029
spec 65 17 23065
refl 23058
law 23072
subst 23070 2891 70 23071 23073
subst 23060 23061 77 23069 23074
* 5 103
+ 20718 59
= 23076 23077
spec 73 17 22038
spec 23078 5 23079
subst 23057 23058 77 23075 23080
* 20002 1
* 1 20002
= 23082 23083
spec 66 18 333
spec 23084 1 23085
subst 23054 23055 77 23081 23086
gen 23087
gen 23088
gen 23089
mp 81 23052 23090
intro 23091
* 17 22183
+ 69 180
= 23093 23094
imp 72 23095
all 23096
* 5 5105
+ 59 22978
= 23098 23099
ind 72
* 17 22065
= 23102 1
= 69 1
+ 59 0
+ 69 0
= 23106 23024
refl 23105
law 23108
subst 23107 0 22978 22993 23109
= 1 23106
add0 59
law 23112
subst 23111 23105 59 23113 23109
subst 23104 23105 23099 23110 23114
= 23102 70
refl 23098
law 23117
subst 23116 5105 1 22448 23118
subst 23103 59 23099 23115 23119
mp 23100 23101 23120
* 102 22202
= 23122 1
* 17 9
* 102 22200
= 23125 1
+ 68 17
* 102 18
+ 23128 102
= 23129 1
+ 71 17
+ 313 125
+ 23132 102
= 23133 1
+ 70 17
+ 69 23135
+ 125 102
+ 313 23137
+ 313 1
= 23138 23139
mulS 17 1
law 23141
subst 21839 180 23135 23142 21841
refl 23136
law 23144
subst 23140 23135 180 23143 23145
+ 23132 1
+ 313 23063
= 23147 23148
+ 385 5
+ 23150 1
+ 385 8
= 23151 23152
all 23153
spec 23 69 333
spec 23154 70 23155
spec 23149 17 23156
subst 23134 23136 23094 23146 23157
= 23129 208
refl 23127
law 23160
subst 23159 68 71 333 23161
subst 23130 23131 23094 23158 23162
mulS 17 8
law 23164
subst 23126 23127 23094 23163 23165
= 23122 239
refl 23093
law 23168
subst 23167 22183 9 22205 23169
subst 23123 23124 23094 23166 23170
intro 23171
gen 23172
mp 23097 23121 23173
gen 23174
gen 23175
mp 75 23092 23176
intro 23177
* 161 5
= 181 23179
imp 65 23180
all 23181
= 22972 48
ind 65
= 22978 1
= 1 7339
refl 48
law 23187
subst 23186 48 0 11505 23188
subst 23185 0 48 23189 22983
mp 23183 23184 23190
= 21940 1
= 23011 1
+ 64 5
* 6 17
= 1 23195
spec 62 1 333
spec 61 5 23197
refl 23179
law 23199
subst 23196 23179 23194 23198 23200
= 23011 42
refl 23009
law 23203
subst 23202 59 64 333 23204
subst 23193 23194 23179 23201 23205
subst 23192 23009 23179 23206 23016
intro 23207
gen 23208
mp 23182 23191 23209
gen 23210
mp 67 23178 23211
intro 23212
* 6 161
+ 181 161
= 23214 23215
imp 61 23216
all 23217
* 161 0
+ 22972 0
= 23219 23220
ind 61
* 6 0
= 23223 1
+ 22978 0
= 1 23225
add0 22972
law 23227
refl 23220
law 23229
subst 23226 23220 22972 23228 23230
subst 340 22972 23220 23231 22986
mul0 161
law 23233
subst 23224 0 23220 23232 23234
mp 23221 23222 23235
* 136 6
= 23237 1
+ 58 6
* 136 5
+ 23240 136
= 23241 1
+ 60 6
+ 69 5
+ 23244 136
= 23245 1
+ 60 5
s 23247
+ 23244 17
s 23249
= 23250 1
+ 23009 1
s 23252
+ 23011 5
s 23254
= 23255 1
+ 23009 161
+ 23011 6
= 23258 22382
refl 23257
law 23260
subst 23259 23009 181 23019 23261
= 1 23258
addS 23009 1
law 23264
subst 23263 23257 23253 23265 23261
subst 23256 23257 23215 23262 23266
= 23250 161
+ 23244 1
+ 23024 5
= 23269 23270
+ 313 5
+ 23272 1
+ 23139 5
= 23273 23274
all 23275
spec 29 59 333
spec 23276 1 23277
spec 23271 5 23278
refl 23248
law 23280
subst 23268 23247 23252 23279 23281
subst 23251 23253 23215 23267 23282
addS 60 5
law 23284
subst 23246 23248 23215 23283 23285
= 23241 22386
refl 23239
law 23288
subst 23287 58 60 333 23289
subst 23242 23243 23215 23286 23290
mulS 6 1
law 23292
subst 23238 23239 23215 23291 23293
intro 23294
gen 23295
mp 23218 23236 23296
gen 23297
mp 63 23213 23298
intro 23299
* 51 161
= 23301 161
imp 56 23302
all 23303
* 51 0
= 23305 0
ind 56
mul0 51
law 23308
mp 23306 23307 23309
* 51 6
= 23311 1
+ 55 51
+ 2469 51
= 23314 1
+ 55 0
s 23316
+ 2469 0
s 23318
= 23319 1
s 55
s 2469
= 23322 161
refl 23321
law 23324
subst 23323 55 1 333 23325
= 23319 161
add0 55
law 23328
refl 23317
law 23330
subst 23327 23316 55 23329 23331
subst 23320 23321 161 23326 23332
addS 55 0
law 23334
subst 23315 23317 161 23333 23335
mulS 51 1
law 23337
subst 23312 23313 161 23336 23338
intro 23339
gen 23340
mp 23304 23310 23341
mp 57 23300 23342
intro 23343
= 22027 1
+ 22972 1
+ 22978 5
= 23347 1
= 23347 13
refl 23346
law 23350
subst 23349 22972 0 22983 23351
subst 23348 2 1 22960 23352
mulS 1 0
law 23354
subst 23345 23346 1 23353 23355
gen 23356
mp 54 23344 23357
intro 23358
* 0 161
= 23360 0
imp 49 23361
all 23362
* 0 0
= 23364 0
ind 49
mul0 0
law 23367
mp 23365 23366 23368
* 0 6
= 23370 1
+ 48 0
+ 7339 0
= 23373 1
add0 48
law 23375
subst 23374 48 0 333 23376
mulS 0 1
law 23378
subst 23371 23372 0 23377 23379
intro 23380
gen 23381
mp 23363 23369 23382
mp 50 23359 23383
intro 23384
= 103 25
imp 23386 21850
= 118 8
imp 23388 21859
all 23389
spec 40 17 333
spec 23390 5 23391
spec 23387 1 23392
= 21593 1
= 22494 1
spec 14 5 22441
subst 23395 13 8 23396 333
subst 23394 42 8 23397 22535
mp 36 23393 23398
intro 23399
gen 23400
gen 23401
gen 23402
mp 47 23385 23403
intro 23404
+ 17 161
= 23406 22183
imp 23407 37
imp 38 23408
all 23409
= 22065 5105
imp 23411 94
ind 38
= 17 1
subst 22950 5105 1 22448 333
subst 23414 22065 1 23415 22400
intro 23416
mp 23412 23413 23417
= 22489 9
inj 25 8
law 23420
+ 102 6
= 23422 1
subst 23423 22183 9 22205 333
= 1 23422
addS 17 1
law 23426
refl 23406
law 23428
subst 23425 23406 22489 23427 23429
subst 22492 23406 9 23424 23430
mp 23419 23421 23431
mp 36 333 23432
intro 23433
intro 23434
gen 23435
mp 23410 23418 23436
gen 23437
gen 23438
mp 41 23405 23439
intro 23440
+ 102 18
= 23442 1
+ 20002 5
= 23444 1
+ 207 1
+ 21272 1
= 23447 21208
spec 21597 17 21598
spec 23448 1 23449
= 23444 13
refl 19
law 23452
subst 23451 18 207 21337 23453
subst 23445 23446 31 23450 23454
= 1 23444
+ 20002 1
= 23457 21207
spec 21249 5 21250
spec 23458 1 23459
subst 23456 19 20 23460 23453
subst 23443 19 31 23455 23461
gen 23462
gen 23463
gen 23464
mp 35 23441 23465
intro 23466
+ 17 13
+ 21593 17
= 1 23469
spec 21249 1 21250
spec 21596 5 23471
refl 26
law 23473
subst 23470 26 23468 23472 23474
= 23442 103
refl 20
law 23477
subst 23476 8 13 22410 23478
subst 23443 23468 26 23475 23479
subst 23445 20 26 23480 23460
gen 23481
gen 23482
gen 23483
mp 30 23467 23484
intro 23485
+ 18 161
+ 17 22183
= 23487 23488
imp 21 23489
all 23490
+ 8 0
+ 5 5105
= 23492 23493
ind 21
+ 18 0
= 23496 1
= 18 25
= 1 22065
refl 5105
law 23500
subst 23499 5105 1 22448 23501
refl 8
law 23503
subst 23498 1 5105 23502 23504
add0 8
law 23506
subst 23497 8 23493 23505 23507
mp 23494 23495 23508
+ 20002 6
= 23510 1
s 19
s 23444
= 23513 1
s 20
s 23442
= 23516 1
+ 17 9
+ 102 22200
= 23519 103
refl 23518
law 23521
subst 23520 9 22183 22208 23522
= 1 23519
addS 17 8
law 23525
subst 23524 23518 23515 23526 23522
subst 23517 23518 23488 23523 23527
= 23513 161
refl 23512
law 23530
subst 23529 19 20 333 23531
subst 23514 23515 23488 23528 23532
addS 18 1
law 23534
subst 23511 23512 23488 23533 23535
intro 23536
gen 23537
mp 23491 23509 23538
gen 23539
gen 23540
mp 24 23486 23541
intro 23542
+ 161 5
= 22183 23544
imp 14 23545
all 23546
= 5105 2
ind 14
+ 0 5
= 1 23550
refl 2
law 23552
subst 23551 2 1 22960 23553
subst 22948 1 2 23554 22448
mp 23548 23549 23555
s 13
+ 6 17
= 1 23558
spec 11 1 333
spec 10 5 23560
refl 23544
law 23562
subst 23559 23544 23557 23561 23563
= 22200 161
refl 9
law 23566
subst 23565 8 13 333 23567
subst 22201 23557 23544 23564 23568
subst 22394 9 23544 23569 22205
intro 23570
gen 23571
mp 23547 23556 23572
gen 23573
mp 16 23543 23574
intro 23575
+ 6 161
s 22183
= 23577 23578
imp 10 23579
all 23580
+ 161 0
= 23582 22445
ind 10
+ 6 0
= 23585 1
subst 22314 1 5105 23502 22336
add0 161
law 23588
subst 23586 161 22445 23587 23589
mp 23583 23584 23590
+ 136 6
= 23592 1
s 7
s 22395
= 23595 1
s 9
s 22200
= 23598 161
refl 23597
law 23600
subst 23599 9 22183 22208 23601
= 23595 161
refl 23594
law 23604
subst 23603 7 9 333 23605
subst 23596 23597 23578 23602 23606
addS 6 1
law 23608
subst 23593 23594 23578 23607 23609
intro 23610
gen 23611
mp 23581 23591 23612
gen 23613
mp 12 23576 23614
intro 23615
+ 0 161
= 23617 161
imp 3 23618
all 23619
+ 0 0
= 23621 0
ind 3
add0 0
law 23624
mp 23622 23623 23625
+ 0 6
= 23627 1
s 2
s 23550
= 23630 161
refl 23629
law 23632
subst 23631 2 1 333 23633
addS 0 1
law 23635
subst 23628 23629 161 23634 23636
intro 23637
gen 23638
mp 23620 23626 23639
mp 4 23616 23640"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (n5 + n6)) → False)) → False) → (((((((n1 * n3) * (n1 * n3)) + ((n0 * (n2 * n4)) * (n0 * (n2 * n4)))) + ((0 * (((n1 * n4) * (n1 * n4)) + ((n3 * n2) * (n3 * n2)))) + (n0 * (((n3 * n2) * (n1 * n4)) + ((n1 * n4) * (n3 * n2)))))) + 0) = (((((n0 * (n2 * n4)) * (n1 * n3)) + ((n1 * n3) * (n0 * (n2 * n4)))) + ((n0 * (((n1 * n4) * (n1 * n4)) + ((n3 * n2) * (n3 * n2)))) + (0 * (((n3 * n2) * (n1 * n4)) + ((n1 * n4) * (n3 * n2)))))) + ((n5 + n6) * (n5 + n6)))) → ((((n1 * n3) + ((0 * n7) + ((n5 + n6) * n8))) = ((n0 * (n2 * n4)) + (((n5 + n6) * n7) + (0 * n8)))) → ((((n1 * n4) + ((0 * n9) + ((n5 + n6) * n10))) = ((n3 * n2) + (((n5 + n6) * n9) + (0 * n10)))) → (((((n7 * n7) + (n8 * n8)) + ((0 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (0 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0)))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ 0) + n11) = (n5 + n6))) → (((((((n1 * n3) * (n1 * n3)) + ((n0 * (n2 * n4)) * (n0 * (n2 * n4)))) + ((0 * (((n1 * n4) * (n1 * n4)) + ((n3 * n2) * (n3 * n2)))) + (n0 * (((n3 * n2) * (n1 * n4)) + ((n1 * n4) * (n3 * n2)))))) + 0) = (((((n0 * (n2 * n4)) * (n1 * n3)) + ((n1 * n3) * (n0 * (n2 * n4)))) + ((n0 * (((n1 * n4) * (n1 * n4)) + ((n3 * n2) * (n3 * n2)))) + (0 * (((n3 * n2) * (n1 * n4)) + ((n1 * n4) * (n3 * n2)))))) + ((n5 + n6) * (n5 + n6)))) → ((((n1 * n3) + ((0 * n7) + ((n5 + n6) * n8))) = ((n0 * (n2 * n4)) + (((n5 + n6) * n7) + (0 * n8)))) → ((((n1 * n4) + ((0 * n9) + ((n5 + n6) * n10))) = ((n3 * n2) + (((n5 + n6) * n9) + (0 * n10)))) → (((((n7 * n7) + (n8 * n8)) + ((0 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (0 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0)))))))))))))))))) :=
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
