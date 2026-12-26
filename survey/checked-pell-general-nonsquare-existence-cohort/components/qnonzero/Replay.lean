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
  peanis_table% "v n5
* 0 0
v n0
+ 1 2
v n6
v n4
* 5 5
* 4 6
v n1
+ 7 8
= 3 9
v n3
* 11 11
+ 12 2
v n2
* 14 14
* 4 15
+ 16 8
= 13 17
* 0 14
* 11 5
= 19 20
* 8 15
z
* 2 23
+ 22 24
* 2 6
* 8 23
+ 26 27
+ 25 28
* 2 15
+ 30 27
* 8 6
+ 32 24
+ 31 33
= 29 34
imp 21 35
imp 18 36
imp 10 37
all 38
all 39
all 40
all 41
all 42
all 43
all 44
* 11 14
= 46 23
s 23
+ 48 2
+ 5 11
= 49 50
bot
imp 51 52
all 53
imp 54 52
* 11 8
* 14 23
+ 56 57
* 14 2
* 11 23
+ 59 60
+ 58 61
* 14 8
+ 63 60
* 11 2
+ 65 57
+ 64 66
= 62 67
= 8 2
imp 68 69
imp 55 70
imp 47 71
all 72
all 73
all 74
all 75
s 0
+ 77 2
= 78 11
imp 79 52
all 80
imp 81 52
* 8 2
= 83 23
+ 14 8
= 49 85
imp 86 52
all 87
imp 88 52
imp 21 52
imp 18 90
imp 10 91
imp 89 92
imp 84 93
imp 82 94
all 95
all 96
all 97
all 98
all 99
all 100
all 101
imp 76 102
imp 45 103"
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
= 5 1
= 25 5
bot
imp 83 84
all 85
imp 86 84
imp 82 87
all 88
all 89
v n3
+ 91 1
= 92 17
imp 93 84
all 94
imp 95 84
= 92 5
imp 97 84
all 98
imp 99 84
imp 87 100
imp 96 101
all 102
all 103
all 104
v n4
+ 106 1
= 107 91
imp 108 84
all 109
imp 110 84
* 106 17
+ 112 1
* 91 5
= 113 114
imp 115 84
all 116
imp 117 84
imp 87 118
imp 111 119
all 120
all 121
all 122
all 123
= 7 5
imp 125 84
all 126
imp 127 84
imp 128 84
all 129
* 5 5
s 131
+ 132 1
* 6 6
= 133 134
imp 135 84
all 136
imp 137 84
all 138
* 91 17
= 140 0
+ 51 1
+ 106 91
= 142 143
imp 144 84
all 145
imp 146 84
* 17 0
+ 114 148
* 91 0
+ 70 150
+ 149 151
+ 69 150
* 91 1
+ 154 148
+ 153 155
= 152 156
imp 157 82
imp 147 158
imp 141 159
all 160
all 161
all 162
all 163
imp 164 164
v n5
* 166 166
+ 167 1
v n6
* 106 106
* 169 170
+ 171 5
= 168 172
* 91 91
+ 174 1
* 17 17
* 169 176
+ 177 5
= 175 178
* 166 17
* 91 106
= 180 181
* 5 176
* 1 0
+ 183 184
* 1 170
* 5 0
+ 186 187
+ 185 188
* 1 176
+ 190 187
* 5 170
+ 192 184
+ 191 193
= 189 194
imp 182 195
imp 179 196
imp 173 197
all 198
all 199
all 200
all 201
all 202
all 203
all 204
imp 205 205
s 167
+ 207 1
= 208 167
imp 209 84
all 210
imp 211 84
hyp
spec 129 170 213
= 175 167
imp 215 84
all 216
imp 217 84
= 208 174
imp 219 84
all 220
imp 221 84
* 169 169
s 223
+ 224 1
= 225 170
imp 226 84
all 227
imp 228 84
+ 170 1
= 230 5
imp 231 84
all 232
imp 233 84
= 225 5
imp 235 84
all 236
imp 237 84
imp 234 238
imp 229 239
v n7
* 241 241
s 242
+ 243 1
= 244 17
imp 245 84
all 246
imp 247 84
= 244 5
imp 249 84
all 250
imp 251 84
imp 87 252
imp 248 253
all 254
s 170
spec 104 256 213
spec 255 176 257
spec 240 170 258
s 166
* 260 260
+ 261 1
= 262 174
imp 263 84
all 264
imp 265 84
= 208 261
imp 267 84
all 268
imp 269 84
s 169
* 271 271
= 225 272
imp 273 84
all 274
imp 275 84
+ 272 1
= 277 5
imp 278 84
all 279
imp 280 84
imp 281 238
imp 276 282
s 106
* 284 284
spec 255 285 257
spec 283 176 286
spec 138 106 213
mp 270 287 288
+ 260 1
= 290 91
imp 291 84
all 292
imp 293 84
+ 271 1
= 295 106
imp 296 84
all 297
imp 298 84
= 295 5
imp 300 84
all 301
imp 302 84
* 106 5
= 277 304
imp 305 84
all 306
imp 307 84
imp 303 308
imp 299 309
s 241
+ 311 1
= 312 166
imp 313 84
all 314
imp 315 84
* 311 17
+ 317 1
* 166 5
= 318 319
imp 320 84
all 321
imp 322 84
imp 87 323
imp 316 324
all 325
v n8
s 327
+ 328 1
= 329 91
imp 330 84
all 331
imp 332 84
* 328 17
+ 334 1
= 335 114
imp 336 84
all 337
imp 338 84
imp 87 339
imp 333 340
all 341
all 342
spec 123 284 213
spec 343 17 344
spec 326 284 345
spec 310 17 346
mp 294 347 213
mp 294 348 213
mp 266 289 349
mp 222 259 350
= 176 170
= 174 1
imp 353 234
spec 89 176 213
spec 354 170 355
= 142 18
imp 357 84
all 358
imp 359 84
= 59 0
= 69 0
+ 91 17
= 142 363
imp 364 84
all 365
imp 366 84
* 17 174
+ 368 187
+ 59 148
+ 369 370
* 5 174
+ 372 148
+ 70 187
+ 373 374
= 371 375
imp 376 353
imp 367 377
imp 362 378
= 112 0
+ 166 91
= 142 381
imp 382 84
all 383
imp 384 84
+ 304 148
* 106 0
+ 70 387
+ 386 388
+ 69 387
* 106 1
+ 391 148
+ 390 392
= 389 393
imp 394 82
imp 385 395
imp 380 396
all 397
all 398
mp 164 213 213
spec 163 5 400
spec 399 1 401
spec 161 176 402
spec 379 170 403
mp 361 404 213
mp 360 405 213
+ 223 1
* 241 167
+ 408 17
= 407 409
* 241 174
+ 411 17
= 230 412
* 169 91
* 106 166
= 414 415
+ 368 184
* 1 167
+ 418 148
+ 417 419
* 1 174
+ 421 148
* 17 167
+ 423 184
+ 422 424
= 420 425
imp 416 426
imp 413 427
imp 410 428
+ 242 1
* 327 223
+ 431 5
= 430 432
* 327 170
+ 434 5
= 168 435
* 241 106
* 166 169
= 437 438
* 1 223
+ 440 187
+ 193 441
* 5 223
+ 443 184
+ 188 444
= 442 445
imp 439 446
imp 436 447
imp 433 448
all 449
* 327 327
+ 451 1
v n9
* 453 242
+ 454 5
= 452 455
* 453 176
+ 457 5
= 407 458
* 327 17
* 169 241
= 460 461
* 1 242
+ 463 187
+ 185 464
* 5 242
+ 466 184
+ 191 467
= 465 468
imp 462 469
imp 459 470
imp 456 471
all 472
all 473
* 453 453
+ 475 1
v n10
* 477 451
+ 478 5
= 476 479
* 477 176
+ 481 5
= 175 482
* 453 17
* 91 327
= 484 485
* 1 451
+ 487 187
+ 185 488
* 5 451
+ 490 184
+ 191 491
= 489 492
imp 486 493
imp 483 494
imp 480 495
all 496
all 497
all 498
* 477 477
+ 500 1
v n11
* 502 170
+ 503 5
= 501 504
* 502 176
+ 506 5
= 175 507
* 477 17
= 509 181
imp 510 195
imp 508 511
imp 505 512
all 513
all 514
all 515
all 516
v n12
* 518 170
+ 519 5
= 168 520
* 518 176
+ 522 5
= 175 523
imp 524 196
imp 521 525
all 526
all 527
all 528
all 529
all 530
mp 205 213 213
spec 204 169 532
spec 531 166 533
spec 517 106 534
spec 499 91 535
spec 474 17 536
spec 450 5 537
spec 429 1 538
mp 173 539 213
mp 179 540 213
mp 182 541 213
mp 195 406 542
mp 352 356 543
mp 218 351 544
mp 212 214 545
intro 546
intro 547
intro 548
intro 549
intro 550
intro 551
gen 552
gen 553
gen 554
gen 555
gen 556
gen 557
gen 558
intro 559
intro 560
intro 561
intro 213
mp 206 562 563
intro 564
mp 165 565 563
intro 566
* 1 1
s 568
+ 1 1
+ 569 570
s 1
* 572 572
= 571 573
spec 136 570 213
+ 5 5
+ 132 576
= 577 1
+ 1 568
+ 1 579
+ 51 580
= 1 134
= 134 1
* 142 142
+ 51 5
* 585 585
= 586 1
+ 142 579
+ 585 1
+ 51 8
= 589 590
all 591
spec 23 51 213
spec 592 1 593
spec 591 579 594
* 51 142
* 1 142
+ 596 597
* 51 585
* 5 585
+ 599 600
= 601 1
+ 142 597
+ 585 600
= 604 589
= 600 1
+ 52 568
* 5 51
+ 608 131
+ 1 131
= 609 610
spec 53 1 213
refl 607
law 613
subst 611 52 1 612 614
* 5 142
+ 608 59
= 616 617
spec 74 1 213
spec 73 51 619
spec 618 1 620
subst 606 607 579 615 621
refl 603
law 623
subst 605 597 579 622 624
+ 1 600
= 601 626
= 599 1
* 51 51
+ 629 55
* 51 5
+ 629 631
= 632 1
+ 51 55
+ 51 631
= 635 142
spec 56 1 213
refl 634
law 638
subst 636 55 1 637 639
+ 1 631
= 632 641
spec 56 51 213
refl 630
law 644
subst 642 629 51 643 645
subst 633 634 142 640 646
= 596 630
* 51 8
+ 631 55
= 649 650
all 651
spec 74 51 213
spec 652 51 653
spec 648 1 654
subst 628 630 142 647 655
refl 598
law 657
subst 627 596 142 656 658
subst 602 603 588 625 659
* 585 1
+ 55 59
= 661 662
all 663
spec 80 51 213
spec 664 1 665
spec 663 142 666
subst 587 598 588 660 667
subst 587 588 581 595 668
* 142 572
* 585 6
= 671 661
= 6 1
+ 1 51
spec 15 1 213
spec 14 51 675
+ 5 51
= 1 677
= 677 1
+ 1 0
s 680
+ 5 0
s 682
= 683 572
add0 1
law 685
refl 681
law 687
subst 684 680 1 686 688
addS 1 0
law 690
subst 679 681 572 689 691
refl 674
law 693
subst 678 674 572 692 694
subst 673 674 142 676 695
refl 670
law 697
subst 672 572 142 696 698
* 1 6
= 134 700
refl 573
law 702
subst 701 572 142 696 703
subst 583 670 584 699 704
subst 583 584 581 669 705
subst 582 573 581 706 703
+ 51 568
+ 708 570
+ 51 131
+ 710 576
= 711 1
+ 568 570
+ 51 713
+ 131 576
+ 51 715
= 716 142
= 715 1
+ 568 1
+ 1 719
+ 131 5
+ 5 721
= 722 8
+ 131 1
= 724 610
spec 15 568 213
spec 725 1 726
refl 720
law 728
subst 723 719 579 727 729
+ 131 8
+ 5 724
= 731 732
+ 176 8
+ 176 1
+ 5 735
= 734 736
all 737
spec 34 568 213
spec 738 1 739
spec 733 1 740
subst 718 720 580 730 741
refl 714
law 743
subst 717 713 580 742 744
+ 710 1
+ 51 724
= 746 747
spec 592 568 593
spec 748 570 749
subst 712 714 581 745 750
+ 1 576
= 577 752
= 132 1
+ 568 51
spec 725 51 726
+ 131 51
= 1 757
= 757 1
+ 568 0
s 760
+ 131 0
s 762
= 763 572
add0 568
law 765
refl 761
law 767
subst 764 760 568 766 768
addS 568 0
law 770
subst 759 761 569 769 771
refl 755
law 773
subst 758 755 569 772 774
subst 754 755 708 756 775
refl 571
law 777
subst 753 569 708 776 778
subst 578 709 581 751 779
subst 578 581 573 707 780
mp 574 575 781
intro 782
gen 783
mp 139 567 784
intro 785
= 572 0
nz 1
law 788
+ 5 572
= 790 682
+ 1 6
= 792 680
= 6 0
imp 793 794
s 17
+ 1 796
= 797 13
= 796 5
imp 798 799
all 800
spec 46 572 213
spec 801 0 802
spec 795 5 803
+ 17 6
= 805 1
+ 796 5
= 807 1
+ 17 0
= 1 809
add0 5
law 811
refl 682
law 813
subst 810 682 5 812 814
subst 808 5 682 815 213
+ 51 13
= 1 807
+ 51 17
+ 819 5
= 820 1
+ 51 18
= 822 142
= 25 42
spec 15 5 213
spec 824 1 825
refl 590
law 827
subst 823 8 13 826 828
+ 819 1
+ 51 25
= 830 831
spec 592 5 593
spec 832 1 833
subst 821 590 817 829 834
= 807 13
= 796 1
spec 824 51 825
+ 17 51
= 1 839
= 839 1
s 809
= 842 572
refl 683
law 844
subst 843 682 5 812 845
addS 5 0
law 847
subst 841 683 6 846 848
refl 677
law 850
subst 840 677 6 849 851
subst 837 677 585 838 852
refl 7
law 854
subst 836 6 585 853 855
subst 808 589 817 835 856
subst 818 7 817 857 855
+ 5 142
+ 17 585
= 860 1
+ 17 142
= 862 831
+ 91 8
+ 5 92
= 864 865
all 866
spec 34 5 213
spec 867 51 868
spec 863 1 869
subst 861 590 817 829 870
= 805 25
refl 790
law 873
subst 872 572 142 696 874
subst 806 859 817 871 875
subst 806 817 7 858 876
subst 806 7 682 816 877
mp 791 804 878
mp 787 789 879
mp 84 213 880
intro 881
gen 882
mp 127 213 883
intro 884
dne 885
intro 886
gen 887
mp 130 786 888
intro 889
* 166 91
+ 891 1
= 892 112
imp 893 84
all 894
imp 895 84
* 169 106
+ 897 1
= 898 891
imp 899 84
all 900
imp 901 84
* 5 91
+ 903 391
+ 891 904
= 905 112
spec 900 904 213
* 17 106
+ 908 64
+ 897 909
* 1 91
= 910 911
+ 166 5
= 1 166
+ 169 17
= 1 915
refl 913
law 917
subst 916 913 106 213 918
refl 106
law 920
subst 914 106 913 919 921
* 915 5
+ 908 923
+ 897 924
* 915 1
= 925 926
= 1 91
+ 106 5
= 1 929
refl 92
law 931
subst 930 92 17 213 932
refl 17
law 934
subst 928 17 92 933 935
= 925 1
* 1 166
* 91 166
+ 903 939
+ 938 940
+ 64 941
* 913 92
* 915 929
= 1 944
= 944 1
+ 5 166
+ 1 91
* 947 948
+ 17 169
+ 5 106
* 950 951
= 952 1
+ 64 903
+ 938 939
+ 954 955
* 5 17
+ 957 908
* 5 169
* 106 169
+ 959 960
+ 958 961
= 962 1
+ 903 955
+ 64 964
+ 908 961
+ 957 966
+ 957 1
= 967 968
+ 959 1
+ 908 970
+ 908 1
+ 959 972
= 971 973
+ 939 8
+ 939 1
+ 5 976
= 975 977
all 978
spec 34 903 213
spec 979 938 980
spec 974 939 981
refl 965
law 983
subst 969 964 941 982 984
+ 958 1
+ 957 972
= 986 987
* 17 91
+ 989 5
+ 990 1
+ 989 8
= 991 992
all 993
spec 23 64 213
spec 994 903 995
spec 988 955 996
subst 963 965 942 985 997
* 5 948
* 166 948
+ 999 1000
* 17 951
* 169 951
+ 1002 1003
= 1004 1
+ 954 1000
+ 958 1003
= 1007 986
= 1003 1
* 166 1
+ 1010 891
* 169 5
+ 1012 897
= 1013 1
+ 938 891
+ 959 897
= 1016 970
* 169 1
* 1 169
= 1018 1019
spec 66 166 213
spec 1020 91 1021
refl 1015
law 1023
subst 1017 891 939 1022 1024
+ 1 897
= 1013 1026
spec 1020 1 1021
refl 1011
law 1029
subst 1027 1010 938 1028 1030
subst 1014 1015 955 1025 1031
* 169 8
+ 1012 1018
= 1033 1034
* 241 8
* 241 5
* 241 1
+ 1037 1038
= 1036 1039
all 1040
spec 74 166 213
spec 1041 1 1042
spec 1035 91 1043
subst 1009 1011 955 1032 1044
refl 1006
law 1046
subst 1008 1000 955 1045 1047
+ 1 1003
= 1004 1049
= 1002 1
+ 59 903
+ 69 908
+ 1 908
= 1053 1054
* 1 17
= 70 1056
spec 66 5 213
spec 1057 1 1058
refl 1052
law 1060
subst 1055 59 64 1059 1061
* 91 8
+ 114 154
= 1063 1064
all 1065
spec 74 5 213
spec 1066 1 1067
spec 72 91 1068
subst 1051 1052 954 1062 1069
refl 1001
law 1071
subst 1050 999 954 1070 1072
subst 1005 1006 956 1048 1073
* 950 1
+ 70 1018
= 1075 1076
+ 91 5
* 1078 1
+ 154 59
= 1079 1080
all 1081
spec 80 5 213
spec 1082 166 1083
spec 1077 948 1084
subst 953 1001 956 1074 1085
subst 953 956 942 998 1086
* 947 92
* 950 929
= 1089 1075
+ 1 106
= 107 1091
spec 15 91 213
spec 1092 1 1093
refl 1088
law 1095
subst 1090 92 948 1094 1096
* 1 929
= 944 1098
+ 169 1
+ 1 169
= 1100 1101
spec 15 166 213
spec 1102 5 1103
refl 943
law 1105
subst 1099 913 947 1104 1106
subst 946 1088 949 1097 1107
subst 946 949 942 1087 1108
subst 945 943 942 1109 1106
+ 938 903
+ 64 1111
+ 939 1112
+ 959 908
+ 957 1114
+ 960 1115
= 1116 1
+ 939 1111
+ 64 1118
+ 960 1114
+ 957 1120
= 1121 968
= 1120 1
+ 939 903
+ 938 1124
+ 960 908
+ 959 1126
= 1127 970
+ 960 1
+ 1 960
= 1129 1130
spec 15 939 213
spec 1131 903 1132
refl 1125
law 1134
subst 1128 1124 940 1133 1135
+ 960 970
+ 959 1129
= 1137 1138
* 166 241
+ 1140 8
+ 1140 1
+ 5 1142
= 1141 1143
all 1144
spec 34 939 213
spec 1145 938 1146
spec 1139 903 1147
subst 1123 1125 941 1136 1148
refl 1119
law 1150
subst 1122 1118 941 1149 1151
+ 960 968
+ 957 1129
= 1153 1154
spec 1145 64 1146
spec 1155 1111 1156
subst 1117 1119 942 1152 1157
* 913 1
+ 903 1159
+ 939 1160
+ 960 924
= 1162 1129
= 924 1
+ 64 938
+ 903 1165
+ 957 959
+ 908 1167
= 1168 1
+ 903 938
+ 64 1170
+ 908 959
+ 957 1172
= 1173 968
= 972 1054
spec 15 903 213
spec 1175 938 1176
refl 1171
law 1178
subst 1174 1170 1111 1177 1179
+ 908 968
= 1181 987
spec 979 64 980
spec 1182 938 1183
subst 1169 1171 1112 1180 1184
= 924 972
= 923 1
* 947 1
* 950 5
= 1189 1
+ 59 1010
+ 69 1012
= 1192 1
+ 64 1010
+ 957 1012
= 1195 968
refl 1194
law 1197
subst 1196 1010 938 1028 1198
+ 1 1012
= 1192 1200
refl 1191
law 1202
subst 1201 59 64 1059 1203
subst 1193 1194 1165 1199 1204
spec 1077 1 1084
subst 1190 1191 1165 1205 1206
= 923 64
refl 1159
law 1209
subst 1208 913 947 1104 1210
subst 1187 1188 1165 1207 1211
refl 1160
law 1213
subst 1186 1159 1165 1212 1214
subst 1164 1166 1112 1185 1215
refl 1161
law 1217
subst 1163 1160 1112 1216 1218
+ 1 924
= 925 1220
+ 891 1160
refl 1222
law 1223
subst 1221 891 939 1022 1224
subst 937 1161 1113 1219 1225
subst 937 1113 942 1158 1226
subst 937 942 943 1110 1227
subst 927 92 17 936 1228
subst 912 913 106 922 1229
mp 906 907 1230
intro 1231
mp 902 213 1232
intro 1233
gen 1234
mp 95 213 1235
intro 1236
dne 1237
mp 896 213 1238
intro 1239
gen 1240
mp 110 213 1241
intro 1242
dne 1243
intro 1244
intro 1245
gen 1246
gen 1247
gen 1248
gen 1249
mp 124 890 1250
intro 1251
= 107 17
imp 1253 84
all 1254
imp 1255 84
+ 166 1
= 1257 91
imp 1258 84
all 1259
imp 1260 84
+ 106 8
= 1262 17
spec 1259 8 213
+ 166 18
= 1265 1
= 1265 13
= 1 106
+ 166 17
= 1 1269
refl 929
law 1271
subst 1270 929 91 213 1272
refl 91
law 1274
subst 1268 91 929 1273 1275
+ 1 951
+ 929 1
+ 1269 5
= 1 1279
= 1279 1
+ 951 1
+ 17 166
+ 1283 5
= 1284 1
+ 5 1091
spec 867 1 868
spec 32 106 1287
+ 5 107
+ 17 913
= 1290 25
+ 1 166
= 1257 1292
spec 15 106 213
spec 1293 1 1294
refl 1289
law 1296
subst 1291 107 1091 1295 1297
+ 1283 1
+ 17 1257
= 1299 1300
+ 1078 1
= 1302 864
all 1303
spec 23 5 213
spec 1304 106 1305
spec 1301 1 1306
subst 1285 1289 1286 1298 1307
subst 1285 1286 1277 1288 1308
= 1279 13
spec 1293 5 1294
refl 1278
law 1312
subst 1310 929 951 1311 1313
subst 1281 1282 1277 1309 1314
subst 1280 1278 1277 1315 1313
+ 106 13
+ 5 17
+ 166 1318
= 1319 1
+ 1 929
+ 5 1269
= 1322 8
refl 1321
law 1324
subst 1323 929 951 1311 1325
+ 166 8
+ 5 1257
= 1327 1328
+ 169 8
+ 5 1100
= 1330 1331
all 1332
spec 34 106 213
spec 1333 1 1334
spec 1329 5 1335
subst 1320 1321 1277 1326 1336
= 1265 1257
refl 1262
law 1339
subst 1338 8 13 826 1340
subst 1266 1317 1277 1337 1341
subst 1266 1277 1278 1316 1342
subst 1267 929 91 1276 1343
subst 1266 92 17 936 1344
mp 1263 1264 1345
intro 1346
mp 1261 213 1347
intro 1348
gen 1349
mp 95 213 1350
intro 1351
dne 1352
mp 1256 213 1353
intro 1354
gen 1355
mp 95 213 1356
intro 1357
dne 1358
intro 1359
intro 1360
gen 1361
gen 1362
gen 1363
mp 105 1252 1364
intro 1365
= 682 1
spec 85 0 213
= 809 1
subst 1369 5 1 213 812
mp 1367 1368 1370
intro 1371
intro 1372
gen 1373
gen 1374
mp 90 1366 1375
intro 1376
* 363 5
= 1378 1
* 1 18
* 5 363
= 1381 1
+ 1056 64
+ 903 957
= 1384 1
+ 70 64
+ 114 957
+ 114 1
= 1387 1388
spec 66 1 213
spec 65 5 1390
refl 1386
law 1392
subst 1389 64 59 1391 1393
+ 1 957
= 1384 1395
spec 65 17 1390
refl 1383
law 1398
subst 1396 1056 70 1397 1399
subst 1385 1386 77 1394 1400
* 5 92
+ 903 59
= 1402 1403
spec 73 17 619
spec 1404 5 1405
subst 1382 1383 77 1401 1406
* 363 1
* 1 363
= 1408 1409
spec 66 18 213
spec 1410 1 1411
subst 1379 1380 77 1407 1412
gen 1413
gen 1414
gen 1415
mp 81 1377 1416
intro 1417
* 17 790
* 17 572
+ 69 1420
= 1419 1421
imp 72 1422
all 1423
* 5 680
+ 59 187
= 1425 1426
ind 72
* 17 682
= 1429 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 1433 1434
= 1 148
mul0 5
law 1437
refl 187
law 1439
subst 1436 187 0 1438 1440
refl 1432
law 1442
subst 1435 0 187 1441 1443
= 1 1433
add0 59
law 1446
subst 1445 1432 59 1447 1443
subst 1431 1432 1426 1444 1448
= 1429 70
refl 1425
law 1451
subst 1450 680 1 686 1452
subst 1430 59 1426 1449 1453
mp 1427 1428 1454
* 91 805
= 1456 1
* 17 9
s 18
* 91 1459
= 1460 1
+ 68 17
* 91 18
+ 1463 91
= 1464 1
+ 71 17
+ 140 114
+ 1467 91
= 1468 1
+ 70 17
+ 69 1470
+ 114 91
+ 140 1472
+ 140 1
= 1473 1474
* 91 6
= 1 1476
mulS 17 1
law 1478
refl 1420
law 1480
subst 1477 1420 1470 1479 1481
refl 1471
law 1483
subst 1475 1470 1420 1482 1484
+ 1467 1
+ 140 1388
= 1486 1487
* 106 91
+ 1489 5
+ 1490 1
+ 1489 8
= 1491 1492
all 1493
spec 23 69 213
spec 1494 70 1495
spec 1488 17 1496
subst 1469 1471 1421 1485 1497
= 1464 948
refl 1462
law 1500
subst 1499 68 71 213 1501
subst 1465 1466 1421 1498 1502
mulS 17 8
law 1504
subst 1461 1462 1421 1503 1505
= 1456 154
addS 5 1
law 1508
refl 1419
law 1510
subst 1507 790 9 1509 1511
subst 1457 1458 1421 1506 1512
intro 1513
gen 1514
mp 1424 1455 1515
gen 1516
gen 1517
mp 75 1418 1518
intro 1519
* 5 572
* 572 5
= 1521 1522
imp 65 1523
all 1524
= 184 48
ind 65
= 187 1
* 0 5
= 1 1529
spec 49 1 213
refl 48
law 1532
subst 1530 48 0 1531 1533
mul0 1
law 1535
subst 1528 0 48 1534 1536
mp 1526 1527 1537
* 17 6
= 1539 1
+ 59 5
+ 69 17
= 1542 1
+ 64 5
* 6 17
= 1 1545
spec 62 1 213
spec 61 5 1547
refl 1522
law 1549
subst 1546 1522 1544 1548 1550
= 1542 42
refl 1541
law 1553
subst 1552 59 64 213 1554
subst 1543 1544 1522 1551 1555
mulS 5 1
law 1557
subst 1540 1541 1522 1556 1558
intro 1559
gen 1560
mp 1525 1538 1561
gen 1562
mp 67 1520 1563
intro 1564
* 6 572
+ 1521 572
= 1566 1567
imp 61 1568
all 1569
* 572 0
+ 184 0
= 1571 1572
ind 61
* 6 0
= 1575 1
= 0 1
+ 187 0
= 1 1578
add0 184
law 1580
refl 1572
law 1582
subst 1579 1572 184 1581 1583
= 1 187
refl 184
law 1586
subst 1585 184 0 1536 1587
subst 1577 184 1572 1584 1588
mul0 572
law 1590
subst 1576 0 1572 1589 1591
mp 1573 1574 1592
* 796 6
= 1594 1
+ 58 6
* 796 5
+ 1597 796
= 1598 1
+ 60 6
+ 69 5
+ 1601 796
= 1602 1
+ 60 5
s 1604
+ 1601 17
s 1606
= 1607 1
+ 1541 1
s 1609
+ 1542 5
s 1611
= 1612 1
+ 1541 572
+ 1542 6
= 1615 792
= 1 1539
refl 1521
law 1618
subst 1617 1521 1541 1558 1619
refl 1614
law 1621
subst 1616 1541 1521 1620 1622
= 1 1615
addS 1541 1
law 1625
subst 1624 1614 1610 1626 1622
subst 1613 1614 1567 1623 1627
= 1607 572
+ 1601 1
+ 1434 5
= 1630 1631
+ 140 5
+ 1633 1
+ 1474 5
= 1634 1635
all 1636
spec 29 59 213
spec 1637 1 1638
spec 1632 5 1639
refl 1605
law 1641
subst 1629 1604 1609 1640 1642
subst 1608 1610 1567 1628 1643
addS 60 5
law 1645
subst 1603 1605 1567 1644 1646
= 1598 797
refl 1596
law 1649
subst 1648 58 60 213 1650
subst 1599 1600 1567 1647 1651
mulS 6 1
law 1653
subst 1595 1596 1567 1652 1654
intro 1655
gen 1656
mp 1570 1593 1657
gen 1658
mp 63 1565 1659
intro 1660
* 51 572
= 1662 572
imp 56 1663
all 1664
* 51 0
= 1666 0
ind 56
mul0 51
law 1669
mp 1667 1668 1670
* 51 6
= 1672 1
+ 55 51
+ 631 51
= 1675 1
+ 55 0
s 1677
+ 631 0
s 1679
= 1680 1
s 55
s 631
= 1683 572
refl 1682
law 1685
subst 1684 55 1 213 1686
= 1680 572
add0 55
law 1689
refl 1678
law 1691
subst 1688 1677 55 1690 1692
subst 1681 1682 572 1687 1693
addS 55 0
law 1695
subst 1676 1678 572 1694 1696
mulS 51 1
law 1698
subst 1673 1674 572 1697 1699
intro 1700
gen 1701
mp 1665 1671 1702
mp 57 1661 1703
intro 1704
= 608 1
+ 184 1
+ 187 5
= 1708 1
spec 3 1 213
= 1708 13
refl 1707
law 1712
subst 1711 184 0 1536 1713
subst 1709 2 1 1710 1714
mulS 1 0
law 1716
subst 1706 1707 1 1715 1717
gen 1718
mp 54 1705 1719
intro 1720
* 0 572
= 1722 0
imp 49 1723
all 1724
* 0 0
= 1726 0
ind 49
mul0 0
law 1729
mp 1727 1728 1730
* 0 6
= 1732 1
+ 48 0
+ 1529 0
= 1735 1
add0 48
law 1737
subst 1736 48 0 213 1738
mulS 0 1
law 1740
subst 1733 1734 0 1739 1741
intro 1742
gen 1743
mp 1725 1731 1744
mp 50 1721 1745
intro 1746
= 92 25
= 91 17
imp 1748 1749
= 107 8
= 106 5
imp 1751 1752
all 1753
spec 40 17 213
spec 1754 5 1755
spec 1750 1 1756
= 1078 1
+ 5 91
= 1759 1
spec 14 5 675
subst 1760 13 8 1761 213
= 92 948
spec 15 17 213
spec 1763 1 1764
subst 1758 42 8 1762 1765
mp 36 1757 1766
intro 1767
gen 1768
gen 1769
gen 1770
mp 47 1747 1771
intro 1772
+ 17 572
= 1774 790
imp 1775 37
imp 38 1776
all 1777
= 682 680
imp 1779 82
ind 38
= 17 1
subst 1369 680 1 686 213
subst 1782 682 1 1783 815
intro 1784
mp 1780 1781 1785
s 25
= 1787 9
inj 25 8
law 1789
s 1078
= 1791 1
+ 91 6
= 1793 1
subst 1794 790 9 1509 213
= 1 1793
addS 17 1
law 1797
refl 1774
law 1799
subst 1796 1774 1787 1798 1800
subst 1792 1774 9 1795 1801
mp 1788 1790 1802
mp 36 213 1803
intro 1804
intro 1805
gen 1806
mp 1778 1786 1807
gen 1808
gen 1809
mp 41 1773 1810
intro 1811
+ 91 18
= 1813 1
+ 363 5
= 1815 1
+ 1318 1
+ 17 91
+ 1818 1
+ 17 92
= 1819 1820
spec 1304 17 1305
spec 1821 1 1822
= 1815 13
spec 1763 5 1764
refl 19
law 1826
subst 1824 18 1318 1825 1827
subst 1816 1817 31 1823 1828
= 1 1815
+ 363 1
+ 91 25
= 1831 1832
= 1278 1262
all 1834
spec 23 17 213
spec 1835 5 1836
spec 1833 1 1837
subst 1830 19 20 1838 1827
subst 1814 19 31 1829 1839
gen 1840
gen 1841
gen 1842
mp 35 1812 1843
intro 1844
+ 17 13
+ 1078 17
= 1 1847
spec 1835 1 1836
spec 1303 5 1849
refl 26
law 1851
subst 1848 26 1846 1850 1852
= 1813 92
refl 20
law 1855
subst 1854 8 13 826 1856
subst 1814 1846 26 1853 1857
subst 1816 20 26 1858 1838
gen 1859
gen 1860
gen 1861
mp 30 1845 1862
intro 1863
+ 18 572
+ 17 790
= 1865 1866
imp 21 1867
all 1868
+ 8 0
+ 5 680
= 1870 1871
ind 21
+ 18 0
= 1874 1
= 18 25
= 1 682
refl 680
law 1878
subst 1877 680 1 686 1879
refl 8
law 1881
subst 1876 1 680 1880 1882
add0 8
law 1884
subst 1875 8 1871 1883 1885
mp 1872 1873 1886
+ 363 6
= 1888 1
s 19
s 1815
= 1891 1
s 20
s 1813
= 1894 1
+ 17 9
+ 91 1459
= 1897 92
= 1 805
subst 1899 790 9 1509 874
refl 1896
law 1901
subst 1898 9 790 1900 1902
= 1 1897
addS 17 8
law 1905
subst 1904 1896 1893 1906 1902
subst 1895 1896 1866 1903 1907
= 1891 572
refl 1890
law 1910
subst 1909 19 20 213 1911
subst 1892 1893 1866 1908 1912
addS 18 1
law 1914
subst 1889 1890 1866 1913 1915
intro 1916
gen 1917
mp 1869 1887 1918
gen 1919
gen 1920
mp 24 1864 1921
intro 1922
+ 572 5
= 790 1924
imp 14 1925
all 1926
= 680 2
ind 14
+ 0 5
= 1 1930
refl 2
law 1932
subst 1931 2 1 1710 1933
subst 1367 1 2 1934 686
mp 1928 1929 1935
= 1459 1
s 13
+ 6 17
= 1 1939
spec 11 1 213
spec 10 5 1941
refl 1924
law 1943
subst 1940 1924 1938 1942 1944
= 1459 572
refl 9
law 1947
subst 1946 8 13 213 1948
subst 1937 1938 1924 1945 1949
subst 806 9 1924 1950 1509
intro 1951
gen 1952
mp 1927 1936 1953
gen 1954
mp 16 1923 1955
intro 1956
+ 6 572
s 790
= 1958 1959
imp 10 1960
all 1961
+ 572 0
= 1963 681
ind 10
+ 6 0
= 1966 1
= 6 572
refl 572
law 1969
subst 1968 1 680 1880 1970
add0 572
law 1972
subst 1967 572 681 1971 1973
mp 1964 1965 1974
+ 796 6
= 1976 1
s 7
s 807
= 1979 1
s 9
s 1459
= 1982 572
refl 1981
law 1984
subst 1983 9 790 1900 1985
= 1979 572
refl 1978
law 1988
subst 1987 7 9 213 1989
subst 1980 1981 1959 1986 1990
addS 6 1
law 1992
subst 1977 1978 1959 1991 1993
intro 1994
gen 1995
mp 1962 1975 1996
gen 1997
mp 12 1957 1998
intro 1999
+ 0 572
= 2001 572
imp 3 2002
all 2003
+ 0 0
= 2005 0
ind 3
add0 0
law 2008
mp 2006 2007 2009
+ 0 6
= 2011 1
s 2
s 1930
= 2014 572
refl 2013
law 2016
subst 2015 2 1 213 2017
addS 0 1
law 2019
subst 2012 2013 572 2018 2020
intro 2021
gen 2022
mp 2004 2010 2023
mp 4 2000 2024"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n1 * n1) + n6) = ((n0 * (n2 * n2)) + n5)) → ((((n3 * n3) + n6) = ((n0 * (n4 * n4)) + n5)) → (((n1 * n4) = (n3 * n2)) → ((((n5 * (n4 * n4)) + (n6 * 0)) + ((n6 * (n2 * n2)) + (n5 * 0))) = (((n6 * (n4 * n4)) + (n5 * 0)) + ((n5 * (n2 * n2)) + (n6 * 0)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 * n1) = 0) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n0 + n1)) → False)) → False) → (((((n0 * n2) + (n1 * 0)) + ((n1 * n3) + (n0 * 0))) = (((n1 * n2) + (n0 * 0)) + ((n0 * n3) + (n1 * 0)))) → (n2 = n3)))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n2) + n7) = n4) → False)) → False) → (((n5 * n6) = 0) → (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (n5 + n6)) → False)) → False) → ((((n1 * n1) + n6) = ((n0 * (n2 * n2)) + n5)) → ((((n3 * n3) + n6) = ((n0 * (n4 * n4)) + n5)) → (((n1 * n4) = (n3 * n2)) → False))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n1 * n1) + n6) = ((n0 * (n2 * n2)) + n5)) → ((((n3 * n3) + n6) = ((n0 * (n4 * n4)) + n5)) → (((n1 * n4) = (n3 * n2)) → ((((n5 * (n4 * n4)) + (n6 * 0)) + ((n6 * (n2 * n2)) + (n5 * 0))) = (((n6 * (n4 * n4)) + (n5 * 0)) + ((n5 * (n2 * n2)) + (n6 * 0)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 * n1) = 0) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n0 + n1))) → (((((n0 * n2) + (n1 * 0)) + ((n1 * n3) + (n0 * 0))) = (((n1 * n2) + (n0 * 0)) + ((n0 * n3) + (n1 * 0)))) → (n2 = n3)))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n2) + n7) = n4)) → (((n5 * n6) = 0) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (n5 + n6))) → ((((n1 * n1) + n6) = ((n0 * (n2 * n2)) + n5)) → ((((n3 * n3) + n6) = ((n0 * (n4 * n4)) + n5)) → (((n1 * n4) = (n3 * n2)) → False))))))))))))))) :=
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
