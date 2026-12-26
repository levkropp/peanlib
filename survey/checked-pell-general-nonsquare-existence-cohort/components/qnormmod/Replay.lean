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
v n2
+ 5 6
* 7 0
+ 5 8
* 7 1
+ 6 10
= 9 11
bot
imp 12 13
all 14
imp 15 13
imp 16 13
all 17
imp 18 13
imp 4 19
all 20
all 21
* 5 5
+ 23 1
v n4
* 6 6
* 25 26
+ 27 0
= 24 28
v n5
* 30 30
+ 31 8
v n6
* 25 25
* 33 34
+ 35 10
= 32 36
imp 37 13
all 38
imp 39 13
imp 40 13
all 41
imp 42 13
imp 29 43
imp 4 44
all 45
all 46
all 47
all 48
all 49
imp 22 50"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 62 1
* 17 52
= 69 70
all 71
all 72
all 73
v n4
+ 17 75
v n5
* 77 5
+ 76 78
v n3
+ 17 80
* 77 1
+ 81 82
= 79 83
bot
imp 84 85
all 86
imp 87 85
imp 88 85
all 89
imp 90 85
+ 75 78
+ 80 82
= 92 93
imp 94 85
all 95
imp 96 85
imp 97 85
all 98
imp 99 85
imp 91 100
all 101
all 102
all 103
all 104
+ 80 78
+ 17 82
= 106 107
imp 108 85
all 109
imp 110 85
imp 111 85
all 112
imp 113 85
= 92 107
imp 115 85
all 116
imp 117 85
imp 118 85
all 119
imp 120 85
imp 114 121
imp 100 122
all 123
all 124
all 125
all 126
+ 75 17
+ 128 78
+ 80 17
+ 130 82
= 129 131
imp 132 85
all 133
imp 134 85
imp 135 85
all 136
imp 137 85
imp 100 138
all 139
all 140
all 141
all 142
* 75 5
+ 80 144
* 75 1
+ 17 146
= 145 147
imp 148 85
all 149
imp 150 85
imp 151 85
all 152
imp 153 85
+ 17 144
+ 80 146
= 155 156
imp 157 85
all 158
imp 159 85
imp 160 85
all 161
imp 162 85
imp 154 163
all 164
all 165
all 166
v n6
* 168 5
+ 77 169
* 168 1
+ 75 171
= 170 172
imp 173 85
all 174
imp 175 85
imp 176 85
all 177
imp 178 85
+ 77 80
+ 180 169
+ 128 171
= 181 182
imp 183 85
all 184
imp 185 85
imp 186 85
all 187
imp 188 85
+ 80 169
+ 17 171
= 190 191
imp 192 85
all 193
imp 194 85
imp 195 85
all 196
imp 197 85
imp 189 198
imp 179 199
all 200
all 201
all 202
all 203
all 204
= 52 0
* 130 5
+ 80 207
* 130 1
+ 17 209
= 208 210
imp 211 85
all 212
imp 213 85
imp 214 85
all 215
imp 216 85
imp 206 217
all 218
all 219
imp 220 220
* 80 5
+ 17 222
* 80 1
+ 17 224
= 223 225
imp 226 85
all 227
imp 228 85
imp 229 85
all 230
imp 231 85
all 232
all 233
* 77 77
+ 17 235
+ 236 207
* 75 75
* 168 238
+ 80 239
+ 240 209
= 237 241
imp 242 85
all 243
imp 244 85
imp 245 85
all 246
imp 247 85
+ 17 207
+ 80 209
= 249 250
imp 251 85
all 252
imp 253 85
imp 254 85
all 255
imp 256 85
+ 75 80
* 258 5
+ 80 259
* 258 1
+ 75 261
= 260 262
imp 263 85
all 264
imp 265 85
imp 266 85
all 267
imp 268 85
* 168 168
+ 80 270
+ 271 259
+ 128 261
= 272 273
imp 274 85
all 275
imp 276 85
imp 277 85
all 278
imp 279 85
+ 270 259
+ 17 261
= 281 282
imp 283 85
all 284
imp 285 85
imp 286 85
all 287
imp 288 85
imp 280 289
imp 269 290
* 17 17
* 75 292
+ 77 75
* 294 5
+ 75 295
* 294 1
+ 77 297
= 296 298
imp 299 85
all 300
imp 301 85
imp 302 85
all 303
imp 304 85
+ 258 295
+ 77 17
+ 307 297
= 306 308
imp 309 85
all 310
imp 311 85
imp 312 85
all 313
imp 314 85
+ 80 295
+ 17 297
= 316 317
imp 318 85
all 319
imp 320 85
imp 321 85
all 322
imp 323 85
imp 315 324
imp 305 325
all 326
* 80 80
+ 168 77
* 329 5
+ 77 330
* 329 1
+ 75 332
= 331 333
imp 334 85
all 335
imp 336 85
imp 337 85
all 338
imp 339 85
+ 180 330
+ 128 332
= 341 342
imp 343 85
all 344
imp 345 85
imp 346 85
all 347
imp 348 85
+ 80 330
+ 17 332
= 350 351
imp 352 85
all 353
imp 354 85
imp 355 85
all 356
imp 357 85
imp 349 358
imp 340 359
all 360
all 361
v n7
+ 363 168
* 364 5
+ 77 365
* 364 1
+ 75 367
= 366 368
imp 369 85
all 370
imp 371 85
imp 372 85
all 373
imp 374 85
+ 180 365
+ 128 367
= 376 377
imp 378 85
all 379
imp 380 85
imp 381 85
all 382
imp 383 85
+ 80 365
+ 17 367
= 385 386
imp 387 85
all 388
imp 389 85
imp 390 85
all 391
imp 392 85
imp 384 393
imp 375 394
all 395
all 396
all 397
hyp
spec 204 8 399
spec 398 1 400
spec 362 5 401
spec 327 328 402
spec 291 293 403
+ 75 259
= 405 282
imp 406 85
all 407
imp 408 85
imp 409 85
all 410
imp 411 85
+ 17 259
= 413 262
imp 414 85
all 415
imp 416 85
imp 417 85
all 418
imp 419 85
imp 412 420
+ 17 295
+ 80 297
= 422 423
imp 424 85
all 425
imp 426 85
imp 427 85
all 428
imp 429 85
imp 324 430
all 431
spec 166 8 399
spec 432 5 433
spec 421 1 434
= 63 0
* 128 5
+ 75 437
* 128 1
+ 17 439
= 438 440
imp 441 85
all 442
imp 443 85
imp 444 85
all 445
imp 446 85
imp 436 447
mp 220 399 399
spec 219 5 449
spec 448 1 450
mp 206 451 399
mp 217 435 452
mp 257 404 453
= 272 282
imp 455 85
all 456
imp 457 85
imp 458 85
all 459
imp 460 85
+ 1 328
+ 5 293
+ 5 238
= 464 1
+ 328 1
+ 238 5
= 467 1
+ 293 5
* 77 328
+ 470 17
= 471 1
* 17 75
* 17 473
+ 5 474
+ 17 470
= 1 476
= 476 25
= 470 1
* 75 17
* 17 480
* 77 80
* 80 482
= 483 224
* 1 77
= 82 485
spec 59 75 399
spec 486 17 487
refl 481
law 489
subst 484 480 473 488 490
* 473 17
* 80 77
* 493 1
* 80 82
= 494 495
* 144 1
* 75 52
= 497 498
all 499
spec 73 17 399
spec 500 75 501
spec 496 17 502
* 480 17
* 482 80
* 1 80
= 505 506
refl 504
law 508
subst 507 480 473 488 509
= 1 505
* 482 1
* 77 224
= 512 513
* 169 1
* 168 52
= 515 516
all 517
spec 73 75 399
spec 518 17 519
spec 514 17 520
subst 511 504 293 521 509
subst 479 504 492 510 522
subst 479 492 481 503 523
subst 479 481 474 491 524
refl 463
law 526
subst 478 293 474 525 527
subst 477 463 475 528 527
+ 474 5
* 80 493
+ 531 1
+ 1 531
= 532 533
spec 15 474 399
spec 534 5 535
= 471 42
refl 469
law 538
subst 537 293 474 525 539
subst 472 530 475 536 540
subst 472 475 463 529 541
subst 468 469 463 542 399
= 1 467
+ 238 1
+ 1 238
= 545 546
spec 15 328 399
spec 547 1 548
refl 466
law 550
subst 544 466 462 549 551
subst 465 466 463 543 552
= 413 282
imp 554 85
all 555
imp 556 85
imp 557 85
all 558
imp 559 85
spec 233 8 399
spec 560 462 561
subst 461 462 463 553 562
mp 248 454 563
intro 564
intro 565
gen 566
gen 567
gen 568
gen 569
gen 570
intro 571
intro 572
* 17 0
+ 5 574
+ 5 63
= 575 576
imp 577 85
all 578
imp 579 85
spec 230 0 399
* 5 0
+ 1 582
= 583 583
spec 578 0 399
refl 583
law 586
mp 584 585 587
intro 588
mp 580 581 589
intro 590
gen 591
gen 592
mp 234 573 593
intro 594
intro 399
mp 221 595 596
intro 597
+ 258 169
= 599 182
imp 600 85
all 601
imp 602 85
imp 603 85
all 604
imp 605 85
* 363 5
+ 76 607
* 363 1
+ 81 609
= 608 610
imp 611 85
all 612
imp 613 85
imp 614 85
all 615
imp 616 85
+ 75 607
+ 80 609
= 618 619
imp 620 85
all 621
imp 622 85
imp 623 85
all 624
imp 625 85
imp 617 626
+ 17 77
v n8
* 629 5
+ 628 630
* 629 1
+ 81 632
= 631 633
imp 634 85
all 635
imp 636 85
imp 637 85
all 638
imp 639 85
+ 77 630
+ 80 632
= 641 642
imp 643 85
all 644
imp 645 85
imp 646 85
all 647
imp 648 85
imp 640 649
all 650
v n9
* 652 5
+ 76 653
* 652 1
+ 81 655
= 654 656
imp 657 85
all 658
imp 659 85
imp 660 85
all 661
imp 662 85
+ 75 653
+ 80 655
= 664 665
imp 666 85
all 667
imp 668 85
imp 669 85
all 670
imp 671 85
imp 663 672
all 673
all 674
spec 104 75 399
spec 675 5 676
spec 651 1 677
spec 627 17 678
+ 180 171
= 599 680
imp 681 85
all 682
imp 683 85
imp 684 85
all 685
imp 686 85
+ 294 607
+ 168 75
+ 689 609
= 688 690
imp 691 85
all 692
imp 693 85
imp 694 85
all 695
imp 696 85
+ 689 607
+ 17 609
= 698 699
imp 700 85
all 701
imp 702 85
imp 703 85
all 704
imp 705 85
= 688 699
imp 707 85
all 708
imp 709 85
imp 710 85
all 711
imp 712 85
imp 706 713
imp 697 714
+ 329 630
= 716 642
imp 717 85
all 718
imp 719 85
imp 720 85
all 721
imp 722 85
+ 80 630
+ 17 632
= 724 725
imp 726 85
all 727
imp 728 85
imp 729 85
all 730
imp 731 85
= 716 725
imp 733 85
all 734
imp 735 85
imp 736 85
all 737
imp 738 85
imp 732 739
imp 723 740
all 741
+ 80 5
+ 80 653
+ 17 655
= 744 745
imp 746 85
all 747
imp 748 85
imp 749 85
all 750
imp 751 85
= 664 745
imp 753 85
all 754
imp 755 85
imp 756 85
all 757
imp 758 85
imp 752 759
imp 672 760
all 761
all 762
spec 126 75 399
spec 763 18 764
spec 742 743 765
spec 715 25 766
+ 75 169
+ 77 171
= 768 769
imp 770 85
all 771
imp 772 85
imp 773 85
all 774
imp 775 85
+ 77 607
+ 168 609
= 777 778
imp 779 85
all 780
imp 781 85
imp 782 85
all 783
imp 784 85
+ 307 607
+ 168 17
+ 787 609
= 786 788
imp 789 85
all 790
imp 791 85
imp 792 85
all 793
imp 794 85
imp 785 795
+ 168 630
= 797 642
imp 798 85
all 799
imp 800 85
imp 801 85
all 802
imp 803 85
+ 787 630
+ 130 632
= 805 806
imp 807 85
all 808
imp 809 85
imp 810 85
all 811
imp 812 85
imp 804 813
all 814
+ 128 653
+ 130 655
= 816 817
imp 818 85
all 819
imp 820 85
imp 821 85
all 822
imp 823 85
imp 672 824
all 825
all 826
spec 142 75 399
spec 827 17 828
spec 815 80 829
spec 796 5 830
+ 168 607
= 832 699
imp 833 85
all 834
imp 835 85
imp 836 85
all 837
imp 838 85
+ 17 607
= 840 778
imp 841 85
all 842
imp 843 85
imp 844 85
all 845
imp 846 85
imp 839 847
+ 17 630
= 849 642
imp 850 85
all 851
imp 852 85
imp 853 85
all 854
imp 855 85
imp 732 856
all 857
spec 166 75 399
spec 858 80 859
spec 848 17 860
mp 179 861 399
mp 776 831 862
mp 687 767 863
mp 189 864 399
mp 606 679 865
intro 866
intro 867
gen 868
gen 869
gen 870
gen 871
gen 872
mp 205 598 873
intro 874
+ 75 82
= 106 876
imp 877 85
all 878
imp 879 85
imp 880 85
all 881
imp 882 85
spec 774 1 399
= 147 145
spec 878 5 399
* 77 17
+ 75 887
= 1 888
refl 145
law 890
subst 889 145 147 399 891
mp 885 886 892
intro 893
mp 880 884 894
intro 895
mp 776 399 896
intro 897
gen 898
mp 150 399 899
intro 900
dne 901
mp 883 399 902
intro 903
gen 904
mp 153 399 905
intro 906
dne 907
intro 908
gen 909
gen 910
gen 911
mp 167 875 912
intro 913
+ 258 171
= 181 915
imp 916 85
all 917
imp 918 85
imp 919 85
all 920
imp 921 85
+ 294 609
= 698 923
imp 924 85
all 925
imp 926 85
imp 927 85
all 928
imp 929 85
* 168 17
+ 180 931
= 932 915
imp 933 85
all 934
imp 935 85
spec 928 5 399
spec 934 1 399
= 932 1
+ 92 17
+ 77 931
+ 941 80
= 942 1
+ 93 17
+ 768 80
= 945 1
+ 485 81
= 1 599
= 599 1
+ 81 485
+ 80 75
* 5 168
+ 951 952
= 953 1
+ 485 80
+ 17 955
+ 952 1
+ 80 957
+ 80 1
+ 952 959
= 958 960
+ 75 8
+ 75 1
+ 5 963
= 962 964
all 965
spec 34 17 399
spec 966 485 967
spec 961 80 968
+ 80 485
+ 17 970
+ 75 952
+ 80 972
= 973 959
+ 1 75
= 963 975
spec 15 80 399
spec 976 485 977
refl 971
law 979
subst 974 970 955 978 980
+ 951 1
+ 80 963
= 982 983
+ 75 5
+ 985 1
= 986 962
all 987
spec 23 17 399
spec 988 80 989
spec 984 485 990
subst 954 971 956 981 991
subst 954 956 947 969 992
+ 951 169
= 994 982
* 1 168
= 171 996
spec 59 77 399
spec 997 1 998
refl 83
law 1000
subst 995 82 485 999 1001
+ 1 169
= 599 1003
spec 976 17 977
refl 131
law 1006
subst 1004 130 81 1005 1007
subst 949 83 950 1002 1008
subst 949 950 947 993 1009
subst 948 131 947 1010 1007
+ 955 17
+ 952 75
+ 1013 80
= 1014 1
+ 485 130
+ 952 258
= 1017 957
refl 1016
law 1019
subst 1018 130 81 1005 1020
+ 1013 1
+ 952 963
= 1022 1023
* 17 363
+ 1025 5
+ 1026 1
+ 1025 8
= 1027 1028
all 1029
spec 23 485 399
spec 1030 80 1031
spec 1024 17 1032
subst 1015 1016 947 1021 1033
+ 1 80
= 945 1035
= 768 1
= 768 963
refl 93
law 1039
subst 1038 82 485 999 1040
subst 1037 970 955 978 1041
refl 944
law 1043
subst 1036 93 955 1042 1044
subst 946 1012 947 1034 1045
subst 946 947 131 1011 1046
= 942 1035
refl 940
law 1049
subst 1048 92 93 399 1050
subst 943 944 131 1047 1051
* 5 77
+ 1053 76
= 1 942
+ 1053 75
+ 1056 17
* 17 168
+ 1058 77
+ 1059 80
= 1060 1
+ 1053 128
+ 1058 180
+ 1058 1
= 1063 1064
+ 77 1
+ 1 77
= 1066 1067
spec 15 75 399
spec 1068 17 1069
refl 1062
law 1071
subst 1065 128 76 1070 1072
+ 1059 1
+ 1058 1066
= 1074 1075
* 80 363
+ 1077 5
+ 1078 1
+ 1077 8
= 1079 1080
all 1081
spec 23 1053 399
spec 1082 75 1083
spec 1076 17 1084
subst 1061 1062 1054 1073 1085
= 941 1
+ 75 1053
spec 1068 1053 1069
= 941 1066
spec 997 5 998
refl 92
law 1092
subst 1090 78 1053 1091 1093
subst 1087 1088 1056 1089 1094
subst 1048 92 1056 1095 1050
subst 943 1057 1054 1086 1096
subst 1055 940 1054 1097 1050
+ 76 1053
+ 80 77
+ 1100 1058
= 1101 1
+ 17 1056
+ 80 1064
+ 1058 959
= 1104 1105
spec 966 1053 967
spec 1106 75 1107
+ 17 1088
+ 77 1058
+ 80 1110
= 1111 959
refl 1109
law 1113
subst 1112 1088 1056 1089 1114
+ 1100 1
+ 80 1066
= 1116 1117
spec 988 75 989
spec 1118 1053 1119
subst 1102 1109 1103 1115 1120
subst 1102 1103 1054 1108 1121
+ 1100 931
= 1123 1116
refl 79
law 1125
subst 1124 78 1053 1091 1126
+ 1 931
= 932 1128
refl 129
law 1130
subst 1129 128 76 1070 1131
subst 939 79 1099 1127 1132
subst 939 1099 1054 1122 1133
subst 939 1054 940 1098 1134
subst 939 940 131 1052 1135
mp 132 938 1136
intro 1137
mp 936 937 1138
intro 1139
mp 930 399 1140
intro 1141
gen 1142
mp 96 399 1143
intro 1144
dne 1145
mp 922 399 1146
intro 1147
gen 1148
mp 99 399 1149
intro 1150
dne 1151
intro 1152
gen 1153
gen 1154
gen 1155
gen 1156
mp 143 914 1157
intro 1158
+ 80 171
= 170 1160
imp 1161 85
all 1162
imp 1163 85
imp 1164 85
all 1165
imp 1166 85
+ 75 609
= 832 1168
imp 1169 85
all 1170
imp 1171 85
imp 1172 85
all 1173
imp 1174 85
= 777 1168
imp 1176 85
all 1177
imp 1178 85
imp 1179 85
all 1180
+ 363 630
+ 77 632
= 1182 1183
imp 1184 85
all 1185
imp 1186 85
imp 1187 85
all 1188
imp 1189 85
+ 629 653
+ 168 655
= 1191 1192
imp 1193 85
all 1194
imp 1195 85
imp 1196 85
all 1197
imp 1198 85
* 629 128
+ 363 1200
= 1201 1183
imp 1202 85
all 1203
imp 1204 85
spec 1197 743 399
* 363 743
+ 168 1207
* 363 25
+ 75 1209
= 1208 1210
spec 1203 25 399
= 1201 1
* 363 80
+ 168 1214
+ 1215 607
* 629 75
+ 363 1217
* 629 17
+ 1218 1219
= 1220 1
* 363 17
+ 77 1222
+ 1223 607
* 629 80
+ 168 1225
+ 1226 1219
= 1227 1
+ 777 1222
+ 168 1219
+ 1230 1225
= 1231 1
+ 1168 1222
+ 641 1225
= 1234 1
* 1 363
+ 1025 75
+ 1236 1237
* 629 743
+ 77 1239
= 1 1240
= 1240 1
+ 1236 1025
+ 75 1243
* 5 629
* 80 629
+ 1245 1246
+ 77 1247
= 1248 1
+ 75 1025
+ 1236 1250
+ 77 1246
+ 1245 1252
+ 1245 1
= 1253 1254
spec 1068 1025 1069
refl 1251
law 1257
subst 1255 1250 1237 1256 1258
+ 77 1254
+ 1245 1066
= 1260 1261
+ 168 8
+ 168 1
+ 5 1264
= 1263 1265
all 1266
spec 34 75 399
spec 1267 1236 1268
spec 1262 1025 1269
subst 1249 1251 1238 1259 1270
= 1240 1066
= 1239 1
* 363 42
+ 5 80
* 629 1275
= 1276 1
+ 609 1222
+ 630 1225
= 1279 1
+ 1236 1222
+ 1245 1225
= 1282 1254
* 1 629
= 632 1284
spec 59 363 399
spec 1285 17 1286
refl 1281
law 1288
subst 1283 1222 1025 1287 1289
+ 1 1225
= 1279 1291
spec 1285 1 1286
refl 1278
law 1294
subst 1292 609 1236 1293 1295
subst 1280 1281 1243 1290 1296
* 629 8
+ 630 632
= 1298 1299
* 652 8
+ 653 655
= 1301 1302
all 1303
spec 67 363 399
spec 1304 1 1305
spec 1300 17 1306
subst 1277 1278 1243 1297 1307
= 1239 632
= 959 1035
spec 15 17 399
spec 1310 1 1311
refl 1209
law 1313
subst 1309 25 42 1312 1314
subst 1273 1274 1243 1308 1315
refl 1210
law 1317
subst 1272 1209 1243 1316 1318
subst 1242 1244 1238 1271 1319
subst 1241 1210 1238 1320 1318
+ 1236 75
+ 1322 1025
+ 1245 77
+ 1324 1246
= 1325 1
+ 1324 1
= 1327 1261
* 17 652
+ 1329 5
+ 1330 1
+ 1329 8
= 1331 1332
all 1333
spec 23 1236 399
spec 1334 75 1335
spec 1328 1025 1336
subst 1326 1251 1238 1259 1337
+ 1322 1222
+ 1324 1225
= 1340 1327
refl 1339
law 1342
subst 1341 1222 1025 1287 1343
= 1234 1291
= 641 1
+ 75 1236
spec 1068 1236 1069
= 641 1066
refl 1168
law 1350
subst 1349 609 1236 1293 1351
subst 1346 1347 1322 1348 1352
refl 1233
law 1354
subst 1345 1168 1322 1353 1355
subst 1235 1339 1323 1344 1356
subst 1235 1323 1238 1338 1357
subst 1235 1238 1210 1321 1358
= 1231 1291
refl 1229
law 1361
subst 1360 777 1168 399 1362
subst 1232 1233 1210 1359 1363
* 5 363
+ 1025 77
+ 1365 1366
= 1 1231
+ 1365 77
+ 1369 1025
* 17 629
+ 1371 168
+ 1372 1246
= 1373 1
+ 77 1025
+ 1365 1375
+ 168 1246
+ 1371 1377
+ 1371 1
= 1378 1379
+ 1 168
= 1264 1381
spec 15 77 399
spec 1382 1025 1383
refl 1376
law 1385
subst 1380 1375 1366 1384 1386
+ 1372 1
+ 1371 1264
= 1388 1389
* 80 652
+ 1391 5
+ 1392 1
+ 1391 8
= 1393 1394
all 1395
spec 23 1365 399
spec 1396 77 1397
spec 1390 1025 1398
subst 1374 1376 1367 1387 1399
+ 1369 1222
+ 1372 1225
= 1402 1388
refl 1401
law 1404
subst 1403 1222 1025 1287 1405
= 1230 1
+ 77 1365
spec 1382 1365 1383
= 1230 1264
spec 1285 5 1286
refl 777
law 1412
subst 1410 607 1365 1411 1413
subst 1407 1408 1369 1409 1414
subst 1360 777 1369 1415 1362
subst 1232 1401 1370 1406 1416
subst 1232 1370 1367 1400 1417
subst 1368 1229 1367 1418 1362
+ 1366 1365
+ 1246 168
+ 1421 1371
= 1422 1
+ 1025 1369
+ 1246 1379
+ 1246 1
+ 1371 1426
= 1425 1427
* 75 652
+ 1429 8
+ 1429 1
+ 5 1431
= 1430 1432
all 1433
spec 34 1025 399
spec 1434 1365 1435
spec 1428 77 1436
+ 1025 1408
+ 168 1371
+ 1246 1439
= 1440 1426
refl 1438
law 1442
subst 1441 1408 1369 1409 1443
+ 1421 1
+ 1246 1264
= 1445 1446
+ 1429 5
+ 1448 1
= 1449 1430
all 1450
spec 23 1025 399
spec 1451 77 1452
spec 1447 1365 1453
subst 1423 1438 1424 1444 1454
subst 1423 1424 1367 1437 1455
+ 1366 607
+ 1421 1219
= 1458 1445
refl 1457
law 1460
subst 1459 607 1365 1411 1461
+ 1 1219
= 1227 1463
= 1226 1
= 1226 1264
refl 1223
law 1467
subst 1466 1222 1025 1287 1468
subst 1465 1375 1366 1384 1469
refl 1224
law 1471
subst 1464 1223 1366 1470 1472
subst 1228 1457 1420 1462 1473
subst 1228 1420 1367 1456 1474
subst 1228 1367 1229 1419 1475
subst 1228 1229 1210 1364 1476
= 1220 1463
refl 1216
law 1479
subst 1478 1215 1223 399 1480
subst 1221 1224 1210 1477 1481
+ 1077 168
+ 1365 1483
= 1 1220
+ 1483 1365
* 75 629
+ 1487 363
+ 1488 1371
= 1489 1
+ 1365 168
+ 1077 1491
+ 1487 1379
+ 1487 1
+ 1371 1494
= 1493 1495
* 77 652
+ 1497 8
+ 1497 1
+ 5 1499
= 1498 1500
all 1501
spec 34 1077 399
spec 1502 1365 1503
spec 1496 168 1504
+ 168 1365
+ 1077 1506
+ 363 1371
+ 1487 1508
= 1509 1494
+ 363 1
+ 1 363
= 1511 1512
spec 15 168 399
spec 1513 1365 1514
refl 1507
law 1516
subst 1510 1506 1491 1515 1517
+ 1488 1
+ 1487 1511
= 1519 1520
+ 1497 5
+ 1522 1
= 1523 1498
all 1524
spec 23 1077 399
spec 1525 168 1526
spec 1521 1365 1527
subst 1490 1507 1492 1518 1528
subst 1490 1492 1484 1505 1529
+ 1483 607
+ 1488 1219
= 1532 1519
refl 1531
law 1534
subst 1533 607 1365 1411 1535
= 1218 1
+ 168 1077
spec 1513 1077 1514
= 1218 1511
spec 1285 80 1286
refl 1215
law 1542
subst 1540 1214 1077 1541 1543
subst 1537 1538 1483 1539 1544
subst 1478 1215 1483 1545 1480
subst 1221 1531 1486 1536 1546
subst 1221 1486 1484 1530 1547
subst 1485 1216 1484 1548 1480
+ 1365 1077
+ 168 1550
+ 1371 1487
+ 363 1552
= 1553 1
+ 1365 1538
+ 363 1487
+ 1371 1556
= 1557 1379
refl 1555
law 1559
subst 1558 1538 1483 1539 1560
+ 363 1379
+ 1371 1511
= 1562 1563
+ 629 8
+ 629 1
+ 5 1566
= 1565 1567
all 1568
spec 34 168 399
spec 1569 1365 1570
spec 1564 1077 1571
subst 1554 1555 1484 1561 1572
= 1201 1511
= 1200 1
* 363 1275
* 629 76
= 1577 1
+ 607 1214
+ 1219 1217
= 1580 1
+ 1365 1214
+ 1371 1217
= 1583 1379
refl 1582
law 1585
subst 1584 1214 1077 1541 1586
+ 1 1217
= 1580 1588
refl 1579
law 1590
subst 1589 607 1365 1411 1591
subst 1581 1582 1550 1587 1592
* 629 25
+ 1219 632
= 1594 1595
spec 1304 5 1305
spec 1596 80 1597
subst 1578 1579 1550 1593 1598
= 1200 632
spec 976 5 977
refl 1207
law 1602
subst 1600 743 1275 1601 1603
subst 1575 1576 1550 1599 1604
refl 1208
law 1606
subst 1574 1207 1550 1605 1607
subst 1213 1551 1484 1573 1608
subst 1213 1484 1216 1549 1609
subst 1213 1216 1210 1482 1610
mp 1211 1212 1611
intro 1612
mp 1205 1206 1613
intro 1614
mp 1199 399 1615
intro 1616
gen 1617
mp 1178 399 1618
intro 1619
dne 1620
mp 1190 399 1621
intro 1622
gen 1623
mp 1181 399 1624
intro 1625
dne 1626
mp 1175 399 1627
intro 1628
gen 1629
mp 96 399 1630
intro 1631
dne 1632
mp 1167 399 1633
intro 1634
gen 1635
mp 99 399 1636
intro 1637
dne 1638
intro 1639
intro 1640
gen 1641
gen 1642
gen 1643
gen 1644
mp 127 1159 1645
intro 1646
+ 77 609
= 832 1648
imp 1649 85
all 1650
imp 1651 85
imp 1652 85
all 1653
imp 1654 85
= 941 172
imp 1656 85
all 1657
imp 1658 85
spec 1653 5 399
spec 1657 1 399
+ 17 92
+ 17 93
= 1662 1663
+ 1 941
+ 1 768
= 1665 1666
= 941 768
imp 1667 1668
+ 1 1215
= 1670 13
= 1215 5
imp 1671 1672
all 1673
spec 46 92 399
spec 1674 93 1675
spec 1669 17 1676
+ 80 941
= 1678 1
= 1123 1
= 994 1
+ 80 768
= 1 1682
= 1682 1
= 1682 959
refl 1663
law 1686
subst 1685 93 955 1042 1687
subst 1684 956 947 969 1688
subst 1683 1663 947 1689 1687
subst 1681 950 947 993 1002
subst 1681 947 1663 1690 1691
subst 1680 83 1663 1692 399
= 1 1123
subst 1680 1099 1054 1122 1127
subst 1694 79 1054 1695 1126
= 1678 959
refl 1662
law 1698
subst 1697 92 1056 1095 1699
subst 1679 1103 1054 1108 1700
subst 1679 1054 79 1696 1701
subst 1679 79 1663 1693 1702
mp 1664 1677 1703
mp 94 1661 1704
intro 1705
mp 1659 1660 1706
intro 1707
mp 1655 399 1708
intro 1709
gen 1710
mp 87 399 1711
intro 1712
dne 1713
mp 179 399 1714
intro 1715
gen 1716
mp 90 399 1717
intro 1718
dne 1719
intro 1720
gen 1721
gen 1722
gen 1723
gen 1724
mp 105 1647 1725
intro 1726
s 1
* 62 1728
* 5 1728
* 17 1730
= 1729 1731
imp 71 1732
all 1733
* 52 0
* 1 0
* 5 1736
= 1735 1737
ind 71
* 62 0
= 1740 1
= 0 1
= 574 63
= 1 582
mul0 1
law 1745
refl 1736
law 1747
subst 1744 1736 0 1746 1748
refl 582
law 1750
subst 1743 0 1736 1749 1751
= 1 574
mul0 5
law 1754
subst 1753 582 0 1755 1751
subst 1742 582 1737 1752 1756
mul0 52
law 1758
subst 1741 0 1737 1757 1759
mp 1738 1739 1760
* 80 17
* 1762 6
= 1763 1
+ 69 62
* 1762 5
+ 1766 1762
= 1767 1
+ 70 62
* 80 62
+ 1770 1762
= 1771 1
+ 52 5
* 17 1773
+ 62 17
* 80 1775
= 1776 224
* 17 6
= 1 1778
mulS 5 1
law 1780
refl 1730
law 1782
subst 1779 1730 1773 1781 1783
refl 1774
law 1785
subst 1777 1773 1730 1784 1786
= 1 1776
+ 62 1
* 80 1789
+ 1770 224
= 1790 1791
* 75 8
+ 144 146
= 1793 1794
all 1795
spec 67 17 399
spec 1796 52 1797
spec 1792 5 1798
subst 1788 1774 1769 1799 1786
subst 1772 1774 1731 1787 1800
+ 1 1762
= 1767 1802
refl 1765
law 1804
subst 1803 69 70 399 1805
subst 1768 1769 1731 1801 1806
mulS 62 1
law 1808
subst 1764 1765 1731 1807 1809
intro 1810
gen 1811
mp 1734 1761 1812
gen 1813
gen 1814
mp 74 1727 1815
intro 1816
+ 5 1728
* 17 1818
* 17 1728
+ 62 1820
= 1819 1821
imp 65 1822
all 1823
+ 1 0
* 5 1825
+ 52 582
= 1826 1827
ind 65
+ 5 0
* 17 1830
= 1831 1
= 62 1
+ 52 0
+ 62 0
= 1835 1789
refl 1834
law 1837
subst 1836 0 582 1756 1838
= 1 1835
add0 52
law 1841
subst 1840 1834 52 1842 1838
subst 1833 1834 1827 1839 1843
= 1831 63
add0 1
law 1846
refl 1826
law 1848
subst 1845 1825 1 1847 1849
subst 1832 52 1827 1844 1850
mp 1828 1829 1851
+ 17 6
* 80 1853
= 1854 1
* 17 9
s 18
* 80 1857
= 1858 1
+ 61 17
* 80 18
+ 1861 80
= 1862 1
+ 64 17
+ 1762 222
+ 1865 80
= 1866 1
+ 63 17
+ 62 1868
+ 222 80
+ 1762 1870
+ 1762 1
= 1871 1872
* 80 6
= 1 1874
mulS 17 1
law 1876
refl 1820
law 1878
subst 1875 1820 1868 1877 1879
refl 1869
law 1881
subst 1873 1868 1820 1880 1882
+ 1865 1
+ 222 1
+ 1762 1885
= 1884 1886
* 75 80
+ 1888 5
+ 1889 1
+ 1888 8
= 1890 1891
all 1892
spec 23 62 399
spec 1893 63 1894
spec 1887 17 1895
subst 1867 1869 1821 1883 1896
= 1862 1035
refl 1860
law 1899
subst 1898 61 64 399 1900
subst 1863 1864 1821 1897 1901
mulS 17 8
law 1903
subst 1859 1860 1821 1902 1904
= 1854 224
addS 5 1
law 1907
refl 1819
law 1909
subst 1906 1818 9 1908 1910
subst 1855 1856 1821 1905 1911
intro 1912
gen 1913
mp 1824 1852 1914
gen 1915
gen 1916
mp 68 1817 1917
intro 1918
* 1728 5
= 1730 1920
imp 58 1921
all 1922
= 1736 48
ind 58
= 582 1
* 0 5
= 1 1927
spec 49 1 399
refl 48
law 1930
subst 1928 48 0 1929 1931
subst 1926 0 48 1932 1746
mp 1924 1925 1933
= 1778 1
= 1775 1
+ 57 5
* 6 17
= 1 1938
spec 55 1 399
spec 54 5 1940
refl 1920
law 1942
subst 1939 1920 1937 1941 1943
= 1775 42
refl 1773
law 1946
subst 1945 52 57 399 1947
subst 1936 1937 1920 1944 1948
subst 1935 1773 1920 1949 1781
intro 1950
gen 1951
mp 1923 1934 1952
gen 1953
mp 60 1919 1954
intro 1955
* 6 1728
+ 1730 1728
= 1957 1958
imp 54 1959
all 1960
* 1728 0
+ 1736 0
= 1962 1963
ind 54
* 6 0
= 1966 1
+ 582 0
= 1 1968
add0 1736
law 1970
refl 1963
law 1972
subst 1969 1963 1736 1971 1973
subst 1742 1736 1963 1974 1749
mul0 1728
law 1976
subst 1967 0 1963 1975 1977
mp 1964 1965 1978
s 17
* 1980 6
= 1981 1
+ 51 6
* 1980 5
+ 1984 1980
= 1985 1
+ 53 6
+ 62 5
+ 1988 1980
= 1989 1
+ 53 5
s 1991
+ 1988 17
s 1993
= 1994 1
+ 1773 1
s 1996
+ 1775 5
s 1998
= 1999 1
+ 1773 1728
+ 1775 6
+ 1 6
= 2002 2003
refl 2001
law 2005
subst 2004 1773 1730 1784 2006
= 1 2002
addS 1773 1
law 2009
subst 2008 2001 1997 2010 2006
subst 2000 2001 1958 2007 2011
= 1994 1728
+ 1988 1
+ 1789 5
= 2014 2015
+ 1762 5
+ 2017 1
+ 1872 5
= 2018 2019
all 2020
spec 29 52 399
spec 2021 1 2022
spec 2016 5 2023
refl 1992
law 2025
subst 2013 1991 1996 2024 2026
subst 1995 1997 1958 2012 2027
addS 53 5
law 2029
subst 1990 1992 1958 2028 2030
+ 1 1980
= 1985 2032
refl 1983
law 2034
subst 2033 51 53 399 2035
subst 1986 1987 1958 2031 2036
mulS 6 1
law 2038
subst 1982 1983 1958 2037 2039
intro 2040
gen 2041
mp 1961 1979 2042
gen 2043
mp 56 1956 2044
intro 2045
* 0 1728
= 2047 0
imp 49 2048
all 2049
* 0 0
= 2051 0
ind 49
mul0 0
law 2054
mp 2052 2053 2055
* 0 6
= 2057 1
+ 48 0
+ 1927 0
= 2060 1
add0 48
law 2062
subst 2061 48 0 399 2063
mulS 0 1
law 2065
subst 2058 2059 0 2064 2066
intro 2067
gen 2068
mp 2050 2056 2069
mp 50 2046 2070
intro 2071
= 959 25
= 80 17
imp 2073 2074
= 963 8
= 75 5
imp 2076 2077
all 2078
spec 40 17 399
spec 2079 5 2080
spec 2075 1 2081
= 743 1
= 1275 1
spec 15 1 399
spec 14 5 2085
subst 2084 13 8 2086 399
subst 2083 42 8 2087 1312
mp 36 2082 2088
intro 2089
gen 2090
gen 2091
gen 2092
mp 47 2072 2093
intro 2094
+ 17 1728
= 2096 1818
imp 2097 37
imp 38 2098
all 2099
= 1830 1825
= 5 1
imp 2101 2102
ind 38
= 17 1
+ 17 0
= 2106 1
subst 2107 1825 1 1847 399
= 1 2106
add0 5
law 2110
refl 1830
law 2112
subst 2109 1830 5 2111 2113
subst 2105 1830 1 2108 2114
intro 2115
mp 2103 2104 2116
s 25
= 2118 9
inj 25 8
law 2120
s 743
= 2122 1
+ 80 6
= 2124 1
subst 2125 1818 9 1908 399
= 1 2124
addS 17 1
law 2128
refl 2096
law 2130
subst 2127 2096 2118 2129 2131
subst 2123 2096 9 2126 2132
mp 2119 2121 2133
mp 36 399 2134
intro 2135
intro 2136
gen 2137
mp 2100 2117 2138
gen 2139
gen 2140
mp 41 2095 2141
intro 2142
+ 80 18
= 2144 1
+ 130 5
= 2146 1
+ 5 17
+ 2148 1
+ 81 1
+ 17 959
= 2150 2151
+ 743 1
+ 80 8
= 2153 2154
all 2155
spec 23 5 399
spec 2156 17 2157
spec 2152 1 2158
= 2146 13
spec 1310 5 1311
refl 19
law 2162
subst 2160 18 2148 2161 2163
subst 2147 2149 31 2159 2164
= 1 2146
+ 130 1
+ 80 25
= 2167 2168
spec 988 5 989
spec 2169 1 2170
subst 2166 19 20 2171 2163
subst 2145 19 31 2165 2172
gen 2173
gen 2174
gen 2175
mp 35 2143 2176
intro 2177
+ 17 13
+ 743 17
= 1 2180
spec 988 1 989
spec 2155 5 2182
refl 26
law 2184
subst 2181 26 2179 2183 2185
= 2144 959
= 25 42
spec 15 5 399
spec 2188 1 2189
refl 20
law 2191
subst 2187 8 13 2190 2192
subst 2145 2179 26 2186 2193
subst 2147 20 26 2194 2171
gen 2195
gen 2196
gen 2197
mp 30 2178 2198
intro 2199
+ 18 1728
+ 17 1818
= 2201 2202
imp 21 2203
all 2204
+ 8 0
+ 5 1825
= 2206 2207
ind 21
+ 18 0
= 2210 1
= 18 25
= 1 1830
refl 1825
law 2214
subst 2213 1825 1 1847 2215
refl 8
law 2217
subst 2212 1 1825 2216 2218
add0 8
law 2220
subst 2211 8 2207 2219 2221
mp 2208 2209 2222
+ 130 6
= 2224 1
s 19
s 2146
= 2227 1
s 20
s 2144
= 2230 1
+ 17 9
+ 80 1857
= 2233 959
= 1 1853
refl 1818
law 2236
subst 2235 1818 9 1908 2237
refl 2232
law 2239
subst 2234 9 1818 2238 2240
= 1 2233
addS 17 8
law 2243
subst 2242 2232 2229 2244 2240
subst 2231 2232 2202 2241 2245
= 2227 1728
refl 2226
law 2248
subst 2247 19 20 399 2249
subst 2228 2229 2202 2246 2250
addS 18 1
law 2252
subst 2225 2226 2202 2251 2253
intro 2254
gen 2255
mp 2205 2223 2256
gen 2257
gen 2258
mp 24 2200 2259
intro 2260
+ 1728 5
= 1818 2262
imp 14 2263
all 2264
= 1825 2
ind 14
= 1830 1
+ 0 5
= 1 2269
spec 3 1 399
refl 2
law 2272
subst 2270 2 1 2271 2273
subst 2268 1 2 2274 1847
mp 2266 2267 2275
= 1853 1
= 1857 1
s 13
+ 6 17
= 1 2280
spec 11 1 399
spec 10 5 2282
refl 2262
law 2284
subst 2281 2262 2279 2283 2285
= 1857 1728
refl 9
law 2288
subst 2287 8 13 399 2289
subst 2278 2279 2262 2286 2290
subst 2277 9 2262 2291 1908
intro 2292
gen 2293
mp 2265 2276 2294
gen 2295
mp 16 2261 2296
intro 2297
+ 6 1728
s 1818
= 2299 2300
imp 10 2301
all 2302
+ 1728 0
s 1825
= 2304 2305
ind 10
+ 6 0
= 2308 1
= 6 1728
refl 1728
law 2311
subst 2310 1 1825 2216 2312
add0 1728
law 2314
subst 2309 1728 2305 2313 2315
mp 2306 2307 2316
+ 1980 6
= 2318 1
s 7
+ 1980 5
s 2321
= 2322 1
s 9
s 1857
= 2325 1728
refl 2324
law 2327
subst 2326 9 1818 2238 2328
= 2322 1728
refl 2320
law 2331
subst 2330 7 9 399 2332
subst 2323 2324 2300 2329 2333
addS 6 1
law 2335
subst 2319 2320 2300 2334 2336
intro 2337
gen 2338
mp 2303 2317 2339
gen 2340
mp 12 2298 2341
intro 2342
+ 0 1728
= 2344 1728
imp 3 2345
all 2346
+ 0 0
= 2348 0
ind 3
add0 0
law 2351
mp 2349 2350 2352
+ 0 6
= 2354 1
s 2
s 2269
= 2357 1728
refl 2356
law 2359
subst 2358 2 1 399 2360
addS 0 1
law 2362
subst 2355 2356 1728 2361 2363
intro 2364
gen 2365
mp 2347 2353 2366
mp 4 2343 2367"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) = 0) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((n0 + n1) * n2)) = (n1 + ((n0 + n1) * n3))) → False)) → False) → False)) → False)))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n3 * n4) = 0) → ((((n1 * n1) + n4) = ((n0 * (n2 * n2)) + n3)) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((n1 * n1) + ((n3 + n4) * n5)) = ((n0 * (n2 * n2)) + ((n3 + n4) * n6))) → False)) → False) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) = 0) → (∃ n2 : Nat, (∃ n3 : Nat, ((n0 + ((n0 + n1) * n2)) = (n1 + ((n0 + n1) * n3)))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n3 * n4) = 0) → ((((n1 * n1) + n4) = ((n0 * (n2 * n2)) + n3)) → (∃ n5 : Nat, (∃ n6 : Nat, (((n1 * n1) + ((n3 + n4) * n5)) = ((n0 * (n2 * n2)) + ((n3 + n4) * n6))))))))))))) :=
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
