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
v n5
v n4
+ 1 2
v n1
* 3 4
+ 0 5
v n2
v n0
* 3 8
+ 7 9
= 6 10
bot
imp 11 12
all 13
imp 14 12
imp 15 12
all 16
imp 17 12
* 4 8
z
= 19 20
* 20 4
+ 22 9
+ 0 23
* 20 8
+ 5 25
+ 7 26
= 24 27
imp 28 12
imp 21 29
imp 30 12
imp 31 12
all 32
imp 33 12
imp 34 12
all 35
imp 36 12
imp 18 37
all 38
all 39
all 40
all 41"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
* 0 1
= 45 1
all 46
* 1 0
= 48 1
all 49
* 9 0
* 8 0
+ 52 0
= 51 53
all 54
all 55
* 0 8
= 52 57
all 58
all 59
* 20 11
* 20 8
* 20 0
+ 62 63
= 61 64
all 65
all 66
all 67
* 21 0
+ 63 52
= 69 70
all 71
all 72
all 73
= 5 8
bot
imp 75 76
all 77
imp 78 76
all 79
= 28 8
imp 81 76
all 82
imp 83 76
s 20
+ 85 0
= 86 9
imp 87 76
all 88
imp 89 76
imp 84 90
all 91
all 92
= 0 1
imp 94 76
s 0
= 8 96
imp 97 76
all 98
imp 99 76
imp 95 100
all 101
imp 84 76
= 11 20
imp 104 76
all 105
imp 106 76
imp 103 107
all 108
all 109
= 52 1
v n3
+ 112 0
= 113 21
imp 114 76
imp 111 115
imp 116 76
imp 117 76
all 118
imp 119 76
imp 120 76
all 121
imp 122 76
all 123
all 124
v n5
+ 126 20
v n4
+ 128 112
= 127 129
+ 126 0
+ 128 8
= 131 132
imp 114 133
imp 130 134
all 135
all 136
all 137
all 138
all 139
all 140
* 126 8
* 128 0
+ 142 143
* 112 0
+ 62 145
+ 144 146
* 128 8
* 126 0
+ 148 149
* 112 8
+ 151 63
+ 150 152
= 147 153
imp 130 154
all 155
all 156
all 157
all 158
all 159
all 160
v n7
+ 162 128
v n6
+ 164 126
= 163 165
* 162 112
* 164 20
+ 167 168
+ 169 150
* 164 112
* 162 20
+ 171 172
+ 173 144
= 170 174
imp 114 175
imp 166 176
all 177
all 178
all 179
all 180
all 181
all 182
all 183
all 184
+ 126 128
* 186 8
+ 112 187
* 186 0
+ 20 189
= 188 190
imp 191 76
all 192
imp 193 76
imp 194 76
all 195
hyp
* 1 8
* 165 0
+ 198 199
+ 128 200
* 165 8
+ 202 48
+ 112 203
= 201 204
imp 205 76
imp 111 206
imp 207 76
imp 208 76
all 209
imp 210 76
imp 211 76
all 212
imp 213 76
+ 162 164
* 215 0
+ 198 216
+ 126 217
* 215 8
+ 219 48
+ 128 220
= 218 221
imp 222 76
imp 111 223
imp 224 76
imp 225 76
all 226
imp 227 76
imp 228 76
all 229
imp 230 76
+ 112 8
= 28 232
imp 233 76
imp 111 234
imp 235 76
imp 236 76
all 237
imp 238 76
imp 239 76
all 240
spec 124 0 197
spec 123 8 242
v n8
+ 244 162
* 245 0
+ 198 246
+ 164 247
* 245 8
+ 249 48
+ 126 250
= 248 251
imp 252 76
imp 111 253
imp 254 76
imp 255 76
all 256
imp 257 76
imp 258 76
all 259
imp 260 76
v n9
+ 262 244
* 263 0
+ 198 264
+ 162 265
* 263 8
+ 267 48
+ 164 268
= 266 269
imp 270 76
imp 111 271
imp 272 76
imp 273 76
all 274
imp 275 76
imp 276 76
all 277
imp 278 76
= 63 1
* 1 20
+ 281 246
+ 164 282
* 245 20
+ 284 48
+ 126 285
= 283 286
imp 287 76
imp 280 288
imp 289 76
imp 290 76
all 291
imp 292 76
spec 277 8 197
spec 291 0 197
mp 111 197 197
* 215 20
* 1 112
+ 297 298
+ 299 217
* 215 112
+ 281 301
+ 302 220
= 300 303
+ 126 302
+ 128 299
= 305 306
* 245 128
+ 298 308
+ 164 309
* 245 112
* 1 128
+ 311 312
+ 126 313
= 310 314
+ 313 0
+ 284 198
+ 309 317
= 316 318
+ 164 0
+ 126 317
= 320 321
imp 319 322
imp 315 323
* 263 126
+ 312 325
+ 162 326
* 263 128
* 1 126
+ 328 329
+ 164 330
= 327 331
+ 330 0
+ 326 8
= 333 334
+ 162 0
+ 164 8
= 336 337
imp 335 338
imp 332 339
all 340
+ 244 20
v n10
+ 343 262
* 344 126
* 1 164
+ 345 346
+ 162 347
= 342 348
+ 347 0
= 350 21
+ 244 0
+ 162 8
= 352 353
imp 351 354
imp 349 355
all 356
all 357
+ 262 20
+ 244 112
= 359 360
+ 262 0
+ 244 8
= 362 363
imp 114 364
imp 361 365
all 366
all 367
all 368
+ 343 20
= 370 129
+ 343 0
= 372 132
imp 114 373
imp 371 374
all 375
all 376
all 377
all 378
spec 140 126 197
spec 379 128 380
spec 369 299 381
spec 358 302 382
spec 341 220 383
spec 324 217 384
= 310 0
+ 126 301
+ 164 308
= 388 0
+ 128 297
+ 126 311
= 391 0
* 20 164
* 20 162
+ 394 128
+ 393 395
= 0 314
= 314 0
+ 393 394
+ 128 399
* 112 162
* 112 244
+ 401 402
+ 126 403
= 404 0
+ 128 394
+ 393 406
+ 126 402
+ 401 408
+ 401 0
= 409 410
+ 0 126
= 131 412
spec 18 128 197
spec 413 394 414
refl 407
law 416
subst 411 406 395 415 417
+ 126 410
+ 401 131
= 419 420
+ 164 11
+ 8 320
= 422 423
all 424
spec 37 128 197
spec 425 393 426
spec 421 394 427
subst 405 407 396 418 428
= 314 131
= 313 0
+ 399 1
add0 399
law 433
+ 399 298
+ 403 312
+ 403 0
= 436 437
spec 49 112 197
refl 435
law 440
subst 438 298 1 439 441
+ 0 312
= 313 443
= 311 0
+ 164 162
* 446 20
+ 162 244
* 448 112
= 449 0
+ 168 172
* 244 112
+ 167 452
= 453 0
+ 393 172
+ 401 452
= 456 410
* 244 0
* 0 244
= 458 459
spec 59 162 197
spec 460 20 461
refl 455
law 463
subst 457 172 394 462 464
+ 0 452
= 453 466
* 162 0
* 0 162
= 468 469
spec 59 164 197
spec 470 20 471
refl 451
law 473
subst 467 168 393 472 474
subst 454 455 399 465 475
* 448 0
+ 468 458
= 477 478
* 363 0
+ 458 52
= 480 481
all 482
spec 73 164 197
spec 483 162 484
spec 479 20 485
subst 450 451 399 476 486
* 0 112
= 311 488
+ 0 244
= 352 490
spec 18 162 197
spec 491 164 492
refl 297
law 494
subst 489 215 446 493 495
subst 445 447 399 487 496
refl 299
law 498
subst 444 297 399 497 499
subst 431 435 432 442 500
subst 431 432 399 434 501
refl 306
law 503
subst 430 299 399 502 504
subst 398 400 396 429 505
subst 397 306 396 506 504
= 391 131
refl 390
law 509
subst 508 297 399 497 510
subst 392 400 396 429 511
subst 392 396 306 507 512
subst 389 390 306 513 197
* 112 164
+ 401 126
+ 515 516
= 0 388
+ 515 401
+ 126 519
* 128 162
* 128 244
+ 521 522
+ 164 523
= 524 0
+ 126 401
+ 515 526
+ 164 522
+ 521 528
+ 521 0
= 529 530
+ 0 164
= 320 532
spec 18 126 197
spec 533 401 534
refl 527
law 536
subst 531 526 516 535 537
+ 164 530
+ 521 320
= 539 540
+ 162 11
+ 8 336
= 542 543
all 544
spec 37 126 197
spec 545 515 546
spec 541 401 547
subst 525 527 517 538 548
= 388 320
= 308 0
* 446 112
* 448 128
= 553 0
+ 171 167
* 162 128
* 244 128
+ 556 557
= 558 0
+ 515 167
+ 521 557
= 561 530
spec 460 112 461
refl 560
law 564
subst 562 167 401 563 565
+ 0 557
= 558 567
spec 470 112 471
refl 555
law 570
subst 568 171 515 569 571
subst 559 560 519 566 572
spec 479 112 485
subst 554 555 519 573 574
* 0 128
= 308 576
refl 301
law 578
subst 577 215 446 493 579
subst 551 552 519 575 580
refl 387
law 582
subst 550 301 519 581 583
subst 389 520 517 549 584
subst 518 387 517 585 583
= 310 320
= 309 0
+ 1 519
spec 6 519 197
+ 1 301
+ 1 308
= 592 5
refl 591
law 594
subst 593 301 519 581 595
+ 0 308
= 309 597
spec 49 20 197
refl 302
law 600
subst 598 281 1 599 601
subst 588 591 589 596 602
subst 588 589 519 590 603
refl 305
law 605
subst 587 302 519 604 606
subst 386 520 517 549 607
subst 386 517 387 586 608
subst 386 387 306 514 609
mp 307 385 610
+ 215 1
+ 1 215
= 612 613
+ 245 1
+ 1 245
= 615 616
+ 128 20
= 113 618
+ 313 282
+ 309 285
= 620 621
imp 619 622
imp 617 623
+ 263 1
+ 1 263
= 625 626
+ 128 0
+ 126 8
= 628 629
+ 330 265
+ 326 268
= 631 632
imp 630 633
imp 627 634
all 635
+ 344 1
+ 1 344
= 637 638
= 131 21
+ 345 281
* 344 0
+ 198 642
+ 641 643
* 344 20
+ 329 645
* 344 8
+ 647 48
+ 646 648
= 644 649
imp 640 650
imp 639 651
all 652
all 653
v n11
+ 655 343
+ 656 1
+ 1 656
= 657 658
* 656 112
+ 660 281
* 656 0
+ 198 662
+ 661 663
* 656 20
+ 298 665
* 656 8
+ 667 48
+ 666 668
= 664 669
imp 114 670
imp 659 671
all 672
all 673
all 674
v n12
+ 676 655
+ 677 128
+ 1 677
= 678 679
* 677 112
+ 681 281
* 677 0
+ 148 683
+ 682 684
* 677 20
+ 298 686
* 677 8
+ 688 143
+ 687 689
= 685 690
imp 114 691
imp 680 692
all 693
all 694
all 695
all 696
v n13
+ 698 676
+ 699 128
+ 1 126
= 700 701
* 699 112
+ 703 281
+ 704 150
* 699 20
+ 298 706
+ 707 144
= 705 708
imp 114 709
imp 702 710
all 711
all 712
all 713
all 714
all 715
v n14
+ 717 698
+ 718 128
= 719 165
* 718 112
+ 721 168
+ 722 150
* 718 20
+ 171 724
+ 725 144
= 723 726
imp 114 727
imp 720 728
all 729
all 730
all 731
all 732
all 733
all 734
spec 184 215 197
spec 735 1 736
spec 716 215 737
spec 697 1 738
spec 675 20 739
spec 654 112 740
spec 636 8 741
spec 624 0 742
= 615 0
= 0 616
= 616 0
+ 1 446
spec 6 446 197
= 616 5
refl 613
law 750
subst 749 215 446 493 751
subst 746 747 446 748 752
subst 745 613 446 753 751
+ 446 1
add0 446
law 756
= 615 2
refl 612
law 759
subst 758 215 446 493 760
subst 744 755 446 757 761
subst 744 446 613 754 762
mp 614 743 763
mp 233 764 197
mp 304 611 765
mp 222 296 766
intro 767
mp 225 295 768
intro 769
mp 293 294 770
intro 771
intro 772
mp 233 197 197
intro 774
intro 775
mp 235 197 776
intro 777
dne 778
mp 233 773 779
intro 780
intro 296
intro 782
mp 235 197 783
intro 784
dne 785
mp 111 781 786
intro 787
mp 236 788 197
mp 279 197 789
intro 790
gen 791
mp 238 197 792
intro 793
dne 794
mp 261 197 795
intro 796
gen 797
mp 241 243 798
intro 799
dne 800
mp 231 197 801
intro 802
gen 803
mp 193 197 804
intro 805
dne 806
mp 214 197 807
intro 808
gen 809
mp 196 197 810
intro 811
dne 812
intro 813
gen 814
gen 815
gen 816
gen 817
intro 818
* 126 112
* 128 20
+ 820 821
+ 822 150
* 128 112
* 126 20
+ 824 825
+ 826 144
= 823 827
+ 169 826
+ 173 822
= 829 830
+ 557 167
* 126 128
+ 833 171
+ 832 834
+ 556 452
* 164 128
+ 837 820
+ 836 838
= 835 839
+ 838 0
+ 168 142
+ 834 842
= 841 843
+ 832 0
+ 836 842
= 845 846
imp 844 847
imp 840 848
* 262 126
+ 850 557
* 164 126
+ 852 556
+ 851 853
* 244 126
* 262 128
+ 855 856
* 162 126
+ 858 837
+ 857 859
= 854 860
+ 859 0
+ 853 8
= 862 863
+ 851 0
+ 857 8
= 865 866
imp 864 867
imp 861 868
all 869
* 343 164
+ 871 850
+ 872 20
* 262 164
* 343 126
+ 874 875
* 244 164
+ 877 858
+ 876 878
= 873 879
+ 878 0
= 881 21
+ 872 0
+ 876 8
= 883 884
imp 882 885
imp 880 886
all 887
all 888
* 655 162
+ 890 871
+ 891 20
* 343 162
* 655 164
+ 893 894
+ 895 112
= 892 896
+ 891 0
+ 895 8
= 898 899
imp 114 900
imp 897 901
all 902
all 903
all 904
* 676 244
+ 906 890
+ 907 20
= 908 129
+ 907 0
= 910 132
imp 114 911
imp 909 912
all 913
all 914
all 915
all 916
spec 140 169 197
spec 917 173 918
spec 905 822 919
spec 889 826 920
spec 870 144 921
spec 849 150 922
+ 244 126
= 924 215
+ 557 468
* 164 0
+ 833 927
+ 926 928
+ 556 458
+ 837 149
+ 930 931
= 929 932
imp 925 933
+ 262 164
= 935 245
* 262 8
+ 937 458
* 164 8
+ 939 468
+ 938 940
* 244 8
* 262 0
+ 942 943
* 162 8
+ 945 927
+ 944 946
= 941 947
imp 936 948
all 949
= 370 263
* 343 8
+ 952 943
+ 62 458
+ 953 954
* 343 0
+ 937 956
+ 942 63
+ 957 958
= 955 959
imp 951 960
all 961
all 962
+ 655 20
+ 343 112
= 964 965
* 655 8
+ 967 956
+ 968 146
* 655 0
+ 952 970
+ 971 152
= 969 972
imp 966 973
all 974
all 975
all 976
+ 676 20
= 978 129
* 676 8
+ 980 143
+ 981 146
* 676 0
+ 148 983
+ 984 152
= 982 985
imp 979 986
all 987
all 988
all 989
all 990
spec 160 162 197
spec 991 164 992
spec 977 126 993
spec 963 128 994
spec 950 112 995
spec 934 20 996
mp 166 997 197
mp 831 923 998
* 112 126
* 20 128
+ 1000 1001
+ 1002 150
* 20 126
* 112 128
+ 1004 1005
+ 1006 144
= 1003 1007
+ 822 1006
+ 826 1002
= 1009 1010
* 128 126
+ 515 1012
+ 838 1013
* 128 164
+ 1015 1000
+ 834 1016
= 1014 1017
+ 1016 0
+ 1013 842
= 1019 1020
imp 1021 844
imp 1018 1022
* 126 164
+ 521 1024
+ 859 1025
* 126 162
+ 1027 1015
+ 853 1028
= 1026 1029
+ 1028 0
+ 1025 8
= 1031 1032
imp 1033 864
imp 1030 1034
all 1035
+ 878 20
* 162 164
+ 1038 855
* 164 244
+ 1040 1027
+ 1039 1041
= 1037 1042
+ 1041 0
= 1044 21
+ 1039 8
= 881 1046
imp 1045 1047
imp 1043 1048
all 1049
all 1050
* 262 162
+ 1052 877
+ 1053 20
* 244 162
+ 1055 874
+ 1056 112
= 1054 1057
+ 1053 0
+ 1056 8
= 1059 1060
imp 114 1061
imp 1058 1062
all 1063
all 1064
all 1065
* 343 244
+ 1067 1052
+ 1068 20
= 1069 129
+ 1068 0
= 1071 132
imp 114 1072
imp 1070 1073
all 1074
all 1075
all 1076
all 1077
spec 140 822 197
spec 1078 826 1079
spec 1066 1002 1080
spec 1051 1006 1081
spec 1036 144 1082
spec 1023 150 1083
= 1014 0
+ 1005 1000
+ 1004 1086
+ 1001 1087
= 0 1017
= 1017 0
+ 1001 1000
+ 1006 1091
+ 1000 1015
+ 1013 1093
= 1094 0
+ 1001 1086
+ 1004 1096
+ 1000 0
+ 515 1098
+ 515 0
+ 1000 1100
= 1099 1101
+ 521 11
+ 8 530
= 1103 1104
all 1105
spec 37 1004 197
spec 1106 1001 1107
spec 1102 1086 1108
+ 1005 1091
+ 1004 1110
+ 1012 1093
+ 515 1112
= 1113 1100
+ 1012 1098
+ 1012 0
+ 1000 1116
= 1115 1117
+ 1024 11
+ 1024 0
+ 8 1120
= 1119 1121
all 1122
spec 37 1005 197
spec 1123 1001 1124
spec 1118 1000 1125
refl 1111
law 1127
subst 1114 1110 1096 1126 1128
+ 1013 0
+ 515 1116
= 1130 1131
+ 521 8
+ 1133 0
= 1134 1103
all 1135
spec 26 1004 197
spec 1136 1005 1137
spec 1132 1091 1138
subst 1095 1111 1097 1129 1139
subst 1095 1097 1088 1109 1140
+ 1006 1002
+ 1013 1016
= 1143 1130
+ 1015 0
+ 0 1015
= 1145 1146
spec 18 1000 197
spec 1147 1001 1148
refl 1142
law 1150
subst 1144 1002 1091 1149 1151
+ 0 1016
= 1017 1153
= 834 0
+ 1005 1004
+ 0 1012
= 1116 1157
spec 18 1005 197
spec 1158 1004 1159
+ 1005 825
+ 1012 171
= 1162 1116
* 0 164
= 927 1164
spec 59 126 197
spec 1165 20 1166
refl 1161
law 1168
subst 1163 825 1004 1167 1169
+ 0 171
= 834 1171
* 0 126
= 149 1173
spec 59 128 197
spec 1174 112 1175
refl 826
law 1177
subst 1172 824 1005 1176 1178
subst 1155 1161 1156 1170 1179
subst 1155 1156 1006 1160 1180
refl 1010
law 1182
subst 1154 826 1006 1181 1183
subst 1090 1142 1092 1152 1184
subst 1090 1092 1088 1141 1185
subst 1089 1010 1088 1186 1183
+ 1091 1006
+ 1093 1013
= 1189 0
+ 1000 1006
+ 1001 1191
+ 1015 1013
+ 1000 1193
= 1194 1098
= 1193 0
+ 1000 1005
+ 1004 1197
+ 1015 1012
+ 515 1199
= 1200 1100
spec 1147 1005 1148
refl 1198
law 1203
subst 1201 1197 1086 1202 1204
+ 1015 1100
+ 515 1145
= 1206 1207
+ 1027 11
+ 1027 0
+ 8 1210
= 1209 1211
all 1212
spec 37 1000 197
spec 1213 1004 1214
spec 1208 1005 1215
subst 1196 1198 1087 1205 1216
refl 1192
law 1218
subst 1195 1191 1087 1217 1219
+ 1093 0
+ 1000 1145
= 1221 1222
+ 1015 8
+ 1224 0
+ 1015 11
= 1225 1226
all 1227
spec 26 1001 197
spec 1228 1000 1229
spec 1223 1006 1230
subst 1190 1192 1088 1220 1231
+ 0 1013
= 1014 1233
= 838 0
+ 1000 821
+ 1015 820
= 1237 1145
spec 1174 20 1175
refl 1236
law 1240
subst 1238 821 1001 1239 1241
+ 0 820
= 838 1243
spec 1165 112 1166
refl 822
law 1246
subst 1244 820 1000 1245 1247
subst 1235 1236 1002 1242 1248
subst 1235 1002 1091 1149 1249
refl 1009
law 1251
subst 1234 822 1091 1250 1252
subst 1085 1188 1088 1232 1253
subst 1085 1088 1010 1187 1254
mp 1011 1084 1255
* 8 126
+ 1257 576
+ 1258 150
* 8 128
+ 1173 1260
+ 1261 144
= 1259 1262
+ 1002 1261
+ 1006 1258
= 1264 1265
* 8 164
+ 1267 1004
+ 1016 1268
+ 393 1257
+ 1013 1270
= 1269 1271
+ 1270 0
+ 1268 842
= 1273 1274
imp 1275 1021
imp 1272 1276
+ 394 515
+ 1028 1278
+ 401 393
+ 1025 1280
= 1279 1281
+ 1280 0
+ 1278 8
= 1283 1284
imp 1285 1033
imp 1282 1286
all 1287
+ 1041 20
* 126 244
* 164 162
+ 1290 1291
+ 522 401
+ 1292 1293
= 1289 1294
+ 1293 0
= 1296 21
+ 1292 8
= 1044 1298
imp 1297 1299
imp 1295 1300
all 1301
all 1302
* 162 262
+ 1304 1040
+ 1305 20
* 164 262
* 162 244
+ 1307 1308
+ 1309 112
= 1306 1310
+ 1305 0
+ 1309 8
= 1312 1313
imp 114 1314
imp 1311 1315
all 1316
all 1317
all 1318
* 244 343
+ 1320 1304
+ 1321 20
= 1322 129
+ 1321 0
= 1324 132
imp 114 1325
imp 1323 1326
all 1327
all 1328
all 1329
all 1330
spec 140 1002 197
spec 1331 1006 1332
spec 1319 1258 1333
spec 1303 1261 1334
spec 1288 144 1335
spec 1277 150 1336
+ 112 20
= 132 1338
+ 1015 145
+ 1267 63
+ 1340 1341
+ 515 143
+ 393 52
+ 1343 1344
= 1342 1345
imp 1339 1346
+ 164 20
= 1348 186
+ 939 149
+ 62 143
+ 1350 1351
+ 142 927
+ 148 63
+ 1353 1354
= 1352 1355
imp 1349 1356
all 1357
all 1358
+ 162 20
+ 164 112
= 1360 1361
+ 946 146
+ 940 152
= 1363 1364
imp 1362 1365
all 1366
all 1367
all 1368
= 342 129
+ 942 143
+ 1371 146
+ 148 458
+ 1373 152
= 1372 1374
imp 1370 1375
all 1376
all 1377
all 1378
all 1379
spec 160 112 197
spec 1380 20 1381
spec 1369 8 1382
spec 1359 0 1383
spec 156 126 1384
spec 1347 128 1385
mp 114 1386 197
mp 1266 1337 1387
+ 825 939
+ 1270 1389
= 1390 0
+ 1260 1257
+ 1173 1392
+ 576 1393
= 0 1274
= 1274 0
+ 576 1257
+ 1261 1397
+ 1257 393
+ 1268 1399
= 1400 0
+ 576 1392
+ 1173 1402
+ 1257 0
+ 1267 1404
+ 1267 0
+ 1257 1406
= 1405 1407
+ 394 11
+ 394 0
+ 8 1410
= 1409 1411
all 1412
spec 37 1173 197
spec 1413 576 1414
spec 1408 1392 1415
+ 1260 1397
+ 1173 1417
+ 1004 1399
+ 1267 1419
= 1420 1406
+ 1004 1404
+ 1004 0
+ 1257 1423
= 1422 1424
+ 515 11
+ 8 1100
= 1426 1427
all 1428
spec 37 1260 197
spec 1429 576 1430
spec 1425 1257 1431
refl 1418
law 1433
subst 1421 1417 1402 1432 1434
+ 1268 0
+ 1267 1423
= 1436 1437
+ 394 8
+ 1439 0
= 1440 1409
all 1441
spec 26 1173 197
spec 1442 1260 1443
spec 1438 1397 1444
subst 1401 1418 1403 1435 1445
subst 1401 1403 1394 1416 1446
= 1274 1436
= 842 0
+ 393 0
+ 0 393
= 1450 1451
spec 18 1257 197
spec 1452 576 1453
+ 1257 143
+ 393 142
= 1456 1450
spec 1174 0 1175
refl 1455
law 1459
subst 1457 143 576 1458 1460
+ 0 142
= 842 1462
spec 1165 8 1166
refl 144
law 1465
subst 1463 142 1257 1464 1466
subst 1449 1455 1258 1461 1467
subst 1449 1258 1397 1454 1468
refl 1262
law 1470
subst 1448 144 1397 1469 1471
subst 1396 1398 1394 1447 1472
subst 1395 1262 1394 1473 1471
+ 1397 1261
+ 1399 1268
= 1476 0
+ 1257 1261
+ 576 1478
+ 393 1268
+ 1257 1480
= 1481 1404
= 1480 0
+ 1257 1260
+ 1173 1484
+ 393 1004
+ 1267 1486
= 1487 1406
spec 1452 1260 1453
refl 1485
law 1490
subst 1488 1484 1392 1489 1491
+ 393 1406
+ 1267 1450
= 1493 1494
+ 401 11
+ 8 410
= 1496 1497
all 1498
spec 37 1257 197
spec 1499 1173 1500
spec 1495 1260 1501
subst 1483 1485 1393 1492 1502
refl 1479
law 1504
subst 1482 1478 1393 1503 1505
+ 1399 0
+ 1257 1450
= 1507 1508
+ 393 8
+ 1510 0
+ 393 11
= 1511 1512
all 1513
spec 26 576 197
spec 1514 1257 1515
spec 1509 1261 1516
subst 1477 1479 1394 1506 1517
+ 1397 150
+ 1399 1389
= 1520 1507
= 1389 0
+ 1260 1173
+ 0 1004
= 1423 1524
spec 18 1260 197
spec 1525 1173 1526
+ 1260 149
+ 1004 939
= 1529 1423
spec 1165 0 1166
refl 1528
law 1532
subst 1530 149 1173 1531 1533
+ 0 939
= 1389 1535
spec 1174 8 1175
refl 150
law 1538
subst 1536 148 1260 1537 1539
subst 1522 1528 1523 1534 1540
subst 1522 1523 1261 1527 1541
refl 1519
law 1543
subst 1521 150 1261 1542 1544
+ 0 1389
= 1390 1546
refl 1259
law 1548
subst 1547 1258 1397 1454 1549
subst 1391 1519 1475 1545 1550
subst 1391 1475 1394 1518 1551
subst 1391 1394 1262 1474 1552
mp 1263 1388 1553
mp 1008 1256 1554
mp 828 999 1555
intro 1556
intro 1557
gen 1558
gen 1559
gen 1560
gen 1561
gen 1562
gen 1563
gen 1564
gen 1565
mp 185 819 1566
intro 1567
* 112 20
+ 1569 148
+ 842 1570
= 1571 0
* 127 8
* 129 0
+ 1573 1574
* 1361 20
+ 1576 187
= 1577 0
* 129 8
+ 1579 1574
* 186 20
+ 1581 187
= 1582 0
* 127 0
+ 1579 1584
* 1361 8
+ 1581 1586
= 1587 0
* 0 20
* 8 112
+ 1590 1260
+ 1173 1591
+ 1589 1592
+ 821 151
+ 1389 1594
= 0 1595
= 1595 0
+ 1589 1590
+ 1261 1598
+ 1590 1001
+ 1268 1600
= 1601 0
+ 1589 1591
+ 1173 1603
+ 1590 0
+ 1267 1605
+ 1590 1406
= 1606 1607
spec 1413 1589 1414
spec 1608 1591 1609
+ 1260 1598
+ 1173 1611
+ 1004 1600
+ 1267 1613
= 1614 1406
= 1613 0
+ 1260 1590
+ 1589 1617
+ 1004 1001
+ 1590 1619
= 1620 1605
spec 1525 1590 1526
refl 1618
law 1623
subst 1621 1617 1591 1622 1624
+ 1004 1605
+ 1590 1423
= 1626 1627
spec 1429 1589 1430
spec 1628 1590 1629
subst 1616 1618 1603 1625 1630
refl 1612
law 1632
subst 1615 1611 1603 1631 1633
spec 1438 1598 1444
subst 1602 1612 1604 1634 1635
subst 1602 1604 1593 1610 1636
+ 1261 152
+ 1268 1594
= 1639 1436
= 1594 0
+ 1590 1589
+ 1001 0
+ 0 1001
= 1643 1644
spec 18 1590 197
spec 1645 1589 1646
+ 1590 63
+ 1001 151
= 1649 1643
= 145 488
spec 59 20 197
spec 1651 0 1652
refl 1648
law 1654
subst 1650 63 1589 1653 1655
+ 0 151
= 1594 1657
= 143 576
spec 59 112 197
spec 1659 8 1660
refl 152
law 1662
subst 1658 151 1590 1661 1663
subst 1641 1648 1642 1656 1664
subst 1641 1642 1598 1647 1665
refl 1638
law 1667
subst 1640 152 1598 1666 1668
+ 0 1594
= 1595 1670
refl 153
law 1672
subst 1671 150 1261 1542 1673
subst 1597 1638 1599 1669 1674
subst 1597 1599 1593 1637 1675
subst 1596 153 1593 1676 1673
+ 1589 1173
+ 1591 1678
+ 1001 1004
+ 1590 1267
+ 1680 1681
= 1682 0
+ 1589 1261
+ 1590 1684
+ 1590 1268
+ 1001 1686
= 1687 0
+ 1590 1261
+ 1589 1689
+ 1001 1268
+ 1590 1691
= 1692 1605
+ 1001 1406
+ 1267 1643
= 1694 1695
+ 1000 11
+ 8 1098
= 1697 1698
all 1699
spec 37 1590 197
spec 1700 1173 1701
spec 1696 1260 1702
refl 1690
law 1704
subst 1693 1689 1592 1703 1705
+ 1001 1605
+ 1590 1643
= 1707 1708
spec 1700 1589 1701
spec 1709 1261 1710
subst 1688 1690 1593 1706 1711
+ 1260 1678
+ 1590 1713
+ 1004 1681
+ 1001 1715
= 1716 1643
= 1715 0
+ 1589 1523
+ 1004 1267
+ 1590 1720
= 1721 1605
refl 1719
law 1723
subst 1722 1523 1261 1527 1724
spec 1628 1173 1629
subst 1718 1719 1684 1725 1726
refl 1714
law 1728
subst 1717 1713 1684 1727 1729
+ 1680 0
+ 1001 1423
= 1731 1732
+ 1000 8
+ 1734 0
= 1735 1697
all 1736
spec 26 1590 197
spec 1737 1260 1738
spec 1733 1678 1739
subst 1683 1714 1685 1730 1740
subst 1683 1685 1593 1712 1741
+ 1591 1584
+ 1680 1586
= 1744 1731
= 1586 0
+ 20 126
* 1747 0
+ 112 164
* 1749 8
= 1750 0
+ 63 149
+ 151 939
= 1753 0
+ 1589 149
+ 1590 939
= 1756 1605
refl 1755
law 1758
subst 1757 149 1173 1531 1759
= 1753 1535
refl 1752
law 1762
subst 1761 63 1589 1653 1763
subst 1754 1755 1678 1760 1764
* 1749 0
+ 145 927
= 1766 1767
* 132 0
+ 143 52
= 1769 1770
all 1771
spec 73 20 197
spec 1772 126 1773
spec 1768 0 1774
subst 1751 1752 1678 1765 1775
= 1586 57
spec 533 20 534
refl 1584
law 1779
subst 1777 127 1747 1778 1780
subst 1746 1748 1678 1776 1781
refl 1743
law 1783
subst 1745 1584 1678 1782 1784
+ 0 1586
= 1587 1786
= 1581 0
+ 112 128
* 1789 8
+ 128 126
* 1791 20
= 1792 0
+ 151 148
+ 821 825
= 1795 0
+ 1590 148
+ 1001 825
= 1798 1643
refl 1797
law 1800
subst 1799 148 1260 1537 1801
+ 0 825
= 1795 1803
refl 1794
law 1805
subst 1804 151 1590 1661 1806
subst 1796 1797 1591 1802 1807
* 1791 0
+ 143 149
= 1809 1810
* 629 0
+ 149 52
= 1812 1813
all 1814
spec 73 112 197
spec 1815 128 1816
spec 1811 8 1817
subst 1793 1794 1591 1808 1818
= 1581 1589
spec 413 112 414
refl 1579
law 1822
subst 1820 129 1789 1821 1823
subst 1788 1790 1591 1819 1824
refl 1585
law 1826
subst 1787 1579 1591 1825 1827
subst 1588 1743 1679 1785 1828
subst 1588 1679 1593 1742 1829
subst 1588 1593 153 1677 1830
+ 1581 57
= 1582 1832
= 0 1361
refl 127
law 1835
subst 1834 127 129 197 1836
refl 1580
law 1838
subst 1833 129 127 1837 1839
subst 1583 1585 153 1831 1840
+ 1589 187
= 1577 1842
refl 1575
law 1844
subst 1843 127 129 197 1845
subst 1578 1580 153 1841 1846
* 8 20
+ 1848 1257
+ 576 1849
+ 488 1850
= 0 1577
+ 488 576
+ 1849 1853
* 20 112
+ 1855 393
+ 1856 1392
= 1857 0
+ 488 1397
+ 1848 1859
+ 1260 1399
+ 1855 1861
= 1862 0
+ 1848 1397
+ 488 1864
+ 1855 1399
+ 1260 1866
+ 1260 0
= 1867 1868
+ 1855 1404
+ 1855 0
+ 1257 1871
= 1870 1872
+ 1005 11
+ 1005 0
+ 8 1875
= 1874 1876
all 1877
spec 37 1848 197
spec 1878 576 1879
spec 1873 1257 1880
refl 1865
law 1882
subst 1869 1864 1850 1881 1883
+ 1855 1868
+ 1260 1871
= 1885 1886
spec 1878 488 1879
spec 1887 1397 1888
subst 1863 1865 1851 1884 1889
+ 1257 1853
+ 1848 1891
+ 393 1392
+ 1855 1893
= 1894 1871
= 1893 0
+ 488 1258
+ 1260 1270
= 1898 1868
refl 1897
law 1900
subst 1899 1258 1397 1454 1901
+ 393 1868
+ 1260 1450
= 1903 1904
spec 1499 488 1500
spec 1905 576 1906
subst 1896 1897 1859 1902 1907
refl 1892
law 1909
subst 1895 1891 1859 1908 1910
+ 1856 0
+ 1855 1450
= 1912 1913
+ 1005 8
+ 1915 0
= 1916 1874
all 1917
spec 26 1848 197
spec 1918 1257 1919
spec 1914 1853 1920
subst 1858 1892 1860 1911 1921
subst 1858 1860 1851 1890 1922
+ 1849 1574
+ 1856 187
= 1925 1912
= 187 0
* 1789 0
* 1791 8
= 1929 0
+ 145 143
+ 148 142
= 1932 0
+ 488 143
+ 1260 142
= 1935 1868
refl 1934
law 1937
subst 1936 143 576 1458 1938
= 1932 1462
spec 1659 0 1660
refl 1931
law 1942
subst 1940 145 488 1941 1943
subst 1933 1934 1853 1939 1944
spec 1811 0 1817
subst 1930 1931 1853 1945 1946
= 187 57
refl 1574
law 1949
subst 1948 129 1789 1821 1950
subst 1927 1928 1853 1947 1951
refl 1924
law 1953
subst 1926 1574 1853 1952 1954
+ 0 187
= 1577 1956
= 1576 0
* 1747 8
* 1749 20
= 1960 0
+ 62 142
+ 1569 168
= 1963 0
+ 1848 142
+ 1855 168
= 1966 1871
refl 1965
law 1968
subst 1967 142 1257 1464 1969
+ 0 168
= 1963 1971
spec 1651 8 1652
refl 1962
law 1974
subst 1972 62 1848 1973 1975
subst 1964 1965 1849 1970 1976
spec 1768 8 1774
subst 1961 1962 1849 1977 1978
= 1576 1589
refl 1573
law 1981
subst 1980 127 1747 1778 1982
subst 1958 1959 1849 1979 1983
subst 1957 1573 1849 1984 1845
subst 1578 1924 1854 1955 1985
subst 1578 1854 1851 1923 1986
subst 1852 1575 1851 1987 1845
+ 488 1848
+ 1397 1989
+ 1260 1855
+ 1399 1991
= 1992 0
+ 488 1849
+ 576 1994
+ 1257 1868
+ 1260 1404
= 1996 1997
+ 8 1450
= 1512 1999
all 2000
spec 37 576 197
spec 2001 488 2002
spec 1998 1849 2003
+ 1257 1989
+ 576 2005
+ 393 1991
+ 1257 2007
= 2008 1404
= 2007 0
+ 1257 1848
+ 488 2011
+ 393 1855
+ 1260 2013
= 2014 1868
spec 1452 1848 1453
refl 2012
law 2017
subst 2015 2011 1849 2016 2018
spec 1905 1848 1906
subst 2010 2012 1994 2019 2020
refl 2006
law 2022
subst 2009 2005 1994 2021 2023
spec 1509 1989 1516
subst 1993 2006 1995 2024 2025
subst 1993 1995 1851 2004 2026
+ 1397 146
+ 1399 1570
= 2029 1507
= 1570 0
+ 1848 488
+ 0 1855
= 1871 2033
spec 18 1848 197
spec 2034 488 2035
+ 1848 145
+ 1855 148
= 2038 1871
refl 2037
law 2040
subst 2039 145 488 1941 2041
+ 0 148
= 1570 2043
refl 146
law 2045
subst 2044 62 1848 1973 2046
subst 2031 2037 2032 2042 2047
subst 2031 2032 1989 2036 2048
refl 2028
law 2050
subst 2030 146 1989 2049 2051
+ 0 1570
= 1571 2053
refl 147
law 2055
subst 2054 144 1397 1469 2056
subst 1572 2028 1990 2052 2057
subst 1572 1990 1851 2027 2058
subst 1572 1851 1575 1988 2059
subst 1572 1575 153 1847 2060
intro 2061
gen 2062
gen 2063
gen 2064
gen 2065
gen 2066
gen 2067
mp 161 1568 2068
intro 2069
+ 131 1338
+ 132 1338
= 2071 2072
+ 337 0
+ 127 0
= 2074 2075
= 337 127
imp 2076 2077
+ 1360 0
= 2079 11
= 1360 8
imp 2080 2081
all 2082
spec 43 131 197
spec 2083 132 2084
spec 2078 1338 2085
mp 2073 2086 197
intro 2087
+ 337 129
= 2089 0
+ 127 113
+ 1361 132
= 2092 0
+ 129 21
+ 186 1338
= 2095 0
+ 20 1789
+ 8 2097
+ 127 129
= 0 2099
= 2099 0
+ 8 128
+ 20 112
+ 2102 2103
+ 1747 1789
= 2105 0
+ 128 2103
+ 8 2107
+ 126 1789
+ 20 2109
= 2110 28
= 2109 0
+ 20 129
+ 112 186
= 2114 113
refl 2113
law 2116
subst 2115 129 1789 1821 2117
+ 126 113
+ 112 131
= 2119 2120
spec 425 20 426
spec 2121 112 2122
subst 2112 2113 2097 2118 2123
refl 2108
law 2125
subst 2111 2107 2097 2124 2126
+ 1747 0
+ 20 131
= 2128 2129
+ 232 0
+ 112 11
= 2131 2132
all 2133
spec 26 8 197
spec 2134 128 2135
spec 2130 2103 2136
subst 2106 2108 2098 2127 2137
+ 2102 1338
+ 1747 129
= 2140 2128
+ 0 128
= 628 2142
spec 18 112 197
spec 2143 20 2144
refl 2139
law 2146
subst 2141 1338 2103 2145 2147
+ 0 129
= 2099 2149
spec 413 8 414
refl 2072
law 2152
subst 2150 132 2102 2151 2153
subst 2101 2139 2104 2148 2154
subst 2101 2104 2098 2138 2155
subst 2100 2072 2098 2156 2153
+ 8 20
+ 1789 2158
+ 1791 2103
= 2160 0
+ 20 128
+ 8 2162
+ 112 2163
+ 112 126
+ 20 2165
+ 128 2166
= 2167 0
+ 112 2162
+ 8 2169
+ 128 2165
+ 20 2171
= 2172 28
+ 128 113
+ 112 628
= 2174 2175
+ 126 11
+ 8 131
= 2177 2178
all 2179
spec 37 112 197
spec 2180 20 2181
spec 2176 128 2182
refl 2170
law 2184
subst 2173 2169 2097 2183 2185
+ 128 28
+ 20 628
= 2187 2188
spec 2180 8 2181
spec 2189 2162 2190
subst 2168 2170 2098 2186 2191
+ 128 2158
+ 112 2193
+ 126 2103
+ 128 2195
= 2196 628
= 2195 0
+ 8 618
+ 126 112
+ 20 2200
= 2201 28
spec 413 20 414
refl 2199
law 2204
subst 2202 618 2162 2203 2205
+ 126 28
= 2207 2129
spec 425 8 426
spec 2208 20 2209
subst 2198 2199 2163 2206 2210
refl 2194
law 2212
subst 2197 2193 2163 2211 2213
+ 1791 0
+ 128 131
= 2215 2216
+ 629 0
= 2218 2177
all 2219
spec 26 112 197
spec 2220 128 2221
spec 2217 2158 2222
subst 2161 2194 2164 2214 2223
subst 2161 2164 2098 2192 2224
+ 1789 21
+ 1791 1338
= 2227 2215
+ 0 112
= 113 2229
spec 18 20 197
spec 2230 8 2231
refl 2226
law 2233
subst 2228 21 2158 2232 2234
+ 0 1338
= 2095 2236
refl 2094
law 2238
subst 2237 129 1789 1821 2239
subst 2096 2226 2159 2235 2240
subst 2096 2159 2098 2225 2241
subst 2096 2098 2072 2157 2242
+ 0 132
= 2244 2095
+ 186 0
= 2246 2095
= 0 132
refl 113
law 2249
subst 2248 113 21 197 2250
subst 2247 21 113 2251 2239
subst 2245 129 127 1837 2252
subst 2093 2094 2072 2243 2253
+ 0 2166
= 0 2092
+ 1747 2229
+ 1749 2102
= 2258 0
+ 0 2165
+ 20 2260
+ 8 113
= 2132 2262
+ 128 11
+ 8 628
= 2264 2265
all 2266
spec 37 20 197
spec 2267 0 2268
spec 2263 2165 2269
+ 126 2229
+ 20 2271
+ 164 2102
+ 112 2273
= 2274 113
= 2273 0
+ 0 2200
+ 164 128
+ 8 2278
= 2279 11
spec 533 112 534
refl 2277
law 2282
subst 2280 2200 2165 2281 2283
spec 545 0 546
spec 424 112 2285
subst 2276 2277 2260 2284 2286
refl 2272
law 2288
subst 2275 2271 2260 2287 2289
+ 1749 0
+ 112 320
= 2291 2292
+ 132 0
= 2294 2264
all 2295
spec 26 20 197
spec 2296 126 2297
spec 2293 2229 2298
subst 2259 2272 2261 2290 2299
subst 2259 2261 2255 2270 2300
+ 1747 113
+ 1749 132
= 2303 2291
spec 2143 0 2144
refl 2302
law 2306
subst 2304 113 2229 2305 2307
= 2092 2244
refl 2091
law 2310
subst 2309 127 1747 1778 2311
subst 2093 2302 2257 2308 2312
subst 2093 2257 2255 2301 2313
subst 2256 2091 2255 2314 2311
+ 412 2103
+ 8 164
+ 2317 1789
= 2318 0
+ 0 2195
+ 164 1789
+ 8 2321
= 2322 11
= 2321 0
+ 112 2278
= 2325 113
refl 2201
law 2327
subst 2326 2200 2165 2281 2328
+ 164 113
= 2330 2292
spec 545 20 546
spec 2331 112 2332
subst 2324 2201 2166 2329 2333
refl 2320
law 2335
subst 2323 2195 2166 2334 2336
+ 2317 0
= 2338 423
spec 26 0 197
spec 25 126 2340
spec 2339 2103 2341
subst 2319 2320 2255 2337 2342
+ 412 1338
+ 2317 129
= 2345 2338
refl 2344
law 2347
subst 2346 1338 2103 2145 2348
= 2089 2149
spec 533 0 534
refl 2071
law 2352
subst 2350 131 412 2351 2353
subst 2090 2344 2316 2349 2354
subst 2090 2316 2255 2343 2355
subst 2090 2255 2091 2315 2356
subst 2090 2091 2072 2254 2357
mp 2073 2088 2358
intro 2359
intro 2360
gen 2361
gen 2362
gen 2363
gen 2364
gen 2365
gen 2366
mp 141 2070 2367
intro 2368
imp 107 76
= 628 232
imp 2371 76
imp 111 2372
imp 2373 76
imp 2374 76
all 2375
imp 2376 76
imp 2377 76
all 2378
imp 2379 76
+ 20 1
= 113 2381
imp 2382 76
imp 49 2383
imp 2384 76
imp 2385 76
all 2386
imp 2387 76
spec 2378 1 197
+ 8 1
= 28 2390
imp 2391 76
imp 49 2392
imp 2393 76
spec 2386 0 197
spec 49 0 197
mp 49 197 2396
= 232 0
= 0 2381
spec 3 8 197
refl 2390
law 2401
subst 2399 2390 8 2400 2402
subst 2398 8 2390 2403 197
mp 2391 2397 2404
intro 2405
mp 2394 2395 2406
intro 2407
mp 2388 2389 2408
intro 2409
mp 2380 197 2410
mp 76 197 2411
intro 2412
gen 2413
mp 83 197 2414
intro 2415
dne 2416
intro 2417
spec 109 0 197
spec 108 8 2419
mp 2370 2420 197
mp 84 2418 2421
intro 2422
spec 2378 0 197
= 2381 11
imp 2425 76
imp 46 2426
imp 2427 76
spec 118 1 197
spec 46 0 197
mp 46 197 2430
+ 112 1
= 2432 0
= 0 21
refl 11
law 2435
subst 2434 11 20 197 2436
spec 3 20 197
subst 2433 20 11 2437 2438
mp 2425 2431 2439
intro 2440
mp 2428 2429 2441
intro 2442
mp 120 2424 2443
intro 2444
mp 2380 197 2445
mp 76 197 2446
intro 2447
gen 2448
mp 106 197 2449
intro 2450
dne 2451
intro 2452
mp 2370 2423 2453
intro 2454
dne 2455
gen 2456
gen 2457
mp 125 2369 2458
intro 2459
= 86 8
imp 2461 76
all 2462
imp 2463 76
imp 2464 76
= 11 85
imp 2466 76
all 2467
imp 2468 76
imp 2465 2469
all 2470
imp 109 2471
all 2472
imp 79 76
= 11 1
imp 2475 76
all 2476
imp 2477 76
imp 2474 2478
all 2479
ind 109
spec 79 0 197
mp 79 197 2482
intro 2483
dne 2484
intro 2485
gen 2486
mp 2480 2481 2487
spec 101 0 197
mp 95 2489 197
s 112
= 28 2491
imp 2492 76
all 2493
imp 2494 76
s 128
= 11 2496
imp 2497 76
all 2498
imp 2499 76
= 0 20
refl 8
law 2502
subst 2501 8 96 197 2503
= 11 112
imp 2505 76
all 2506
imp 2507 76
spec 92 0 197
spec 91 20 2509
= 113 8
imp 2511 76
all 2512
imp 2513 76
imp 2514 76
= 628 8
imp 2516 76
all 2517
imp 2518 76
imp 2519 76
= 11 128
imp 2521 76
all 2522
imp 2523 76
imp 2520 2524
spec 2525 0 197
+ 2491 0
= 2527 20
imp 2528 76
all 2529
imp 2530 76
+ 2496 0
= 2532 8
imp 2533 76
all 2534
imp 2535 76
= 2532 9
imp 2537 76
all 2538
imp 2539 76
imp 2519 2540
spec 92 20 197
spec 2541 0 2542
mp 2514 2543 197
subst 2536 96 8 2504 2544
mp 2531 197 2545
intro 2546
mp 2515 2526 2547
mp 2508 2510 2548
subst 2500 96 8 2504 2549
mp 2495 197 2550
intro 2551
gen 2552
mp 99 2490 2553
intro 2554
dne 2555
mp 2469 197 2556
intro 2557
= 11 2491
imp 2559 76
all 2560
imp 2561 76
= 0 8
refl 0
law 2564
subst 2563 0 1 197 2565
spec 79 9 197
subst 2562 1 0 2566 2567
mp 2469 197 2568
intro 2569
mp 95 2558 2570
intro 2571
dne 2572
intro 2573
gen 2574
intro 2575
gen 2576
mp 2473 2488 2577
mp 110 2460 2578
intro 2579
= 96 1
imp 2581 76
= 9 96
imp 2583 76
all 2584
imp 2585 76
imp 2582 2586
imp 101 2587
all 2588
= 1 1
imp 2590 76
= 1 96
imp 2592 76
all 2593
imp 2594 76
imp 2591 2595
ind 101
refl 1
law 2598
mp 2590 197 2599
intro 2600
dne 2601
intro 2602
mp 2596 2597 2603
= 96 96
spec 2584 0 197
refl 96
law 2607
mp 2605 2606 2608
intro 2609
intro 2610
intro 2611
gen 2612
mp 2589 2604 2613
mp 102 2580 2614
intro 2615
= 2527 85
imp 2617 76
all 2618
imp 2619 76
spec 2618 0 197
+ 2491 8
= 2622 96
= 0 232
refl 28
law 2625
subst 2624 28 8 197 2626
subst 2501 8 28 2627 2503
= 2622 0
s 1
+ 0 20
+ 2630 2631
s 28
s 232
= 0 2634
= 2634 0
+ 2631 2630
+ 8 112
+ 2638 2630
= 2639 0
+ 2630 20
+ 0 2641
+ 2630 0
+ 8 2643
+ 2630 11
= 2644 2645
spec 37 0 197
spec 36 2630 2647
spec 2646 20 2648
+ 20 2630
+ 0 2650
+ 112 2630
+ 8 2652
= 2653 11
spec 2230 2630 2231
refl 2651
law 2656
subst 2654 2650 2641 2655 2657
+ 2638 0
= 2659 2262
spec 25 20 2340
spec 2660 2630 2661
subst 2640 2651 2642 2658 2662
subst 2640 2642 2632 2649 2663
s 2631
= 0 2639
+ 2631 1
s 2667
+ 2638 1
s 2669
= 2670 96
add0 2631
law 2672
refl 2668
law 2674
subst 2671 2667 2631 2673 2675
addS 2631 1
law 2677
subst 2640 2668 2665 2676 2678
refl 2637
law 2680
subst 2666 2637 2665 2679 2681
= 2634 96
spec 2230 0 2231
refl 2633
law 2685
subst 2683 28 2631 2684 2686
subst 2636 2665 2637 2682 2687
subst 2636 2637 2632 2664 2688
subst 2635 2633 2632 2689 2686
+ 2641 0
+ 2630 112
+ 2692 8
= 2693 0
+ 2630 28
+ 2630 232
= 2696 2643
refl 2695
law 2698
subst 2697 28 2631 2684 2699
+ 2692 0
+ 2630 113
= 2701 2702
+ 2630 8
+ 2704 0
= 2705 2645
all 2706
spec 26 2630 197
spec 2707 20 2708
spec 2703 0 2709
subst 2694 2695 2632 2700 2710
= 2622 16
= 2491 0
= 0 2652
= 2652 0
s 2381
s 2432
= 2717 96
add0 20
law 2719
refl 2716
law 2721
subst 2718 2381 20 2720 2722
addS 20 1
law 2724
subst 2715 2716 85 2723 2725
refl 2650
law 2727
subst 2714 2650 85 2726 2728
subst 2713 2650 2641 2655 2729
refl 86
law 2731
subst 2712 85 2641 2730 2732
subst 2629 2691 2632 2711 2733
subst 2629 2632 2633 2690 2734
subst 2623 28 8 2628 2735
mp 87 2621 2736
intro 2737
mp 2620 197 2738
intro 2739
gen 2740
mp 83 197 2741
intro 2742
dne 2743
intro 2744
gen 2745
gen 2746
mp 93 2616 2747
intro 2748
spec 77 0 197
spec 6 0 197
mp 6 2750 2751
intro 2752
gen 2753
mp 80 2749 2754
intro 2755
* 1338 8
= 2757 0
* 0 21
* 8 1338
= 2760 0
+ 1589 57
+ 1590 1848
= 2763 0
+ 63 57
+ 151 1848
+ 151 0
= 2766 2767
spec 59 0 197
spec 58 8 2769
refl 2765
law 2771
subst 2768 57 52 2770 2772
+ 0 1848
= 2763 2774
spec 58 20 2769
refl 2762
law 2777
subst 2775 1589 63 2776 2778
subst 2764 2765 70 2773 2779
* 8 113
+ 1590 52
= 2781 2782
spec 67 0 197
spec 66 20 2784
spec 2783 8 2785
subst 2761 2762 70 2780 2786
* 1338 0
* 0 1338
= 2788 2789
spec 59 21 197
spec 2790 0 2791
subst 2758 2759 70 2787 2792
gen 2793
gen 2794
gen 2795
mp 74 2756 2796
intro 2797
+ 8 96
* 20 2799
* 20 96
+ 62 2801
= 2800 2802
imp 65 2803
all 2804
* 8 2
* 8 1
+ 52 2807
= 2806 2808
ind 65
* 20 2390
= 2811 0
= 62 0
+ 52 1
+ 62 1
+ 62 0
= 2815 2816
* 20 1
= 0 2818
mul0 8
law 2820
refl 2807
law 2822
subst 2819 2807 1 2821 2823
refl 2814
law 2825
subst 2817 1 2807 2824 2826
= 0 2815
add0 52
law 2829
subst 2828 2814 52 2830 2826
subst 2813 2814 2808 2827 2831
= 2811 63
add0 0
law 2834
refl 2806
law 2836
subst 2833 2 0 2835 2837
subst 2812 52 2808 2832 2838
mp 2809 2810 2839
+ 20 9
* 112 2841
= 2842 0
* 20 12
s 21
* 112 2845
= 2846 0
+ 61 20
* 112 21
+ 2849 112
= 2850 0
+ 64 20
+ 1569 151
+ 2853 112
= 2854 0
+ 63 20
+ 62 2856
+ 151 112
+ 1569 2858
+ 1569 0
= 2859 2860
* 112 9
= 0 2862
mulS 20 0
law 2864
refl 2801
law 2866
subst 2863 2801 2856 2865 2867
refl 2857
law 2869
subst 2861 2856 2801 2868 2870
+ 2853 0
+ 1569 2767
= 2872 2873
+ 824 8
+ 2875 0
+ 824 11
= 2876 2877
all 2878
spec 26 62 197
spec 2879 63 2880
spec 2874 20 2881
subst 2855 2857 2802 2871 2882
= 2850 2229
refl 2848
law 2885
subst 2884 61 64 197 2886
subst 2851 2852 2802 2883 2887
mulS 20 11
law 2889
subst 2847 2848 2802 2888 2890
= 2842 145
addS 8 0
law 2893
refl 2800
law 2895
subst 2892 2799 12 2894 2896
subst 2843 2844 2802 2891 2897
intro 2898
gen 2899
mp 2805 2840 2900
gen 2901
gen 2902
mp 68 2798 2903
intro 2904
* 8 96
* 96 8
= 2906 2907
imp 58 2908
all 2909
= 45 48
ind 58
= 2807 0
= 0 198
refl 48
law 2915
subst 2914 48 1 2396 2916
mul0 0
law 2918
subst 2913 1 48 2917 2919
mp 2911 2912 2920
* 20 9
= 2922 0
+ 52 8
+ 62 20
= 2925 0
+ 57 8
* 9 20
= 0 2928
spec 55 0 197
spec 54 8 2930
refl 2907
law 2932
subst 2929 2907 2927 2931 2933
= 2925 2631
refl 2924
law 2936
subst 2935 52 57 197 2937
subst 2926 2927 2907 2934 2938
mulS 8 0
law 2940
subst 2923 2924 2907 2939 2941
intro 2942
gen 2943
mp 2910 2921 2944
gen 2945
mp 60 2905 2946
intro 2947
* 9 96
+ 2906 96
= 2949 2950
imp 54 2951
all 2952
* 96 1
+ 45 1
= 2954 2955
ind 54
* 9 1
= 2958 0
= 1 0
+ 2807 1
= 0 2961
add0 45
law 2963
refl 2955
law 2965
subst 2962 2955 45 2964 2966
= 0 2807
refl 45
law 2969
subst 2968 45 1 2919 2970
subst 2960 45 2955 2967 2971
mul0 96
law 2973
subst 2959 1 2955 2972 2974
mp 2956 2957 2975
* 85 9
= 2977 0
+ 51 9
* 85 8
+ 2980 85
= 2981 0
+ 53 9
+ 62 8
+ 2984 85
= 2985 0
+ 53 8
s 2987
+ 2984 20
s 2989
= 2990 0
+ 2924 0
s 2992
+ 2925 8
s 2994
= 2995 0
+ 2924 96
+ 2925 9
+ 0 9
= 2998 2999
= 0 2922
refl 2906
law 3002
subst 3001 2906 2924 2941 3003
refl 2997
law 3005
subst 3000 2924 2906 3004 3006
= 0 2998
addS 2924 0
law 3009
subst 3008 2997 2993 3010 3006
subst 2996 2997 2950 3007 3011
= 2990 96
+ 2984 0
+ 2816 8
= 3014 3015
+ 1569 8
+ 3017 0
+ 2860 8
= 3018 3019
all 3020
spec 32 52 197
spec 3021 0 3022
spec 3016 8 3023
refl 2988
law 3025
subst 3013 2987 2992 3024 3026
subst 2991 2993 2950 3012 3027
addS 53 8
law 3029
subst 2986 2988 2950 3028 3030
+ 0 85
= 2981 3032
refl 2979
law 3034
subst 3033 51 53 197 3035
subst 2982 2983 2950 3031 3036
mulS 9 0
law 3038
subst 2978 2979 2950 3037 3039
intro 3040
gen 3041
mp 2953 2976 3042
gen 3043
mp 56 2948 3044
intro 3045
* 1 96
= 3047 1
imp 49 3048
all 3049
* 1 1
= 3051 1
ind 49
mul0 1
law 3054
mp 3052 3053 3055
* 1 9
= 3057 0
+ 48 1
+ 198 1
= 3060 0
add0 48
law 3062
subst 3061 48 1 197 3063
mulS 1 0
law 3065
subst 3058 3059 1 3064 3066
intro 3067
gen 3068
mp 3050 3056 3069
mp 50 3046 3070
intro 3071
gen 2919
mp 47 3072 3073
intro 3074
+ 20 96
= 3076 2799
imp 3077 40
imp 41 3078
all 3079
= 2390 2
= 8 0
imp 3081 3082
ind 41
= 20 0
= 2381 0
subst 3086 2 0 2835 197
add0 8
law 3088
subst 2399 2390 8 3089 2402
subst 3085 2390 0 3087 3090
intro 3091
mp 3083 3084 3092
= 2633 12
inj 28 11
law 3095
+ 112 9
= 3097 0
subst 3098 2799 12 2894 197
= 0 3097
addS 20 0
law 3101
refl 3076
law 3103
subst 3100 3076 2633 3102 3104
subst 2636 3076 12 3099 3105
mp 3094 3096 3106
mp 39 197 3107
intro 3108
intro 3109
gen 3110
mp 3080 3093 3111
gen 3112
gen 3113
mp 44 3075 3114
intro 3115
+ 112 21
= 3117 0
+ 1338 8
= 3119 0
+ 2158 0
+ 2103 0
+ 20 113
= 3122 3123
spec 2134 20 2135
spec 3124 0 3125
= 3119 16
refl 22
law 3128
subst 3127 21 2158 2232 3129
subst 3120 3121 34 3126 3130
= 0 3119
+ 1338 0
+ 112 28
= 3133 3134
spec 2296 8 2297
spec 3135 0 3136
subst 3132 22 23 3137 3129
subst 3118 22 34 3131 3138
gen 3139
gen 3140
gen 3141
mp 38 3116 3142
intro 3143
+ 20 16
+ 232 20
= 0 3146
spec 2296 0 2297
spec 2133 8 3148
refl 29
law 3150
subst 3147 29 3145 3149 3151
= 3117 113
= 28 2631
spec 18 8 197
spec 3154 0 3155
refl 23
law 3157
subst 3153 11 16 3156 3158
subst 3118 3145 29 3152 3159
subst 3120 23 29 3160 3137
gen 3161
gen 3162
gen 3163
mp 33 3144 3164
intro 3165
+ 21 96
+ 20 2799
= 3167 3168
imp 24 3169
all 3170
+ 11 1
+ 8 2
= 3172 3173
ind 24
+ 21 1
= 3176 0
= 21 28
= 0 2390
refl 2
law 3180
subst 3179 2 0 2835 3181
subst 3178 0 2 3182 2436
add0 11
law 3184
subst 3177 11 3173 3183 3185
mp 3174 3175 3186
+ 1338 9
= 3188 0
s 22
s 3119
= 3191 0
s 23
s 3117
= 3194 0
+ 20 12
+ 112 2845
= 3197 113
= 0 2841
refl 2799
law 3200
subst 3199 2799 12 2894 3201
refl 3196
law 3203
subst 3198 12 2799 3202 3204
= 0 3197
addS 20 11
law 3207
subst 3206 3196 3193 3208 3204
subst 3195 3196 3168 3205 3209
= 3191 96
refl 3190
law 3212
subst 3211 22 23 197 3213
subst 3192 3193 3168 3210 3214
addS 21 0
law 3216
subst 3189 3190 3168 3215 3217
intro 3218
gen 3219
mp 3171 3187 3220
gen 3221
gen 3222
mp 27 3166 3223
intro 3224
+ 96 8
= 2799 3226
imp 17 3227
all 3228
= 2 5
ind 17
= 2390 0
+ 1 8
= 0 3233
refl 5
law 3235
subst 3234 5 0 2751 3236
subst 3232 0 5 3237 2835
mp 3230 3231 3238
= 2841 0
= 2845 0
s 16
+ 9 20
= 0 3243
spec 14 0 197
spec 13 8 3245
refl 3226
law 3247
subst 3244 3226 3242 3246 3248
= 2845 96
refl 12
law 3251
subst 3250 11 16 197 3252
subst 3241 3242 3226 3249 3253
subst 3240 12 3226 3254 2894
intro 3255
gen 3256
mp 3229 3239 3257
gen 3258
mp 19 3225 3259
intro 3260
+ 9 96
s 2799
= 3262 3263
imp 13 3264
all 3265
+ 96 1
s 2
= 3267 3268
ind 13
+ 9 1
= 3271 0
subst 2583 0 2 3182 2608
add0 96
law 3274
subst 3272 96 3268 3273 3275
mp 3269 3270 3276
+ 85 9
= 3278 0
s 10
+ 85 8
s 3281
= 3282 0
s 12
s 2845
= 3285 96
refl 3284
law 3287
subst 3286 12 2799 3202 3288
= 3282 96
refl 3280
law 3291
subst 3290 10 12 197 3292
subst 3283 3284 3263 3289 3293
addS 9 0
law 3295
subst 3279 3280 3263 3294 3296
intro 3297
gen 3298
mp 3266 3277 3299
gen 3300
mp 15 3261 3301
intro 3302
+ 1 96
= 3304 96
imp 6 3305
all 3306
+ 1 1
= 3308 1
ind 6
add0 1
law 3311
mp 3309 3310 3312
+ 1 9
= 3314 0
s 5
s 3233
= 3317 96
refl 3316
law 3319
subst 3318 5 0 197 3320
addS 1 0
law 3322
subst 3315 3316 96 3321 3323
intro 3324
gen 3325
mp 3307 3313 3326
mp 7 3303 3327
intro 3328
gen 2835
mp 4 3329 3330"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + ((n0 + n1) * n4)) = (n3 + ((n0 + n1) * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((n4 * n5) = 0) → (((n2 + ((0 * n4) + ((n0 + n1) * n5))) = (n3 + (((n0 + n1) * n4) + (0 * n5)))) → False)) → False) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((n2 + ((n0 + n1) * n4)) = (n3 + ((n0 + n1) * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, (((n4 * n5) = 0) ∧ ((n2 + ((0 * n4) + ((n0 + n1) * n5))) = (n3 + (((n0 + n1) * n4) + (0 * n5)))))))))))) :=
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
