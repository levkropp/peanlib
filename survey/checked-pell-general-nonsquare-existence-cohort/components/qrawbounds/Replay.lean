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
  peanis_table% "v n4
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
+ 9 1
= 10 3
imp 11 5
all 12
imp 13 5
v n5
+ 15 1
v n6
* 17 0
= 16 18
imp 19 5
all 20
imp 21 5
v n3
+ 23 1
* 17 9
= 24 25
imp 26 5
all 27
imp 28 5
* 15 23
* 0 9
* 17 31
+ 30 32
+ 33 1
* 17 17
z
s 36
s 37
* 38 17
+ 35 39
+ 40 38
* 3 3
* 41 42
= 34 43
imp 44 5
all 45
imp 46 5
* 15 9
* 23 0
+ 48 49
+ 50 1
= 51 43
imp 52 5
all 53
imp 54 5
imp 55 5
imp 47 56
imp 57 5
imp 29 58
imp 22 59
imp 14 60
imp 8 61
all 62
all 63
all 64
all 65
all 66
all 67"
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
= 2 5
imp 79 74
all 80
imp 81 74
all 82
= 5 1
= 25 5
imp 85 74
all 86
imp 87 74
imp 84 88
all 89
all 90
v n3
+ 92 1
= 93 17
imp 94 74
all 95
imp 96 74
= 93 5
imp 98 74
all 99
imp 100 74
imp 88 101
imp 97 102
all 103
all 104
all 105
v n4
+ 107 1
= 108 92
imp 109 74
all 110
imp 111 74
+ 107 17
+ 113 1
+ 92 5
= 114 115
imp 116 74
all 117
imp 118 74
imp 88 119
imp 112 120
all 121
all 122
all 123
all 124
* 107 17
+ 126 1
* 92 5
= 127 128
imp 129 74
all 130
imp 131 74
imp 88 132
imp 112 133
all 134
all 135
all 136
all 137
v n5
* 139 17
* 92 107
+ 140 141
+ 142 1
v n6
* 144 144
s 39
* 146 144
+ 145 147
+ 148 146
* 5 5
* 149 150
= 143 151
imp 152 74
all 153
imp 154 74
* 139 92
* 144 126
+ 156 157
+ 158 1
= 159 151
imp 160 74
all 161
imp 162 74
hyp
+ 158 0
+ 165 1
= 166 151
imp 167 74
all 168
imp 169 74
= 159 165
imp 171 74
all 172
imp 173 74
* 144 107
v n7
* 176 156
+ 175 177
+ 178 1
+ 178 0
= 179 180
imp 181 74
all 182
imp 183 74
+ 180 1
= 185 5
imp 186 74
all 187
imp 188 74
= 179 5
imp 190 74
all 191
imp 192 74
imp 189 193
imp 184 194
* 139 139
* 146 139
+ 196 197
+ 198 146
* 1 1
* 199 200
* 176 139
v n8
* 203 175
+ 202 204
+ 205 1
= 206 17
imp 207 74
all 208
imp 209 74
= 206 5
imp 211 74
all 212
imp 213 74
imp 88 214
imp 210 215
all 216
* 139 128
+ 126 218
+ 219 0
spec 105 219 164
spec 217 220 221
spec 195 201 222
= 219 220
= 158 1
imp 225 193
spec 90 219 164
spec 226 220 227
* 92 139
* 5 229
* 17 107
+ 230 231
= 1 165
= 165 1
+ 232 0
add0 232
law 236
+ 1 0
= 165 238
+ 231 230
+ 229 1
+ 1 229
= 241 242
spec 15 231 164
spec 243 230 244
+ 231 218
+ 229 157
= 247 241
= 157 1
* 5 92
* 139 250
* 144 231
= 252 1
* 5 156
* 17 175
= 255 55
* 144 1
* 1 144
= 257 258
spec 51 139 164
spec 259 92 260
refl 254
law 262
subst 256 156 229 261 263
* 5 139
* 265 92
* 17 144
* 267 1
* 17 257
= 268 269
* 128 1
* 92 44
= 271 272
all 273
spec 71 5 164
spec 274 139 275
spec 270 92 276
* 139 5
* 278 92
* 144 17
* 280 107
* 1 107
= 281 282
spec 259 5 260
refl 279
law 285
subst 283 278 265 284 286
= 1 281
* 280 1
* 144 55
= 289 290
* 176 5
* 292 1
* 176 44
= 293 294
all 295
spec 71 139 164
spec 296 5 297
spec 291 92 298
subst 288 279 251 299 286
subst 253 279 266 287 300
subst 253 266 254 277 301
subst 253 254 230 264 302
= 157 257
* 107 1
= 305 282
spec 51 92 164
spec 306 5 307
refl 218
law 309
subst 304 128 250 308 310
subst 249 251 230 303 311
refl 246
law 313
subst 248 218 230 312 314
+ 1 157
= 158 316
* 139 1
* 1 139
= 318 319
spec 51 107 164
spec 320 17 321
refl 219
law 323
subst 317 126 231 322 324
subst 225 246 240 315 325
subst 225 240 232 245 326
refl 220
law 328
subst 239 219 232 327 329
subst 234 235 232 237 330
subst 233 220 232 331 329
subst 225 232 220 332 327
mp 224 228 333
mp 174 223 334
* 145 150
* 144 150
+ 336 337
+ 144 146
* 339 150
+ 338 340
+ 341 1
= 342 151
imp 343 74
all 344
imp 345 74
= 166 341
imp 347 74
all 348
imp 349 74
* 176 176
* 17 17
* 351 352
* 176 352
+ 353 354
+ 176 146
* 356 352
+ 355 357
= 185 358
imp 359 74
all 360
imp 361 74
+ 358 1
= 363 5
imp 364 74
all 365
imp 366 74
imp 367 189
imp 362 368
+ 205 0
+ 370 1
= 371 17
imp 372 74
all 373
imp 374 74
= 371 5
imp 376 74
all 377
imp 378 74
imp 88 379
imp 375 380
all 381
* 196 200
* 139 200
+ 383 384
+ 139 146
* 386 200
+ 385 387
spec 105 220 164
spec 382 388 389
spec 369 201 390
= 2 340
imp 392 74
all 393
imp 394 74
= 159 338
imp 396 74
all 397
imp 398 74
= 179 355
imp 400 74
all 401
imp 402 74
+ 355 5
= 185 404
imp 405 74
all 406
imp 407 74
imp 82 408
imp 403 409
* 203 203
* 92 92
* 411 412
* 203 412
+ 413 414
= 206 415
imp 416 74
all 417
imp 418 74
+ 205 17
+ 420 1
+ 415 5
= 421 422
imp 423 74
all 424
imp 425 74
imp 88 426
imp 419 427
all 428
* 203 144
v n9
* 431 202
+ 430 432
+ 433 1
= 434 92
imp 435 74
all 436
imp 437 74
+ 433 17
+ 439 1
= 440 115
imp 441 74
all 442
imp 443 74
imp 88 444
imp 438 445
all 446
all 447
spec 124 219 164
spec 448 385 449
spec 429 0 450
spec 410 387 451
+ 157 1
= 453 337
imp 454 74
all 455
imp 456 74
+ 156 1
= 458 336
imp 459 74
all 460
imp 461 74
+ 175 1
= 463 353
imp 464 74
all 465
imp 466 74
+ 177 1
= 468 5
imp 469 74
all 470
imp 471 74
+ 353 5
= 179 473
imp 474 74
all 475
imp 476 74
imp 472 477
imp 467 478
+ 202 1
= 480 413
imp 481 74
all 482
imp 483 74
+ 202 17
+ 485 1
+ 413 5
= 486 487
imp 488 74
all 489
imp 490 74
imp 88 491
imp 484 492
all 493
+ 430 1
= 495 92
imp 496 74
all 497
imp 498 74
+ 430 17
+ 500 1
= 501 115
imp 502 74
all 503
imp 504 74
imp 88 505
imp 499 506
all 507
all 508
spec 124 126 164
spec 509 383 510
spec 494 218 511
spec 479 384 512
= 458 156
imp 514 74
all 515
imp 516 74
= 463 175
imp 518 74
all 519
imp 520 74
= 463 5
imp 522 74
all 523
imp 524 74
imp 525 525
imp 521 526
= 480 17
imp 528 74
all 529
imp 530 74
= 480 5
imp 532 74
all 533
imp 534 74
imp 88 535
imp 531 536
all 537
spec 105 126 164
spec 538 126 539
spec 527 383 540
= 126 126
= 156 1
imp 543 525
spec 90 126 164
spec 544 126 545
refl 126
law 547
mp 542 546 548
mp 517 541 549
* 144 5
* 551 551
+ 552 1
= 553 336
imp 554 74
all 555
imp 556 74
= 458 552
imp 558 74
all 559
imp 560 74
* 176 17
* 562 562
= 463 563
imp 564 74
all 565
imp 566 74
+ 563 1
= 568 5
imp 569 74
all 570
imp 571 74
imp 572 525
imp 567 573
* 318 318
spec 538 575 539
spec 574 383 576
= 93 551
imp 578 74
all 579
imp 580 74
+ 139 1
= 582 551
imp 583 74
all 584
imp 585 74
+ 144 1
= 587 562
imp 588 74
all 589
imp 590 74
= 108 5
imp 592 74
all 593
imp 594 74
* 562 5
= 463 596
imp 597 74
all 598
imp 599 74
imp 595 600
imp 591 601
+ 176 1
* 203 92
= 603 604
imp 605 74
all 606
imp 607 74
+ 562 1
* 604 5
= 609 610
imp 611 74
all 612
imp 613 74
imp 88 614
imp 608 615
all 616
+ 203 1
= 618 92
imp 619 74
all 620
imp 621 74
* 203 17
+ 623 1
= 624 128
imp 625 74
all 626
imp 627 74
imp 88 628
imp 622 629
all 630
all 631
spec 137 107 164
spec 632 318 633
spec 617 17 634
spec 602 318 635
= 463 551
imp 637 74
all 638
imp 639 74
= 582 175
imp 641 74
all 642
imp 643 74
= 587 202
imp 645 74
all 646
imp 647 74
= 587 5
imp 649 74
all 650
imp 651 74
imp 535 652
imp 648 653
= 603 17
imp 655 74
all 656
imp 657 74
= 603 5
imp 659 74
all 660
imp 661 74
imp 88 662
imp 658 663
all 664
spec 105 107 164
spec 665 156 666
spec 654 318 667
mp 644 668 164
= 587 144
imp 670 74
all 671
imp 672 74
= 603 176
imp 674 74
all 675
imp 676 74
= 582 5
imp 678 74
all 679
imp 680 74
= 480 292
imp 682 74
all 683
imp 684 74
imp 681 685
imp 677 686
= 618 203
imp 688 74
all 689
imp 690 74
* 203 5
= 624 692
imp 693 74
all 694
imp 695 74
imp 88 696
imp 691 697
all 698
+ 431 1
= 700 92
imp 701 74
all 702
imp 703 74
* 431 17
+ 705 1
= 706 128
imp 707 74
all 708
imp 709 74
imp 88 710
imp 704 711
all 712
all 713
spec 137 139 164
spec 714 139 715
spec 699 92 716
spec 687 1 717
spec 77 139 164
mp 673 718 719
mp 595 720 164
mp 640 669 721
mp 586 636 722
+ 280 1
= 724 551
imp 725 74
all 726
imp 727 74
= 93 280
imp 729 74
all 730
imp 731 74
* 176 92
= 108 733
imp 734 74
all 735
imp 736 74
+ 733 1
= 738 5
imp 739 74
all 740
imp 741 74
imp 742 595
imp 737 743
= 582 17
imp 745 74
all 746
imp 747 74
imp 88 681
imp 748 749
all 750
spec 105 17 164
spec 751 278 752
spec 744 318 753
mp 732 754 164
= 738 292
imp 756 74
all 757
imp 758 74
imp 101 759
imp 677 760
spec 699 5 716
spec 761 1 762
mp 673 763 719
mp 88 764 164
mp 728 755 765
mp 581 723 766
mp 561 577 767
= 575 383
= 552 1
imp 770 572
spec 90 575 164
spec 771 383 772
* 1 196
* 1 774
= 1 336
= 336 1
* 1 319
* 139 778
* 5 144
* 5 780
* 144 781
= 782 1
* 139 319
* 1 784
* 144 780
* 5 786
= 787 44
= 786 1
* 319 139
* 780 1
* 5 257
= 791 792
spec 71 1 164
spec 70 139 794
spec 793 139 795
* 318 139
* 551 144
= 798 258
spec 259 1 260
refl 797
law 801
subst 799 318 319 800 802
= 1 798
* 551 1
* 144 44
= 805 806
spec 296 1 297
spec 807 139 808
subst 804 797 784 809 802
subst 789 797 790 803 810
subst 789 790 774 796 811
refl 785
law 813
subst 788 784 774 812 814
* 319 319
spec 793 319 795
* 318 319
* 551 780
* 1 780
= 819 820
refl 818
law 822
subst 821 318 319 800 823
= 1 819
spec 807 319 808
subst 825 818 779 826 823
subst 783 818 816 824 827
subst 783 816 785 817 828
subst 783 785 775 815 829
* 139 384
* 144 337
= 832 257
= 337 1
* 1 318
* 5 551
= 836 44
refl 835
law 838
subst 837 318 319 800 839
* 319 1
spec 793 1 795
* 318 1
* 551 5
= 844 49
refl 843
law 846
subst 845 318 319 800 847
= 1 844
spec 807 1 808
subst 849 843 384 850 847
subst 834 843 841 848 851
subst 834 841 835 842 852
subst 834 835 778 840 853
refl 831
law 855
subst 833 384 778 854 856
* 145 1
* 144 257
= 858 859
spec 296 139 297
spec 860 200 861
subst 777 831 779 857 862
subst 777 779 775 830 863
refl 383
law 865
subst 776 383 775 864 866
* 780 780
= 868 1
subst 869 785 775 815 817
* 319 318
* 780 551
= 872 791
refl 871
law 874
subst 873 318 319 800 875
* 1 551
= 552 877
refl 575
law 879
subst 878 318 319 800 880
subst 770 871 816 876 881
subst 770 816 775 870 882
subst 770 775 383 867 883
mp 769 773 884
mp 557 768 885
mp 462 550 886
mp 462 513 887
= 127 150
imp 889 74
all 890
imp 891 74
= 458 5
imp 893 74
all 894
imp 895 74
= 468 292
imp 897 74
all 898
imp 899 74
imp 896 900
imp 677 901
spec 699 128 716
spec 902 200 903
mp 673 904 719
= 458 54
imp 906 74
all 907
imp 908 74
imp 101 909
imp 748 910
= 587 92
imp 912 74
all 913
imp 914 74
= 724 128
imp 916 74
all 917
imp 918 74
imp 88 919
imp 915 920
all 921
= 603 92
imp 923 74
all 924
imp 925 74
= 609 128
imp 927 74
all 928
imp 929 74
imp 88 930
imp 926 931
all 932
all 933
spec 137 92 164
spec 934 1 935
spec 922 5 936
spec 911 1 937
mp 595 938 164
mp 88 939 164
mp 892 905 940
mp 457 888 941
mp 399 452 942
spec 82 387 164
mp 395 943 944
mp 350 391 945
= 388 201
= 341 1
imp 948 367
spec 90 388 164
spec 949 201 950
+ 778 775
+ 778 952
+ 200 953
+ 200 954
= 1 151
= 151 1
+ 139 196
+ 139 958
+ 39 959
+ 39 960
* 961 200
+ 144 145
+ 144 963
+ 39 964
+ 39 965
* 966 150
= 967 1
* 39 200
* 960 200
+ 969 970
* 39 150
* 965 150
+ 972 973
= 974 1
+ 200 970
+ 150 973
+ 150 1
= 977 978
= 973 1
* 959 200
+ 969 981
* 964 150
+ 972 983
= 984 1
+ 200 981
+ 150 983
= 987 978
= 983 1
* 958 200
+ 384 990
* 963 150
+ 337 992
= 993 1
+ 778 990
+ 781 992
+ 781 1
= 996 997
= 992 1
+ 384 383
+ 337 336
= 1001 1
+ 778 383
+ 781 336
= 1004 997
refl 1003
law 1006
subst 1005 383 775 864 1007
+ 1 336
= 1001 1009
refl 1000
law 1011
subst 1010 384 778 854 1012
subst 1002 1003 952 1008 1013
* 963 1
+ 257 858
= 1015 1016
+ 176 5
* 1018 1
* 176 1
+ 1020 44
= 1019 1021
all 1022
spec 65 139 164
spec 1023 196 1024
spec 1017 200 1025
subst 999 1000 952 1014 1026
refl 995
law 1028
subst 998 990 952 1027 1029
+ 1 992
= 993 1031
refl 991
law 1033
subst 1032 384 778 854 1034
subst 994 995 953 1030 1035
* 964 1
+ 257 1015
= 1037 1038
spec 1023 958 1024
spec 1039 200 1040
subst 989 991 953 1036 1041
refl 986
law 1043
subst 988 981 953 1042 1044
+ 1 983
= 984 1046
spec 41 200 164
refl 982
law 1049
subst 1047 969 200 1048 1050
subst 985 986 954 1045 1051
* 965 1
+ 40 1037
= 1053 1054
+ 39 5
* 1056 1
+ 40 44
= 1057 1058
all 1059
spec 65 39 164
spec 1060 959 1061
spec 1055 200 1062
subst 980 982 954 1052 1063
refl 976
law 1065
subst 979 970 954 1064 1066
+ 1 973
= 974 1068
refl 971
law 1070
subst 1069 969 200 1048 1071
subst 975 976 955 1067 1072
* 966 1
+ 40 1053
= 1074 1075
spec 1060 960 1061
spec 1076 200 1077
subst 968 971 955 1073 1078
* 1 150
= 151 1080
= 149 1
+ 39 39
+ 959 1083
+ 964 1083
= 1085 1
+ 39 958
+ 39 1087
+ 139 1088
+ 39 963
+ 39 1090
+ 144 1091
= 1092 1
+ 139 1087
+ 39 1094
+ 144 1090
+ 39 1096
+ 39 1
= 1097 1098
+ 144 1098
+ 39 587
= 1100 1101
+ 176 8
+ 5 603
= 1103 1104
all 1105
spec 34 139 164
spec 1106 39 1107
spec 1102 958 1108
refl 1095
law 1110
subst 1099 1094 960 1109 1111
spec 1102 1087 1108
subst 1093 1095 961 1112 1113
+ 958 1083
+ 139 1115
+ 963 1083
+ 144 1117
= 1118 587
= 1117 1
+ 39 196
+ 39 1121
+ 139 1122
+ 39 145
+ 39 1124
+ 144 1125
= 1126 1
+ 139 1121
+ 39 1128
+ 144 1124
+ 39 1130
= 1131 1098
spec 1102 196 1108
refl 1129
law 1134
subst 1132 1128 1087 1133 1135
spec 1102 1121 1108
subst 1127 1129 1088 1136 1137
+ 196 1083
+ 139 1139
+ 145 1083
+ 144 1141
= 1142 587
= 1141 1
+ 196 39
+ 39 1145
+ 145 39
+ 39 1147
= 1148 1098
+ 145 1
+ 1 145
= 1150 1151
spec 15 196 164
spec 1152 39 1153
refl 1146
law 1155
subst 1149 1145 1121 1154 1156
+ 145 1098
+ 39 1150
= 1158 1159
+ 351 8
+ 351 1
+ 5 1162
= 1161 1163
all 1164
spec 34 196 164
spec 1165 39 1166
spec 1160 39 1167
subst 1144 1146 1122 1157 1168
refl 1140
law 1170
subst 1143 1139 1122 1169 1171
+ 963 1
+ 144 1150
= 1173 1174
+ 1018 1
= 1176 1103
all 1177
spec 23 139 164
spec 1178 196 1179
spec 1175 1083 1180
subst 1120 1140 1123 1172 1181
subst 1120 1123 1088 1138 1182
refl 1116
law 1184
subst 1119 1115 1088 1183 1185
+ 964 1
+ 144 1173
= 1187 1188
spec 1178 958 1179
spec 1189 1083 1190
subst 1086 1116 1089 1186 1191
subst 1086 1089 961 1114 1192
+ 959 146
+ 964 146
= 1195 1187
= 1 1083
= 1083 1
+ 39 0
s 1199
s 1
= 1200 1201
add0 39
law 1203
refl 1200
law 1205
subst 1202 1199 39 1204 1206
addS 39 0
law 1208
subst 1198 1200 146 1207 1209
refl 1083
law 1211
subst 1197 1083 146 1210 1212
refl 1194
law 1214
subst 1196 146 1083 1213 1215
+ 1 146
= 149 1217
= 148 1
+ 139 139
+ 196 1220
+ 144 144
+ 145 1222
= 1223 1
+ 196 139
+ 139 1225
+ 145 144
+ 144 1227
= 1228 587
spec 1152 139 1153
refl 1226
law 1231
subst 1229 1225 958 1230 1232
+ 145 587
= 1234 1174
spec 1165 139 1166
spec 1235 139 1236
subst 1224 1226 959 1233 1237
= 148 1150
= 147 1
* 1083 139
* 1083 144
= 1242 1
* 39 139
+ 1244 1244
* 39 144
+ 1246 1246
= 1247 1
+ 139 1244
+ 144 1246
= 1250 587
spec 41 139 164
refl 1249
law 1253
subst 1251 1244 139 1252 1254
+ 1 1246
= 1247 1256
refl 1245
law 1258
subst 1257 1244 139 1252 1259
subst 1248 1249 1220 1255 1260
* 1083 1
+ 40 40
= 1262 1263
spec 1060 39 1061
spec 1264 139 1265
subst 1243 1245 1220 1261 1266
= 147 258
refl 197
law 1269
subst 1268 146 1083 1213 1270
subst 1240 1241 1220 1267 1271
refl 198
law 1273
subst 1239 197 1220 1272 1274
subst 1219 1221 959 1238 1275
refl 199
law 1277
subst 1218 198 959 1276 1278
subst 1082 1194 1084 1216 1279
subst 1082 1084 961 1193 1280
refl 201
law 1282
subst 1081 199 961 1281 1283
subst 957 962 955 1079 1284
subst 956 201 955 1285 1283
+ 200 778
+ 200 1287
+ 952 1288
* 5 145
* 5 1290
+ 781 1291
+ 150 781
+ 150 1293
+ 1292 1294
= 1295 1
+ 200 952
+ 200 1297
+ 778 1298
+ 150 1292
+ 150 1300
+ 781 1301
= 1302 1
+ 778 1297
+ 200 1304
+ 781 1300
+ 150 1306
= 1307 978
+ 781 978
+ 150 997
= 1309 1310
* 17 176
* 17 1312
+ 1313 8
+ 1313 1
+ 5 1315
= 1314 1316
all 1317
spec 34 778 164
spec 1318 200 1319
spec 1311 952 1320
refl 1305
law 1322
subst 1308 1304 954 1321 1323
spec 1311 1297 1320
subst 1303 1305 955 1324 1325
+ 775 1288
+ 778 1327
+ 1291 1294
+ 781 1329
= 1330 997
= 1329 1
+ 775 1287
+ 200 1333
+ 1291 1293
+ 150 1335
= 1336 978
= 1335 1
+ 775 778
+ 200 1339
+ 1291 781
+ 150 1341
= 1342 978
+ 1291 1
+ 1 1291
= 1344 1345
spec 15 775 164
spec 1346 778 1347
refl 1340
law 1349
subst 1343 1339 952 1348 1350
+ 1291 978
+ 150 1344
= 1352 1353
* 17 351
* 17 1355
+ 1356 8
+ 1356 1
+ 5 1358
= 1357 1359
all 1360
spec 34 775 164
spec 1361 200 1362
spec 1354 778 1363
subst 1338 1340 1297 1351 1364
refl 1334
law 1366
subst 1337 1333 1297 1365 1367
spec 1354 1287 1363
subst 1332 1334 1298 1368 1369
refl 1328
law 1371
subst 1331 1327 1298 1370 1372
+ 1292 1
+ 781 1344
= 1374 1375
+ 1313 5
+ 1377 1
= 1378 1314
all 1379
spec 23 778 164
spec 1380 775 1381
spec 1376 1288 1382
subst 1296 1328 1299 1373 1383
subst 1296 1299 955 1326 1384
+ 952 387
+ 1292 340
= 1387 1374
= 340 1
+ 39 139
+ 39 1390
* 1391 200
+ 39 144
+ 39 1393
* 1394 150
= 1395 1
* 1390 200
+ 969 1397
* 1393 150
+ 972 1399
= 1400 1
+ 200 1397
+ 150 1399
= 1403 978
= 1399 1
+ 969 384
+ 972 337
= 1407 1
+ 200 384
+ 150 337
= 1410 978
refl 1409
law 1412
subst 1411 384 778 854 1413
+ 1 337
= 1407 1415
refl 1406
law 1417
subst 1416 969 200 1048 1418
subst 1408 1409 1287 1414 1419
* 1393 1
+ 40 257
= 1421 1422
spec 1060 139 1061
spec 1423 200 1424
subst 1405 1406 1287 1420 1425
refl 1402
law 1427
subst 1404 1397 1287 1426 1428
+ 1 1399
= 1400 1430
refl 1398
law 1432
subst 1431 969 200 1048 1433
subst 1401 1402 1288 1429 1434
* 1394 1
+ 40 1421
= 1436 1437
spec 1060 1390 1061
spec 1438 200 1439
subst 1396 1398 1288 1435 1440
= 340 1080
= 339 1
+ 139 1083
+ 144 1083
= 1445 1
+ 139 39
+ 39 1447
+ 144 39
+ 39 1449
= 1450 1098
+ 1 144
= 587 1452
spec 15 139 164
spec 1453 39 1454
refl 1448
law 1456
subst 1451 1447 1390 1455 1457
spec 1102 39 1108
subst 1446 1448 1391 1458 1459
= 339 587
refl 386
law 1462
subst 1461 146 1083 1213 1463
subst 1443 1444 1391 1460 1464
refl 387
law 1466
subst 1442 386 1391 1465 1467
subst 1389 1392 1288 1441 1468
refl 1386
law 1470
subst 1388 387 1288 1469 1471
+ 1 340
= 341 1473
= 338 1
+ 775 384
+ 1291 337
= 1477 1344
refl 1476
law 1479
subst 1478 384 778 854 1480
= 338 1415
refl 385
law 1483
subst 1482 383 775 864 1484
subst 1475 1476 1339 1481 1485
subst 1475 1339 952 1348 1486
refl 388
law 1488
subst 1474 385 952 1487 1489
subst 948 1386 1289 1472 1490
subst 948 1289 955 1385 1491
subst 948 955 201 1286 1492
mp 947 951 1493
mp 346 946 1494
mp 170 335 1495
mp 163 164 1496
+ 142 0
+ 1498 1
= 1499 151
imp 1500 74
all 1501
imp 1502 74
= 143 1498
imp 1504 74
all 1505
imp 1506 74
* 144 92
* 107 139
+ 1508 1509
+ 1510 1
+ 1510 0
= 1511 1512
imp 1513 74
all 1514
imp 1515 74
+ 1512 1
= 1517 5
imp 1518 74
all 1519
imp 1520 74
= 1511 5
imp 1522 74
all 1523
imp 1524 74
imp 1521 1525
imp 1516 1526
* 176 107
* 139 144
+ 1528 1529
+ 1530 1
= 1531 17
imp 1532 74
all 1533
imp 1534 74
= 1531 5
imp 1536 74
all 1537
imp 1538 74
imp 88 1539
imp 1535 1540
all 1541
* 107 5
* 17 92
+ 1543 1544
+ 1545 0
spec 105 1545 164
spec 1542 1546 1547
spec 1527 201 1548
= 1545 1546
= 142 1
imp 1551 1525
spec 90 1545 164
spec 1552 1546 1553
* 5 107
+ 1555 1544
= 1 1498
= 1498 1
+ 1556 0
add0 1556
law 1560
= 1498 238
+ 1 141
= 142 1563
spec 320 5 321
refl 1545
law 1566
subst 1564 1543 1555 1565 1567
refl 1546
law 1569
subst 1562 1545 1556 1568 1570
subst 1558 1559 1556 1561 1571
subst 1557 1546 1556 1572 1570
subst 1551 1556 1546 1573 1568
mp 1550 1554 1574
mp 1507 1549 1575
+ 337 337
+ 145 146
* 1578 150
+ 1577 1579
+ 1580 1
= 1581 151
imp 1582 74
all 1583
imp 1584 74
= 1499 1580
imp 1586 74
all 1587
imp 1588 74
+ 354 354
+ 351 146
* 1591 352
+ 1590 1592
= 1517 1593
imp 1594 74
all 1595
imp 1596 74
+ 1593 1
= 1598 5
imp 1599 74
all 1600
imp 1601 74
imp 1602 1521
imp 1597 1603
+ 1530 0
+ 1605 1
= 1606 17
imp 1607 74
all 1608
imp 1609 74
= 1606 5
imp 1611 74
all 1612
imp 1613 74
imp 88 1614
imp 1610 1615
all 1616
+ 384 384
+ 196 146
* 1619 200
+ 1618 1620
spec 105 1546 164
spec 1617 1621 1622
spec 1604 201 1623
= 2 1579
imp 1625 74
all 1626
imp 1627 74
= 143 1577
imp 1629 74
all 1630
imp 1631 74
= 1511 1590
imp 1633 74
all 1634
imp 1635 74
+ 1590 5
= 1517 1637
imp 1638 74
all 1639
imp 1640 74
imp 82 1641
imp 1636 1642
+ 414 414
= 1531 1644
imp 1645 74
all 1646
imp 1647 74
+ 1530 17
+ 1649 1
+ 1644 5
= 1650 1651
imp 1652 74
all 1653
imp 1654 74
imp 88 1655
imp 1648 1656
all 1657
* 203 139
* 144 176
+ 1659 1660
+ 1661 1
= 1662 92
imp 1663 74
all 1664
imp 1665 74
+ 1661 17
+ 1667 1
= 1668 115
imp 1669 74
all 1670
imp 1671 74
imp 88 1672
imp 1666 1673
all 1674
all 1675
spec 124 1545 164
spec 1676 1618 1677
spec 1658 0 1678
spec 1643 1620 1679
+ 141 1
= 1681 337
imp 1682 74
all 1683
imp 1684 74
+ 140 1
= 1686 337
imp 1687 74
all 1688
imp 1689 74
+ 1508 1
= 1691 354
imp 1692 74
all 1693
imp 1694 74
+ 1509 1
= 1696 5
imp 1697 74
all 1698
imp 1699 74
+ 354 5
= 1511 1701
imp 1702 74
all 1703
imp 1704 74
imp 1700 1705
imp 1695 1706
+ 1528 1
= 1708 414
imp 1709 74
all 1710
imp 1711 74
+ 1528 17
+ 1713 1
+ 414 5
= 1714 1715
imp 1716 74
all 1717
imp 1718 74
imp 88 1719
imp 1712 1720
all 1721
+ 1659 1
= 1723 92
imp 1724 74
all 1725
imp 1726 74
+ 1659 17
+ 1728 1
= 1729 115
imp 1730 74
all 1731
imp 1732 74
imp 88 1733
imp 1727 1734
all 1735
all 1736
spec 124 1543 164
spec 1737 384 1738
spec 1722 1544 1739
spec 1707 384 1740
= 1686 140
imp 1742 74
all 1743
imp 1744 74
= 1691 1508
imp 1746 74
all 1747
imp 1748 74
= 1691 5
imp 1750 74
all 1751
imp 1752 74
imp 1753 1753
imp 1749 1754
= 1708 17
imp 1756 74
all 1757
imp 1758 74
= 1708 5
imp 1760 74
all 1761
imp 1762 74
imp 88 1763
imp 1759 1764
all 1765
spec 105 1543 164
spec 1766 1543 1767
spec 1755 384 1768
= 1543 1543
= 140 1
imp 1771 1753
spec 90 1543 164
spec 1772 1543 1773
refl 1543
law 1775
mp 1770 1774 1776
mp 1745 1769 1777
+ 844 1
= 1779 337
imp 1780 74
all 1781
imp 1782 74
= 1686 844
imp 1784 74
all 1785
imp 1786 74
* 562 17
= 1691 1788
imp 1789 74
all 1790
imp 1791 74
+ 1788 1
= 1793 5
imp 1794 74
all 1795
imp 1796 74
imp 1797 1753
imp 1792 1798
spec 1766 843 1767
spec 1799 384 1800
= 1691 596
imp 1802 74
all 1803
imp 1804 74
imp 101 1805
imp 591 1806
spec 617 5 634
spec 1807 1 1808
mp 586 1809 722
mp 88 1810 164
mp 1787 1801 1811
= 843 384
= 844 1
imp 1814 1797
spec 90 843 164
spec 1815 384 1816
= 1 337
refl 384
law 1819
subst 1818 384 778 854 1820
* 780 5
= 1822 1
subst 1823 835 778 840 842
subst 1814 841 778 1824 848
subst 1814 778 384 1821 1825
mp 1813 1817 1826
mp 1783 1812 1827
mp 1690 1778 1828
mp 1690 1741 1829
= 1681 141
imp 1831 74
all 1832
imp 1833 74
= 1696 1509
imp 1835 74
all 1836
imp 1837 74
imp 1700 1700
imp 1838 1839
+ 1529 1
= 1841 17
imp 1842 74
all 1843
imp 1844 74
= 1841 5
imp 1846 74
all 1847
imp 1848 74
imp 88 1849
imp 1845 1850
all 1851
spec 105 1544 164
spec 1852 1544 1853
spec 1840 384 1854
= 1544 1544
= 141 1
imp 1857 1700
spec 90 1544 164
spec 1858 1544 1859
refl 1544
law 1861
mp 1856 1860 1862
mp 1834 1855 1863
= 1681 844
imp 1865 74
all 1866
imp 1867 74
= 1696 1788
imp 1869 74
all 1870
imp 1871 74
imp 1797 1700
imp 1872 1873
spec 1852 843 1853
spec 1874 384 1875
= 108 562
imp 1877 74
all 1878
imp 1879 74
= 1696 596
imp 1881 74
all 1882
imp 1883 74
imp 681 1884
imp 1880 1885
= 582 604
imp 1887 74
all 1888
imp 1889 74
= 1686 610
imp 1891 74
all 1892
imp 1893 74
imp 88 1894
imp 1890 1895
all 1896
all 922
spec 137 17 164
spec 1898 318 1899
spec 1897 92 1900
spec 1886 1 1901
mp 581 1902 766
mp 595 1903 164
mp 1868 1876 1904
mp 1783 1905 1827
mp 1685 1864 1906
mp 1685 1830 1907
mp 1632 1680 1908
spec 82 1620 164
mp 1628 1909 1910
mp 1589 1624 1911
= 1621 201
= 1580 1
imp 1914 1602
spec 90 1621 164
spec 1915 201 1916
+ 778 778
+ 200 775
+ 200 1919
+ 1918 1920
+ 781 781
+ 150 1291
+ 150 1923
+ 1922 1924
= 1925 1
+ 778 1920
+ 778 1927
+ 781 1924
+ 781 1929
= 1930 997
= 1929 1
+ 778 1919
+ 200 1933
+ 781 1923
+ 150 1935
= 1936 978
spec 1311 775 1320
refl 1934
law 1939
subst 1937 1933 1297 1938 1940
spec 1311 1919 1320
subst 1932 1934 1298 1941 1942
refl 1928
law 1944
subst 1931 1927 1298 1943 1945
+ 1922 1
+ 781 997
= 1947 1948
spec 1380 778 1381
spec 1949 1920 1950
subst 1926 1928 1299 1946 1951
subst 1926 1299 955 1326 1952
+ 1918 1620
+ 1922 1579
= 1955 1947
= 1579 1
* 1122 200
* 1125 150
= 1959 1
* 1121 200
+ 969 1961
* 1124 150
+ 972 1963
= 1964 1
+ 200 1961
+ 150 1963
= 1967 978
= 1963 1
+ 969 383
+ 972 336
= 1971 1
+ 200 383
+ 150 336
= 1974 978
refl 1973
law 1976
subst 1975 383 775 864 1977
= 1971 1009
refl 1970
law 1980
subst 1979 969 200 1048 1981
subst 1972 1973 1919 1978 1982
* 1124 1
+ 40 858
= 1984 1985
spec 1060 196 1061
spec 1986 200 1987
subst 1969 1970 1919 1983 1988
refl 1966
law 1990
subst 1968 1961 1919 1989 1991
+ 1 1963
= 1964 1993
refl 1962
law 1995
subst 1994 969 200 1048 1996
subst 1965 1966 1920 1992 1997
* 1125 1
+ 40 1984
= 1999 2000
spec 1060 1121 1061
spec 2001 200 2002
subst 1960 1962 1920 1998 2003
= 1579 1080
= 1578 1
= 1578 1150
refl 1619
law 2008
subst 2007 146 1083 1213 2009
subst 2006 1139 1122 1169 2010
refl 1620
law 2012
subst 2005 1619 1122 2011 2013
subst 1957 1958 1920 2004 2014
refl 1954
law 2016
subst 1956 1620 1920 2015 2017
+ 1 1579
= 1580 2019
= 1577 1
+ 778 384
+ 781 337
= 2023 997
refl 2022
law 2025
subst 2024 384 778 854 2026
= 1577 1415
refl 1618
law 2029
subst 2028 384 778 854 2030
subst 2021 2022 1918 2027 2031
refl 1621
law 2033
subst 2020 1618 1918 2032 2034
subst 1914 1954 1921 2018 2035
subst 1914 1921 955 1953 2036
subst 1914 955 201 1286 2037
mp 1913 1917 2038
mp 1585 1912 2039
mp 1503 1576 2040
mp 155 1497 2041
intro 2042
intro 2043
intro 2044
intro 2045
intro 2046
gen 2047
gen 2048
gen 2049
gen 2050
gen 2051
gen 2052
intro 2053
= 458 126
imp 2055 74
all 2056
imp 2057 74
= 463 156
imp 2059 74
all 2060
imp 2061 74
+ 250 305
+ 156 2063
= 2064 126
spec 2060 2063 164
+ 231 49
+ 175 2067
* 1 92
= 2068 2069
+ 139 5
= 1 139
+ 144 17
= 1 2073
refl 2071
law 2075
subst 2074 2071 107 164 2076
refl 107
law 2078
subst 2072 107 2071 2077 2079
* 2073 5
+ 231 2081
+ 175 2082
* 2073 1
= 2083 2084
= 1 92
+ 107 5
= 1 2087
refl 93
law 2089
subst 2088 93 17 164 2090
refl 17
law 2092
subst 2086 17 93 2091 2093
= 2083 1
+ 250 229
+ 319 2096
+ 49 2097
* 2071 93
* 2073 2087
= 1 2100
= 2100 1
+ 5 139
+ 1 92
* 2103 2104
+ 17 144
+ 5 107
* 2106 2107
= 2108 1
+ 49 250
+ 319 229
+ 2110 2111
* 5 17
+ 2113 231
* 107 144
+ 780 2115
+ 2114 2116
= 2117 1
+ 250 2111
+ 49 2119
+ 231 2116
+ 2113 2121
+ 2113 1
= 2122 2123
+ 780 1
+ 231 2125
+ 231 1
+ 780 2127
= 2126 2128
+ 229 8
+ 5 241
= 2130 2131
all 2132
spec 34 250 164
spec 2133 319 2134
spec 2129 229 2135
refl 2120
law 2137
subst 2124 2119 2097 2136 2138
+ 2114 1
+ 2113 2127
= 2140 2141
+ 1544 5
+ 2143 1
+ 1544 8
= 2144 2145
all 2146
spec 23 49 164
spec 2147 250 2148
spec 2142 2111 2149
subst 2118 2120 2098 2139 2150
* 5 2104
* 139 2104
+ 2152 2153
* 17 2107
* 144 2107
+ 2155 2156
= 2157 1
+ 2110 2153
+ 2114 2156
= 2160 2140
= 2156 1
+ 318 156
+ 551 175
= 2164 1
+ 319 156
+ 780 175
= 2167 2125
refl 2166
law 2169
subst 2168 156 229 261 2170
+ 1 175
= 2164 2172
refl 2163
law 2174
subst 2173 318 319 800 2175
subst 2165 2166 2111 2171 2176
* 144 8
+ 551 257
= 2178 2179
* 176 8
+ 292 1020
= 2181 2182
all 2183
spec 59 139 164
spec 2184 1 2185
spec 2180 92 2186
subst 2162 2163 2111 2177 2187
refl 2159
law 2189
subst 2161 2153 2111 2188 2190
+ 1 2156
= 2157 2192
= 2155 1
+ 44 250
+ 54 231
+ 1 231
= 2196 2197
* 1 17
= 55 2199
spec 51 5 164
spec 2200 1 2201
refl 2195
law 2203
subst 2198 44 49 2202 2204
* 92 8
* 92 1
+ 128 2207
= 2206 2208
all 2209
spec 59 5 164
spec 2210 1 2211
spec 57 92 2212
subst 2194 2195 2110 2205 2213
refl 2154
law 2215
subst 2193 2152 2110 2214 2216
subst 2158 2159 2112 2191 2217
* 2106 1
+ 55 257
= 2219 2220
* 115 1
+ 2207 44
= 2222 2223
all 2224
spec 65 5 164
spec 2225 139 2226
spec 2221 2104 2227
subst 2109 2154 2112 2218 2228
subst 2109 2112 2098 2151 2229
* 2103 93
* 2106 2087
= 2232 2219
+ 1 107
= 108 2234
spec 15 92 164
spec 2235 1 2236
refl 2231
law 2238
subst 2233 93 2104 2237 2239
* 1 2087
= 2100 2241
spec 1453 5 1454
refl 2099
law 2244
subst 2242 2071 2103 2243 2245
subst 2102 2231 2105 2240 2246
subst 2102 2105 2098 2230 2247
subst 2101 2099 2098 2248 2245
+ 319 250
+ 49 2250
+ 229 2251
+ 780 231
+ 2113 2253
+ 2115 2254
= 2255 1
+ 229 2250
+ 49 2257
+ 2115 2253
+ 2113 2259
= 2260 2123
= 2259 1
+ 229 250
+ 319 2263
+ 2115 231
+ 780 2265
= 2266 2125
+ 2115 1
+ 1 2115
= 2268 2269
spec 15 229 164
spec 2270 250 2271
refl 2264
law 2273
subst 2267 2263 2096 2272 2274
+ 2115 2125
+ 780 2268
= 2276 2277
* 139 176
+ 2279 8
+ 2279 1
+ 5 2281
= 2280 2282
all 2283
spec 34 229 164
spec 2284 319 2285
spec 2278 250 2286
subst 2262 2264 2097 2275 2287
refl 2258
law 2289
subst 2261 2257 2097 2288 2290
+ 2115 2123
+ 2113 2268
= 2292 2293
spec 2284 49 2285
spec 2294 2250 2295
subst 2256 2258 2098 2291 2296
* 2071 1
+ 250 2298
+ 229 2299
+ 2115 2082
= 2301 2268
= 2082 1
+ 49 319
+ 250 2304
+ 2113 780
+ 231 2306
= 2307 1
+ 250 319
+ 49 2309
+ 231 780
+ 2113 2311
= 2312 2123
= 2127 2197
spec 15 250 164
spec 2314 319 2315
refl 2310
law 2317
subst 2313 2309 2250 2316 2318
+ 231 2123
= 2320 2141
spec 2133 49 2134
spec 2321 319 2322
subst 2308 2310 2251 2319 2323
= 2082 2127
= 2081 1
* 2103 1
* 2106 5
= 2328 1
+ 44 318
+ 54 551
= 2331 1
+ 49 318
+ 2113 551
= 2334 2123
refl 2333
law 2336
subst 2335 318 319 800 2337
+ 1 551
= 2331 2339
refl 2330
law 2341
subst 2340 44 49 2202 2342
subst 2332 2333 2304 2338 2343
spec 2221 1 2227
subst 2329 2330 2304 2344 2345
= 2081 49
refl 2298
law 2348
subst 2347 2071 2103 2243 2349
subst 2326 2327 2304 2346 2350
refl 2299
law 2352
subst 2325 2298 2304 2351 2353
subst 2303 2305 2251 2324 2354
refl 2300
law 2356
subst 2302 2299 2251 2355 2357
+ 1 2082
= 2083 2359
+ 156 2299
refl 2361
law 2362
subst 2360 156 229 261 2363
subst 2095 2300 2252 2358 2364
subst 2095 2252 2098 2297 2365
subst 2095 2098 2099 2249 2366
subst 2085 93 17 2094 2367
subst 2070 2071 107 2080 2368
mp 2065 2066 2369
intro 2370
mp 2062 164 2371
intro 2372
gen 2373
mp 96 164 2374
intro 2375
dne 2376
mp 2058 164 2377
intro 2378
gen 2379
mp 111 164 2380
intro 2381
dne 2382
intro 2383
intro 2384
gen 2385
gen 2386
gen 2387
gen 2388
mp 138 2054 2389
intro 2390
+ 139 92
+ 2392 1
= 2393 113
imp 2394 74
all 2395
imp 2396 74
+ 144 107
+ 2398 1
= 2399 2392
imp 2400 74
all 2401
imp 2402 74
+ 2392 8
= 2404 113
spec 2401 8 164
+ 2398 18
= 2407 2104
+ 2073 1
= 2407 2409
= 2407 1
+ 92 139
+ 5 2412
+ 1 2413
+ 2071 93
+ 2073 2087
= 1 2416
= 2416 1
+ 2103 2104
+ 2106 2107
= 2420 1
+ 1 2412
+ 5 2422
+ 92 8
+ 5 93
= 2424 2425
all 2426
spec 34 5 164
spec 2427 1 2428
spec 32 2412 2429
+ 139 2104
+ 5 2431
+ 144 2107
+ 17 2433
= 2434 25
= 2433 1
+ 1 2392
+ 5 2398
= 2438 8
spec 1453 92 1454
refl 2437
law 2441
subst 2439 2392 2412 2440 2442
+ 144 8
+ 5 587
= 2444 2445
spec 1106 1 1107
spec 2446 92 2447
subst 2436 2437 2422 2443 2448
refl 2432
law 2450
subst 2435 2431 2422 2449 2451
+ 2106 1
+ 17 587
= 2453 2454
+ 115 1
= 2456 2424
all 2457
spec 23 5 164
spec 2458 139 2459
spec 2455 2104 2460
subst 2421 2432 2423 2452 2461
subst 2421 2423 2414 2430 2462
+ 2103 93
+ 2106 2087
= 2465 2453
refl 2464
law 2467
subst 2466 93 2104 2237 2468
+ 1 2087
= 2416 2470
refl 2415
law 2472
subst 2471 2071 2103 2243 2473
subst 2418 2464 2419 2469 2474
subst 2418 2419 2414 2463 2475
subst 2417 2415 2414 2476 2473
+ 2412 13
+ 107 144
+ 5 17
+ 2479 2480
= 2481 1
+ 1 2103
+ 92 2483
+ 5 2106
+ 107 2485
= 2486 1
+ 92 2103
+ 1 2488
+ 107 2106
+ 5 2490
= 2491 8
+ 107 25
+ 17 108
= 2493 2494
+ 139 8
+ 5 582
= 2496 2497
all 2498
spec 34 92 164
spec 2499 5 2500
spec 2495 139 2501
refl 2489
law 2503
subst 2492 2488 2413 2502 2504
+ 107 8
+ 5 108
= 2506 2507
spec 2499 1 2500
spec 2508 2103 2509
subst 2487 2489 2414 2505 2510
+ 139 13
+ 92 2512
+ 144 2480
+ 107 2514
= 2515 108
= 2514 1
+ 1 2071
+ 5 2073
= 2519 8
refl 2518
law 2521
subst 2520 2071 2103 2243 2522
spec 2446 5 2447
subst 2517 2518 2483 2523 2524
refl 2513
law 2526
subst 2516 2512 2483 2525 2527
+ 2479 1
+ 107 587
= 2529 2530
+ 2071 1
= 2532 2496
all 2533
spec 23 92 164
spec 2534 139 2535
spec 2531 13 2536
subst 2482 2513 2484 2528 2537
subst 2482 2484 2414 2511 2538
+ 2412 8
+ 2479 18
= 2541 2529
+ 1 17
= 25 2543
spec 15 5 164
spec 2544 1 2545
refl 2540
law 2547
subst 2542 8 13 2546 2548
+ 1 18
= 2407 2550
refl 2404
law 2552
subst 2551 2392 2412 2440 2553
subst 2411 2540 2478 2549 2554
subst 2411 2478 2414 2539 2555
subst 2411 2414 2415 2477 2556
subst 2410 93 17 2094 2557
subst 2408 2071 107 2080 2558
mp 2405 2406 2559
intro 2560
mp 2403 164 2561
intro 2562
gen 2563
mp 96 164 2564
intro 2565
dne 2566
mp 2397 164 2567
intro 2568
gen 2569
mp 111 164 2570
intro 2571
dne 2572
intro 2573
intro 2574
gen 2575
gen 2576
gen 2577
gen 2578
mp 125 2391 2579
intro 2580
= 108 17
imp 2582 74
all 2583
imp 2584 74
= 582 92
imp 2586 74
all 2587
imp 2588 74
= 2506 17
spec 2587 8 164
+ 139 18
= 2592 1
= 2592 13
= 1 107
+ 139 17
= 1 2596
refl 2087
law 2598
subst 2597 2087 92 164 2599
refl 92
law 2601
subst 2595 92 2087 2600 2602
+ 1 2107
+ 2087 1
+ 2596 5
= 1 2606
= 2606 1
+ 2107 1
+ 17 139
+ 2610 5
= 2611 1
+ 5 2234
spec 32 107 2429
+ 17 2071
= 2615 25
+ 1 139
= 582 2617
spec 15 107 164
spec 2618 1 2619
refl 2507
law 2621
subst 2616 108 2234 2620 2622
+ 2610 1
+ 17 582
= 2624 2625
spec 2458 107 2459
spec 2626 1 2627
subst 2612 2507 2613 2623 2628
subst 2612 2613 2604 2614 2629
= 2606 13
spec 2618 5 2619
refl 2605
law 2633
subst 2631 2087 2107 2632 2634
subst 2608 2609 2604 2630 2635
subst 2607 2605 2604 2636 2634
+ 107 13
+ 139 2480
= 2639 1
+ 5 2596
= 2641 8
refl 2470
law 2643
subst 2642 2087 2107 2632 2644
all 2446
spec 34 107 164
spec 2646 1 2647
spec 2498 5 2648
subst 2640 2470 2604 2645 2649
= 2592 582
refl 2506
law 2652
subst 2651 8 13 2546 2653
subst 2593 2638 2604 2650 2654
subst 2593 2604 2605 2637 2655
subst 2594 2087 92 2603 2656
subst 2593 93 17 2094 2657
mp 2590 2591 2658
intro 2659
mp 2589 164 2660
intro 2661
gen 2662
mp 96 164 2663
intro 2664
dne 2665
mp 2585 164 2666
intro 2667
gen 2668
mp 96 164 2669
intro 2670
dne 2671
intro 2672
intro 2673
gen 2674
gen 2675
gen 2676
mp 106 2581 2677
intro 2678
+ 5 0
= 2680 1
spec 86 0 164
+ 17 0
= 2683 1
add0 5
law 2685
subst 2684 5 1 164 2686
mp 2681 2682 2687
intro 2688
intro 2689
gen 2690
gen 2691
mp 91 2679 2692
intro 2693
spec 80 1 164
spec 3 1 164
mp 3 2695 2696
intro 2697
gen 2698
mp 83 2694 2699
intro 2700
= 238 1
spec 75 0 164
add0 1
law 2704
mp 2702 2703 2705
intro 2706
gen 2707
mp 78 2701 2708
intro 2709
* 54 1201
* 5 1201
* 17 2712
= 2711 2713
imp 69 2714
all 2715
* 44 0
* 1 0
* 5 2718
= 2717 2719
ind 69
* 54 0
= 2722 1
= 0 1
* 5 0
* 17 0
= 2726 55
= 1 2725
mul0 1
law 2729
refl 2718
law 2731
subst 2728 2718 0 2730 2732
refl 2725
law 2734
subst 2727 0 2718 2733 2735
= 1 2726
mul0 5
law 2738
subst 2737 2725 0 2739 2735
subst 2724 2725 2719 2736 2740
mul0 44
law 2742
subst 2723 0 2719 2741 2743
mp 2720 2721 2744
* 92 17
* 2746 6
= 2747 1
+ 67 54
* 2746 5
+ 2750 2746
= 2751 1
+ 68 54
* 92 54
+ 2754 2746
= 2755 1
+ 44 5
* 17 2757
+ 54 17
* 92 2759
= 2760 2207
* 17 6
= 1 2762
mulS 5 1
law 2764
refl 2712
law 2766
subst 2763 2712 2757 2765 2767
refl 2758
law 2769
subst 2761 2757 2712 2768 2770
= 1 2760
+ 54 1
* 92 2773
+ 2754 2207
= 2774 2775
* 107 8
+ 1543 305
= 2777 2778
all 2779
spec 59 17 164
spec 2780 44 2781
spec 2776 5 2782
subst 2772 2758 2753 2783 2770
subst 2756 2758 2713 2771 2784
+ 1 2746
= 2751 2786
refl 2749
law 2788
subst 2787 67 68 164 2789
subst 2752 2753 2713 2785 2790
mulS 54 1
law 2792
subst 2748 2749 2713 2791 2793
intro 2794
gen 2795
mp 2716 2745 2796
gen 2797
gen 2798
mp 72 2710 2799
intro 2800
+ 92 17
* 2802 5
= 2803 1
* 1 18
* 5 2802
= 2806 1
+ 2199 49
+ 250 2113
= 2809 1
+ 55 49
+ 128 2113
+ 128 1
= 2812 2813
spec 51 1 164
spec 50 5 2815
refl 2811
law 2817
subst 2814 49 44 2816 2818
+ 1 2113
= 2809 2820
spec 50 17 2815
refl 2808
law 2823
subst 2821 2199 55 2822 2824
subst 2810 2811 62 2819 2825
* 5 93
+ 250 44
= 2827 2828
spec 59 1 164
spec 58 17 2830
spec 2829 5 2831
subst 2807 2808 62 2826 2832
* 2802 1
* 1 2802
= 2834 2835
spec 51 18 164
spec 2836 1 2837
subst 2804 2805 62 2833 2838
gen 2839
gen 2840
gen 2841
mp 66 2801 2842
intro 2843
+ 5 1201
* 17 2845
* 17 1201
+ 54 2847
= 2846 2848
imp 57 2849
all 2850
* 5 238
+ 44 2725
= 2852 2853
ind 57
* 17 2680
= 2856 1
= 54 1
+ 44 0
+ 54 0
= 2860 2773
refl 2859
law 2862
subst 2861 0 2725 2740 2863
= 1 2860
add0 44
law 2866
subst 2865 2859 44 2867 2863
subst 2858 2859 2853 2864 2868
= 2856 55
refl 2852
law 2871
subst 2870 238 1 2705 2872
subst 2857 44 2853 2869 2873
mp 2854 2855 2874
+ 17 6
* 92 2876
= 2877 1
* 17 9
s 18
* 92 2880
= 2881 1
+ 53 17
* 92 18
+ 2884 92
= 2885 1
+ 56 17
+ 2746 128
+ 2888 92
= 2889 1
+ 55 17
+ 54 2891
+ 128 92
+ 2746 2893
+ 2746 1
= 2894 2895
* 92 6
= 1 2897
mulS 17 1
law 2899
refl 2847
law 2901
subst 2898 2847 2891 2900 2902
refl 2892
law 2904
subst 2896 2891 2847 2903 2905
+ 2888 1
+ 2746 2813
= 2907 2908
* 107 92
+ 2910 5
+ 2911 1
+ 2910 8
= 2912 2913
all 2914
spec 23 54 164
spec 2915 55 2916
spec 2909 17 2917
subst 2890 2892 2848 2906 2918
= 2885 2104
refl 2883
law 2921
subst 2920 53 56 164 2922
subst 2886 2887 2848 2919 2923
mulS 17 8
law 2925
subst 2882 2883 2848 2924 2926
= 2877 2207
addS 5 1
law 2929
refl 2846
law 2931
subst 2928 2845 9 2930 2932
subst 2878 2879 2848 2927 2933
intro 2934
gen 2935
mp 2851 2875 2936
gen 2937
gen 2938
mp 60 2844 2939
intro 2940
* 1201 5
= 2712 2942
imp 50 2943
all 2944
= 2718 36
ind 50
= 2725 1
* 0 5
= 1 2949
spec 37 1 164
refl 36
law 2952
subst 2950 36 0 2951 2953
subst 2948 0 36 2954 2730
mp 2946 2947 2955
= 2762 1
= 2759 1
+ 49 5
* 6 17
= 1 2960
spec 47 1 164
spec 46 5 2962
refl 2942
law 2964
subst 2961 2942 2959 2963 2965
= 2759 2543
refl 2757
law 2968
subst 2967 44 49 164 2969
subst 2958 2959 2942 2966 2970
subst 2957 2757 2942 2971 2765
intro 2972
gen 2973
mp 2945 2956 2974
gen 2975
mp 52 2941 2976
intro 2977
* 6 1201
+ 2712 1201
= 2979 2980
imp 46 2981
all 2982
* 1201 0
+ 2718 0
= 2984 2985
ind 46
* 6 0
= 2988 1
+ 2725 0
= 1 2990
add0 2718
law 2992
refl 2985
law 2994
subst 2991 2985 2718 2993 2995
subst 2724 2718 2985 2996 2733
mul0 1201
law 2998
subst 2989 0 2985 2997 2999
mp 2986 2987 3000
s 17
* 3002 6
= 3003 1
+ 43 6
* 3002 5
+ 3006 3002
= 3007 1
+ 45 6
+ 54 5
+ 3010 3002
= 3011 1
+ 45 5
s 3013
+ 3010 17
s 3015
= 3016 1
+ 2757 1
s 3018
+ 2759 5
s 3020
= 3021 1
+ 2757 1201
+ 2759 6
+ 1 6
= 3024 3025
refl 3023
law 3027
subst 3026 2757 2712 2768 3028
= 1 3024
addS 2757 1
law 3031
subst 3030 3023 3019 3032 3028
subst 3022 3023 2980 3029 3033
= 3016 1201
+ 3010 1
+ 2773 5
= 3036 3037
+ 2746 5
+ 3039 1
+ 2895 5
= 3040 3041
all 3042
spec 29 44 164
spec 3043 1 3044
spec 3038 5 3045
refl 3014
law 3047
subst 3035 3013 3018 3046 3048
subst 3017 3019 2980 3034 3049
addS 45 5
law 3051
subst 3012 3014 2980 3050 3052
+ 1 3002
= 3007 3054
refl 3005
law 3056
subst 3055 43 45 164 3057
subst 3008 3009 2980 3053 3058
mulS 6 1
law 3060
subst 3004 3005 2980 3059 3061
intro 3062
gen 3063
mp 2983 3001 3064
gen 3065
mp 48 2978 3066
intro 3067
* 39 1201
= 3069 1201
imp 41 3070
all 3071
* 39 0
= 3073 0
ind 41
mul0 39
law 3076
mp 3074 3075 3077
* 39 6
= 3079 1
+ 40 39
* 39 5
+ 3082 39
= 3083 1
+ 40 0
s 3085
+ 3082 0
s 3087
= 3088 1
s 40
s 3082
= 3091 1201
refl 3090
law 3093
subst 3092 40 1 164 3094
= 3088 1201
add0 40
law 3097
refl 3086
law 3099
subst 3096 3085 40 3098 3100
subst 3089 3090 1201 3095 3101
addS 40 0
law 3103
subst 3084 3086 1201 3102 3104
mulS 39 1
law 3106
subst 3080 3081 1201 3105 3107
intro 3108
gen 3109
mp 3072 3078 3110
mp 42 3068 3111
intro 3112
* 0 1201
= 3114 0
imp 37 3115
all 3116
* 0 0
= 3118 0
ind 37
mul0 0
law 3121
mp 3119 3120 3122
* 0 6
= 3124 1
+ 36 0
+ 2949 0
= 3127 1
add0 36
law 3129
subst 3128 36 0 164 3130
mulS 0 1
law 3132
subst 3125 3126 0 3131 3133
intro 3134
gen 3135
mp 3117 3123 3136
mp 38 3113 3137
intro 3138
+ 92 18
= 3140 1
+ 2802 5
= 3142 1
+ 2480 1
+ 17 92
+ 3145 1
+ 17 93
= 3146 3147
spec 2458 17 2459
spec 3148 1 3149
= 3142 13
= 93 2104
spec 15 17 164
spec 3152 5 3153
refl 19
law 3155
subst 3151 18 2480 3154 3156
subst 3143 3144 31 3150 3157
= 1 3142
+ 2802 1
+ 92 25
= 3160 3161
= 2605 2506
all 3163
spec 23 17 164
spec 3164 5 3165
spec 3162 1 3166
subst 3159 19 20 3167 3156
subst 3141 19 31 3158 3168
gen 3169
gen 3170
gen 3171
mp 35 3139 3172
intro 3173
+ 17 13
+ 115 17
= 1 3176
spec 3164 1 3165
spec 2457 5 3178
refl 26
law 3180
subst 3177 26 3175 3179 3181
= 3140 93
refl 20
law 3184
subst 3183 8 13 2546 3185
subst 3141 3175 26 3182 3186
subst 3143 20 26 3187 3167
gen 3188
gen 3189
gen 3190
mp 30 3174 3191
intro 3192
+ 18 1201
+ 17 2845
= 3194 3195
imp 21 3196
all 3197
+ 8 0
+ 5 238
= 3199 3200
ind 21
+ 18 0
= 3203 1
= 18 25
= 1 2680
refl 238
law 3207
subst 3206 238 1 2705 3208
refl 8
law 3210
subst 3205 1 238 3209 3211
add0 8
law 3213
subst 3204 8 3200 3212 3214
mp 3201 3202 3215
+ 2802 6
= 3217 1
s 19
s 3142
= 3220 1
s 20
s 3140
= 3223 1
+ 17 9
+ 92 2880
= 3226 93
= 1 2876
refl 2845
law 3229
subst 3228 2845 9 2930 3230
refl 3225
law 3232
subst 3227 9 2845 3231 3233
= 1 3226
addS 17 8
law 3236
subst 3235 3225 3222 3237 3233
subst 3224 3225 3195 3234 3238
= 3220 1201
refl 3219
law 3241
subst 3240 19 20 164 3242
subst 3221 3222 3195 3239 3243
addS 18 1
law 3245
subst 3218 3219 3195 3244 3246
intro 3247
gen 3248
mp 3198 3216 3249
gen 3250
gen 3251
mp 24 3193 3252
intro 3253
+ 1201 5
= 2845 3255
imp 14 3256
all 3257
= 238 2
ind 14
+ 0 5
= 1 3261
refl 2
law 3263
subst 3262 2 1 2696 3264
subst 2681 1 2 3265 2705
mp 3259 3260 3266
= 2876 1
= 2880 1
s 13
+ 6 17
= 1 3271
spec 11 1 164
spec 10 5 3273
refl 3255
law 3275
subst 3272 3255 3270 3274 3276
= 2880 1201
refl 9
law 3279
subst 3278 8 13 164 3280
subst 3269 3270 3255 3277 3281
subst 3268 9 3255 3282 2930
intro 3283
gen 3284
mp 3258 3267 3285
gen 3286
mp 16 3254 3287
intro 3288
+ 6 1201
s 2845
= 3290 3291
imp 10 3292
all 3293
+ 1201 0
s 238
= 3295 3296
ind 10
+ 6 0
= 3299 1
= 6 1201
refl 1201
law 3302
subst 3301 1 238 3209 3303
add0 1201
law 3305
subst 3300 1201 3296 3304 3306
mp 3297 3298 3307
+ 3002 6
= 3309 1
s 7
+ 3002 5
s 3312
= 3313 1
s 9
s 2880
= 3316 1201
refl 3315
law 3318
subst 3317 9 2845 3231 3319
= 3313 1201
refl 3311
law 3322
subst 3321 7 9 164 3323
subst 3314 3315 3291 3320 3324
addS 6 1
law 3326
subst 3310 3311 3291 3325 3327
intro 3328
gen 3329
mp 3294 3308 3330
gen 3331
mp 12 3289 3332
intro 3333
+ 0 1201
= 3335 1201
imp 3 3336
all 3337
+ 0 0
= 3339 0
ind 3
add0 0
law 3342
mp 3340 3341 3343
+ 0 6
= 3345 1
s 2
s 3261
= 3348 1201
refl 3347
law 3350
subst 3349 2 1 164 3351
addS 0 1
law 3353
subst 3346 3347 1201 3352 3354
intro 3355
gen 3356
mp 3338 3344 3357
mp 4 3334 3358"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((n2 + n6) = n5) → False)) → False) → (((∀ n6 : Nat, (((n4 + n6) = n5) → False)) → False) → (((∀ n6 : Nat, (((n1 + n6) = (n0 * n2)) → False)) → False) → (((∀ n6 : Nat, (((n3 + n6) = (n0 * n4)) → False)) → False) → ((((∀ n6 : Nat, (((((n1 * n3) + (n0 * (n2 * n4))) + n6) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n5 * n5))) → False)) → False) → (((∀ n6 : Nat, (((((n1 * n4) + (n3 * n2)) + n6) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n5 * n5))) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, ((n2 + n6) = n5)) → ((∃ n6 : Nat, ((n4 + n6) = n5)) → ((∃ n6 : Nat, ((n1 + n6) = (n0 * n2))) → ((∃ n6 : Nat, ((n3 + n6) = (n0 * n4))) → ((∃ n6 : Nat, ((((n1 * n3) + (n0 * (n2 * n4))) + n6) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n5 * n5)))) ∧ (∃ n6 : Nat, ((((n1 * n4) + (n3 * n2)) + n6) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n5 * n5))))))))))))))) :=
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
