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
v n2
* 0 1
v n0
+ 2 3
v n3
= 4 5
* 0 5
v n1
+ 7 8
v n5
* 10 1
= 9 11
* 5 5
* 1 1
* 10 14
= 13 15
* 8 8
* 3 3
* 10 18
= 17 19
imp 16 20
imp 12 21
imp 6 22
all 23
all 24
all 25
all 26
all 27
all 28"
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
* 6 1
* 5 1
+ 46 1
= 45 47
all 48
all 49
* 1 5
= 46 51
all 52
all 53
* 17 8
* 17 5
* 17 1
+ 56 57
= 55 58
all 59
all 60
all 61
* 18 1
+ 57 46
= 63 64
all 65
all 66
all 67
* 56 1
* 17 46
= 69 70
all 71
all 72
all 73
v n5
+ 75 17
v n4
v n3
+ 77 78
= 76 79
+ 78 1
= 81 18
+ 75 1
+ 77 5
= 83 84
imp 82 85
imp 80 86
all 87
all 88
all 89
all 90
all 91
all 92
v n7
+ 94 77
v n6
+ 96 75
= 95 97
+ 94 78
+ 77 1
+ 99 100
+ 96 17
+ 75 5
+ 102 103
= 101 104
imp 82 105
imp 98 106
all 107
all 108
all 109
all 110
all 111
all 112
all 113
all 114
* 75 5
* 77 1
+ 116 117
* 78 1
+ 56 119
+ 118 120
* 77 5
* 75 1
+ 122 123
* 78 5
+ 125 57
+ 124 126
= 121 127
imp 80 128
all 129
all 130
all 131
all 132
all 133
all 134
* 94 78
* 96 17
+ 136 137
+ 138 124
* 96 78
* 94 17
+ 140 141
+ 142 118
= 139 143
imp 82 144
imp 98 145
all 146
all 147
all 148
all 149
all 150
all 151
all 152
all 153
+ 5 17
+ 1 78
= 155 156
imp 82 157
all 158
all 159
all 160
all 161
= 18 81
imp 82 163
all 164
all 165
all 166
all 167
* 17 17
= 169 1
* 5 5
* 0 0
+ 171 172
* 1 1
+ 174 172
* 0 175
* 1 0
+ 42 177
* 75 178
+ 176 179
+ 173 180
+ 181 0
* 75 174
+ 169 172
* 0 173
* 0 5
* 5 0
+ 186 187
* 96 188
+ 185 189
+ 184 190
+ 191 0
= 192 1
* 75 175
* 0 178
+ 194 195
+ 188 196
+ 197 0
* 0 17
* 17 0
+ 199 200
* 96 173
* 0 188
+ 202 203
+ 201 204
+ 205 0
= 206 1
* 1 75
* 1 208
* 96 171
= 1 210
= 210 1
* 1 123
* 96 5
* 5 214
= 215 46
* 96 1
* 1 96
= 217 218
hyp
spec 53 75 220
spec 219 1 221
refl 213
law 223
subst 216 123 208 222 224
* 208 1
* 5 96
* 227 1
* 5 217
= 228 229
spec 73 1 220
spec 72 75 231
spec 230 1 232
* 123 1
* 214 5
= 235 51
refl 234
law 237
subst 236 123 208 222 238
= 1 235
* 214 1
* 96 46
= 241 242
* 94 5
* 244 1
* 94 46
= 245 246
all 247
spec 73 75 220
spec 248 1 249
spec 243 1 250
subst 240 234 183 251 238
subst 212 234 226 239 252
subst 212 226 213 233 253
subst 212 213 209 225 254
refl 183
law 256
subst 211 183 209 255 257
+ 209 0
add0 209
law 260
+ 1 0
= 206 262
= 205 1
+ 0 209
spec 3 209 220
+ 0 196
+ 0 204
= 268 2
= 204 1
+ 209 195
* 5 227
+ 272 203
+ 272 1
= 273 274
= 203 1
mul0 0
law 277
= 203 42
= 188 1
+ 0 0
add0 0
law 282
+ 0 177
+ 0 187
= 285 2
mul0 1
law 287
refl 284
law 289
subst 286 177 0 288 290
+ 1 187
= 188 292
spec 43 1 220
refl 178
law 295
subst 293 42 0 294 296
subst 280 284 281 291 297
subst 280 281 0 283 298
refl 195
law 300
subst 279 178 0 299 301
subst 276 172 0 278 302
refl 271
law 304
subst 275 195 0 303 305
+ 1 203
= 204 307
= 202 1
= 202 217
= 173 1
+ 174 0
add0 174
law 313
+ 171 1
= 173 315
refl 175
law 317
subst 316 172 0 278 318
subst 311 312 174 314 319
refl 194
law 321
subst 310 175 174 320 322
subst 309 183 209 255 323
refl 196
law 325
subst 308 194 209 324 326
subst 270 271 259 306 327
subst 270 259 209 261 328
refl 267
law 330
subst 269 196 209 329 331
+ 1 204
= 205 333
= 201 1
+ 0 200
= 336 2
mul0 5
law 338
refl 285
law 340
subst 337 187 0 339 341
+ 1 200
= 201 343
spec 43 5 220
refl 188
law 346
subst 344 186 0 345 347
subst 335 285 281 342 348
subst 335 281 0 283 349
refl 197
law 351
subst 334 188 0 350 352
subst 264 267 265 332 353
subst 264 265 209 266 354
refl 198
law 356
subst 263 197 209 355 357
subst 207 259 209 261 358
subst 207 209 183 258 359
* 75 17
+ 361 172
* 0 78
* 77 0
+ 363 364
+ 362 365
* 366 366
* 75 0
+ 199 368
* 77 78
+ 370 172
+ 369 371
* 372 372
+ 367 373
+ 199 364
+ 78 375
* 376 376
* 77 17
+ 378 172
+ 0 379
* 380 380
+ 377 381
* 0 382
* 380 376
* 376 380
+ 384 385
* 75 386
+ 383 387
+ 374 388
+ 389 0
* 372 366
* 366 372
+ 391 392
* 75 382
* 0 386
+ 394 395
+ 393 396
+ 397 0
= 390 398
+ 181 397
+ 197 389
= 400 401
* 96 0
+ 363 403
* 75 77
+ 405 172
+ 404 406
+ 140 172
* 0 77
+ 409 368
+ 408 410
* 407 411
* 411 407
+ 412 413
+ 363 368
+ 77 415
* 416 416
* 75 78
+ 418 172
+ 0 419
* 420 420
+ 417 421
* 96 422
* 420 416
* 416 420
+ 424 425
* 0 426
+ 423 427
+ 414 428
+ 191 429
* 411 411
* 407 407
+ 431 432
* 0 422
* 96 426
+ 434 435
+ 433 436
+ 205 437
= 430 438
+ 437 1
+ 429 0
= 440 441
+ 191 1
= 443 206
imp 442 444
imp 439 445
* 78 78
+ 447 172
* 0 184
* 94 201
+ 449 450
+ 448 451
* 94 0
+ 409 453
* 96 75
+ 455 172
+ 454 456
* 94 77
+ 458 172
* 0 75
+ 460 403
+ 459 461
* 457 462
* 462 457
+ 463 464
+ 409 403
+ 75 466
* 467 467
* 96 77
+ 469 172
+ 0 470
* 471 471
+ 468 472
* 94 473
* 471 467
* 467 471
+ 475 476
* 0 477
+ 474 478
+ 465 479
+ 452 480
* 78 0
+ 363 482
* 94 184
* 0 201
+ 484 485
+ 483 486
* 462 462
* 457 457
+ 488 489
* 0 473
* 94 477
+ 491 492
+ 490 493
+ 487 494
= 481 495
+ 494 1
+ 480 5
= 497 498
+ 452 1
+ 487 5
= 500 501
imp 499 502
imp 496 503
all 504
* 77 77
+ 506 172
* 0 448
v n8
* 509 483
+ 508 510
+ 507 511
+ 512 17
+ 409 364
* 509 448
* 0 483
+ 515 516
+ 514 517
* 509 75
+ 519 172
* 0 96
+ 521 453
+ 520 522
* 523 523
* 509 0
+ 460 525
* 94 96
+ 527 172
+ 526 528
* 529 529
+ 524 530
+ 460 453
+ 96 532
* 533 533
* 94 75
+ 535 172
+ 0 536
* 537 537
+ 534 538
* 0 539
* 537 533
* 533 537
+ 541 542
* 509 543
+ 540 544
+ 531 545
+ 518 546
= 513 547
+ 546 1
= 549 18
+ 512 1
+ 518 5
= 551 552
imp 550 553
imp 548 554
all 555
all 556
* 75 75
+ 558 172
* 0 507
v n9
* 561 514
+ 560 562
+ 559 563
+ 564 17
+ 460 368
* 561 507
* 0 514
+ 567 568
+ 566 569
+ 570 78
= 565 571
+ 564 1
+ 570 5
= 573 574
imp 82 575
imp 572 576
all 577
all 578
all 579
* 96 96
+ 581 172
* 0 559
v n10
* 584 566
+ 583 585
+ 582 586
+ 587 17
= 588 79
+ 587 1
= 590 84
imp 82 591
imp 589 592
all 593
all 594
all 595
all 596
spec 92 181 220
spec 597 197 598
spec 580 389 599
spec 557 397 600
spec 505 0 601
spec 446 0 602
+ 180 396
+ 196 388
= 604 605
+ 173 393
+ 188 374
= 607 608
+ 184 414
+ 201 433
= 610 611
+ 190 1
+ 204 436
= 613 614
+ 414 1
+ 191 616
= 617 438
imp 615 618
imp 612 619
+ 448 465
+ 483 490
= 621 622
+ 451 1
+ 486 5
= 624 625
+ 465 1
+ 452 627
+ 490 5
+ 487 629
= 628 630
imp 626 631
imp 623 632
all 633
* 529 523
* 523 529
+ 635 636
+ 507 637
+ 514 531
= 638 639
+ 511 1
= 641 18
+ 637 1
+ 512 643
+ 514 17
+ 531 5
+ 645 646
= 644 647
imp 642 648
imp 640 649
all 650
all 651
* 561 0
+ 521 653
* 509 94
+ 655 172
+ 654 656
* 561 96
+ 658 172
* 0 94
+ 660 525
+ 659 661
* 657 662
* 662 657
+ 663 664
+ 559 665
* 662 662
* 657 657
+ 667 668
+ 566 669
= 666 670
+ 559 78
+ 665 1
+ 672 673
+ 566 17
+ 669 5
+ 675 676
= 674 677
imp 82 678
imp 671 679
all 680
all 681
all 682
+ 582 77
+ 521 403
* 584 94
+ 686 172
* 0 509
+ 688 653
+ 687 689
* 690 690
* 584 0
+ 660 692
* 561 509
+ 694 172
+ 693 695
* 696 696
+ 691 697
+ 685 698
= 684 699
+ 582 78
+ 701 100
+ 685 17
+ 698 5
+ 703 704
= 702 705
imp 82 706
imp 700 707
all 708
all 709
all 710
all 711
* 94 94
+ 713 172
+ 714 77
+ 660 453
+ 716 75
= 715 717
+ 714 78
+ 719 100
+ 716 17
+ 721 103
= 720 722
imp 82 723
imp 718 724
all 725
all 726
all 727
all 728
all 729
* 509 509
+ 731 172
+ 732 77
= 733 97
+ 732 78
+ 735 100
= 736 104
imp 82 737
imp 734 738
all 739
all 740
all 741
all 742
all 743
all 744
spec 114 173 220
spec 745 188 746
spec 730 374 747
spec 712 393 748
spec 683 180 749
spec 652 196 750
spec 634 388 751
spec 620 396 752
+ 5 372
+ 0 366
= 754 755
+ 17 407
+ 0 411
= 757 758
= 25 758
* 411 1
+ 412 761
+ 184 762
* 407 1
+ 431 764
+ 201 765
= 763 766
imp 760 767
imp 759 768
+ 78 457
+ 0 462
= 770 771
+ 0 5
= 81 773
* 457 5
* 462 1
+ 775 776
+ 448 777
* 462 5
* 457 1
+ 779 780
+ 483 781
= 778 782
imp 774 783
imp 772 784
all 785
+ 77 529
+ 0 523
= 787 788
= 100 18
+ 506 199
* 529 5
* 523 1
+ 792 793
+ 791 794
+ 409 378
* 523 5
* 529 1
+ 797 798
+ 796 799
= 795 800
imp 790 801
imp 789 802
all 803
all 804
+ 75 657
+ 0 662
= 806 807
+ 418 199
* 657 5
* 662 1
+ 810 811
+ 809 812
+ 363 361
* 662 5
* 657 1
+ 815 816
+ 814 817
= 813 818
imp 82 819
imp 808 820
all 821
all 822
all 823
+ 96 77
+ 0 690
= 825 826
+ 140 199
* 690 1
+ 122 829
+ 828 830
+ 363 137
* 690 5
+ 833 117
+ 832 834
= 831 835
imp 82 836
imp 827 837
all 838
all 839
all 840
all 841
+ 0 75
= 95 843
+ 136 199
+ 845 124
+ 363 141
+ 847 118
= 846 848
imp 82 849
imp 844 850
all 851
all 852
all 853
all 854
all 855
+ 509 77
= 857 97
* 509 78
+ 859 137
+ 860 124
* 509 17
+ 140 862
+ 863 118
= 861 864
imp 82 865
imp 858 866
all 867
all 868
all 869
all 870
all 871
all 872
spec 153 5 220
spec 873 0 874
spec 856 366 875
spec 842 372 876
spec 824 5 877
spec 805 0 878
spec 786 366 879
spec 769 372 880
+ 366 0
+ 372 5
= 882 883
+ 411 1
+ 407 17
= 885 886
+ 1 411
= 757 888
imp 887 889
+ 462 1
+ 457 5
= 891 892
+ 5 457
+ 1 462
= 894 895
imp 893 896
all 897
+ 523 1
= 899 18
+ 1 523
= 155 901
imp 900 902
all 903
all 904
spec 161 366 220
spec 905 372 906
spec 898 5 907
spec 890 0 908
+ 411 0
= 910 1
= 140 1
+ 370 5
+ 405 17
= 914 1
* 78 77
+ 5 916
= 1 886
= 886 1
+ 916 5
* 77 75
+ 921 1
+ 1 921
= 922 923
spec 15 916 220
spec 924 5 925
+ 1 17
= 886 927
= 407 1
+ 0 916
spec 3 916 220
+ 0 371
+ 0 406
= 933 2
= 406 1
+ 916 0
add0 916
law 937
+ 916 172
+ 921 172
= 940 922
refl 939
law 942
subst 941 172 0 278 943
+ 1 172
= 406 945
= 123 208
spec 53 77 220
spec 947 78 948
refl 371
law 950
subst 946 370 916 949 951
subst 935 939 936 944 952
subst 935 936 916 938 953
refl 932
law 955
subst 934 371 916 954 956
+ 1 406
= 407 958
= 404 1
+ 0 368
+ 0 403
= 962 2
mul0 75
law 964
refl 961
law 966
subst 963 368 0 965 967
+ 1 403
= 404 969
spec 43 17 220
refl 369
law 972
subst 970 199 0 971 973
subst 960 961 281 968 974
subst 960 281 0 283 975
refl 372
law 977
subst 959 369 0 976 978
subst 929 932 930 957 979
subst 929 930 916 931 980
refl 883
law 982
subst 928 372 916 981 983
subst 919 920 917 926 984
subst 918 883 917 985 983
= 914 927
refl 913
law 988
subst 987 370 916 949 989
subst 915 920 917 926 990
subst 915 917 883 986 991
= 1 914
subst 993 913 361 220 989
subst 912 913 883 992 994
* 17 75
= 1 140
spec 219 17 221
refl 361
law 999
subst 997 361 996 998 1000
+ 996 0
add0 996
law 1003
= 910 262
= 411 1
+ 996 365
* 78 96
+ 1008 410
+ 1008 1
= 1009 1010
= 410 1
+ 0 364
= 961 2
mul0 77
law 1015
refl 1013
law 1017
subst 1014 364 0 1016 1018
+ 1 368
= 410 1020
spec 43 78 220
refl 365
law 1023
subst 1021 363 0 1022 1024
subst 1012 1013 281 1019 1025
subst 1012 281 0 283 1026
refl 1007
law 1028
subst 1011 365 0 1027 1029
+ 1 410
= 411 1031
= 408 1
+ 996 172
+ 1008 172
= 1035 1010
refl 1034
law 1037
subst 1036 172 0 278 1038
= 408 945
refl 362
law 1041
subst 1040 361 996 998 1042
subst 1033 1034 1002 1039 1043
subst 1033 1002 996 1004 1044
refl 366
law 1046
subst 1032 362 996 1045 1047
subst 1006 1007 1002 1030 1048
subst 1006 1002 996 1004 1049
refl 882
law 1051
subst 1005 366 996 1050 1052
subst 911 1002 996 1004 1053
subst 911 996 361 1001 1054
subst 911 361 883 995 1055
mp 884 909 1056
mp 756 881 1057
mp 756 1058 1057
mp 609 753 1059
= 605 604
+ 204 1
+ 190 428
= 1062 1063
= 1063 1062
imp 1064 1065
+ 486 1
+ 451 5
= 1067 1068
= 1068 1067
imp 1069 1070
all 1071
+ 517 1
= 1073 18
= 18 1073
imp 1074 1075
all 1076
all 1077
spec 167 196 220
spec 1078 180 1079
spec 1072 396 1080
spec 1066 388 1081
+ 175 386
+ 178 382
= 1083 1084
+ 75 0
= 1086 843
+ 96 0
+ 0 96
= 1088 1089
+ 173 1
+ 188 422
= 1091 1092
+ 434 217
+ 204 1094
+ 423 42
+ 190 1096
= 1095 1097
imp 1093 1098
imp 1090 1099
+ 94 0
+ 0 94
= 1101 1102
+ 184 1
+ 201 5
= 1104 1105
* 94 1
+ 186 1107
+ 486 1108
+ 244 42
+ 451 1110
= 1109 1111
imp 1106 1112
imp 1103 1113
all 1114
+ 509 0
+ 0 509
= 1116 1117
+ 448 1
= 1119 18
+ 515 199
* 509 1
+ 186 1122
+ 1121 1123
+ 508 862
* 509 5
+ 1126 42
+ 1125 1127
= 1124 1128
imp 1120 1129
imp 1118 1130
all 1131
all 1132
+ 561 0
+ 0 561
= 1134 1135
* 561 78
+ 1137 199
* 561 1
+ 186 1139
+ 1138 1140
* 561 17
+ 363 1142
* 561 5
+ 1144 42
+ 1143 1145
= 1141 1146
imp 82 1147
imp 1136 1148
all 1149
all 1150
all 1151
+ 584 77
+ 0 584
= 1153 1154
* 584 78
+ 1156 199
* 584 1
+ 122 1158
+ 1157 1159
* 584 17
+ 363 1161
* 584 5
+ 1163 117
+ 1162 1164
= 1160 1165
imp 82 1166
imp 1155 1167
all 1168
all 1169
all 1170
all 1171
v n11
+ 1173 77
= 1174 843
* 1173 78
+ 1176 199
+ 1177 124
* 1173 17
+ 363 1179
+ 1180 118
= 1178 1181
imp 82 1182
imp 1175 1183
all 1184
all 1185
all 1186
all 1187
all 1188
v n12
+ 1190 77
= 1191 97
* 1190 78
+ 1193 137
+ 1194 124
* 1190 17
+ 140 1196
+ 1197 118
= 1195 1198
imp 82 1199
imp 1192 1200
all 1201
all 1202
all 1203
all 1204
all 1205
all 1206
spec 153 75 220
spec 1207 0 1208
spec 1189 75 1209
spec 1172 0 1210
spec 1152 175 1211
spec 1133 178 1212
spec 1115 382 1213
spec 1100 386 1214
= 1088 1
= 1 1089
spec 3 75 220
refl 843
law 1219
subst 1217 843 75 1218 1220
add0 75
law 1222
subst 1216 75 843 1221 1223
mp 1087 1215 1224
+ 1 380
+ 0 376
= 1226 1227
+ 5 420
+ 0 416
= 1229 1230
= 8 1230
* 416 1
+ 424 1233
+ 173 1234
* 420 1
+ 417 1236
+ 188 1237
= 1235 1238
imp 1232 1239
imp 1231 1240
+ 17 471
+ 0 467
= 1242 1243
= 25 773
* 471 5
* 467 1
+ 1246 1247
+ 184 1248
* 467 5
* 471 1
+ 1250 1251
+ 201 1252
= 1249 1253
imp 1245 1254
imp 1244 1255
all 1256
+ 78 537
+ 0 533
= 1258 1259
+ 447 199
* 537 5
* 533 1
+ 1262 1263
+ 1261 1264
* 78 17
+ 363 1266
* 533 5
* 537 1
+ 1268 1269
+ 1267 1270
= 1265 1271
imp 82 1272
imp 1260 1273
all 1274
all 1275
* 509 96
+ 1277 172
+ 0 1278
+ 77 1279
+ 521 525
+ 94 1281
+ 0 1282
= 1280 1283
+ 370 199
* 1279 5
* 1282 1
+ 1286 1287
+ 1285 1288
+ 363 378
* 1282 5
* 1279 1
+ 1291 1292
+ 1290 1293
= 1289 1294
imp 82 1295
imp 1284 1296
all 1297
all 1298
all 1299
+ 75 77
+ 660 653
+ 509 1302
+ 0 1303
= 1301 1304
* 1303 1
+ 122 1306
+ 809 1307
* 1303 5
+ 1309 117
+ 814 1310
= 1308 1311
imp 82 1312
imp 1305 1313
all 1314
all 1315
all 1316
all 1317
= 825 843
+ 828 124
+ 832 118
= 1320 1321
imp 82 1322
imp 1319 1323
all 1324
all 1325
all 1326
all 1327
all 1328
spec 153 1 220
spec 152 0 1330
spec 1329 376 1331
spec 1318 380 1332
spec 1300 1 1333
spec 1276 0 1334
spec 1257 376 1335
spec 1241 380 1336
+ 376 0
+ 380 1
= 1338 1339
+ 416 1
+ 420 5
= 1341 1342
+ 1 416
= 1229 1344
imp 1343 1345
+ 467 1
+ 471 5
= 1347 1348
+ 5 471
+ 1 467
= 1350 1351
imp 1349 1352
all 1353
+ 533 1
= 1355 18
+ 1 533
= 155 1357
imp 1356 1358
all 1359
all 1360
spec 161 376 220
spec 1361 380 1362
spec 1354 1 1363
spec 1346 0 1364
+ 416 0
= 1366 1
= 77 1
+ 378 1
+ 418 5
= 1370 1
* 17 77
+ 1 1372
= 1 1342
= 1342 1
+ 1372 1
* 78 75
+ 1377 1
+ 1 1377
= 1378 1379
spec 15 1372 220
spec 1380 1 1381
= 1342 13
= 420 1
+ 0 1372
spec 3 1372 220
= 420 2
= 419 1
+ 1372 0
add0 1372
law 1390
+ 1372 172
+ 1377 172
= 1393 1378
refl 1392
law 1395
subst 1394 172 0 278 1396
= 419 945
spec 947 17 948
refl 379
law 1400
subst 1398 378 1372 1399 1401
subst 1388 1392 1389 1397 1402
subst 1388 1389 1372 1391 1403
refl 380
law 1405
subst 1387 379 1372 1404 1406
subst 1384 1385 1372 1386 1407
refl 1339
law 1409
subst 1383 380 1372 1408 1410
subst 1375 1376 1373 1382 1411
subst 1374 1339 1373 1412 1410
= 1370 13
refl 1369
law 1415
subst 1414 378 1372 1399 1416
subst 1371 1376 1373 1382 1417
subst 1371 1373 1339 1413 1418
= 1 1370
subst 1420 1369 78 220 1416
subst 1368 1369 1339 1419 1421
+ 78 0
add0 78
law 1424
= 1366 262
= 416 1
= 416 100
= 415 1
= 415 1020
refl 375
law 1431
subst 1430 199 0 971 1432
subst 1429 1013 281 1019 1433
subst 1429 281 0 283 1434
refl 376
law 1436
subst 1428 375 0 1435 1437
subst 1427 1423 78 1425 1438
refl 1338
law 1440
subst 1426 376 78 1439 1441
subst 1367 1423 78 1425 1442
subst 1367 78 1339 1422 1443
mp 1340 1365 1444
mp 1228 1337 1445
mp 1228 1446 1445
mp 1085 1225 1447
mp 1061 1082 1448
mp 606 1060 1449
mp 402 603 1450
+ 507 0
* 75 201
+ 449 1453
+ 448 1454
* 1452 1455
+ 514 75
* 75 184
+ 1458 485
+ 483 1459
* 1457 1460
+ 1456 1461
+ 1462 0
* 1457 1455
* 1452 1460
+ 1464 1465
+ 1466 0
= 1463 1467
+ 389 1466
+ 397 1462
= 1469 1470
+ 566 96
* 96 483
+ 508 1473
+ 507 1474
* 1472 1475
+ 559 0
* 96 448
+ 1478 516
+ 514 1479
* 1477 1480
+ 1476 1481
+ 437 1482
* 1477 1475
* 1472 1480
+ 1484 1485
+ 429 1486
= 1483 1487
+ 1486 1
+ 1482 0
= 1489 1490
imp 1491 442
imp 1488 1492
+ 685 94
* 94 514
+ 560 1495
+ 559 1496
* 1494 1497
+ 582 0
* 94 507
+ 1500 568
+ 566 1501
* 1499 1502
+ 1498 1503
+ 494 1504
* 1499 1497
* 1494 1502
+ 1506 1507
+ 480 1508
= 1505 1509
+ 1508 1
+ 1504 5
= 1511 1512
imp 1513 499
imp 1510 1514
all 1515
+ 546 17
* 509 539
* 0 543
+ 1518 1519
+ 637 1520
+ 714 0
* 509 566
+ 583 1523
+ 582 1524
* 1522 1525
+ 716 509
* 509 559
* 0 566
+ 1528 1529
+ 685 1530
* 1527 1531
+ 1526 1532
+ 1521 1533
= 1517 1534
+ 1533 1
= 1536 18
+ 1521 5
= 549 1538
imp 1537 1539
imp 1535 1540
all 1541
all 1542
* 1282 1282
* 1279 1279
+ 1544 1545
* 0 1546
* 1279 1282
* 1282 1279
+ 1548 1549
* 561 1550
+ 1547 1551
+ 669 1552
+ 1553 17
* 561 1546
* 0 1550
+ 1555 1556
+ 665 1557
+ 1558 78
= 1554 1559
+ 1553 1
+ 1558 5
= 1561 1562
imp 82 1563
imp 1560 1564
all 1565
all 1566
all 1567
* 1303 1303
* 561 94
+ 1570 172
+ 0 1571
* 1572 1572
+ 1569 1573
* 0 1574
* 1572 1303
* 1303 1572
+ 1576 1577
* 584 1578
+ 1575 1579
+ 698 1580
+ 1581 17
= 1582 79
+ 1581 1
= 1584 84
imp 82 1585
imp 1583 1586
all 1587
all 1588
all 1589
all 1590
spec 92 389 220
spec 1591 397 1592
spec 1568 1462 1593
spec 1543 1466 1594
spec 1516 0 1595
spec 1493 0 1596
= 1483 1
* 77 921
* 17 1599
* 17 1600
* 17 558
* 17 1602
* 78 921
* 17 1604
* 78 506
* 78 1606
* 78 1377
+ 1607 1608
+ 1605 1609
+ 1605 1610
+ 1603 1611
+ 1601 1612
= 1 1487
= 1487 1
+ 1605 1608
+ 1605 1616
+ 1601 1617
+ 1603 1607
+ 1618 1619
* 75 96
* 75 1621
* 78 1622
* 78 1623
* 77 1621
* 78 1625
* 77 96
* 77 1627
+ 1626 1628
+ 1626 1629
+ 1624 1630
* 78 581
* 78 1632
* 77 558
* 77 1634
+ 1633 1635
+ 1631 1636
= 1637 1
+ 1617 1619
+ 1601 1639
+ 1630 1636
+ 1624 1641
+ 1624 1
= 1642 1643
= 1641 1
+ 1603 1610
+ 1605 1646
+ 1633 1
+ 1626 1648
+ 1626 1
+ 1633 1650
= 1649 1651
* 96 94
* 75 1653
* 77 1654
+ 1655 8
+ 1655 1
+ 5 1657
= 1656 1658
all 1659
spec 34 1605 220
spec 1660 1603 1661
spec 1652 1610 1662
+ 1616 1619
+ 1605 1664
+ 1629 1636
+ 1626 1666
= 1667 1650
= 1666 1
+ 1603 1609
+ 1605 1670
spec 1652 1609 1662
+ 1608 1619
+ 1605 1673
+ 1628 1636
+ 1626 1675
= 1676 1650
= 1675 1
+ 1608 1607
+ 1603 1679
+ 1628 1635
+ 1633 1681
= 1682 1648
+ 1628 1
+ 1 1628
= 1684 1685
spec 15 1608 220
spec 1686 1607 1687
refl 1680
law 1689
subst 1683 1679 1609 1688 1690
+ 1628 1648
+ 1633 1684
= 1692 1693
* 75 94
* 75 1695
+ 1696 8
+ 1696 1
+ 5 1698
= 1697 1699
all 1700
spec 34 1608 220
spec 1701 1603 1702
spec 1694 1607 1703
subst 1678 1680 1670 1691 1704
refl 1674
law 1706
subst 1677 1673 1670 1705 1707
+ 1629 1
+ 1626 1684
= 1709 1710
+ 1655 5
+ 1712 1
= 1713 1656
all 1714
spec 23 1605 220
spec 1715 1608 1716
spec 1711 1619 1717
subst 1669 1674 1671 1708 1718
subst 1669 1671 1646 1672 1719
refl 1665
law 1721
subst 1668 1664 1646 1720 1722
+ 1630 1
+ 1626 1709
= 1724 1725
spec 1715 1616 1716
spec 1726 1619 1727
subst 1645 1665 1647 1723 1728
subst 1645 1647 1612 1663 1729
refl 1640
law 1731
subst 1644 1639 1612 1730 1732
+ 1631 1
+ 1624 1724
= 1734 1735
* 96 1653
* 77 1737
* 77 1738
+ 1739 5
+ 1740 1
+ 1739 8
= 1741 1742
all 1743
spec 23 1601 220
spec 1744 1617 1745
spec 1736 1619 1746
subst 1638 1640 1613 1733 1747
+ 1618 1462
+ 1631 1486
= 1750 1734
= 1486 1
+ 1607 1603
+ 1635 1
+ 1 1635
= 1754 1755
spec 15 1607 220
spec 1756 1603 1757
+ 1607 1461
+ 1635 1485
= 1760 1754
= 1485 1
* 17 996
* 75 1763
* 78 1008
* 96 1765
= 1766 1
* 75 996
* 17 1768
* 96 1008
* 78 1770
= 1771 119
= 1770 1
* 996 75
* 1008 1
* 78 217
= 1775 1776
* 122 1
* 77 46
= 1778 1779
all 1780
spec 73 17 220
spec 1781 75 1782
spec 1777 75 1783
* 361 75
* 140 96
= 1786 218
refl 1785
law 1788
subst 1787 361 996 998 1789
= 1 1786
* 140 1
* 96 119
= 1792 1793
spec 248 17 249
spec 1794 75 1795
subst 1791 1785 1768 1796 1789
subst 1773 1785 1774 1790 1797
subst 1773 1774 1602 1784 1798
refl 1769
law 1800
subst 1772 1768 1602 1799 1801
* 996 996
spec 1777 996 1783
* 361 996
* 140 1008
* 1 1008
= 1806 1807
refl 1805
law 1809
subst 1808 361 996 998 1810
= 1 1806
spec 1794 996 1795
subst 1812 1805 1764 1813 1810
subst 1767 1805 1803 1811 1814
subst 1767 1803 1769 1804 1815
subst 1767 1769 1603 1802 1816
* 75 1460
* 96 1480
= 1819 217
= 1480 1
+ 0 1763
spec 3 1763 220
+ 0 1459
+ 0 1479
= 1825 2
= 1479 1
+ 1763 0
add0 1763
law 1829
+ 1763 485
+ 1765 516
+ 1765 1
= 1832 1833
= 516 1
= 516 42
= 483 1
+ 0 482
= 1838 2
mul0 17
law 1840
refl 336
law 1842
subst 1839 200 0 1841 1843
+ 1 482
= 483 1845
refl 201
law 1847
subst 1846 199 0 971 1848
subst 1837 336 281 1844 1849
subst 1837 281 0 283 1850
refl 485
law 1852
subst 1836 201 0 1851 1853
subst 1835 172 0 278 1854
refl 1831
law 1856
subst 1834 485 0 1855 1857
+ 1 516
= 1479 1859
= 1478 1
* 75 169
* 96 447
= 1863 1
* 17 361
* 78 140
= 1866 119
refl 1865
law 1868
subst 1867 361 996 998 1869
* 996 17
spec 1777 17 1783
* 361 17
* 140 78
* 1 78
= 1874 1875
refl 1873
law 1877
subst 1876 361 996 998 1878
= 1 1874
spec 1794 17 1795
subst 1880 1873 1862 1881 1878
subst 1864 1873 1871 1879 1882
subst 1864 1871 1865 1872 1883
subst 1864 1865 1763 1870 1884
= 1478 217
= 448 1
+ 169 0
add0 169
law 1889
+ 447 1
= 448 1891
refl 184
law 1893
subst 1892 172 0 278 1894
subst 1887 1888 169 1890 1895
refl 1458
law 1897
subst 1886 184 169 1896 1898
subst 1861 1862 1763 1885 1899
refl 1459
law 1901
subst 1860 1458 1763 1900 1902
subst 1827 1831 1828 1858 1903
subst 1827 1828 1763 1830 1904
refl 1824
law 1906
subst 1826 1459 1763 1905 1907
+ 1 1479
= 1480 1909
= 514 1
= 1013 2
mul0 78
law 1913
refl 1838
law 1915
subst 1912 482 0 1914 1916
+ 1 364
= 514 1918
refl 483
law 1920
subst 1919 363 0 1022 1921
subst 1911 1838 281 1917 1922
subst 1911 281 0 283 1923
refl 1460
law 1925
subst 1910 483 0 1924 1926
subst 1821 1824 1822 1908 1927
subst 1821 1822 1763 1823 1928
refl 1818
law 1930
subst 1820 1460 1763 1929 1931
* 1 1480
= 1485 1933
= 1472 1
+ 1 96
= 1472 1936
= 566 1
= 566 1020
spec 43 77 220
refl 514
law 1941
subst 1939 409 0 1940 1942
subst 1938 1013 281 1019 1943
subst 1938 281 0 283 1944
refl 1457
law 1946
subst 1937 514 0 1945 1947
subst 1935 843 75 1218 1948
refl 1461
law 1950
subst 1934 1457 75 1949 1951
subst 1762 1818 1764 1932 1952
subst 1762 1764 1603 1817 1953
refl 1759
law 1955
subst 1761 1461 1603 1954 1956
+ 1 1485
= 1486 1958
= 1484 1
* 506 447
* 558 506
= 1962 1
* 78 916
* 77 1964
* 75 1599
= 1966 1
* 77 916
* 78 1968
* 75 921
* 77 1970
= 1971 117
= 1970 1
* 916 77
* 921 1
* 77 123
= 1975 1976
* 116 1
* 75 46
= 1978 1979
all 1980
spec 73 78 220
spec 1981 77 1982
spec 1977 77 1983
* 370 77
* 405 75
= 1986 208
refl 1985
law 1988
subst 1987 370 916 949 1989
= 1 1986
* 405 1
* 75 117
= 1992 1993
all 243
spec 73 77 220
spec 1995 78 1996
spec 1994 77 1997
subst 1991 1985 1968 1998 1989
subst 1973 1985 1974 1990 1999
subst 1973 1974 1606 1984 2000
refl 1969
law 2002
subst 1972 1968 1606 2001 2003
* 916 916
spec 1977 916 1983
* 370 916
* 405 921
* 1 921
= 2008 2009
refl 2007
law 2011
subst 2010 370 916 949 2012
= 1 2008
spec 1994 916 1997
subst 2014 2007 1965 2015 2012
subst 1967 2007 2005 2013 2016
subst 1967 2005 1969 2006 2017
subst 1967 1969 1607 2004 2018
* 77 447
* 77 2020
* 75 506
* 75 2022
= 2023 123
= 2022 1
* 78 370
* 77 405
= 2027 117
refl 2026
law 2029
subst 2028 370 916 949 2030
* 916 78
spec 1977 78 1983
* 370 78
* 405 77
* 1 77
= 2035 2036
refl 2034
law 2038
subst 2037 370 916 949 2039
= 1 2035
spec 1994 78 1997
subst 2041 2034 2020 2042 2039
subst 2025 2034 2032 2040 2043
subst 2025 2032 2026 2033 2044
subst 2025 2026 1964 2031 2045
refl 2021
law 2047
subst 2024 2020 1964 2046 2048
* 558 1
* 75 123
= 2050 2051
spec 1995 77 1996
spec 2052 447 2053
subst 1963 2021 1965 2049 2054
subst 1963 1965 1607 2019 2055
* 506 1455
* 558 1475
= 2058 2050
= 1475 1
+ 447 0
add0 447
law 2062
+ 447 1454
+ 506 1474
+ 506 1
= 2065 2066
= 1474 1
+ 0 1453
+ 0 1473
= 2070 2
= 1473 1
= 1473 217
refl 1453
law 2074
subst 2073 201 0 1851 2075
subst 2072 368 0 965 2076
refl 2069
law 2078
subst 2071 1453 0 2077 2079
+ 1 1473
= 1474 2081
= 508 1
* 0 169
spec 43 169 220
= 508 42
refl 449
law 2087
subst 2086 184 169 1896 2088
subst 2083 2084 0 2085 2089
refl 1454
law 2091
subst 2082 449 0 2090 2092
subst 2068 2069 281 2080 2093
subst 2068 281 0 283 2094
refl 2064
law 2096
subst 2067 1454 0 2095 2097
+ 1 1474
= 1475 2099
= 507 1
= 507 2066
refl 448
law 2103
subst 2102 172 0 278 2104
subst 2101 2061 447 2063 2105
refl 1455
law 2107
subst 2100 448 447 2106 2108
subst 2060 2064 2061 2098 2109
subst 2060 2061 447 2063 2110
refl 2057
law 2112
subst 2059 1455 447 2111 2113
* 1 1475
= 1484 2115
= 1477 1
+ 506 0
add0 506
law 2119
= 1477 262
= 559 1
+ 558 1
= 559 2123
refl 507
law 2125
subst 2124 172 0 278 2126
subst 2122 2118 506 2120 2127
refl 1452
law 2129
subst 2121 507 506 2128 2130
subst 2117 2118 506 2120 2131
refl 1456
law 2133
subst 2116 1452 506 2132 2134
subst 1960 2057 1961 2114 2135
subst 1960 1961 1607 2056 2136
refl 1462
law 2138
subst 1959 1456 1607 2137 2139
subst 1752 1759 1753 1957 2140
subst 1752 1753 1619 1758 2141
refl 1749
law 2143
subst 1751 1462 1619 2142 2144
+ 1 1486
= 1487 2146
= 429 1
+ 1605 1605
+ 1601 1608
+ 2149 2150
+ 1626 1626
+ 1624 1628
+ 2152 2153
= 2154 1
+ 1601 1616
+ 1605 2156
+ 1626 1643
+ 1624 1650
= 2158 2159
spec 1660 1601 1661
spec 2160 1616 2161
+ 1605 2150
+ 1605 2163
+ 1626 2153
+ 1626 2165
= 2166 1650
spec 2160 1608 2161
refl 2164
law 2169
subst 2167 2163 2156 2168 2170
+ 2152 1
+ 1626 1650
= 2172 2173
spec 1715 1605 1716
spec 2174 2150 2175
subst 2155 2164 2157 2171 2176
subst 2155 2157 1618 2162 2177
+ 2149 396
+ 2152 428
= 2180 2172
= 428 1
+ 2150 0
add0 2150
law 2184
+ 2150 395
+ 2153 427
+ 2153 1
= 2187 2188
= 427 1
* 17 916
+ 2191 2191
* 0 2192
spec 43 2192 220
= 427 42
= 426 1
+ 2191 385
+ 1604 425
+ 1604 1
= 2198 2199
= 425 1
* 78 1372
* 77 1377
= 2203 1
* 17 78
* 2205 77
* 916 1
* 78 117
= 2207 2208
spec 1781 78 1782
spec 2209 77 2210
* 1266 77
* 370 75
= 2213 208
= 117 2036
spec 53 78 220
spec 2215 17 2216
refl 2212
law 2218
subst 2214 1266 2205 2217 2219
= 1 2213
* 370 1
* 77 119
= 2222 2223
spec 1981 17 1982
spec 2224 77 2225
subst 2221 2212 2202 2226 2219
subst 2204 2212 2206 2220 2227
subst 2204 2206 2191 2211 2228
* 78 380
* 77 420
= 2231 117
refl 2230
law 2233
subst 2232 380 1372 1408 2234
* 1 420
= 425 2236
refl 385
law 2238
subst 2237 376 78 1439 2239
subst 2201 2230 2202 2235 2240
subst 2201 2202 2191 2229 2241
refl 2197
law 2243
subst 2200 385 2191 2242 2244
+ 1 425
= 426 2246
= 424 1
* 1372 78
* 1377 77
= 2250 1
* 17 370
* 78 405
= 2253 119
refl 2252
law 2255
subst 2254 370 916 949 2256
* 1377 1
* 78 123
= 2258 2259
spec 1781 77 1782
spec 2260 78 2261
subst 2251 2252 2191 2257 2262
* 1372 376
* 1377 416
= 2265 2258
refl 2264
law 2267
subst 2266 376 78 1439 2268
* 1 416
= 424 2270
refl 384
law 2272
subst 2271 380 1372 1408 2273
subst 2248 2264 2249 2269 2274
subst 2248 2249 2191 2263 2275
refl 386
law 2277
subst 2247 384 2191 2276 2278
subst 2196 2197 2192 2245 2279
refl 395
law 2281
subst 2195 386 2192 2280 2282
subst 2190 2193 0 2194 2283
refl 2186
law 2285
subst 2189 395 0 2284 2286
+ 1 427
= 428 2288
= 423 1
* 17 506
* 17 2291
+ 2292 447
* 75 2293
* 78 558
* 78 2295
+ 2296 506
* 96 2297
= 2298 1
* 75 2292
* 75 447
+ 2300 2301
* 96 2296
* 96 506
+ 2303 2304
= 2305 1
+ 1601 2301
+ 1624 2304
= 2308 1643
= 2304 1
* 78 418
* 77 469
= 2312 117
spec 219 78 221
refl 2311
law 2315
subst 2313 418 1377 2314 2316
* 1377 78
* 1627 1
* 77 217
= 2319 2320
spec 1981 75 1982
spec 2321 78 2322
* 418 78
* 469 77
= 2325 2036
refl 2324
law 2327
subst 2326 418 1377 2314 2328
= 1 2325
* 469 1
* 96 117
= 2331 2332
spec 248 78 249
spec 2333 78 2334
subst 2330 2324 2301 2335 2328
subst 2310 2324 2318 2329 2336
subst 2310 2318 2311 2323 2337
subst 2310 2311 1608 2317 2338
refl 2307
law 2340
subst 2309 2301 1608 2339 2341
+ 1 2304
= 2305 2343
= 2303 1
* 75 2291
* 17 2346
* 96 2295
* 78 2348
= 2349 119
= 2348 1
* 17 2022
* 96 558
* 78 2353
= 2354 119
= 2353 1
* 75 455
= 2357 123
spec 219 77 221
refl 2027
law 2360
subst 2358 405 921 2359 2361
* 921 77
* 1621 1
* 75 217
= 2364 2365
spec 1995 75 1996
spec 2366 77 2367
* 455 75
= 2369 208
refl 2035
law 2371
subst 2370 405 921 2359 2372
= 1 2369
* 455 1
* 96 123
= 2375 2376
spec 248 77 249
spec 2377 77 2378
subst 2374 2035 2022 2379 2372
subst 2356 2035 2363 2373 2380
subst 2356 2363 2027 2368 2381
subst 2356 2027 1599 2362 2382
refl 2352
law 2384
subst 2355 2022 1599 2383 2385
* 996 506
spec 1777 506 1783
* 361 506
* 140 558
* 1 558
= 2390 2391
refl 2389
law 2393
subst 2392 361 996 998 2394
= 1 2390
spec 1794 506 1795
subst 2396 2389 2346 2397 2394
subst 2351 2389 2387 2395 2398
subst 2351 2387 2352 2388 2399
subst 2351 2352 1600 2386 2400
refl 2347
law 2402
subst 2350 2346 1600 2401 2403
* 996 2291
spec 1777 2291 1783
* 361 2291
* 140 2295
* 1 2295
= 2408 2409
refl 2407
law 2411
subst 2410 361 996 998 2412
= 1 2408
spec 1794 2291 1795
subst 2414 2407 2300 2415 2412
subst 2345 2407 2405 2413 2416
subst 2345 2405 2347 2406 2417
subst 2345 2347 1601 2404 2418
refl 2302
law 2420
subst 2344 2300 1601 2419 2421
subst 2306 2307 2150 2342 2422
+ 2296 1
* 96 2424
+ 2303 217
= 2425 2426
* 94 8
+ 244 1107
= 2428 2429
all 2430
spec 61 75 220
spec 2431 2292 2432
spec 2427 447 2433
subst 2299 2302 2150 2423 2434
= 423 217
= 422 1
+ 447 2292
+ 1 506
= 2066 2439
spec 15 447 220
spec 2440 2292 2441
+ 447 381
+ 506 421
= 2444 2066
= 421 1
* 1372 1372
* 1377 1377
= 2448 1
* 77 1372
* 17 2450
* 75 1377
* 78 2452
= 2453 119
= 2452 1
* 1372 77
spec 2260 77 2261
* 378 77
* 418 75
= 2459 208
refl 2458
law 2461
subst 2460 378 1372 1399 2462
= 1 2459
* 418 1
* 75 119
= 2465 2466
spec 1995 17 1996
spec 2467 77 2468
subst 2464 2458 2450 2469 2462
subst 2455 2458 2456 2463 2470
subst 2455 2456 2291 2457 2471
refl 2451
law 2473
subst 2454 2450 2291 2472 2474
spec 2260 1372 2261
subst 2449 2451 2292 2475 2476
* 1372 380
* 1377 420
= 2479 2258
refl 2478
law 2481
subst 2480 380 1372 1408 2482
= 421 2236
refl 381
law 2485
subst 2484 380 1372 1408 2486
subst 2446 2478 2447 2483 2487
subst 2446 2447 2292 2477 2488
refl 2443
law 2490
subst 2445 381 2292 2489 2491
+ 1 421
= 422 2493
= 417 1
* 78 376
* 77 416
= 2497 117
refl 2496
law 2499
subst 2498 376 78 1439 2500
= 417 2270
refl 377
law 2503
subst 2502 376 78 1439 2504
subst 2495 2496 447 2501 2505
refl 382
law 2507
subst 2494 377 447 2506 2508
subst 2437 2443 2438 2492 2509
subst 2437 2438 2293 2442 2510
refl 394
law 2512
subst 2436 382 2293 2511 2513
subst 2290 2294 2150 2435 2514
refl 396
law 2516
subst 2289 394 2150 2515 2517
subst 2182 2186 2183 2287 2518
subst 2182 2183 2150 2185 2519
refl 2179
law 2521
subst 2181 396 2150 2520 2522
+ 1 428
= 429 2524
= 414 1
+ 1605 392
+ 1626 413
= 2528 1650
= 413 1
* 996 916
* 1008 921
= 2532 1
* 75 916
* 17 2534
* 96 921
* 78 2536
= 2537 119
= 2536 1
* 77 455
= 2540 117
refl 2253
law 2542
subst 2541 405 921 2359 2543
spec 2321 77 2322
* 418 77
* 469 75
= 2547 208
refl 2546
law 2549
subst 2548 418 1377 2314 2550
= 1 2547
spec 2333 77 2334
subst 2552 2546 2534 2553 2550
subst 2539 2546 2250 2551 2554
subst 2539 2250 2253 2545 2555
subst 2539 2253 1604 2544 2556
refl 2535
law 2558
subst 2538 2534 1604 2557 2559
spec 1777 916 1783
subst 2533 2535 1605 2560 2561
* 996 372
* 1008 407
= 2564 1775
refl 2563
law 2566
subst 2565 372 916 981 2567
* 1 407
= 413 2569
refl 392
law 2571
subst 2570 366 996 1050 2572
subst 2530 2563 2531 2568 2573
subst 2530 2531 1605 2562 2574
refl 2527
law 2576
subst 2529 392 1605 2575 2577
+ 1 413
= 414 2579
= 412 1
* 916 996
* 921 1008
= 2583 1
* 17 921
* 78 2585
* 78 1621
* 77 2587
= 2588 1
* 2205 921
spec 2209 921 2210
* 1266 921
* 370 1621
* 1 1621
= 2593 2594
refl 2592
law 2596
subst 2595 1266 2205 2217 2597
= 1 2593
spec 2224 921 2225
subst 2599 2592 2586 2600 2597
subst 2589 2592 2590 2598 2601
subst 2589 2590 1605 2591 2602
* 77 996
* 78 2604
* 75 1008
* 77 2606
= 2607 117
= 2606 1
* 1372 75
spec 2260 75 2261
* 378 75
* 418 96
= 2613 218
refl 2612
law 2615
subst 2614 378 1372 1399 2616
= 1 2613
spec 2467 75 2468
subst 2618 2612 2604 2619 2616
subst 2609 2612 2610 2617 2620
subst 2609 2610 2585 2611 2621
refl 2605
law 2623
subst 2608 2604 2585 2622 2624
spec 1977 996 1983
subst 2584 2605 2586 2625 2626
subst 2584 2586 1605 2603 2627
* 916 366
* 921 411
= 2630 1975
refl 2629
law 2632
subst 2631 366 996 1050 2633
* 1 411
= 412 2635
refl 391
law 2637
subst 2636 372 916 981 2638
subst 2581 2629 2582 2634 2639
subst 2581 2582 1605 2628 2640
refl 393
law 2642
subst 2580 391 1605 2641 2643
subst 2526 2527 2149 2578 2644
refl 397
law 2646
subst 2525 393 2149 2645 2647
subst 2148 2179 2151 2523 2648
subst 2148 2151 1618 2178 2649
refl 1470
law 2651
subst 2147 397 1618 2650 2652
subst 1615 1749 1620 2145 2653
subst 1615 1620 1613 1748 2654
subst 1614 1470 1613 2655 2652
+ 1605 1607
+ 1605 2657
+ 1603 2658
+ 2659 2150
+ 1626 1635
+ 1626 2661
+ 1633 2662
+ 2663 2153
= 2664 1
+ 1601 1611
+ 1603 2666
+ 1633 1643
+ 1624 1648
= 2668 2669
* 77 713
* 77 2671
+ 2672 8
+ 2672 1
+ 5 2674
= 2673 2675
all 2676
spec 34 1603 220
spec 2677 1601 2678
spec 2670 1611 2679
+ 2658 2150
+ 1603 2681
+ 2662 2153
+ 1633 2683
= 2684 1648
= 2683 1
+ 1601 1610
+ 1605 2687
spec 2160 1610 2161
+ 2657 2150
+ 1605 2690
+ 2661 2153
+ 1626 2692
= 2693 1650
= 2692 1
+ 1601 1609
+ 1605 2696
spec 2160 1609 2161
+ 1607 2150
+ 1605 2699
+ 1635 2153
+ 1626 2701
= 2702 1650
+ 1635 1643
+ 1624 1754
= 2704 2705
* 75 581
* 75 2707
+ 2708 8
+ 2708 1
+ 5 2710
= 2709 2711
all 2712
spec 34 1607 220
spec 2713 1601 2714
spec 2706 1608 2715
refl 2700
law 2717
subst 2703 2699 2696 2716 2718
+ 2661 1
+ 1626 1754
= 2720 2721
spec 1715 1607 1716
spec 2722 2150 2723
subst 2695 2700 2697 2719 2724
subst 2695 2697 2687 2698 2725
refl 2691
law 2727
subst 2694 2690 2687 2726 2728
+ 2662 1
+ 1626 2720
= 2730 2731
spec 1715 2657 1716
spec 2732 2150 2733
subst 2686 2691 2688 2729 2734
subst 2686 2688 2666 2689 2735
refl 2682
law 2737
subst 2685 2681 2666 2736 2738
+ 2663 1
+ 1633 2730
= 2740 2741
+ 2672 5
+ 2743 1
= 2744 2673
all 2745
spec 23 1603 220
spec 2746 2658 2747
spec 2742 2150 2748
subst 2665 2682 2667 2739 2749
subst 2665 2667 1613 2680 2750
+ 2659 1466
+ 2663 1482
= 2753 2740
= 1482 1
+ 1608 1601
spec 1686 1601 1687
+ 1608 1465
+ 1628 1481
= 2759 1684
= 1481 1
* 506 1763
* 558 1765
= 2763 1
* 17 2585
* 77 2765
* 78 2587
* 75 2767
= 2768 1
* 77 2585
* 17 2770
* 75 2587
* 78 2772
= 2773 119
= 2772 1
* 1372 921
spec 2260 921 2261
* 378 921
* 418 1621
= 2779 2594
refl 2778
law 2781
subst 2780 378 1372 1399 2782
= 1 2779
spec 2467 921 2468
subst 2784 2778 2770 2785 2782
subst 2775 2778 2776 2783 2786
subst 2775 2776 1600 2777 2787
refl 2771
law 2789
subst 2774 2770 1600 2788 2790
* 1372 2585
spec 2260 2585 2261
* 378 2585
* 418 2587
* 1 2587
= 2795 2796
refl 2794
law 2798
subst 2797 378 1372 1399 2799
= 1 2795
spec 2467 2585 2468
subst 2801 2794 2766 2802 2799
subst 2769 2794 2792 2800 2803
subst 2769 2792 2771 2793 2804
subst 2769 2771 1601 2791 2805
* 77 1763
* 77 2807
* 75 1765
* 75 2809
= 2810 123
= 2809 1
* 17 2604
* 78 2606
= 2814 119
refl 2813
law 2816
subst 2815 2604 2585 2622 2817
* 1372 996
spec 2260 996 2261
* 378 996
* 418 1008
= 2822 1807
refl 2821
law 2824
subst 2823 378 1372 1399 2825
= 1 2822
spec 2467 996 2468
subst 2827 2821 2807 2828 2825
subst 2812 2821 2819 2826 2829
subst 2812 2819 2813 2820 2830
subst 2812 2813 2765 2818 2831
refl 2808
law 2833
subst 2811 2807 2765 2832 2834
spec 2052 1763 2053
subst 2764 2808 2766 2835 2836
subst 2764 2766 1601 2806 2837
* 506 1460
* 558 1480
= 2840 2050
refl 2839
law 2842
subst 2841 1460 1763 1929 2843
= 1481 1933
refl 1465
law 2846
subst 2845 1452 506 2132 2847
subst 2761 2839 2762 2844 2848
subst 2761 2762 1601 2838 2849
refl 2758
law 2851
subst 2760 1465 1601 2850 2852
+ 1 1481
= 1482 2854
= 1476 1
* 75 1455
* 96 1475
= 2858 217
refl 2857
law 2860
subst 2859 1455 447 2111 2861
= 1476 2115
refl 1464
law 2864
subst 2863 1457 75 1949 2865
subst 2856 2857 2301 2862 2866
subst 2856 2301 1608 2339 2867
refl 1466
law 2869
subst 2855 1464 1608 2868 2870
subst 2755 2758 2756 2853 2871
subst 2755 2756 2150 2757 2872
refl 2752
law 2874
subst 2754 1466 2150 2873 2875
+ 1 1482
= 1483 2877
= 437 1
+ 1619 2149
+ 1636 2152
= 2881 1
+ 1607 2149
+ 1603 2883
+ 1635 2152
+ 1633 2885
= 2886 1648
= 2885 1
+ 1607 1605
+ 1605 2889
+ 1635 1626
+ 1626 2891
= 2892 1650
spec 1756 1605 1757
refl 2890
law 2895
subst 2893 2889 2657 2894 2896
+ 1635 1650
= 2898 2721
spec 2713 1605 2714
spec 2899 1605 2900
subst 2888 2890 2658 2897 2901
refl 2884
law 2903
subst 2887 2883 2658 2902 2904
+ 1636 1
+ 1633 1754
= 2906 2907
spec 2746 1607 2747
spec 2908 2149 2909
subst 2882 2884 2659 2905 2910
+ 1619 388
+ 1636 436
= 2913 2906
= 436 1
+ 0 2149
spec 3 2149 220
+ 0 387
+ 0 435
= 2919 2
= 435 1
* 75 2192
+ 1604 1604
* 96 2923
= 2924 1
* 75 2191
+ 2926 2926
* 96 1604
+ 2928 2928
= 2929 1
+ 1605 2926
+ 1626 2928
= 2932 1650
= 2928 1
* 361 916
* 140 921
= 2936 2009
refl 2935
law 2938
subst 2937 361 996 998 2939
= 1 2936
spec 1794 916 1795
subst 2941 2935 2926 2942 2939
subst 2934 2935 2531 2940 2943
subst 2934 2531 2535 2561 2944
subst 2934 2535 1605 2560 2945
refl 2931
law 2947
subst 2933 2926 1605 2946 2948
+ 1 2928
= 2929 2950
refl 2927
law 2952
subst 2951 2926 1605 2946 2953
subst 2930 2931 2149 2949 2954
* 96 2199
+ 2928 217
= 2956 2957
spec 2431 2191 2432
spec 2958 2191 2959
subst 2925 2927 2149 2955 2960
= 435 217
refl 387
law 2963
subst 2962 386 2192 2280 2964
subst 2921 2922 2149 2961 2965
refl 2918
law 2967
subst 2920 387 2149 2966 2968
+ 1 435
= 436 2970
= 434 1
* 0 2293
spec 43 2293 220
= 434 42
refl 383
law 2976
subst 2975 382 2293 2511 2977
subst 2972 2973 0 2974 2978
refl 388
law 2980
subst 2971 383 0 2979 2981
subst 2915 2918 2916 2969 2982
subst 2915 2916 2149 2917 2983
refl 2912
law 2985
subst 2914 388 2149 2984 2986
+ 1 436
= 437 2988
= 433 1
+ 1603 373
+ 1633 432
= 2992 1648
= 432 1
* 921 921
= 2995 1
subst 2996 1969 1607 2004 2006
* 916 372
* 921 407
= 2999 1975
refl 2998
law 3001
subst 3000 372 916 981 3002
= 432 2569
refl 373
law 3005
subst 3004 372 916 981 3006
subst 2994 2998 2005 3003 3007
subst 2994 2005 1607 2997 3008
refl 2991
law 3010
subst 2993 373 1607 3009 3011
+ 1 432
= 433 3013
= 431 1
* 1008 1008
= 3016 1
subst 3017 1769 1603 1802 1804
* 996 366
* 1008 411
= 3020 1775
refl 3019
law 3022
subst 3021 366 996 1050 3023
= 431 2635
refl 367
law 3026
subst 3025 366 996 1050 3027
subst 3015 3019 1803 3024 3028
subst 3015 1803 1603 3018 3029
refl 374
law 3031
subst 3014 367 1603 3030 3032
subst 2990 2991 1619 3012 3033
refl 389
law 3035
subst 2989 374 1619 3034 3036
subst 2879 2912 2880 2987 3037
subst 2879 2880 2659 2911 3038
refl 1469
law 3040
subst 2878 389 2659 3039 3041
subst 1598 2752 2660 2876 3042
subst 1598 2660 1613 2751 3043
subst 1598 1613 1470 2656 3044
mp 1471 1597 3045
* 1452 0
* 1457 0
+ 3047 3048
+ 3049 0
+ 3048 3047
+ 3051 0
= 3050 3052
+ 1462 3051
+ 1466 3049
= 3054 3055
* 1472 0
* 1477 0
+ 3057 3058
+ 1486 3059
+ 3058 3057
+ 1482 3061
= 3060 3062
+ 3061 1
+ 3059 0
= 3064 3065
imp 3066 1491
imp 3063 3067
* 1494 0
* 1499 0
+ 3069 3070
+ 1508 3071
+ 3070 3069
+ 1504 3073
= 3072 3074
+ 3073 1
+ 3071 5
= 3076 3077
imp 3078 1513
imp 3075 3079
all 3080
+ 1533 17
* 1527 1525
* 1522 1531
+ 3083 3084
* 1522 0
* 1527 0
+ 3086 3087
+ 3085 3088
= 3082 3089
+ 3088 1
= 3091 18
+ 3085 5
= 1536 3093
imp 3092 3094
imp 3090 3095
all 3096
all 3097
+ 732 0
* 0 582
* 561 685
+ 3100 3101
+ 714 3102
* 3099 3103
+ 688 525
+ 3105 561
* 561 582
* 0 685
+ 3107 3108
+ 716 3109
* 3106 3110
+ 3104 3111
+ 3112 17
* 3106 3103
* 3099 3110
+ 3114 3115
+ 3116 78
= 3113 3117
+ 3112 1
+ 3116 5
= 3119 3120
imp 82 3121
imp 3118 3122
all 3123
all 3124
all 3125
* 561 561
+ 3127 172
+ 3128 0
* 0 714
* 584 716
+ 3130 3131
+ 732 3132
* 3129 3133
* 0 561
+ 3135 653
+ 3136 584
* 584 714
* 0 716
+ 3138 3139
+ 3105 3140
* 3137 3141
+ 3134 3142
+ 3143 17
= 3144 79
+ 3143 1
= 3146 84
imp 82 3147
imp 3145 3148
all 3149
all 3150
all 3151
all 3152
spec 92 1462 220
spec 3153 1466 3154
spec 3126 3049 3155
spec 3098 3051 3156
spec 3081 0 3157
spec 3068 0 3158
+ 1455 0
+ 1460 0
= 3160 3161
+ 1452 1457
+ 1457 1452
= 3163 3164
+ 1477 1472
+ 1472 1477
= 3166 3167
+ 1475 1
+ 1480 0
= 3169 3170
* 1477 1
+ 3057 3172
+ 1486 3173
* 1472 1
+ 3058 3175
+ 1482 3176
= 3174 3177
imp 3171 3178
imp 3168 3179
+ 1499 1494
+ 1494 1499
= 3181 3182
+ 1497 1
+ 1502 5
= 3184 3185
* 1494 5
* 1499 1
+ 3187 3188
+ 1508 3189
* 1499 5
* 1494 1
+ 3191 3192
+ 1504 3193
= 3190 3194
imp 3186 3195
imp 3183 3196
all 3197
+ 1522 1527
+ 1527 1522
= 3199 3200
+ 1525 1
= 3202 18
* 1527 17
+ 1526 3204
* 1527 5
* 1522 1
+ 3206 3207
+ 3205 3208
* 1522 17
+ 3083 3210
* 1522 5
* 1527 1
+ 3212 3213
+ 3211 3214
= 3209 3215
imp 3203 3216
imp 3201 3217
all 3218
all 3219
+ 3099 3106
+ 3106 3099
= 3221 3222
* 3099 78
* 3106 17
+ 3224 3225
* 3106 5
* 3099 1
+ 3227 3228
+ 3226 3229
* 3106 78
* 3099 17
+ 3231 3232
* 3099 5
* 3106 1
+ 3234 3235
+ 3233 3236
= 3230 3237
imp 82 3238
imp 3223 3239
all 3240
all 3241
all 3242
+ 3129 77
+ 3137 3129
= 3244 3245
* 3129 78
* 3137 17
+ 3247 3248
* 3129 1
+ 122 3250
+ 3249 3251
* 3137 78
* 3129 17
+ 3253 3254
* 3129 5
+ 3256 117
+ 3255 3257
= 3252 3258
imp 82 3259
imp 3246 3260
all 3261
all 3262
all 3263
all 3264
* 584 584
+ 3266 172
+ 3267 0
+ 3268 77
* 0 584
+ 3270 692
+ 3271 1173
+ 3272 75
= 3269 3273
* 3268 78
* 3272 17
+ 3275 3276
+ 3277 124
* 3272 78
* 3268 17
+ 3279 3280
+ 3281 118
= 3278 3282
imp 82 3283
imp 3274 3284
all 3285
all 3286
all 3287
all 3288
all 3289
* 1173 1173
+ 3291 172
+ 3292 0
+ 3293 77
= 3294 97
* 3293 78
+ 3296 137
+ 3297 124
* 3293 17
+ 140 3299
+ 3300 118
= 3298 3301
imp 82 3302
imp 3295 3303
all 3304
all 3305
all 3306
all 3307
all 3308
all 3309
spec 153 1452 220
spec 3310 1457 3311
spec 3290 1452 3312
spec 3265 1457 3313
spec 3243 1455 3314
spec 3220 1460 3315
spec 3198 0 3316
spec 3180 0 3317
= 3166 1
+ 506 75
= 1 3167
= 3167 1
+ 75 506
+ 96 1
= 3324 1936
spec 15 75 220
spec 3325 506 3326
+ 75 1452
+ 96 1477
= 3329 3324
refl 3328
law 3331
subst 3330 1452 506 2132 3332
+ 1 1477
= 3167 3334
refl 3164
law 3336
subst 3335 1457 75 1949 3337
subst 3322 3328 3323 3333 3338
subst 3322 3323 3320 3327 3339
subst 3321 3164 3320 3340 3337
+ 506 1457
+ 558 1472
= 3343 2123
refl 3342
law 3345
subst 3344 1457 75 1949 3346
+ 1 1472
= 3166 3348
refl 3163
law 3350
subst 3349 1452 506 2132 3351
subst 3319 3342 3320 3347 3352
subst 3319 3320 3164 3341 3353
mp 3165 3318 3354
+ 1475 0
= 3356 1
= 506 1
= 1 3170
= 3170 1
= 3170 262
refl 3161
law 3362
subst 3361 1460 1763 1929 3363
subst 3360 1828 1763 1830 3364
subst 3359 3161 1763 3365 3363
subst 1864 1763 3161 3366 1885
subst 3358 1862 3161 3367 220
= 3356 262
refl 3160
law 3370
subst 3369 1455 447 2111 3371
subst 3357 2061 447 2063 3372
subst 3357 447 3161 3368 3373
mp 3162 3355 3374
mp 3056 3159 3375
+ 3061 0
= 3377 1
= 1 3065
= 3065 1
= 3065 262
= 3059 1
+ 0 3047
+ 0 3058
= 3384 2
= 3058 1
* 506 0
mul0 506
law 3388
= 3058 177
refl 3047
law 3391
subst 3390 1452 506 2132 3392
subst 3386 3387 0 3389 3393
refl 3383
law 3395
subst 3385 3047 0 3394 3396
+ 1 3058
= 3059 3398
= 3057 1
= 3057 177
refl 3048
law 3402
subst 3401 1457 75 1949 3403
subst 3400 368 0 965 3404
refl 3051
law 3406
subst 3399 3048 0 3405 3407
subst 3382 3383 281 3397 3408
subst 3382 281 0 283 3409
refl 3052
law 3411
subst 3381 3051 0 3410 3412
subst 3380 281 0 283 3413
subst 3379 3052 0 3414 3412
= 3377 262
= 3061 1
+ 0 3048
+ 0 3057
= 3419 2
refl 3418
law 3421
subst 3420 3048 0 3405 3422
+ 1 3057
= 3061 3424
refl 3049
law 3426
subst 3425 3047 0 3394 3427
subst 3417 3418 281 3423 3428
subst 3417 281 0 283 3429
refl 3050
law 3431
subst 3416 3049 0 3430 3432
subst 3378 281 0 283 3433
subst 3378 0 3052 3415 3434
mp 3053 3376 3435
mp 1468 3046 3436
mp 399 1451 3437
subst 193 198 183 360 3438
= 1 192
+ 171 0
add0 171
law 3442
= 192 262
= 191 1
+ 171 180
+ 169 190
+ 169 1
= 3447 3448
= 190 1
+ 0 179
+ 0 189
= 3452 2
= 189 1
= 189 217
refl 179
law 3456
subst 3455 178 0 299 3457
subst 3454 368 0 965 3458
refl 3451
law 3460
subst 3453 179 0 3459 3461
+ 1 189
= 190 3463
= 185 1
* 0 174
spec 43 174 220
= 185 42
refl 176
law 3469
subst 3468 175 174 320 3470
subst 3465 3466 0 3467 3471
refl 180
law 3473
subst 3464 176 0 3472 3474
subst 3450 3451 281 3462 3475
subst 3450 281 0 283 3476
refl 3446
law 3478
subst 3449 180 0 3477 3479
+ 1 190
= 191 3481
= 184 1
= 184 3448
refl 173
law 3485
subst 3484 172 0 278 3486
subst 3483 3441 171 3443 3487
refl 181
law 3489
subst 3482 173 171 3488 3490
subst 3445 3446 3441 3480 3491
subst 3445 3441 171 3443 3492
refl 182
law 3494
subst 3444 181 171 3493 3495
subst 193 3441 171 3443 3496
subst 3440 182 171 3497 3495
subst 170 182 183 3439 3498
intro 3499
intro 3500
intro 3501
gen 3502
gen 3503
gen 3504
gen 3505
gen 3506
gen 3507
intro 3508
+ 78 17
= 3510 1
refl 81
law 3512
= 1 84
subst 3514 81 18 220 3513
subst 3511 81 81 3513 3515
refl 18
law 3517
subst 3511 18 81 3516 3518
intro 3519
gen 3520
gen 3521
gen 3522
gen 3523
mp 168 3509 3524
intro 3525
+ 17 78
= 3527 1
+ 1 77
= 100 3529
spec 15 78 220
spec 3530 1 3531
subst 3511 81 156 3532 3515
= 1 3510
= 81 156
spec 15 17 220
spec 3535 5 3536
subst 3534 18 155 3537 3518
subst 3528 18 156 3533 3538
intro 3539
gen 3540
gen 3541
gen 3542
gen 3543
mp 162 3526 3544
intro 3545
+ 418 378
+ 3547 124
+ 370 361
+ 3549 118
= 3548 3550
+ 138 3549
+ 142 3547
= 3552 3553
* 509 77
+ 3555 136
+ 405 140
+ 3556 3557
+ 458 859
+ 469 418
+ 3559 3560
= 3558 3561
+ 3560 1
+ 137 116
+ 3557 3564
= 3563 3565
+ 3556 1
+ 3559 3564
= 3567 3568
imp 3566 3569
imp 3562 3570
* 561 75
+ 3572 3555
+ 455 458
+ 3573 3574
* 561 77
+ 519 3576
+ 535 469
+ 3577 3578
= 3575 3579
+ 3578 1
+ 3574 5
= 3581 3582
+ 3573 1
+ 3577 5
= 3584 3585
imp 3583 3586
imp 3580 3587
all 3588
* 584 96
+ 3590 3572
+ 3591 17
* 584 75
+ 658 3593
+ 1277 535
+ 3594 3595
= 3592 3596
+ 3595 1
= 3598 18
+ 3591 1
+ 3594 5
= 3600 3601
imp 3599 3602
imp 3597 3603
all 3604
all 3605
* 1173 94
+ 3607 3590
+ 3608 17
* 1173 96
+ 686 3610
+ 3611 78
= 3609 3612
+ 3608 1
+ 3611 5
= 3614 3615
imp 82 3616
imp 3613 3617
all 3618
all 3619
all 3620
* 1190 509
+ 3622 3607
+ 3623 17
= 3624 79
+ 3623 1
= 3626 84
imp 82 3627
imp 3625 3628
all 3629
all 3630
all 3631
all 3632
spec 92 138 220
spec 3633 142 3634
spec 3621 3547 3635
spec 3606 3549 3636
spec 3589 118 3637
spec 3571 124 3638
+ 509 75
+ 94 96
= 3640 3641
+ 3555 1107
+ 405 217
+ 3643 3644
+ 458 1122
+ 469 123
+ 3646 3647
= 3645 3648
imp 3642 3649
+ 561 96
+ 509 94
= 3651 3652
+ 1144 1122
+ 214 1107
+ 3654 3655
+ 1126 1139
+ 244 217
+ 3657 3658
= 3656 3659
imp 3653 3660
all 3661
+ 584 17
+ 561 509
= 3663 3664
+ 1163 1139
+ 56 1122
+ 3666 3667
+ 1144 1158
+ 1126 57
+ 3669 3670
= 3668 3671
imp 3665 3672
all 3673
all 3674
+ 1173 17
+ 584 78
= 3676 3677
* 1173 5
+ 3679 1158
+ 3680 120
* 1173 1
+ 1163 3682
+ 3683 126
= 3681 3684
imp 3678 3685
all 3686
all 3687
all 3688
+ 1190 17
= 3690 79
* 1190 5
+ 3692 117
+ 3693 120
* 1190 1
+ 122 3695
+ 3696 126
= 3694 3697
imp 3691 3698
all 3699
all 3700
all 3701
all 3702
spec 134 94 220
spec 3703 96 3704
spec 3689 75 3705
spec 3675 77 3706
spec 3662 78 3707
spec 3650 17 3708
mp 98 3709 220
mp 3554 3639 3710
+ 1377 1372
+ 3712 124
+ 996 916
+ 3714 118
= 3713 3715
+ 3547 3714
+ 3549 3712
= 3717 3718
+ 1008 921
+ 3560 3720
+ 1627 1377
+ 3557 3722
= 3721 3723
+ 3722 1
+ 3720 3564
= 3725 3726
imp 3727 3566
imp 3724 3728
* 77 94
+ 3730 1621
+ 3578 3731
+ 1695 1627
+ 3574 3733
= 3732 3734
+ 3733 1
+ 3731 5
= 3736 3737
imp 3738 3583
imp 3735 3739
all 3740
+ 3595 17
+ 527 519
* 96 509
+ 3744 1695
+ 3743 3745
= 3742 3746
+ 3745 1
= 3748 18
+ 3743 5
= 3598 3750
imp 3749 3751
imp 3747 3752
all 3753
all 3754
+ 1570 1277
+ 3756 17
+ 655 658
+ 3758 78
= 3757 3759
+ 3756 1
+ 3758 5
= 3761 3762
imp 82 3763
imp 3760 3764
all 3765
all 3766
all 3767
* 584 509
+ 3769 1570
+ 3770 17
= 3771 79
+ 3770 1
= 3773 84
imp 82 3774
imp 3772 3775
all 3776
all 3777
all 3778
all 3779
spec 92 3547 220
spec 3780 3549 3781
spec 3768 3712 3782
spec 3755 3714 3783
spec 3741 118 3784
spec 3729 124 3785
= 3721 1
+ 916 1377
+ 996 3788
+ 1372 3789
= 1 3723
= 3723 1
+ 1372 1377
+ 3714 3793
+ 1377 1627
+ 3720 3795
= 3796 1
+ 1372 3788
+ 996 3798
+ 1008 1378
+ 1377 1010
= 3800 3801
+ 3730 8
+ 3730 1
+ 5 3804
= 3803 3805
all 3806
spec 34 996 220
spec 3807 1372 3808
spec 3802 3788 3809
+ 916 3793
+ 996 3811
+ 921 3795
+ 1008 3813
= 3814 1010
+ 921 1378
+ 1377 922
= 3816 3817
+ 1621 8
+ 1621 1
+ 5 3820
= 3819 3821
all 3822
spec 34 916 220
spec 3823 1372 3824
spec 3818 1377 3825
refl 3812
law 3827
subst 3815 3811 3798 3826 3828
+ 3720 1
+ 1008 922
= 3830 3831
+ 3730 5
+ 3833 1
= 3834 3803
all 3835
spec 23 996 220
spec 3836 916 3837
spec 3832 3793 3838
subst 3797 3812 3799 3829 3839
subst 3797 3799 3790 3810 3840
+ 3714 3712
+ 3720 3722
= 3843 3830
+ 1627 1
+ 1 1627
= 3845 3846
spec 15 1377 220
spec 3847 1372 3848
refl 3842
law 3850
subst 3844 3712 3793 3849 3851
+ 1 3722
= 3723 3853
= 3557 1
+ 916 996
spec 924 996 925
+ 916 361
+ 921 140
= 3859 922
refl 3858
law 3861
subst 3860 361 996 998 3862
+ 1 140
= 3557 3864
refl 3549
law 3866
subst 3865 370 916 949 3867
subst 3855 3858 3856 3863 3868
subst 3855 3856 3714 3857 3869
refl 3718
law 3871
subst 3854 3549 3714 3870 3872
subst 3792 3842 3794 3852 3873
subst 3792 3794 3790 3841 3874
subst 3791 3718 3790 3875 3872
+ 3793 3714
+ 3795 3720
= 3878 1
+ 1377 3714
+ 1372 3880
+ 1627 3720
+ 1377 3882
= 3883 1378
= 3882 1
+ 1377 916
+ 996 3886
+ 1627 921
+ 1008 3888
= 3889 1010
spec 3847 916 3848
refl 3887
law 3892
subst 3890 3886 3788 3891 3893
+ 1627 1010
+ 1008 3845
= 3895 3896
+ 1695 8
+ 1695 1
+ 5 3899
= 3898 3900
all 3901
spec 34 1377 220
spec 3902 996 3903
spec 3897 916 3904
subst 3885 3887 3789 3894 3905
refl 3881
law 3907
subst 3884 3880 3789 3906 3908
+ 3795 1
+ 1377 3845
= 3910 3911
+ 1627 5
+ 3913 1
+ 1627 8
= 3914 3915
all 3916
spec 23 1372 220
spec 3917 1377 3918
spec 3912 3714 3919
subst 3879 3881 3790 3909 3920
+ 1 3720
= 3721 3922
= 3560 1
+ 1377 378
+ 1627 418
= 3926 3845
refl 3925
law 3928
subst 3927 378 1372 1399 3929
+ 1 418
= 3560 3931
refl 3547
law 3933
subst 3932 418 1377 2314 3934
subst 3924 3925 3712 3930 3935
subst 3924 3712 3793 3849 3936
refl 3717
law 3938
subst 3923 3547 3793 3937 3939
subst 3787 3877 3790 3921 3940
subst 3787 3790 3718 3876 3941
mp 3719 3786 3942
* 5 75
+ 3944 2036
+ 3945 124
* 5 77
+ 208 3947
+ 3948 118
= 3946 3949
+ 3712 3948
+ 3714 3945
= 3951 3952
+ 227 996
+ 3722 3954
* 17 96
+ 3956 3944
+ 3720 3957
= 3955 3958
+ 3957 1
+ 3954 3564
= 3960 3961
imp 3962 3727
imp 3959 3963
* 17 94
+ 3965 1008
+ 3733 3966
* 78 94
+ 3968 3956
+ 3731 3969
= 3967 3970
+ 3969 1
+ 3966 5
= 3972 3973
imp 3974 3738
imp 3971 3975
all 3976
+ 3745 17
* 75 509
+ 3979 1653
* 77 509
+ 3981 3968
+ 3980 3982
= 3978 3983
+ 3982 1
= 3985 18
+ 3980 5
= 3748 3987
imp 3986 3988
imp 3984 3989
all 3990
all 3991
* 94 561
+ 3993 3744
+ 3994 17
* 96 561
* 94 509
+ 3996 3997
+ 3998 78
= 3995 3999
+ 3994 1
+ 3998 5
= 4001 4002
imp 82 4003
imp 4000 4004
all 4005
all 4006
all 4007
* 509 584
+ 4009 3993
+ 4010 17
= 4011 79
+ 4010 1
= 4013 84
imp 82 4014
imp 4012 4015
all 4016
all 4017
all 4018
all 4019
spec 92 3712 220
spec 4020 3714 4021
spec 4008 3945 4022
spec 3992 3948 4023
spec 3977 118 4024
spec 3964 124 4025
= 84 3510
+ 1627 119
+ 227 57
+ 4028 4029
+ 1008 117
+ 3956 46
+ 4031 4032
= 4030 4033
imp 4027 4034
= 102 1301
+ 214 123
+ 56 117
+ 4037 4038
+ 116 217
+ 122 57
+ 4040 4041
= 4039 4042
imp 4036 4043
all 4044
all 4045
+ 94 17
+ 96 78
= 4047 4048
+ 3658 120
+ 3655 126
= 4050 4051
imp 4049 4052
all 4053
all 4054
all 4055
+ 509 17
= 4057 79
+ 1126 117
+ 4059 120
+ 122 1122
+ 4061 126
= 4060 4062
imp 4058 4063
all 4064
all 4065
all 4066
all 4067
spec 134 78 220
spec 4068 17 4069
spec 4056 5 4070
spec 4046 1 4071
spec 130 75 4072
spec 4035 77 4073
mp 82 4074 220
mp 3953 4026 4075
+ 361 214
+ 3957 4077
= 4078 1
+ 3947 3944
+ 208 4080
+ 2036 4081
= 1 3961
= 3961 1
+ 2036 3944
+ 3948 4085
+ 3944 3956
+ 3954 4087
= 4088 1
+ 2036 4080
+ 208 4090
+ 3944 1
+ 227 4092
+ 227 1
+ 3944 4094
= 4093 4095
+ 3965 8
+ 3965 1
+ 5 4098
= 4097 4099
all 4100
spec 34 208 220
spec 4101 2036 4102
spec 4096 4080 4103
+ 3947 4085
+ 208 4105
+ 996 4087
+ 227 4107
= 4108 4094
+ 996 4092
+ 996 1
+ 3944 4111
= 4110 4112
+ 1008 8
+ 5 1010
= 4114 4115
all 4116
spec 34 3947 220
spec 4117 2036 4118
spec 4113 3944 4119
refl 4106
law 4121
subst 4109 4105 4090 4120 4122
+ 3954 1
+ 227 4111
= 4124 4125
+ 3965 5
+ 4127 1
= 4128 4097
all 4129
spec 23 208 220
spec 4130 3947 4131
spec 4126 4085 4132
subst 4089 4106 4091 4123 4133
subst 4089 4091 4082 4104 4134
= 3961 4124
= 3564 1
+ 3956 1
+ 1 3956
= 4138 4139
spec 15 3944 220
spec 4140 2036 4141
+ 3944 117
+ 3956 116
= 4144 4138
spec 947 1 948
refl 4143
law 4147
subst 4145 117 2036 4146 4148
+ 1 116
= 3564 4150
spec 219 5 221
refl 118
law 4153
subst 4151 116 3944 4152 4154
subst 4137 4143 3945 4149 4155
subst 4137 3945 4085 4142 4156
refl 3949
law 4158
subst 4136 118 4085 4157 4159
subst 4084 4086 4082 4135 4160
subst 4083 3949 4082 4161 4159
+ 4085 3948
+ 4087 3954
= 4164 1
+ 3944 3948
+ 2036 4166
+ 3956 3954
+ 3944 4168
= 4169 4092
= 4168 1
+ 3944 3947
+ 208 4172
+ 3956 996
+ 227 4174
= 4175 4094
spec 4140 3947 4141
refl 4173
law 4178
subst 4176 4172 4080 4177 4179
+ 3956 4094
+ 227 4138
= 4181 4182
+ 3968 8
+ 3968 1
+ 5 4185
= 4184 4186
all 4187
spec 34 3944 220
spec 4188 208 4189
spec 4183 3947 4190
subst 4171 4173 4081 4180 4191
refl 4167
law 4193
subst 4170 4166 4081 4192 4194
+ 4087 1
+ 3944 4138
= 4196 4197
+ 3956 5
+ 4199 1
+ 3956 8
= 4200 4201
all 4202
spec 23 2036 220
spec 4203 3944 4204
spec 4198 3948 4205
subst 4165 4167 4082 4195 4206
+ 4085 124
+ 4087 4077
= 4209 4196
= 4077 1
+ 3947 208
+ 1 996
= 4111 4213
spec 15 3947 220
spec 4214 208 4215
+ 3947 123
+ 996 214
= 4218 4111
refl 4217
law 4220
subst 4219 123 208 222 4221
+ 1 214
= 4077 4223
spec 947 5 948
refl 124
law 4226
subst 4224 122 3947 4225 4227
subst 4211 4217 4212 4222 4228
subst 4211 4212 3948 4216 4229
refl 4208
law 4231
subst 4210 124 3948 4230 4232
+ 1 4077
= 4078 4234
refl 3946
law 4236
subst 4235 3945 4085 4142 4237
subst 4079 4208 4163 4233 4238
subst 4079 4163 4082 4207 4239
subst 4079 4082 3949 4162 4240
mp 3950 4076 4241
mp 3716 3943 4242
mp 3551 3711 4243
intro 4244
intro 4245
gen 4246
gen 4247
gen 4248
gen 4249
gen 4250
gen 4251
gen 4252
gen 4253
mp 154 3546 4254
intro 4255
+ 1266 122
+ 3564 4257
= 4258 1
* 76 5
* 79 1
+ 4260 4261
* 4048 17
* 1301 5
+ 4263 4264
= 4265 1
* 79 5
+ 4267 4261
* 1301 17
+ 4269 4264
= 4270 1
* 76 1
+ 4267 4272
* 4048 5
+ 4269 4274
= 4275 1
* 1 17
* 5 78
+ 4278 3947
+ 208 4279
+ 4277 4280
+ 378 125
+ 4077 4282
= 1 4283
= 4283 1
+ 4277 4278
+ 3948 4286
+ 4278 1372
+ 3954 4288
= 4289 1
+ 4277 4279
+ 208 4291
+ 4278 1
+ 227 4293
+ 4278 4094
= 4294 4295
spec 4101 4277 4102
spec 4296 4279 4297
+ 3947 4286
+ 208 4299
+ 996 4288
+ 227 4301
= 4302 4094
= 4301 1
+ 3947 4278
+ 4277 4305
+ 996 1372
+ 4278 4307
= 4308 4293
spec 4214 4278 4215
refl 4306
law 4311
subst 4309 4305 4279 4310 4312
+ 996 4293
+ 4278 4111
= 4314 4315
spec 4117 4277 4118
spec 4316 4278 4317
subst 4304 4306 4291 4313 4318
refl 4300
law 4320
subst 4303 4299 4291 4319 4321
spec 4126 4286 4132
subst 4290 4300 4292 4322 4323
subst 4290 4292 4281 4298 4324
+ 3948 126
+ 3954 4282
= 4327 4124
= 4282 1
+ 4278 4277
= 1376 1373
spec 15 4278 220
spec 4331 4277 4332
+ 4278 57
+ 1372 125
= 4335 1376
= 119 1875
spec 53 17 220
spec 4337 1 4338
refl 4334
law 4340
subst 4336 57 4277 4339 4341
+ 1 125
= 4282 4343
spec 2215 5 2216
refl 126
law 4346
subst 4344 125 4278 4345 4347
subst 4329 4334 4330 4342 4348
subst 4329 4330 4286 4333 4349
refl 4326
law 4351
subst 4328 126 4286 4350 4352
+ 1 4282
= 4283 4354
refl 127
law 4356
subst 4355 124 3948 4230 4357
subst 4285 4326 4287 4353 4358
subst 4285 4287 4281 4325 4359
subst 4284 127 4281 4360 4357
+ 4277 208
+ 4279 4362
+ 1372 996
+ 4278 227
+ 4364 4365
= 4366 1
+ 4277 3948
+ 4278 4368
+ 4278 3954
+ 1372 4370
= 4371 1
+ 4278 3948
+ 4277 4373
+ 1372 3954
+ 4278 4375
= 4376 4293
+ 1372 4094
+ 227 1376
= 4378 4379
+ 1377 8
+ 5 1378
= 4381 4382
all 4383
spec 34 4278 220
spec 4384 208 4385
spec 4380 3947 4386
refl 4374
law 4388
subst 4377 4373 4280 4387 4389
+ 1372 4293
+ 4278 1376
= 4391 4392
spec 4384 4277 4385
spec 4393 3948 4394
subst 4372 4374 4281 4390 4395
+ 3947 4362
+ 4278 4397
+ 996 4365
+ 1372 4399
= 4400 1376
= 4399 1
+ 4277 4212
+ 996 227
+ 4278 4404
= 4405 4293
refl 4403
law 4407
subst 4406 4212 3948 4216 4408
spec 4316 208 4317
subst 4402 4403 4368 4409 4410
refl 4398
law 4412
subst 4401 4397 4368 4411 4413
+ 4364 1
+ 1372 4111
= 4415 4416
+ 1377 5
+ 4418 1
= 4419 4381
all 4420
spec 23 4278 220
spec 4421 3947 4422
spec 4417 4362 4423
subst 4367 4398 4369 4414 4424
subst 4367 4369 4281 4396 4425
+ 4279 4272
+ 4364 4274
= 4428 4415
= 4274 1
+ 17 75
* 4431 1
+ 78 96
* 4433 5
= 4434 1
+ 57 123
+ 125 214
= 4437 1
+ 4277 123
+ 4278 214
= 4440 4293
refl 4439
law 4442
subst 4441 123 208 222 4443
= 4437 4223
refl 4436
law 4446
subst 4445 57 4277 4339 4447
subst 4438 4439 4362 4444 4448
* 4433 1
+ 119 217
= 4450 4451
* 84 1
+ 117 46
= 4453 4454
all 4455
spec 67 17 220
spec 4456 75 4457
spec 4452 1 4458
subst 4435 4436 4362 4449 4459
= 4274 51
spec 3325 17 3326
refl 4272
law 4463
subst 4461 76 4431 4462 4464
subst 4430 4432 4362 4460 4465
refl 4427
law 4467
subst 4429 4272 4362 4466 4468
+ 1 4274
= 4275 4470
= 4269 1
+ 78 77
* 4473 5
+ 77 75
* 4475 17
= 4476 1
+ 125 122
+ 378 361
= 4479 1
+ 4278 122
+ 1372 361
= 4482 1376
refl 4481
law 4484
subst 4483 122 3947 4225 4485
+ 1 361
= 4479 4487
refl 4478
law 4489
subst 4488 125 4278 4345 4490
subst 4480 4481 4279 4486 4491
* 4475 1
+ 117 123
= 4493 4494
* 103 1
+ 123 46
= 4496 4497
all 4498
spec 67 78 220
spec 4499 77 4500
spec 4495 5 4501
subst 4477 4478 4279 4492 4502
= 4269 4277
+ 1 75
= 83 4505
spec 15 77 220
spec 4506 78 4507
refl 4267
law 4509
subst 4504 79 4473 4508 4510
subst 4472 4474 4279 4503 4511
refl 4273
law 4513
subst 4471 4267 4279 4512 4514
subst 4276 4427 4363 4469 4515
subst 4276 4363 4281 4426 4516
subst 4276 4281 127 4361 4517
+ 4269 51
= 4270 4519
= 1 4048
refl 76
law 4522
subst 4521 76 79 220 4523
refl 4268
law 4525
subst 4520 79 76 4524 4526
subst 4271 4273 127 4518 4527
+ 4277 4264
= 4265 4529
refl 4262
law 4531
subst 4530 76 79 220 4532
subst 4266 4268 127 4528 4533
* 5 17
+ 4535 3944
+ 2036 4536
+ 1875 4537
= 1 4265
+ 1875 2036
+ 4536 4540
+ 2205 3956
+ 4542 4080
= 4543 1
+ 1875 4085
+ 4535 4545
+ 3947 4087
+ 2205 4547
= 4548 1
+ 4535 4085
+ 1875 4550
+ 2205 4087
+ 3947 4552
+ 3947 1
= 4553 4554
+ 2205 4092
+ 2205 1
+ 3944 4557
= 4556 4558
+ 916 8
+ 916 1
+ 5 4561
= 4560 4562
all 4563
spec 34 4535 220
spec 4564 2036 4565
spec 4559 3944 4566
refl 4551
law 4568
subst 4555 4550 4537 4567 4569
+ 2205 4554
+ 3947 4557
= 4571 4572
spec 4564 1875 4565
spec 4573 4085 4574
subst 4549 4551 4538 4570 4575
+ 3944 4540
+ 4535 4577
+ 3956 4080
+ 2205 4579
= 4580 4557
= 4579 1
+ 1875 3945
+ 3947 3957
= 4584 4554
refl 4583
law 4586
subst 4585 3945 4085 4142 4587
+ 3956 4554
+ 3947 4138
= 4589 4590
spec 4188 1875 4189
spec 4591 2036 4592
subst 4582 4583 4545 4588 4593
refl 4578
law 4595
subst 4581 4577 4545 4594 4596
+ 4542 1
+ 2205 4138
= 4598 4599
+ 920 1
= 4601 4560
all 4602
spec 23 4535 220
spec 4603 3944 4604
spec 4600 4540 4605
subst 4544 4578 4546 4597 4606
subst 4544 4546 4538 4576 4607
+ 4536 4261
+ 4542 4264
= 4610 4598
= 4264 1
* 4473 1
* 4475 5
= 4614 1
+ 119 117
+ 122 116
= 4617 1
+ 1875 117
+ 3947 116
= 4620 4554
refl 4619
law 4622
subst 4621 117 2036 4146 4623
= 4617 4150
spec 2215 1 2216
refl 4616
law 4627
subst 4625 119 1875 4626 4628
subst 4618 4619 4540 4624 4629
spec 4495 1 4501
subst 4615 4616 4540 4630 4631
= 4264 51
refl 4261
law 4634
subst 4633 79 4473 4508 4635
subst 4612 4613 4540 4632 4636
refl 4609
law 4638
subst 4611 4261 4540 4637 4639
+ 1 4264
= 4265 4641
= 4263 1
* 4431 5
* 4433 17
= 4645 1
+ 56 116
+ 1266 137
= 4648 1
+ 4535 116
+ 2205 137
= 4651 4557
refl 4650
law 4653
subst 4652 116 3944 4152 4654
+ 1 137
= 4648 4656
spec 4337 5 4338
refl 4647
law 4659
subst 4657 56 4535 4658 4660
subst 4649 4650 4536 4655 4661
spec 4452 5 4458
subst 4646 4647 4536 4662 4663
= 4263 4277
refl 4260
law 4666
subst 4665 76 4431 4462 4667
subst 4643 4644 4536 4664 4668
subst 4642 4260 4536 4669 4532
subst 4266 4609 4541 4640 4670
subst 4266 4541 4538 4608 4671
subst 4539 4262 4538 4672 4532
+ 1875 4535
+ 4085 4674
+ 3947 2205
+ 4087 4676
= 4677 1
+ 1875 4536
+ 2036 4679
+ 3944 4554
+ 3947 4092
= 4681 4682
+ 5 4138
= 4201 4684
all 4685
spec 34 2036 220
spec 4686 1875 4687
spec 4683 4536 4688
+ 3944 4674
+ 2036 4690
+ 3956 4676
+ 3944 4692
= 4693 4092
= 4692 1
+ 3944 4535
+ 1875 4696
+ 3956 2205
+ 3947 4698
= 4699 4554
spec 4140 4535 4141
refl 4697
law 4702
subst 4700 4696 4536 4701 4703
spec 4591 4535 4592
subst 4695 4697 4679 4704 4705
refl 4691
law 4707
subst 4694 4690 4679 4706 4708
spec 4198 4674 4205
subst 4678 4691 4680 4709 4710
subst 4678 4680 4538 4689 4711
+ 4085 120
+ 4087 4257
= 4714 4196
= 4257 1
+ 4535 1875
+ 1 2205
= 4557 4718
spec 15 4535 220
spec 4719 1875 4720
+ 4535 119
+ 2205 122
= 4723 4557
refl 4722
law 4725
subst 4724 119 1875 4626 4726
+ 1 122
= 4257 4728
refl 120
law 4730
subst 4729 56 4535 4658 4731
subst 4716 4722 4717 4727 4732
subst 4716 4717 4674 4721 4733
refl 4713
law 4735
subst 4715 120 4674 4734 4736
+ 1 4257
= 4258 4738
refl 121
law 4740
subst 4739 118 4085 4157 4741
subst 4259 4713 4675 4737 4742
subst 4259 4675 4538 4712 4743
subst 4259 4538 4262 4673 4744
subst 4259 4262 127 4534 4745
intro 4746
gen 4747
gen 4748
gen 4749
gen 4750
gen 4751
gen 4752
mp 135 4256 4753
intro 4754
+ 857 103
= 4756 1
+ 95 81
+ 3640 84
= 4759 1
+ 97 81
+ 3641 84
= 4762 1
+ 97 18
+ 3641 3510
= 4765 1
+ 75 96
+ 17 4767
+ 5 4768
+ 99 102
= 1 4770
= 4770 1
+ 17 96
+ 5 75
+ 4773 4774
+ 78 94
+ 4776 4773
= 4777 1
+ 5 4767
+ 17 4779
+ 78 25
+ 17 81
= 4781 4782
+ 77 8
+ 5 100
= 4784 4785
all 4786
spec 34 17 220
spec 4787 5 4788
spec 4783 4767 4789
+ 96 4774
+ 17 4791
+ 94 4773
+ 78 4793
= 4794 81
= 4793 1
+ 5 97
+ 17 3641
= 4798 25
+ 94 1
+ 1 94
= 4800 4801
spec 15 96 220
spec 4802 75 4803
refl 4797
law 4805
subst 4799 97 4767 4804 4806
+ 94 25
+ 17 4800
= 4808 4809
+ 509 8
+ 509 1
+ 5 4812
= 4811 4813
all 4814
spec 34 96 220
spec 4815 5 4816
spec 4810 75 4817
subst 4796 4797 4779 4807 4818
refl 4792
law 4820
subst 4795 4791 4779 4819 4821
+ 4776 1
+ 78 4800
= 4823 4824
+ 84 1
= 4826 4784
all 4827
spec 23 17 220
spec 4828 96 4829
spec 4825 4774 4830
subst 4778 4792 4780 4822 4831
subst 4778 4780 4769 4790 4832
+ 4773 103
+ 4776 102
= 4835 4823
spec 3325 5 3326
refl 4834
law 4838
subst 4836 103 4774 4837 4839
+ 1 102
= 4770 4841
spec 4802 17 4803
refl 104
law 4844
subst 4842 102 4773 4843 4845
subst 4772 4834 4775 4840 4846
subst 4772 4775 4769 4833 4847
subst 4771 104 4769 4848 4845
+ 4767 155
+ 96 94
+ 4851 3527
= 4852 1
+ 5 4773
+ 75 4854
+ 17 4776
+ 96 4856
= 4857 1
+ 75 4773
+ 5 4859
+ 96 4776
+ 17 4861
= 4862 25
+ 96 81
+ 78 3324
= 4864 4865
+ 94 8
+ 5 4800
= 4867 4868
all 4869
spec 34 75 220
spec 4870 17 4871
spec 4866 96 4872
refl 4860
law 4874
subst 4863 4859 4768 4873 4875
+ 96 25
+ 17 3324
= 4877 4878
spec 4870 5 4871
spec 4879 4773 4880
subst 4858 4860 4769 4876 4881
+ 96 155
+ 75 4883
+ 94 3527
+ 96 4885
= 4886 3324
= 4885 1
+ 5 102
+ 17 99
= 4890 25
refl 4889
law 4892
subst 4891 102 4773 4843 4893
spec 4810 17 4817
subst 4888 4889 4854 4894 4895
refl 4884
law 4897
subst 4887 4883 4854 4896 4898
+ 4851 1
+ 96 4800
= 4900 4901
+ 94 5
+ 4903 1
= 4904 4867
all 4905
spec 23 75 220
spec 4906 96 4907
spec 4902 155 4908
subst 4853 4884 4855 4899 4909
subst 4853 4855 4769 4882 4910
+ 4767 18
+ 4851 3510
= 4913 4900
refl 4912
law 4915
subst 4914 18 155 3537 4916
+ 1 3510
= 4765 4918
refl 4764
law 4920
subst 4919 97 4767 4804 4921
subst 4766 4912 4850 4917 4922
subst 4766 4850 4769 4911 4923
subst 4766 4769 104 4849 4924
+ 3641 1
= 4926 4765
subst 4927 18 81 3515 4921
subst 4763 4764 104 4925 4928
+ 1 84
= 4930 4762
= 1 3640
refl 95
law 4933
subst 4932 95 97 220 4934
refl 4761
law 4936
subst 4931 97 95 4935 4937
subst 4760 4761 104 4929 4938
+ 77 94
+ 78 4940
+ 1 4941
= 1 4759
+ 4940 156
+ 75 509
+ 5 77
+ 4945 4946
= 4947 1
+ 1 4776
+ 77 4949
+ 77 509
+ 5 4951
+ 75 4952
= 4953 1
+ 77 4776
+ 1 4955
+ 75 4951
+ 5 4957
= 4958 8
+ 75 100
+ 77 83
= 4960 4961
+ 96 8
+ 5 3324
= 4963 4964
all 4965
spec 34 77 220
spec 4966 78 4967
spec 4962 94 4968
refl 4956
law 4970
subst 4959 4955 4941 4969 4971
+ 75 8
+ 5 83
= 4973 4974
spec 4966 1 4967
spec 4975 4776 4976
subst 4954 4956 4942 4972 4977
+ 94 156
+ 77 4979
+ 509 4946
+ 75 4981
= 4982 83
= 4981 1
+ 1 99
+ 5 857
= 4986 8
+ 1 509
= 4812 4988
spec 15 94 220
spec 4989 78 4990
refl 4985
law 4992
subst 4987 99 4776 4991 4993
+ 561 8
+ 561 1
+ 5 4996
= 4995 4997
all 4998
spec 34 94 220
spec 4999 1 5000
spec 4814 78 5001
subst 4984 4985 4949 4994 5002
refl 4980
law 5004
subst 4983 4979 4949 5003 5005
+ 4945 1
+ 75 4812
= 5007 5008
+ 96 5
+ 5010 1
= 5011 4963
all 5012
spec 23 77 220
spec 5013 94 5014
spec 5009 156 5015
subst 4948 4980 4950 5006 5016
subst 4948 4950 4942 4978 5017
+ 4940 81
+ 4945 84
= 5020 5007
refl 5019
law 5022
subst 5021 81 156 3532 5023
= 4759 4930
spec 4989 77 4990
refl 4758
law 5027
subst 5025 95 4940 5026 5028
subst 4760 5019 4944 5024 5029
subst 4760 4944 4942 5018 5030
subst 4943 4758 4942 5031 5028
+ 4776 3529
+ 4951 4774
= 5034 1
+ 1 4940
+ 78 5036
all 4975
spec 34 78 220
spec 5038 1 5039
spec 4786 4940 5040
+ 94 3529
+ 78 5042
+ 509 4774
+ 77 5044
= 5045 100
= 5044 1
+ 1 95
+ 5 3640
= 5049 8
refl 5048
law 5051
subst 5050 95 4940 5026 5052
spec 4814 77 5001
subst 5047 5048 5036 5053 5054
refl 5043
law 5056
subst 5046 5042 5036 5055 5057
+ 4951 1
+ 77 4812
= 5059 5060
+ 103 1
= 5062 4973
all 5063
spec 23 78 220
spec 5064 94 5065
spec 5061 3529 5066
subst 5035 5043 5037 5058 5067
subst 5035 5037 4942 5041 5068
+ 4776 100
+ 4951 103
= 5071 5059
spec 4506 1 4507
refl 5070
law 5074
subst 5072 100 3529 5073 5075
+ 1 103
= 4756 5077
refl 101
law 5079
subst 5078 99 4776 4991 5080
subst 4757 5070 5033 5076 5081
subst 4757 5033 4942 5069 5082
subst 4757 4942 4758 5032 5083
subst 4757 4758 104 4939 5084
intro 5085
intro 5086
gen 5087
gen 5088
gen 5089
gen 5090
gen 5091
gen 5092
gen 5093
gen 5094
mp 115 4755 5095
intro 5096
+ 83 3510
+ 84 3510
= 5098 5099
+ 76 1
= 5011 5101
= 5010 76
imp 5102 5103
+ 4047 1
= 5105 8
= 4047 5
imp 5106 5107
all 5108
spec 40 83 220
spec 5109 84 5110
spec 5104 3510 5111
mp 5100 5112 220
intro 5113
+ 5010 79
= 5115 1
+ 76 81
+ 4048 84
= 5118 1
+ 79 18
+ 1301 3510
= 5121 1
+ 17 4473
+ 5 5123
+ 76 79
= 1 5125
= 5125 1
+ 4946 3527
+ 4431 4473
= 5129 1
+ 77 3527
+ 5 5131
+ 75 4473
+ 17 5133
= 5134 25
= 5133 1
+ 17 79
+ 78 1301
= 5138 81
refl 5137
law 5140
subst 5139 79 4473 4508 5141
+ 75 81
+ 78 83
= 5143 5144
spec 4966 17 4967
spec 5145 78 5146
subst 5136 5137 5123 5142 5147
refl 5132
law 5149
subst 5135 5131 5123 5148 5150
+ 4431 1
+ 17 83
= 5152 5153
+ 78 5
+ 5155 1
+ 78 8
= 5156 5157
all 5158
spec 23 5 220
spec 5159 77 5160
spec 5154 3527 5161
subst 5130 5132 5124 5151 5162
+ 4946 3510
+ 4431 79
= 5165 5152
spec 3530 17 3531
refl 5164
law 5168
subst 5166 3510 3527 5167 5169
+ 1 79
= 5125 5171
spec 4506 5 4507
refl 5099
law 5174
subst 5172 84 4946 5173 5175
subst 5127 5164 5128 5170 5176
subst 5127 5128 5124 5163 5177
subst 5126 5099 5124 5178 5175
+ 4473 155
+ 4475 3527
= 5181 1
+ 17 77
+ 5 5183
+ 78 5184
+ 78 75
+ 17 5186
+ 77 5187
= 5188 1
+ 78 5183
+ 5 5190
+ 77 5186
+ 17 5192
= 5193 25
+ 77 81
+ 78 100
= 5195 5196
spec 5038 17 5039
spec 5197 77 5198
refl 5191
law 5200
subst 5194 5190 5123 5199 5201
+ 77 25
+ 17 100
= 5203 5204
spec 5038 5 5039
spec 5205 5183 5206
subst 5189 5191 5124 5202 5207
+ 77 155
+ 78 5209
+ 75 3527
+ 77 5211
= 5212 100
= 5211 1
+ 77 17
+ 5 5215
+ 75 78
+ 17 5217
= 5218 25
spec 4506 17 4507
refl 5216
law 5221
subst 5219 5215 5183 5220 5222
+ 75 25
= 5224 5153
spec 4966 5 4967
spec 5225 17 5226
subst 5214 5216 5184 5223 5227
refl 5210
law 5229
subst 5213 5209 5184 5228 5230
+ 4475 1
= 5232 4961
spec 5064 77 5065
spec 5233 155 5234
subst 5182 5210 5185 5231 5235
subst 5182 5185 5124 5208 5236
+ 4473 18
+ 4475 3510
= 5239 5232
refl 5238
law 5241
subst 5240 18 155 3537 5242
= 5121 4918
refl 5120
law 5245
subst 5244 79 4473 4508 5246
subst 5122 5238 5180 5243 5247
subst 5122 5180 5124 5237 5248
subst 5122 5124 5099 5179 5249
= 4930 5121
+ 1301 1
= 5252 5121
subst 5253 18 81 3515 5246
subst 5251 79 76 4524 5254
subst 5119 5120 5099 5250 5255
+ 1 5187
= 1 5118
+ 4431 156
+ 4433 4946
= 5260 1
+ 1 5186
+ 17 5262
+ 5 81
= 5157 5264
spec 4787 1 4788
spec 5265 5186 5266
+ 75 156
+ 17 5268
+ 96 4946
+ 78 5270
= 5271 81
= 5270 1
+ 1 5217
+ 5 825
= 5275 8
spec 3325 78 3326
refl 5274
law 5278
subst 5276 5217 5186 5277 5279
spec 4870 1 4871
spec 4965 78 5281
subst 5273 5274 5262 5280 5282
refl 5269
law 5284
subst 5272 5268 5262 5283 5285
+ 4433 1
= 5287 4865
spec 4828 75 4829
spec 5288 156 5289
subst 5261 5269 5263 5286 5290
subst 5261 5263 5257 5267 5291
+ 4431 81
+ 4433 84
= 5294 5287
refl 5293
law 5296
subst 5295 81 156 3532 5297
= 5118 4930
refl 5117
law 5300
subst 5299 76 4431 4462 5301
subst 5119 5293 5259 5298 5302
subst 5119 5259 5257 5292 5303
subst 5258 5117 5257 5304 5301
+ 4505 3527
+ 5 96
+ 5307 4473
= 5308 1
+ 1 5211
+ 96 4473
+ 5 5311
= 5312 8
= 5311 1
+ 78 825
= 5315 81
refl 5218
law 5317
subst 5316 5217 5186 5277 5318
spec 4866 78 4872
subst 5314 5218 5187 5319 5320
refl 5310
law 5322
subst 5313 5211 5187 5321 5323
+ 5307 1
= 5325 4964
spec 23 1 220
spec 22 75 5327
spec 5326 3527 5328
subst 5309 5310 5257 5324 5329
+ 4505 3510
+ 5307 79
= 5332 5325
refl 5331
law 5334
subst 5333 3510 3527 5167 5335
= 5115 5171
spec 3325 1 3326
refl 5098
law 5339
subst 5337 83 4505 5338 5340
subst 5116 5331 5306 5336 5341
subst 5116 5306 5257 5330 5342
subst 5116 5257 5117 5305 5343
subst 5116 5117 5099 5256 5344
mp 5100 5114 5345
intro 5346
intro 5347
gen 5348
gen 5349
gen 5350
gen 5351
gen 5352
gen 5353
mp 93 5097 5354
intro 5355
s 1
* 56 5357
* 5 5357
* 17 5359
= 5358 5360
imp 71 5361
all 5362
* 46 0
* 5 177
= 5364 5365
ind 71
* 56 0
= 5368 1
= 0 1
= 200 57
= 1 187
refl 177
law 5373
subst 5372 177 0 288 5374
refl 187
law 5376
subst 5371 0 177 5375 5377
= 1 200
subst 5379 187 0 339 5377
subst 5370 187 5365 5378 5380
mul0 46
law 5382
subst 5369 0 5365 5381 5383
mp 5366 5367 5384
* 1266 6
= 5386 1
+ 69 56
* 1266 5
+ 5389 1266
= 5390 1
+ 70 56
* 78 56
+ 5393 1266
= 5394 1
+ 46 5
* 17 5396
+ 56 17
* 78 5398
= 5399 119
* 17 6
= 1 5401
mulS 5 1
law 5403
refl 5359
law 5405
subst 5402 5359 5396 5404 5406
refl 5397
law 5408
subst 5400 5396 5359 5407 5409
= 1 5399
+ 56 1
* 78 5412
+ 5393 119
= 5413 5414
* 77 8
+ 122 117
= 5416 5417
all 5418
spec 61 17 220
spec 5419 46 5420
spec 5415 5 5421
subst 5411 5397 5392 5422 5409
subst 5395 5397 5360 5410 5423
+ 1 1266
= 5390 5425
refl 5388
law 5427
subst 5426 69 70 220 5428
subst 5391 5392 5360 5424 5429
mulS 56 1
law 5431
subst 5387 5388 5360 5430 5432
intro 5433
gen 5434
mp 5363 5385 5435
gen 5436
gen 5437
mp 74 5356 5438
intro 5439
* 3510 5
= 5441 1
* 1 18
* 5 3510
= 5444 1
+ 4277 51
+ 4278 4535
= 5447 1
+ 57 51
+ 125 4535
+ 125 1
= 5450 5451
spec 53 1 220
spec 52 5 5453
refl 5449
law 5455
subst 5452 51 46 5454 5456
+ 1 4535
= 5447 5458
spec 52 17 5453
refl 5446
law 5461
subst 5459 4277 57 5460 5462
subst 5448 5449 64 5457 5463
* 5 81
+ 4278 46
= 5465 5466
spec 61 1 220
spec 60 17 5468
spec 5467 5 5469
subst 5445 5446 64 5464 5470
* 3510 1
* 1 3510
= 5472 5473
spec 53 18 220
spec 5474 1 5475
subst 5442 5443 64 5471 5476
gen 5477
gen 5478
gen 5479
mp 68 5440 5480
intro 5481
+ 5 5357
* 17 5483
* 17 5357
+ 56 5485
= 5484 5486
imp 59 5487
all 5488
* 5 262
+ 46 187
= 5490 5491
ind 59
+ 5 0
* 17 5494
= 5495 1
= 56 1
+ 46 0
+ 56 0
= 5499 5412
refl 5498
law 5501
subst 5500 0 187 5380 5502
= 1 5499
add0 46
law 5505
subst 5504 5498 46 5506 5502
subst 5497 5498 5491 5503 5507
= 5495 57
add0 1
law 5510
refl 5490
law 5512
subst 5509 262 1 5511 5513
subst 5496 46 5491 5508 5514
mp 5492 5493 5515
+ 17 6
* 78 5517
= 5518 1
* 17 9
s 18
* 78 5521
= 5522 1
+ 55 17
* 78 18
+ 5525 78
= 5526 1
+ 58 17
+ 1266 125
+ 5529 78
= 5530 1
+ 57 17
+ 56 5532
+ 125 78
+ 1266 5534
+ 1266 1
= 5535 5536
* 78 6
= 1 5538
mulS 17 1
law 5540
refl 5485
law 5542
subst 5539 5485 5532 5541 5543
refl 5533
law 5545
subst 5537 5532 5485 5544 5546
+ 5529 1
+ 1266 5451
= 5548 5549
+ 913 1
+ 370 8
= 5551 5552
all 5553
spec 23 56 220
spec 5554 57 5555
spec 5550 17 5556
subst 5531 5533 5486 5547 5557
= 5526 156
refl 5524
law 5560
subst 5559 55 58 220 5561
subst 5527 5528 5486 5558 5562
mulS 17 8
law 5564
subst 5523 5524 5486 5563 5565
= 5518 119
addS 5 1
law 5568
refl 5484
law 5570
subst 5567 5483 9 5569 5571
subst 5519 5520 5486 5566 5572
intro 5573
gen 5574
mp 5489 5516 5575
gen 5576
gen 5577
mp 62 5482 5578
intro 5579
* 5357 5
= 5359 5581
imp 52 5582
all 5583
= 177 42
ind 52
= 187 1
= 1 186
refl 42
law 5589
subst 5588 42 0 294 5590
subst 5587 0 42 5591 288
mp 5585 5586 5592
= 5401 1
= 5398 1
+ 51 5
* 6 17
= 1 5597
spec 49 1 220
spec 48 5 5599
refl 5581
law 5601
subst 5598 5581 5596 5600 5602
= 5398 927
refl 5396
law 5605
subst 5604 46 51 220 5606
subst 5595 5596 5581 5603 5607
subst 5594 5396 5581 5608 5404
intro 5609
gen 5610
mp 5584 5593 5611
gen 5612
mp 54 5580 5613
intro 5614
* 6 5357
+ 5359 5357
= 5616 5617
imp 48 5618
all 5619
* 5357 0
+ 177 0
= 5621 5622
ind 48
* 6 0
= 5625 1
+ 187 0
= 1 5627
add0 177
law 5629
refl 5622
law 5631
subst 5628 5622 177 5630 5632
subst 5370 177 5622 5633 5375
mul0 5357
law 5635
subst 5626 0 5622 5634 5636
mp 5623 5624 5637
s 17
* 5639 6
= 5640 1
+ 45 6
* 5639 5
+ 5643 5639
= 5644 1
+ 47 6
+ 56 5
+ 5647 5639
= 5648 1
+ 47 5
s 5650
+ 5647 17
s 5652
= 5653 1
+ 5396 1
s 5655
+ 5398 5
s 5657
= 5658 1
+ 5396 5357
+ 5398 6
+ 1 6
= 5661 5662
refl 5660
law 5664
subst 5663 5396 5359 5407 5665
= 1 5661
addS 5396 1
law 5668
subst 5667 5660 5656 5669 5665
subst 5659 5660 5617 5666 5670
= 5653 5357
+ 5647 1
+ 5412 5
= 5673 5674
+ 1266 5
+ 5676 1
+ 5536 5
= 5677 5678
all 5679
spec 29 46 220
spec 5680 1 5681
spec 5675 5 5682
refl 5651
law 5684
subst 5672 5650 5655 5683 5685
subst 5654 5656 5617 5671 5686
addS 47 5
law 5688
subst 5649 5651 5617 5687 5689
+ 1 5639
= 5644 5691
refl 5642
law 5693
subst 5692 45 47 220 5694
subst 5645 5646 5617 5690 5695
mulS 6 1
law 5697
subst 5641 5642 5617 5696 5698
intro 5699
gen 5700
mp 5620 5638 5701
gen 5702
mp 50 5615 5703
intro 5704
* 0 5357
= 5706 0
imp 43 5707
all 5708
= 172 0
ind 43
mp 5710 5711 278
* 0 6
= 5713 1
+ 42 0
+ 186 0
= 5716 1
add0 42
law 5718
subst 5717 42 0 220 5719
mulS 0 1
law 5721
subst 5714 5715 0 5720 5722
intro 5723
gen 5724
mp 5709 5712 5725
mp 44 5705 5726
intro 5727
+ 17 5357
= 5729 5483
imp 5730 37
imp 38 5731
all 5732
= 5494 262
= 5 1
imp 5734 5735
ind 38
= 17 1
+ 17 0
= 5739 1
subst 5740 262 1 5511 220
= 1 5739
add0 5
law 5743
refl 5494
law 5745
subst 5742 5494 5 5744 5746
subst 5738 5494 1 5741 5747
intro 5748
mp 5736 5737 5749
s 25
= 5751 9
inj 25 8
law 5753
s 5155
= 5755 1
+ 78 6
= 5757 1
subst 5758 5483 9 5569 220
= 1 5757
addS 17 1
law 5761
refl 5729
law 5763
subst 5760 5729 5751 5762 5764
subst 5756 5729 9 5759 5765
mp 5752 5754 5766
mp 36 220 5767
intro 5768
intro 5769
gen 5770
mp 5733 5750 5771
gen 5772
gen 5773
mp 41 5728 5774
intro 5775
+ 78 18
= 5777 1
+ 3510 5
= 5779 1
+ 155 1
+ 3527 1
= 5782 4782
spec 5159 17 5160
spec 5783 1 5784
= 5779 13
refl 19
law 5787
subst 5786 18 155 3537 5788
subst 5780 5781 31 5785 5789
= 1 5779
+ 3510 1
= 5792 4781
spec 4828 5 4829
spec 5793 1 5794
subst 5791 19 20 5795 5788
subst 5778 19 31 5790 5796
gen 5797
gen 5798
gen 5799
mp 35 5776 5800
intro 5801
+ 17 13
+ 5155 17
= 1 5804
spec 4828 1 4829
spec 5158 5 5806
refl 26
law 5808
subst 5805 26 5803 5807 5809
= 5777 81
= 25 927
spec 15 5 220
spec 5812 1 5813
refl 20
law 5815
subst 5811 8 13 5814 5816
subst 5778 5803 26 5810 5817
subst 5780 20 26 5818 5795
gen 5819
gen 5820
gen 5821
mp 30 5802 5822
intro 5823
+ 18 5357
+ 17 5483
= 5825 5826
imp 21 5827
all 5828
+ 8 0
+ 5 262
= 5830 5831
ind 21
+ 18 0
= 5834 1
= 18 25
= 1 5494
refl 262
law 5838
subst 5837 262 1 5511 5839
refl 8
law 5841
subst 5836 1 262 5840 5842
add0 8
law 5844
subst 5835 8 5831 5843 5845
mp 5832 5833 5846
+ 3510 6
= 5848 1
s 19
s 5779
= 5851 1
s 20
s 5777
= 5854 1
+ 17 9
+ 78 5521
= 5857 81
= 1 5517
refl 5483
law 5860
subst 5859 5483 9 5569 5861
refl 5856
law 5863
subst 5858 9 5483 5862 5864
= 1 5857
addS 17 8
law 5867
subst 5866 5856 5853 5868 5864
subst 5855 5856 5826 5865 5869
= 5851 5357
refl 5850
law 5872
subst 5871 19 20 220 5873
subst 5852 5853 5826 5870 5874
addS 18 1
law 5876
subst 5849 5850 5826 5875 5877
intro 5878
gen 5879
mp 5829 5847 5880
gen 5881
gen 5882
mp 24 5824 5883
intro 5884
+ 5357 5
= 5483 5886
imp 14 5887
all 5888
= 262 2
ind 14
= 5494 1
= 1 773
spec 3 1 220
refl 2
law 5895
subst 5893 2 1 5894 5896
subst 5892 1 2 5897 5511
mp 5890 5891 5898
= 5517 1
= 5521 1
s 13
+ 6 17
= 1 5903
spec 11 1 220
spec 10 5 5905
refl 5886
law 5907
subst 5904 5886 5902 5906 5908
= 5521 5357
refl 9
law 5911
subst 5910 8 13 220 5912
subst 5901 5902 5886 5909 5913
subst 5900 9 5886 5914 5569
intro 5915
gen 5916
mp 5889 5899 5917
gen 5918
mp 16 5885 5919
intro 5920
+ 6 5357
s 5483
= 5922 5923
imp 10 5924
all 5925
+ 5357 0
s 262
= 5927 5928
ind 10
+ 6 0
= 5931 1
= 6 5357
refl 5357
law 5934
subst 5933 1 262 5840 5935
add0 5357
law 5937
subst 5932 5357 5928 5936 5938
mp 5929 5930 5939
+ 5639 6
= 5941 1
s 7
+ 5639 5
s 5944
= 5945 1
s 9
s 5521
= 5948 5357
refl 5947
law 5950
subst 5949 9 5483 5862 5951
= 5945 5357
refl 5943
law 5954
subst 5953 7 9 220 5955
subst 5946 5947 5923 5952 5956
addS 6 1
law 5958
subst 5942 5943 5923 5957 5959
intro 5960
gen 5961
mp 5926 5940 5962
gen 5963
mp 12 5921 5964
intro 5965
+ 0 5357
= 5967 5357
imp 3 5968
all 5969
= 281 0
ind 3
mp 5971 5972 283
+ 0 6
= 5974 1
s 2
s 773
= 5977 5357
refl 5976
law 5979
subst 5978 2 1 220 5980
addS 0 1
law 5982
subst 5975 5976 5357 5981 5983
intro 5984
gen 5985
mp 5970 5973 5986
mp 4 5966 5987"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n1 * n3) + n5) = n2) → ((((n1 * n2) + n4) = (n0 * n3)) → (((n2 * n2) = (n0 * (n3 * n3))) → ((n4 * n4) = (n0 * (n5 * n5)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n1 * n3) + n5) = n2) → ((((n1 * n2) + n4) = (n0 * n3)) → (((n2 * n2) = (n0 * (n3 * n3))) → ((n4 * n4) = (n0 * (n5 * n5)))))))))))) :=
  exportedNegative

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
