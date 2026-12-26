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
all 28
s 13
+ 30 3
= 31 0
bot
imp 32 33
all 34
imp 35 33
s 0
+ 37 3
s 5
* 39 39
= 38 40
imp 41 33
all 42
imp 43 33
z
s 45
+ 46 3
= 47 8
imp 48 33
all 49
imp 50 33
* 5 18
= 17 52
s 8
+ 54 3
= 55 5
imp 56 33
all 57
imp 58 33
imp 20 33
imp 59 60
imp 61 33
imp 62 33
imp 51 63
imp 64 33
imp 65 33
all 66
imp 67 33
imp 68 33
all 69
imp 70 33
imp 53 71
imp 51 72
imp 44 73
imp 36 74
all 75
all 76
all 77
all 78
imp 29 79"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
+ 130 1
= 154 18
imp 155 89
all 156
imp 157 89
imp 158 112
all 159
all 160
all 161
s 17
+ 163 1
= 164 6
imp 165 89
all 166
imp 167 89
imp 103 168
all 169
all 170
= 7 5
imp 172 89
all 173
imp 174 89
imp 175 89
all 176
= 1 0
imp 178 89
s 1
= 5 180
imp 181 89
all 182
imp 183 89
imp 179 184
all 185
imp 103 89
= 8 17
imp 188 89
all 189
imp 190 89
imp 187 191
all 192
all 193
imp 99 89
= 164 5
imp 196 89
all 197
imp 198 89
imp 195 199
imp 103 200
all 201
all 202
= 7 17
imp 204 89
all 205
imp 206 89
imp 187 207
all 208
all 209
s 122
+ 211 1
= 212 107
imp 213 89
all 214
imp 215 89
+ 51 1
= 217 17
imp 218 89
all 219
imp 220 89
s 141
+ 222 1
= 223 143
imp 224 89
all 225
imp 226 89
imp 103 227
imp 221 228
imp 216 229
all 230
all 231
all 232
all 233
= 217 5
imp 235 89
all 236
imp 237 89
= 217 69
imp 239 89
all 240
imp 241 89
imp 238 242
imp 221 243
all 244
all 245
s 143
+ 247 1
= 248 69
imp 249 89
all 250
imp 251 89
s 107
+ 253 1
= 254 17
imp 255 89
all 256
imp 257 89
imp 252 258
all 259
all 260
all 261
= 217 6
imp 263 89
all 264
imp 265 89
all 266
imp 238 101
imp 268 89
imp 269 89
all 270
imp 271 89
imp 199 272
all 273
all 274
s 130
+ 276 1
= 277 18
imp 278 89
all 279
imp 280 89
imp 281 258
all 282
all 283
all 284
= 142 107
* 122 107
+ 287 5
v n5
* 289 17
= 288 290
* 107 107
* 17 17
* 289 293
= 292 294
* 5 5
* 1 1
* 289 297
= 296 298
imp 295 299
imp 291 300
imp 286 301
all 302
all 303
all 304
all 305
all 306
all 307
imp 308 308
= 248 17
imp 310 89
all 311
imp 312 89
* 253 5
= 164 314
imp 315 89
all 316
imp 317 89
* 107 17
s 319
+ 320 1
* 122 5
= 321 322
imp 323 89
all 324
imp 325 89
+ 143 1
= 327 17
imp 328 89
imp 238 329
imp 330 89
imp 331 89
all 332
= 223 5
imp 334 89
all 335
imp 336 89
= 142 5
imp 338 89
imp 238 339
imp 340 89
imp 341 89
all 342
imp 343 89
imp 337 344
hyp
spec 274 70 346
spec 345 5 347
mp 313 348 346
= 7 122
imp 350 89
all 351
imp 352 89
v n6
* 354 297
= 296 355
imp 356 89
imp 353 357
imp 358 89
imp 359 89
imp 238 360
imp 361 89
imp 362 89
all 363
imp 364 89
imp 365 89
all 366
imp 367 89
+ 287 1
= 369 290
imp 370 89
imp 238 371
imp 372 89
imp 373 89
all 374
s 287
+ 376 1
= 377 290
imp 378 89
all 379
imp 380 89
* 289 122
s 382
+ 383 1
= 384 5
imp 385 89
all 386
imp 387 89
+ 382 1
= 389 5
imp 390 89
imp 238 391
imp 392 89
imp 393 89
all 394
imp 395 89
imp 388 396
spec 274 319 346
spec 397 322 398
mp 381 399 346
= 7 289
imp 401 89
all 402
imp 403 89
v n7
* 405 297
= 296 406
imp 407 89
imp 404 408
imp 409 89
imp 410 89
imp 238 411
imp 412 89
imp 413 89
all 414
imp 415 89
imp 416 89
all 417
imp 418 89
spec 417 1 346
= 164 107
imp 421 89
all 422
imp 423 89
* 289 296
= 297 425
imp 426 89
imp 424 427
imp 428 89
imp 429 89
imp 221 430
imp 431 89
spec 363 5 346
mp 221 346 346
* 289 107
+ 17 435
s 436
+ 437 1
+ 107 435
= 438 439
imp 440 89
all 441
imp 442 89
+ 122 5
= 277 444
imp 445 89
all 446
imp 447 89
= 254 122
imp 449 89
all 450
imp 451 89
imp 448 452
s 444
+ 454 1
= 455 18
imp 456 89
all 457
imp 458 89
= 212 17
imp 460 89
all 461
imp 462 89
imp 459 463
all 464
spec 284 5 346
spec 465 17 466
spec 453 141 467
= 212 439
imp 469 89
all 470
imp 471 89
= 438 211
imp 473 89
all 474
imp 475 89
* 354 122
+ 107 477
s 478
+ 479 1
s 289
= 480 481
imp 482 89
all 483
imp 484 89
+ 481 1
= 486 5
imp 487 89
all 488
imp 489 89
= 480 5
imp 491 89
all 492
imp 493 89
imp 490 494
imp 485 495
+ 17 141
* 405 289
+ 122 498
s 499
+ 500 1
= 501 17
imp 502 89
all 503
imp 504 89
= 501 5
imp 506 89
all 507
imp 508 89
imp 103 509
imp 505 510
all 511
+ 5 141
s 513
spec 120 514 346
spec 512 253 515
spec 496 497 516
= 514 253
= 437 1
imp 519 494
spec 105 514 346
spec 520 253 521
= 437 180
+ 141 5
= 1 122
+ 435 17
= 1 526
refl 524
law 528
subst 527 524 107 346 529
refl 107
law 531
subst 525 107 524 530 532
* 17 122
+ 5 534
+ 51 535
s 524
s 526
= 1 538
= 538 1
+ 535 51
* 107 289
+ 17 542
+ 543 51
= 544 1
+ 51 534
+ 5 546
+ 17 217
+ 51 25
= 548 549
+ 107 8
+ 5 108
= 551 552
all 553
spec 34 5 346
spec 554 51 555
spec 550 534 556
+ 534 51
+ 5 558
+ 542 51
+ 17 560
= 561 25
+ 542 1
+ 1 542
= 563 564
spec 15 534 346
spec 565 51 566
refl 559
law 568
subst 562 558 546 567 569
+ 543 1
+ 17 563
= 571 572
= 154 551
all 574
spec 23 5 346
spec 575 534 576
spec 573 51 577
subst 545 559 547 570 578
subst 545 547 536 557 579
s 535
= 1 544
+ 535 0
s 583
+ 543 0
s 585
= 586 180
add0 535
law 588
refl 584
law 590
subst 587 583 535 589 591
addS 535 0
law 593
subst 545 584 581 592 594
refl 541
law 596
subst 582 541 581 595 597
= 538 180
= 526 1
+ 534 5
spec 565 5 566
= 526 42
* 289 1
* 1 289
= 604 605
spec 66 122 346
spec 606 17 607
subst 603 141 534 608 529
subst 600 601 535 602 609
refl 537
law 611
subst 599 524 535 610 612
subst 540 581 541 598 613
subst 540 541 536 580 614
subst 539 537 536 615 612
= 436 25
refl 513
law 618
subst 617 141 534 608 619
refl 514
law 621
subst 523 513 535 620 622
subst 519 581 541 598 623
subst 519 541 536 580 624
subst 519 536 537 616 625
subst 523 524 107 533 626
mp 518 522 627
mp 476 517 628
* 481 107
+ 630 1
= 631 439
imp 632 89
all 633
imp 634 89
= 212 630
imp 636 89
all 637
imp 638 89
s 354
* 640 122
= 486 641
imp 642 89
all 643
imp 644 89
+ 641 1
= 646 5
imp 647 89
all 648
imp 649 89
imp 650 490
imp 645 651
+ 640 1
= 653 17
imp 654 89
all 655
imp 656 89
= 653 5
imp 658 89
all 659
imp 660 89
imp 103 661
imp 657 662
all 663
* 211 17
spec 120 253 346
spec 664 665 666
spec 652 497 667
mp 639 668 346
= 665 497
= 630 1
imp 671 650
spec 105 665 346
spec 672 497 673
+ 17 534
= 1 439
= 439 108
refl 497
law 678
subst 677 141 534 608 679
subst 676 497 675 680 679
+ 51 122
* 682 17
+ 51 289
* 684 107
= 685 1
* 51 17
+ 687 141
* 51 107
+ 689 435
= 690 1
+ 1 435
= 690 692
spec 56 17 346
refl 688
law 695
subst 693 687 17 694 696
subst 691 497 675 680 697
* 684 1
+ 55 604
= 699 700
+ 51 5
* 702 1
+ 55 59
= 703 704
all 705
spec 80 51 346
spec 706 122 707
spec 701 17 708
subst 686 688 675 698 709
* 1 107
= 630 711
= 481 1
+ 122 51
+ 289 1
+ 1 289
= 715 716
spec 15 122 346
spec 717 51 718
+ 289 51
= 1 720
= 720 1
+ 122 0
s 723
+ 289 0
s 725
= 726 180
add0 122
law 728
refl 724
law 730
subst 727 723 122 729 731
addS 122 0
law 733
subst 722 724 211 732 734
refl 714
law 736
subst 721 714 211 735 737
subst 713 714 682 719 738
refl 665
law 740
subst 712 211 682 739 741
subst 671 683 675 710 742
subst 671 675 497 681 743
mp 670 674 744
mp 635 669 745
mp 472 629 746
mp 443 468 747
mp 424 346 748
= 524 107
+ 435 1
= 751 122
+ 382 5
* 354 107
= 753 754
* 122 122
* 354 292
= 756 757
imp 758 356
imp 755 759
imp 752 760
+ 477 1
= 762 289
* 354 289
+ 764 5
* 405 122
= 765 766
* 289 289
* 405 756
= 768 769
imp 770 407
imp 767 771
imp 763 772
all 773
* 405 17
+ 775 1
= 776 354
* 405 354
+ 778 5
v n8
* 780 17
= 779 781
* 354 354
* 780 293
= 783 784
* 780 297
= 296 786
imp 785 787
imp 782 788
imp 777 789
all 790
all 791
+ 781 1
= 793 107
* 780 107
+ 795 5
v n9
* 797 17
= 796 798
* 797 293
= 292 800
* 797 297
= 296 802
imp 801 803
imp 799 804
imp 794 805
all 806
all 807
all 808
v n10
* 810 17
= 288 811
* 810 293
= 292 813
* 810 297
= 296 815
imp 814 816
imp 812 817
imp 286 818
all 819
all 820
all 821
all 822
mp 308 346 346
spec 307 289 824
spec 823 122 825
spec 809 107 826
spec 792 17 827
spec 774 1 828
spec 761 5 829
mp 750 830 346
mp 370 831 346
mp 295 832 346
mp 426 749 833
intro 834
mp 429 434 835
intro 836
mp 432 433 837
intro 838
mp 365 420 839
intro 840
intro 841
mp 370 346 346
intro 843
intro 844
mp 372 346 845
intro 846
dne 847
mp 370 842 848
intro 849
mp 238 346 346
intro 851
intro 852
mp 372 346 853
intro 854
dne 855
mp 238 850 856
intro 857
mp 373 858 346
mp 419 346 859
intro 860
gen 861
mp 375 400 862
intro 863
dne 864
intro 865
mp 328 346 346
intro 867
intro 868
mp 330 346 869
intro 870
dne 871
mp 328 866 872
intro 873
mp 330 346 853
intro 875
dne 876
mp 238 874 877
intro 878
mp 331 879 346
mp 368 346 880
intro 881
gen 882
mp 333 349 883
intro 884
dne 885
intro 886
* 319 5
s 888
+ 889 1
* 322 5
= 890 891
imp 892 89
all 893
imp 894 89
* 287 5
s 896
+ 897 1
* 290 5
= 898 899
imp 900 89
all 901
imp 902 89
imp 903 381
* 382 5
s 905
+ 906 1
= 907 69
imp 908 89
all 909
imp 910 89
= 384 17
imp 912 89
all 913
imp 914 89
imp 911 915
all 916
* 107 1
spec 261 69 346
spec 917 918 919
spec 904 1 920
* 143 17
s 922
+ 923 1
= 924 891
imp 925 89
all 926
imp 927 89
= 890 923
imp 929 89
all 930
imp 931 89
* 287 17
s 933
+ 934 1
* 141 107
s 936
= 935 937
imp 938 89
all 939
imp 940 89
+ 937 1
= 942 5
imp 943 89
all 944
imp 945 89
= 935 5
imp 947 89
all 948
imp 949 89
imp 946 950
imp 941 951
* 918 1
* 382 107
s 954
+ 955 1
= 956 17
imp 957 89
all 958
imp 959 89
= 956 5
imp 961 89
all 962
imp 963 89
imp 103 964
imp 960 965
all 966
* 70 5
s 968
s 82
spec 120 970 346
spec 967 969 971
spec 952 953 972
= 970 969
= 889 1
imp 975 950
spec 105 970 346
spec 976 969 977
* 5 17
* 1 979
+ 51 980
= 1 923
= 923 1
+ 980 51
* 17 107
* 5 985
+ 986 1
+ 1 986
= 987 988
spec 15 980 346
spec 989 51 990
s 980
+ 986 51
= 1 993
= 993 1
+ 980 0
s 996
+ 986 0
s 998
= 999 180
add0 980
law 1001
refl 997
law 1003
subst 1000 996 980 1002 1004
addS 980 0
law 1006
subst 995 997 992 1005 1007
refl 984
law 1009
subst 994 984 992 1008 1010
= 923 180
= 922 1
* 1 17
* 1014 5
* 5 107
* 1016 17
= 1017 1
* 1 69
* 5 319
= 1020 59
= 918 711
spec 66 17 346
spec 1022 5 1023
refl 1019
law 1025
subst 1021 69 979 1024 1026
* 1016 1
* 5 918
= 1028 1029
spec 86 1 346
spec 85 17 1031
spec 1030 5 1032
subst 1018 1019 980 1027 1033
= 922 1014
spec 1022 1 1023
refl 968
law 1037
subst 1035 70 1014 1036 1038
subst 1013 1015 980 1034 1039
refl 969
law 1041
subst 1012 968 980 1040 1042
subst 983 992 984 1011 1043
subst 983 984 981 991 1044
subst 982 969 981 1045 1042
= 889 180
= 888 1
* 979 1
* 985 5
= 1050 1
* 5 1014
* 17 1016
= 1053 1
* 64 17
* 5 70
= 1049 1056
spec 85 5 1031
spec 1057 17 1058
* 59 17
* 69 107
= 1061 711
= 70 1014
spec 66 5 346
spec 1063 1 1064
refl 1060
law 1066
subst 1062 59 64 1065 1067
= 1 1061
* 143 1
* 107 59
= 1070 1071
all 1072
spec 86 5 346
spec 1073 1 1074
spec 84 17 1075
subst 1069 1060 1052 1076 1067
subst 1054 1060 1055 1068 1077
subst 1054 1055 980 1059 1078
* 17 143
= 1080 70
refl 1056
law 1082
subst 1081 70 1014 1036 1083
* 985 1
* 17 918
= 1085 1086
spec 1073 17 1074
spec 1087 1 1088
subst 1051 1056 1052 1084 1089
subst 1051 1052 980 1079 1090
= 888 64
refl 82
law 1093
subst 1092 69 979 1024 1094
subst 1048 1049 980 1091 1095
refl 970
law 1097
subst 1047 82 980 1096 1098
subst 975 992 984 1011 1099
subst 975 984 981 991 1100
subst 975 981 969 1046 1101
mp 974 978 1102
mp 932 973 1103
+ 293 1
= 1105 891
imp 1106 89
all 1107
imp 1108 89
= 924 293
imp 1110 89
all 1111
imp 1112 89
= 942 292
imp 1114 89
all 1115
imp 1116 89
+ 292 1
= 1118 5
imp 1119 89
all 1120
imp 1121 89
imp 1122 946
imp 1117 1123
* 435 122
s 1125
+ 1126 1
= 1127 17
imp 1128 89
all 1129
imp 1130 89
= 1127 5
imp 1132 89
all 1133
imp 1134 89
imp 103 1135
imp 1131 1136
all 1137
spec 120 969 346
spec 1138 296 1139
spec 1124 953 1140
= 25 17
imp 1142 89
all 1143
imp 1144 89
= 223 107
imp 1146 89
all 1147
imp 1148 89
= 217 107
imp 1150 89
all 1151
imp 1152 89
= 942 143
imp 1154 89
all 1155
imp 1156 89
imp 116 1157
imp 1153 1158
imp 1149 1159
s 435
+ 1161 1
= 1162 122
imp 1163 89
all 1164
imp 1165 89
* 435 17
s 1167
+ 1168 1
= 1169 322
imp 1170 89
all 1171
imp 1172 89
imp 103 1173
imp 221 1174
imp 1166 1175
all 1176
s 477
+ 1178 1
= 1179 107
imp 1180 89
all 1181
imp 1182 89
* 477 17
s 1184
+ 1185 1
= 1186 143
imp 1187 89
all 1188
imp 1189 89
imp 103 1190
imp 221 1191
imp 1183 1192
all 1193
all 1194
spec 233 70 346
spec 1195 5 1196
spec 1177 5 1197
spec 1160 5 1198
mp 313 1199 346
mp 221 1200 346
spec 92 5 346
mp 1145 1201 1202
mp 1113 1141 1203
= 296 953
= 293 1
imp 1206 1122
spec 105 296 346
spec 1207 953 1208
* 107 297
* 122 296
= 1211 1
* 1 711
= 1 891
= 891 1
* 711 1
* 5 122
* 1217 5
= 1218 1
* 1 918
* 5 322
= 1221 59
* 122 1
* 1 122
= 1223 1224
spec 66 107 346
spec 1225 1 1226
refl 1220
law 1228
subst 1222 918 711 1227 1229
* 1217 1
* 5 1223
= 1231 1232
spec 85 107 1031
spec 1233 1 1234
subst 1219 1220 1213 1230 1235
= 891 64
refl 953
law 1238
subst 1237 918 711 1227 1239
subst 1215 1216 1213 1236 1240
subst 1214 953 1213 1241 1239
* 322 1
* 122 59
= 1243 1244
* 289 5
* 1246 1
* 289 59
= 1247 1248
all 1249
spec 86 107 346
spec 1250 1 1251
spec 1245 1 1252
subst 1214 953 1210 1253 1239
subst 1212 953 1216 1240 1254
subst 1212 1216 1220 1235 1255
subst 1212 1220 1213 1230 1256
subst 1212 1213 953 1242 1257
subst 1206 1210 953 1258 346
mp 1205 1209 1259
mp 1109 1204 1260
mp 928 1104 1261
mp 895 921 1262
mp 326 887 1263
intro 1264
= 217 247
imp 1266 89
all 1267
imp 1268 89
= 217 222
imp 1270 89
all 1271
imp 1272 89
imp 337 238
imp 1273 1274
imp 103 238
imp 221 1276
all 1277
s 70
spec 120 51 346
spec 1278 1279 1280
spec 1275 5 1281
= 2 143
imp 1283 89
all 1284
imp 1285 89
imp 97 266
spec 170 0 346
spec 1287 70 1288
spec 97 70 346
mp 1286 1289 1290
mp 1269 1282 1291
mp 313 1292 346
mp 221 1265 1293
intro 1294
+ 314 1
= 1296 17
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
+ 665 1
= 1302 5
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
= 7 665
imp 1308 89
all 1309
imp 1310 89
imp 1307 1311
* 163 1
spec 209 1313 346
spec 1312 5 1314
s 293
+ 1316 1
= 1317 293
imp 1318 89
all 1319
imp 1320 89
spec 176 296 346
* 314 314
+ 1323 1
= 1324 293
imp 1325 89
all 1326
imp 1327 89
= 1317 1323
imp 1329 89
all 1330
imp 1331 89
s 292
+ 1333 1
* 665 665
= 1334 1335
imp 1336 89
all 1337
imp 1338 89
+ 1335 1
= 1340 5
imp 1341 89
all 1342
imp 1343 89
= 1334 5
imp 1345 89
all 1346
imp 1347 89
imp 1344 1348
imp 1339 1349
s 756
+ 1351 1
= 1352 17
imp 1353 89
all 1354
imp 1355 89
= 1352 5
imp 1357 89
all 1358
imp 1359 89
imp 103 1360
imp 1356 1361
all 1362
* 1313 1313
s 296
spec 120 1365 346
spec 1363 1364 1366
spec 1350 296 1367
s 1211
+ 1369 1
= 1370 1323
imp 1371 89
all 1372
imp 1373 89
= 1317 1369
imp 1375 89
all 1376
imp 1377 89
s 294
= 1334 1379
imp 1380 89
all 1381
imp 1382 89
+ 1379 1
= 1384 5
imp 1385 89
all 1386
imp 1387 89
imp 1388 1348
imp 1383 1389
s 1210
spec 1363 1391 1366
spec 1390 1364 1392
= 1365 1391
= 1316 1
imp 1395 1348
spec 105 1365 346
spec 1396 1391 1397
= 180 1369
= 1 293
refl 296
law 1401
subst 1400 296 1210 346 1402
refl 1391
law 1404
subst 1399 1210 296 1403 1405
mp 1394 1398 1406
mp 1378 1393 1407
* 253 253
* 1409 296
+ 1410 1
= 1411 1323
imp 1412 89
all 1413
imp 1414 89
= 1370 1410
imp 1416 89
all 1417
imp 1418 89
* 211 211
* 1420 293
= 1384 1421
imp 1422 89
all 1423
imp 1424 89
+ 1421 1
= 1426 5
imp 1427 89
all 1428
imp 1429 89
imp 1430 1388
imp 1425 1431
s 757
+ 1433 1
= 1434 17
imp 1435 89
all 1436
imp 1437 89
= 1434 5
imp 1439 89
all 1440
imp 1441 89
imp 103 1442
imp 1438 1443
all 1444
* 163 163
* 1446 297
spec 120 1391 346
spec 1445 1447 1448
spec 1432 1364 1449
+ 296 1
= 1451 296
imp 1452 89
all 1453
imp 1454 89
= 217 296
imp 1456 89
all 1457
imp 1458 89
= 212 1409
imp 1460 89
all 1461
imp 1462 89
= 486 1420
imp 1464 89
all 1465
imp 1466 89
= 217 293
imp 1468 89
all 1469
imp 1470 89
= 1105 5
imp 1472 89
all 1473
imp 1474 89
* 1420 5
= 1384 1476
imp 1477 89
all 1478
imp 1479 89
imp 1475 1480
imp 1471 1481
imp 1467 1482
* 481 481
= 653 1484
imp 1485 89
all 1486
imp 1487 89
* 354 17
s 1489
+ 1490 1
* 1484 5
= 1491 1492
imp 1493 89
all 1494
imp 1495 89
imp 103 1496
imp 221 1497
imp 1488 1498
all 1499
s 405
+ 1501 1
= 1502 107
imp 1503 89
all 1504
imp 1505 89
s 775
+ 1507 1
= 1508 143
imp 1509 89
all 1510
imp 1511 89
imp 103 1512
imp 221 1513
imp 1506 1514
all 1515
all 1516
spec 233 107 346
spec 1517 1446 1518
spec 1500 297 1519
spec 1483 297 1520
mp 1463 1521 346
spec 245 1 346
spec 244 1 1523
mp 238 1524 346
mp 238 1525 346
mp 1459 1522 1526
spec 92 297 346
mp 1455 1527 1528
mp 1419 1450 1529
= 1447 1364
= 1410 1
imp 1532 1430
spec 105 1447 346
spec 1533 1364 1534
* 1 1014
* 1 293
* 1 1537
+ 1536 1538
+ 1536 1539
+ 297 1540
= 1 1323
= 1323 1
+ 1 1014
* 1544 1544
+ 5 1016
* 1546 1546
= 1547 1
+ 297 1536
+ 1549 1539
* 5 1016
+ 296 1551
+ 1552 1
+ 1551 1
+ 296 1554
= 1553 1555
+ 293 5
+ 1557 1
+ 293 8
= 1558 1559
all 1560
spec 23 297 346
spec 1561 1536 1562
spec 1556 1539 1563
* 1 1544
* 1014 1544
+ 1565 1566
* 5 1546
* 1016 1546
+ 1568 1569
= 1570 1
+ 1549 1566
+ 1552 1569
= 1573 1553
= 1569 1
* 1014 1
* 1014 1014
+ 1576 1577
* 1016 5
* 1016 1016
+ 1579 1580
= 1581 1
+ 1536 1577
+ 1551 1580
= 1584 1554
= 1580 1
* 17 1014
* 1 1587
* 107 1016
* 5 1589
= 1590 59
= 1589 1
* 1014 17
spec 1030 17 1032
* 70 17
* 143 107
= 1596 711
refl 1595
law 1598
subst 1597 70 1014 1036 1599
= 1 1596
all 1245
spec 86 17 346
spec 1602 1 1603
spec 1072 17 1604
subst 1601 1595 1587 1605 1599
subst 1592 1595 1593 1600 1606
subst 1592 1593 1537 1594 1607
refl 1588
law 1609
subst 1591 1587 1537 1608 1610
spec 1030 1014 1032
subst 1586 1588 1538 1611 1612
refl 1583
law 1614
subst 1585 1577 1538 1613 1615
+ 1 1580
= 1581 1617
= 1579 1
* 1 70
* 5 143
= 1621 59
refl 1620
law 1623
subst 1622 70 1014 1036 1624
spec 1030 1 1032
subst 1619 1620 1536 1625 1626
refl 1578
law 1628
subst 1618 1576 1536 1627 1629
subst 1582 1583 1539 1616 1630
* 1016 8
+ 1579 1028
= 1632 1633
* 534 8
* 534 5
* 534 1
+ 1636 1637
= 1635 1638
all 1639
spec 74 1014 346
spec 1640 1 1641
spec 1634 1014 1642
subst 1575 1578 1539 1631 1643
refl 1572
law 1645
subst 1574 1566 1539 1644 1646
+ 1 1569
= 1570 1648
* 5 8
+ 296 59
= 1650 1651
spec 74 1 346
spec 73 1 1653
spec 1652 1014 1654
refl 1567
law 1656
subst 1649 1565 1549 1655 1657
subst 1571 1572 1550 1647 1658
* 1546 1
+ 59 1028
= 1660 1661
spec 80 1 346
spec 79 1014 1663
spec 1662 1544 1664
subst 1548 1567 1550 1659 1665
subst 1548 1550 1541 1564 1666
* 1544 1313
* 1546 314
= 1669 1660
= 314 1
+ 51 17
* 1672 1
+ 51 107
* 1674 5
= 1675 1
+ 55 70
* 51 5
+ 1678 143
= 1679 1
+ 1 70
+ 5 143
= 1682 8
refl 1681
law 1684
subst 1683 70 1014 1036 1685
+ 1 143
= 1679 1687
spec 56 1 346
refl 1677
law 1690
subst 1688 55 1 1689 1691
subst 1680 1681 1544 1686 1692
* 1674 1
+ 55 918
= 1694 1695
spec 706 17 707
spec 1696 1 1697
subst 1676 1677 1544 1693 1698
= 314 64
= 253 1
+ 17 51
+ 1 107
= 108 1703
spec 15 17 346
spec 1704 51 1705
+ 107 51
= 1 1707
= 1707 1
+ 17 0
s 1710
+ 107 0
s 1712
= 1713 180
add0 17
law 1715
refl 1711
law 1717
subst 1714 1710 17 1716 1718
addS 17 0
law 1720
subst 1709 1711 163 1719 1721
refl 1702
law 1723
subst 1708 1702 163 1722 1724
subst 1701 1702 1672 1706 1725
refl 1313
law 1727
subst 1700 163 1672 1726 1728
subst 1671 1673 1544 1699 1729
refl 1668
law 1731
subst 1670 1313 1544 1730 1732
* 1 314
= 1323 1734
refl 1364
law 1736
subst 1735 1313 1544 1730 1737
subst 1543 1668 1545 1733 1738
subst 1543 1545 1541 1667 1739
subst 1542 1364 1541 1740 1737
+ 17 293
+ 17 1742
+ 51 1743
* 1744 297
+ 107 292
+ 107 1746
+ 51 1747
* 1748 296
= 1749 1
* 51 297
* 1743 297
+ 1751 1752
* 51 296
* 1747 296
+ 1754 1755
= 1756 1
+ 297 1752
+ 296 1755
= 1759 1451
= 1755 1
* 17 297
* 1742 297
+ 1762 1763
* 107 296
* 1746 296
+ 1765 1766
= 1767 1
+ 1536 1763
+ 1551 1766
= 1770 1554
= 1766 1
* 293 297
+ 1762 1773
* 292 296
+ 1765 1775
= 1776 1
+ 1536 1773
+ 1551 1775
= 1779 1554
= 1775 1
* 17 1536
* 107 1551
= 1783 1
* 70 1014
* 143 1016
* 1 1016
= 1786 1787
refl 1785
law 1789
subst 1788 70 1014 1036 1790
= 1 1786
spec 1072 1014 1604
subst 1792 1785 1782 1793 1790
subst 1784 1785 1577 1791 1794
subst 1784 1577 1588 1612 1795
subst 1784 1588 1538 1611 1796
* 17 1762
* 107 1765
= 1799 918
= 1765 1
* 70 1
* 143 5
= 1803 64
refl 1802
law 1805
subst 1804 70 1014 1036 1806
= 1 1803
spec 1072 1 1604
subst 1808 1802 1762 1809 1806
subst 1801 1802 1576 1807 1810
subst 1801 1576 1620 1626 1811
subst 1801 1620 1536 1625 1812
refl 1798
law 1814
subst 1800 1762 1536 1813 1815
* 292 1
* 107 918
= 1817 1818
spec 1602 17 1603
spec 1819 297 1820
subst 1781 1798 1782 1816 1821
subst 1781 1782 1538 1797 1822
refl 1778
law 1824
subst 1780 1773 1538 1823 1825
+ 1 1775
= 1776 1827
refl 1774
law 1829
subst 1828 1762 1536 1813 1830
subst 1777 1778 1539 1826 1831
* 1746 1
+ 918 1817
= 1833 1834
* 444 1
+ 1223 59
= 1836 1837
all 1838
spec 80 17 346
spec 1839 293 1840
spec 1835 297 1841
subst 1772 1774 1539 1832 1842
refl 1769
law 1844
subst 1771 1763 1539 1843 1845
+ 1 1766
= 1767 1847
refl 1764
law 1849
subst 1848 1762 1536 1813 1850
subst 1768 1769 1540 1846 1851
* 1747 1
+ 918 1833
= 1853 1854
spec 1839 1742 1840
spec 1855 297 1856
subst 1761 1764 1540 1852 1857
refl 1758
law 1859
subst 1760 1752 1540 1858 1860
+ 1 1755
= 1756 1862
spec 56 297 346
refl 1753
law 1865
subst 1863 1751 297 1864 1866
subst 1757 1758 1541 1861 1867
* 1748 1
+ 55 1853
= 1869 1870
spec 706 1743 707
spec 1871 297 1872
subst 1750 1753 1541 1868 1873
* 1 296
= 1410 1875
= 1409 1
* 1672 1672
* 1674 1674
= 1879 1
+ 1672 1742
+ 1674 1
+ 51 108
= 1882 1883
+ 702 1
+ 51 8
= 1885 1886
all 1887
spec 23 51 346
spec 1888 17 1889
spec 1884 1742 1890
* 51 1672
* 17 1672
+ 1892 1893
* 51 1674
* 107 1674
+ 1895 1896
= 1897 1
+ 1672 1893
+ 1674 1896
= 1900 1882
= 1896 1
* 17 51
+ 1903 293
* 107 51
+ 1905 292
+ 1 292
= 1906 1907
spec 53 17 346
refl 1904
law 1910
subst 1908 1903 17 1909 1911
* 107 217
+ 1905 918
= 1913 1914
* 122 8
+ 322 1223
= 1916 1917
all 1918
spec 74 17 346
spec 1919 51 1920
spec 1915 17 1921
subst 1902 1904 1742 1912 1922
refl 1899
law 1924
subst 1901 1893 1742 1923 1925
+ 1 1896
= 1897 1927
= 1895 1
* 51 51
+ 1930 687
+ 1930 689
= 1932 1
+ 51 687
+ 51 689
= 1935 217
refl 1934
law 1937
subst 1936 687 17 694 1938
+ 1 689
= 1932 1940
spec 56 51 346
refl 1931
law 1943
subst 1941 1930 51 1942 1944
subst 1933 1934 1672 1939 1945
* 51 217
+ 1930 55
= 1947 1948
* 51 8
+ 1678 55
= 1950 1951
all 1952
spec 74 51 346
spec 1953 51 1954
spec 1949 17 1955
subst 1929 1931 1672 1946 1956
refl 1894
law 1958
subst 1928 1892 1672 1957 1959
subst 1898 1899 1881 1926 1960
spec 1696 1672 1697
subst 1880 1894 1881 1961 1962
subst 1880 1881 1744 1891 1963
* 1672 163
* 1674 253
= 1966 1694
refl 1965
law 1968
subst 1967 163 1672 1726 1969
* 1 253
= 1409 1971
refl 1446
law 1973
subst 1972 163 1672 1726 1974
subst 1877 1965 1878 1970 1975
subst 1877 1878 1744 1964 1976
refl 1447
law 1978
subst 1876 1446 1744 1977 1979
subst 1532 1745 1541 1874 1980
subst 1532 1541 1364 1741 1981
mp 1531 1535 1982
mp 1415 1530 1983
mp 1374 1408 1984
mp 1332 1368 1985
= 1302 107
imp 1987 89
all 1988
imp 1989 89
= 1340 143
imp 1991 89
all 1992
imp 1993 89
imp 1306 1994
imp 1990 1995
= 631 122
imp 1997 89
all 1998
imp 1999 89
* 630 17
+ 2001 1
= 2002 322
imp 2003 89
all 2004
imp 2005 89
imp 103 2006
imp 2000 2007
all 2008
= 646 107
imp 2010 89
all 2011
imp 2012 89
* 641 17
+ 2014 1
= 2015 143
imp 2016 89
all 2017
imp 2018 89
imp 103 2019
imp 2013 2020
all 2021
all 2022
spec 152 1313 346
spec 2023 5 2024
spec 2009 1313 2025
spec 1996 5 2026
mp 1300 2027 346
mp 1300 2028 346
mp 1328 1986 2029
mp 1321 1322 2030
intro 2031
mp 1301 1315 2032
mp 318 1295 2033
intro 2034
= 25 143
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
imp 116 89
= 7 107
imp 2042 89
all 2043
imp 2044 89
imp 2041 2045
spec 209 5 346
spec 2046 70 2047
* 143 143
s 2049
+ 2050 1
= 2051 2049
imp 2052 89
all 2053
imp 2054 89
* 70 70
spec 176 2056 346
= 1105 2049
imp 2058 89
all 2059
imp 2060 89
= 2051 293
imp 2062 89
all 2063
imp 2064 89
* 141 141
s 2066
+ 2067 1
= 2068 292
imp 2069 89
all 2070
imp 2071 89
= 2068 5
imp 2073 89
all 2074
imp 2075 89
imp 1122 2076
imp 2072 2077
* 435 435
s 2079
+ 2080 1
= 2081 17
imp 2082 89
all 2083
imp 2084 89
= 2081 5
imp 2086 89
all 2087
imp 2088 89
imp 103 2089
imp 2085 2090
all 2091
s 2056
spec 120 2093 346
spec 2092 296 2094
spec 2078 2056 2095
s 1775
+ 2097 1
= 2098 293
imp 2099 89
all 2100
imp 2101 89
= 2051 2097
imp 2103 89
all 2104
imp 2105 89
* 756 293
s 2107
= 2068 2108
imp 2109 89
all 2110
imp 2111 89
+ 2108 1
= 2113 5
imp 2114 89
all 2115
imp 2116 89
imp 2117 2076
imp 2112 2118
s 1773
spec 2092 2120 2094
spec 2119 296 2121
= 2093 2120
= 2050 1
imp 2124 2076
spec 105 2093 346
spec 2125 2120 2126
+ 51 1538
= 1 2097
= 2097 1
+ 1538 51
* 5 292
* 5 2132
+ 2133 1
+ 1 2133
= 2134 2135
spec 15 1538 346
spec 2136 51 2137
s 1538
+ 2133 51
= 1 2140
= 2140 1
+ 1538 0
s 2143
+ 2133 0
s 2145
= 2146 180
add0 1538
law 2148
refl 2144
law 2150
subst 2147 2143 1538 2149 2151
addS 1538 0
law 2153
subst 2142 2144 2139 2152 2154
refl 2131
law 2156
subst 2141 2131 2139 2155 2157
= 2097 180
refl 2120
law 2160
subst 2159 1773 1538 1823 2161
subst 2130 2139 2131 2158 2162
subst 2130 2131 2128 2138 2163
subst 2129 2120 2128 2164 2161
= 2050 180
= 2049 1
* 1014 70
* 1016 143
= 2169 1028
refl 2168
law 2171
subst 2170 70 1014 1036 2172
* 1 143
= 2049 2174
refl 2056
law 2176
subst 2175 70 1014 1036 2177
subst 2167 2168 1577 2173 2178
subst 2167 1577 1538 1613 2179
refl 2093
law 2181
subst 2166 2056 1538 2180 2182
subst 2124 2139 2131 2158 2183
subst 2124 2131 2128 2138 2184
subst 2124 2128 2120 2165 2185
mp 2123 2127 2186
mp 2106 2122 2187
+ 1211 1
= 2189 293
imp 2190 89
all 2191
imp 2192 89
= 2098 1211
imp 2194 89
all 2195
imp 2196 89
= 2113 294
imp 2198 89
all 2199
imp 2200 89
+ 294 1
= 2202 5
imp 2203 89
all 2204
imp 2205 89
imp 2206 2117
imp 2201 2207
* 768 292
s 2209
+ 2210 1
= 2211 17
imp 2212 89
all 2213
imp 2214 89
= 2211 5
imp 2216 89
all 2217
imp 2218 89
imp 103 2219
imp 2215 2220
all 2221
spec 120 2120 346
spec 2222 1210 2223
spec 2208 296 2224
= 1334 122
imp 2226 89
all 2227
imp 2228 89
= 1352 289
imp 2230 89
all 2231
imp 2232 89
= 2113 1246
imp 2234 89
all 2235
imp 2236 89
imp 1475 2237
imp 1471 2238
imp 2233 2239
s 768
+ 2241 1
= 2242 354
imp 2243 89
all 2244
imp 2245 89
* 768 17
s 2247
+ 2248 1
* 354 5
= 2249 2250
imp 2251 89
all 2252
imp 2253 89
imp 103 2254
imp 221 2255
imp 2246 2256
all 2257
s 783
+ 2259 1
= 2260 107
imp 2261 89
all 2262
imp 2263 89
* 783 17
s 2265
+ 2266 1
= 2267 143
imp 2268 89
all 2269
imp 2270 89
imp 103 2271
imp 221 2272
imp 2264 2273
all 2274
all 2275
spec 233 293 346
spec 2276 107 2277
spec 2258 297 2278
spec 2240 297 2279
mp 2229 2280 346
mp 1459 2281 1526
mp 1455 2282 1528
mp 2197 2225 2283
= 1210 296
imp 1212 2206
spec 105 1210 346
spec 2286 296 2287
mp 2285 2288 1403
mp 2193 2284 2289
mp 2102 2188 2290
mp 2065 2096 2291
= 108 141
imp 2293 89
all 2294
imp 2295 89
* 141 5
= 1118 2297
imp 2298 89
all 2299
imp 2300 89
imp 116 2301
imp 2296 2302
= 123 435
imp 2304 89
all 2305
imp 2306 89
* 435 5
= 142 2308
imp 2309 89
all 2310
imp 2311 89
imp 103 2312
imp 2307 2313
all 2314
= 715 107
imp 2316 89
all 2317
imp 2318 89
+ 290 1
= 2320 143
imp 2321 89
all 2322
imp 2323 89
imp 103 2324
imp 2319 2325
all 2326
all 2327
spec 152 5 346
spec 2328 70 2329
spec 2315 5 2330
spec 2303 70 2331
mp 2039 2332 346
mp 2039 2333 346
mp 2061 2292 2334
mp 2055 2057 2335
intro 2336
mp 2040 2048 2337
mp 313 2035 2338
intro 2339
intro 2340
intro 2341
intro 2342
gen 2343
gen 2344
gen 2345
gen 2346
intro 2347
intro 2348
intro 346
mp 309 2349 2350
intro 2351
+ 253 5
+ 2353 1
= 2354 18
imp 2355 89
all 2356
imp 2357 89
+ 211 5
+ 2359 1
= 2360 130
imp 2361 89
all 2362
imp 2363 89
imp 2364 216
+ 481 5
+ 2366 1
= 2367 18
imp 2368 89
all 2369
imp 2370 89
= 486 17
imp 2372 89
all 2373
imp 2374 89
imp 2371 2375
all 2376
spec 161 163 346
spec 2377 5 2378
spec 2365 1 2379
= 2354 276
imp 2381 89
all 2382
imp 2383 89
+ 211 17
+ 2385 1
s 128
= 2386 2387
imp 2388 89
all 2389
imp 2390 89
+ 2387 1
= 2392 5
imp 2393 89
all 2394
imp 2395 89
= 2386 5
imp 2397 89
all 2398
imp 2399 89
imp 2396 2400
imp 2391 2401
+ 481 107
+ 2403 1
= 2404 17
imp 2405 89
all 2406
imp 2407 89
= 2404 5
imp 2409 89
all 2410
imp 2411 89
imp 103 2412
imp 2408 2413
all 2414
s 25
spec 120 164 346
spec 2415 2416 2417
spec 2402 8 2418
= 164 2416
= 2353 1
imp 2421 2400
spec 105 164 346
spec 2422 2416 2423
s 108
= 254 2425
spec 11 17 346
spec 2426 1 2427
mp 2420 2424 2428
mp 2384 2419 2429
mp 281 2430 346
mp 2358 2380 2431
intro 2432
gen 2433
gen 2434
gen 2435
mp 285 2352 2436
intro 2437
imp 238 110
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
+ 17 180
= 2444 5
imp 2445 89
imp 266 2446
imp 2447 89
spec 2441 180 346
spec 266 1 346
mp 266 346 2450
+ 107 6
= 2452 1
+ 51 42
= 1 2353
+ 1672 1
+ 1674 5
= 2457 1
+ 51 130
= 2459 217
spec 1704 1 1705
refl 549
law 2462
subst 2460 25 42 2461 2463
spec 1884 1 1890
subst 2458 549 2454 2464 2465
= 2353 13
refl 164
law 2468
subst 2467 163 1672 1726 2469
subst 2421 2456 2454 2466 2470
subst 2455 164 2454 2471 2469
+ 107 702
= 2473 1
+ 107 217
= 2475 1883
+ 122 8
+ 5 123
= 2477 2478
all 2479
spec 34 17 346
spec 2480 51 2481
spec 2476 1 2482
subst 2474 549 2454 2464 2483
= 2452 108
= 6 1
+ 1 51
spec 15 1 346
spec 14 51 2488
+ 5 51
= 1 2490
= 2490 1
+ 1 0
s 2493
+ 5 0
s 2495
= 2496 180
add0 1
law 2498
refl 2494
law 2500
subst 2497 2493 1 2499 2501
addS 1 0
law 2503
subst 2492 2494 180 2502 2504
refl 2487
law 2506
subst 2491 2487 180 2505 2507
subst 2486 2487 217 2489 2508
refl 2444
law 2510
subst 2485 180 217 2509 2511
subst 2453 548 2454 2484 2512
subst 2453 2454 164 2472 2513
subst 2453 164 5 346 2514
mp 2445 2451 2515
intro 2516
mp 2448 2449 2517
intro 2518
mp 2443 346 2519
intro 2520
gen 2521
mp 198 346 2522
intro 2523
dne 2524
intro 2525
gen 2526
gen 2527
mp 275 2438 2528
intro 2529
spec 1287 1 1288
spec 97 1 346
mp 97 2531 2532
gen 2533
mp 267 2530 2534
intro 2535
= 25 107
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
spec 2046 17 2047
= 248 143
imp 2543 89
all 2544
imp 2545 89
spec 176 70 346
+ 69 1
= 2548 143
imp 2549 89
all 2550
imp 2551 89
= 223 319
imp 2553 89
all 2554
imp 2555 89
+ 319 1
= 2557 5
imp 2558 89
all 2559
imp 2560 89
imp 2561 337
imp 2556 2562
= 1162 17
imp 2564 89
all 2565
imp 2566 89
= 1162 5
imp 2568 89
all 2569
imp 2570 89
imp 103 2571
imp 2567 2572
all 2573
spec 120 1279 346
spec 2574 59 2575
spec 2563 70 2576
mp 252 2577 346
= 108 122
imp 2579 89
all 2580
imp 2581 89
= 2557 322
imp 2583 89
all 2584
imp 2585 89
imp 103 2586
imp 2582 2587
= 123 289
imp 2589 89
all 2590
imp 2591 89
= 142 1246
imp 2593 89
all 2594
imp 2595 89
imp 103 2596
imp 2592 2597
all 2598
spec 2328 17 2329
spec 2599 1 2600
spec 2588 1 2601
mp 2540 2602 346
spec 92 1 346
mp 92 2603 2604
mp 2552 2578 2605
mp 2546 2547 2606
intro 2607
mp 2541 2542 2608
intro 2609
gen 2610
gen 2611
gen 2612
mp 262 2536 2613
intro 2614
+ 1930 1
= 2616 69
imp 2617 89
all 2618
imp 2619 89
= 217 1930
imp 2621 89
all 2622
imp 2623 89
= 2616 5
imp 2625 89
all 2626
imp 2627 89
imp 2628 238
imp 2624 2629
spec 1278 1930 1280
spec 2630 59 2631
= 51 1930
= 51 1
imp 2634 238
spec 105 51 346
spec 2635 1930 2636
= 1 1930
refl 1930
law 2639
subst 2638 1930 51 1942 2640
mp 2633 2637 2641
mp 2624 2632 2642
= 2616 143
imp 2644 89
all 2645
imp 2646 89
imp 238 2647
imp 1153 2648
= 217 122
imp 2650 89
all 2651
imp 2652 89
+ 687 1
= 2654 322
imp 2655 89
all 2656
imp 2657 89
imp 103 2658
imp 2653 2659
all 2660
= 2654 143
imp 2662 89
all 2663
imp 2664 89
imp 103 2665
imp 1153 2666
all 2667
all 2668
spec 152 51 346
spec 2669 5 2670
spec 2661 51 2671
spec 2649 1 2672
mp 221 2673 346
mp 238 2674 346
mp 2620 2643 2675
intro 2676
intro 2677
gen 2678
gen 2679
mp 246 2615 2680
intro 2681
= 1302 143
imp 2683 89
all 2684
imp 2685 89
= 223 665
imp 2687 89
all 2688
imp 2689 89
= 1162 630
imp 2691 89
all 2692
imp 2693 89
= 631 5
imp 2695 89
all 2696
imp 2697 89
imp 2698 2571
imp 2694 2699
= 1179 17
imp 2701 89
all 2702
imp 2703 89
= 1179 5
imp 2705 89
all 2706
imp 2707 89
imp 103 2708
imp 2704 2709
all 2710
spec 120 247 346
spec 2711 314 2712
spec 2700 70 2713
+ 141 51
+ 2715 1
= 2716 665
imp 2717 89
all 2718
imp 2719 89
= 223 2715
imp 2721 89
all 2722
imp 2723 89
+ 435 51
= 1162 2725
imp 2726 89
all 2727
imp 2728 89
+ 2725 1
= 2730 5
imp 2731 89
all 2732
imp 2733 89
imp 2734 2571
imp 2729 2735
+ 143 51
spec 2711 2737 2712
spec 2736 314 2738
= 247 2737
= 222 1
imp 2741 2571
spec 105 247 346
spec 2742 2737 2743
+ 51 1016
= 1 2715
= 2715 1
+ 1016 51
+ 534 1
+ 1 534
= 2749 2750
spec 15 1016 346
spec 2751 51 2752
= 2715 2487
spec 1225 5 1226
refl 2737
law 2756
subst 2754 143 1016 2755 2757
subst 2747 2748 2745 2753 2758
subst 2746 2737 2745 2759 2757
s 1016
= 1 558
= 558 1
+ 1016 0
s 2764
+ 534 0
s 2766
= 2767 180
add0 1016
law 2769
refl 2765
law 2771
subst 2768 2764 1016 2770 2772
addS 1016 0
law 2774
subst 2763 2765 2761 2773 2775
refl 2748
law 2777
subst 2762 2748 2761 2776 2778
= 222 180
refl 247
law 2781
subst 2780 143 1016 2755 2782
subst 2741 2761 2748 2779 2783
subst 2741 2748 2745 2753 2784
subst 2741 2745 2737 2760 2785
mp 2740 2744 2786
mp 2724 2739 2787
+ 141 17
+ 2789 1
= 2790 665
imp 2791 89
all 2792
imp 2793 89
= 2716 2789
imp 2795 89
all 2796
imp 2797 89
+ 435 107
= 2730 2799
imp 2800 89
all 2801
imp 2802 89
+ 2799 1
= 2804 5
imp 2805 89
all 2806
imp 2807 89
imp 2808 2734
imp 2803 2809
+ 477 51
+ 2811 1
= 2812 17
imp 2813 89
all 2814
imp 2815 89
= 2812 5
imp 2817 89
all 2818
imp 2819 89
imp 103 2820
imp 2816 2821
all 2822
+ 143 5
spec 120 2737 346
spec 2823 2824 2825
spec 2810 314 2826
= 142 141
imp 2828 89
all 2829
imp 2830 89
= 751 435
imp 2832 89
all 2833
imp 2834 89
+ 435 5
= 2730 2836
imp 2837 89
all 2838
imp 2839 89
imp 238 2840
imp 2835 2841
= 762 477
imp 2843 89
all 2844
imp 2845 89
+ 477 17
+ 2847 1
+ 477 5
= 2848 2849
imp 2850 89
all 2851
imp 2852 89
imp 103 2853
imp 2846 2854
all 2855
+ 498 1
= 2857 107
imp 2858 89
all 2859
imp 2860 89
+ 498 17
+ 2862 1
= 2863 130
imp 2864 89
all 2865
imp 2866 89
imp 103 2867
imp 2861 2868
all 2869
all 2870
spec 139 143 346
spec 2871 143 2872
spec 2856 51 2873
spec 2842 5 2874
spec 92 143 346
mp 2831 2875 2876
mp 221 2877 346
mp 2798 2827 2878
= 2824 314
= 2789 1
imp 2881 2808
spec 105 2824 346
spec 2882 314 2883
= 1 665
= 665 1
= 683 1
= 688 1
= 497 25
refl 1682
law 2890
subst 2889 143 1016 2755 2891
+ 1 141
= 688 2893
spec 56 5 346
refl 1679
law 2896
subst 2894 1678 5 2895 2897
subst 2888 1682 1546 2892 2898
* 682 1
+ 55 1223
= 2900 2901
spec 706 107 707
spec 2902 5 2903
subst 2887 1679 1546 2899 2904
= 665 1014
= 211 1
+ 1 122
= 123 2908
spec 15 107 346
spec 2909 51 2910
= 1 714
= 714 1
= 724 180
add0 107
law 2915
refl 1713
law 2917
subst 2914 1712 107 2916 2918
addS 107 0
law 2920
subst 2913 1713 253 2919 2921
refl 1707
law 2923
subst 2912 1707 253 2922 2924
subst 2907 1707 1674 2911 2925
refl 314
law 2927
subst 2906 253 1674 2926 2928
subst 2886 1675 1546 2905 2929
subst 2885 314 1546 2930 2928
+ 1016 5
spec 2751 5 2752
= 2789 42
refl 2824
law 2935
subst 2934 143 1016 2755 2936
subst 2881 2932 1546 2933 2937
subst 2881 1546 314 2931 2938
mp 2880 2884 2939
mp 2794 2879 2940
mp 2720 2788 2941
mp 2690 2714 2942
= 486 122
imp 2944 89
all 2945
imp 2946 89
= 631 322
imp 2948 89
all 2949
imp 2950 89
imp 116 2951
imp 2947 2952
= 653 289
imp 2954 89
all 2955
imp 2956 89
* 640 17
+ 2958 1
= 2959 1246
imp 2960 89
all 2961
imp 2962 89
imp 103 2963
imp 2957 2964
all 2965
* 1501 17
+ 2967 1
= 2968 143
imp 2969 89
all 2970
imp 2971 89
imp 103 2972
imp 1506 2973
all 2974
all 2975
spec 152 253 346
spec 2976 17 2977
spec 2966 5 2978
spec 2953 1 2979
mp 216 2980 346
mp 103 2981 346
mp 2686 2943 2982
intro 2983
intro 2984
intro 2985
gen 2986
gen 2987
gen 2988
gen 2989
mp 234 2682 2990
intro 2991
= 1 5
imp 2993 89
spec 202 1 346
spec 201 5 2995
= 8 107
imp 2997 89
all 2998
imp 2999 89
imp 2041 3000
spec 193 5 346
spec 3001 1 3002
mp 187 3003 346
mp 191 2996 3004
= 17 1
imp 3006 116
spec 105 5 346
spec 3007 1 3008
refl 1
law 3010
subst 2993 1 5 346 3011
mp 99 3009 3012
mp 103 346 3013
intro 3014
mp 2994 3005 3015
intro 3016
gen 3017
gen 3018
mp 210 2992 3019
intro 3020
spec 185 1 346
mp 179 3022 346
spec 214 1 346
= 2359 1
= 1 107
= 1 128
refl 130
law 3028
subst 3027 130 17 346 3029
refl 17
law 3031
subst 3026 17 130 3030 3032
= 2359 123
= 1 17
refl 5
law 3036
subst 3035 5 180 346 3037
+ 51 1703
+ 107 180
+ 122 6
= 1 3041
= 3041 1
+ 122 702
= 3044 1
+ 51 444
= 3046 217
spec 2909 1 2910
refl 1883
law 3049
subst 3047 108 1703 3048 3050
+ 122 217
+ 51 123
= 3052 3053
+ 289 8
+ 5 715
= 3055 3056
all 3057
spec 34 107 346
spec 3058 51 3059
spec 3054 1 3060
subst 3045 1883 3039 3051 3061
= 3041 123
refl 3040
law 3064
subst 3063 180 217 2509 3065
subst 3043 2475 3039 3062 3066
subst 3042 3040 3039 3067 3065
+ 682 5
= 3069 1
+ 682 1
= 3071 3053
spec 1888 107 1889
spec 3072 1 3073
subst 3070 1883 3039 3051 3074
= 2359 13
refl 254
law 3077
subst 3076 253 1674 2926 3078
subst 3025 1882 3039 3075 3079
subst 3025 3039 3040 3068 3080
subst 3034 180 5 3038 3081
subst 3025 130 17 3033 3082
mp 255 3024 3083
intro 3084
mp 216 346 3085
intro 3086
gen 3087
mp 183 3023 3088
intro 3089
dne 3090
mp 258 346 3091
intro 3092
= 107 1
= 107 108
subst 2993 1 0 346 3011
= 1 1712
refl 1710
law 3098
subst 3097 1710 17 1716 3099
subst 3095 0 1 3096 3100
subst 3094 25 5 346 3101
mp 37 346 3102
intro 3103
dne 3104
mp 258 346 3105
intro 3106
mp 179 3093 3107
intro 3108
dne 3109
mp 258 346 3110
intro 3111
gen 3112
mp 102 346 3113
intro 3114
dne 3115
intro 3116
intro 3117
gen 3118
gen 3119
mp 203 3021 3120
intro 3121
imp 199 89
= 8 163
imp 3124 89
all 3125
imp 3126 89
imp 3123 3127
all 3128
imp 193 3129
all 3130
imp 97 89
= 8 0
imp 3133 89
all 3134
imp 3135 89
imp 3132 3136
all 3137
ind 193
mp 97 346 2532
intro 3140
dne 3141
intro 3142
gen 3143
mp 3138 3139 3144
= 25 253
imp 3146 89
all 3147
imp 3148 89
= 8 211
imp 3150 89
all 3151
imp 3152 89
spec 170 1 346
spec 169 17 3154
= 123 5
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
= 8 122
imp 3161 89
all 3162
imp 3163 89
imp 3160 3164
spec 3165 1 346
= 212 5
imp 3167 89
all 3168
imp 3169 89
= 212 6
imp 3171 89
all 3172
imp 3173 89
imp 3159 3174
spec 170 17 346
spec 3175 1 3176
mp 116 3177 346
subst 3170 180 5 3038 3178
mp 258 346 3179
intro 3180
mp 2041 3166 3181
mp 3000 3155 3182
subst 3153 180 5 3038 3183
mp 3149 346 3184
intro 3185
gen 3186
mp 183 3023 3187
intro 3188
dne 3189
mp 3127 346 3190
intro 3191
= 8 253
imp 3193 89
all 3194
imp 3195 89
spec 97 6 346
subst 3196 0 1 3096 3197
mp 3127 346 3198
intro 3199
mp 179 3192 3200
intro 3201
dne 3202
intro 3203
gen 3204
intro 3205
gen 3206
mp 3131 3145 3207
mp 194 3122 3208
intro 3209
= 180 0
imp 3211 89
= 6 180
imp 3213 89
all 3214
imp 3215 89
imp 3212 3216
imp 185 3217
all 3218
= 0 0
imp 3220 89
= 0 180
imp 3222 89
all 3223
imp 3224 89
imp 3221 3225
ind 185
refl 0
law 3228
mp 3220 346 3229
intro 3230
dne 3231
intro 3232
mp 3226 3227 3233
= 180 180
spec 3214 1 346
refl 180
law 3237
mp 3235 3236 3238
intro 3239
intro 3240
intro 3241
gen 3242
mp 3219 3234 3243
mp 186 3210 3244
intro 3245
nz 1
law 3247
+ 5 180
= 3249 2495
+ 1 6
= 3251 2493
= 6 0
imp 3252 3253
+ 1 163
= 3255 13
= 163 5
imp 3256 3257
all 3258
spec 46 180 346
spec 3259 0 3260
spec 3254 5 3261
+ 17 6
= 3263 1
+ 163 5
= 3265 1
= 1 1710
add0 5
law 3268
refl 2495
law 3270
subst 3267 2495 5 3269 3271
subst 3266 5 2495 3272 346
+ 51 13
= 1 3265
+ 1672 5
= 3276 1
+ 51 18
= 3278 217
= 25 42
spec 15 5 346
spec 3280 1 3281
refl 1886
law 3283
subst 3279 8 13 3282 3284
= 2456 549
spec 1888 5 1889
spec 3286 1 3287
subst 3277 1886 3274 3285 3288
= 3265 13
= 163 1
spec 3280 51 3281
= 1 1702
= 1702 1
= 1711 180
refl 2496
law 3296
subst 3295 2495 5 3269 3297
addS 5 0
law 3299
subst 3294 2496 6 3298 3300
refl 2490
law 3302
subst 3293 2490 6 3301 3303
subst 3291 2490 702 3292 3304
refl 7
law 3306
subst 3290 6 702 3305 3307
subst 3266 1885 3274 3289 3308
subst 3275 7 3274 3309 3307
+ 5 217
+ 17 702
= 3312 1
spec 550 1 556
subst 3313 1886 3274 3285 3314
= 3263 25
refl 3249
law 3317
subst 3316 180 217 2509 3318
subst 3264 3311 3274 3315 3319
subst 3264 3274 7 3310 3320
subst 3264 7 2495 3273 3321
mp 3250 3262 3322
mp 3211 3248 3323
mp 89 346 3324
intro 3325
gen 3326
mp 174 346 3327
intro 3328
dne 3329
intro 3330
gen 3331
mp 177 3246 3332
intro 3333
= 254 163
imp 3335 89
all 3336
imp 3337 89
spec 3336 1 346
= 2353 180
= 1 130
refl 25
law 3342
subst 3341 25 5 346 3343
subst 3035 5 25 3344 3037
= 1 276
= 276 1
+ 42 51
+ 5 107
+ 3349 51
= 3350 1
+ 1 1672
= 3311 1886
spec 34 1 346
spec 33 51 3354
spec 3353 17 3355
+ 1 1702
+ 5 1707
= 3358 8
refl 3357
law 3360
subst 3359 1702 1672 1706 3361
+ 3349 1
= 3363 552
spec 23 1 346
spec 22 17 3365
spec 3364 51 3366
subst 3351 3357 3352 3362 3367
subst 3351 3352 2454 3356 3368
s 42
= 1 3350
+ 42 0
s 3372
+ 3349 0
s 3374
= 3375 180
add0 42
law 3377
refl 3373
law 3379
subst 3376 3372 42 3378 3380
addS 42 0
law 3382
subst 3351 3373 3370 3381 3383
refl 3348
law 3385
subst 3371 3348 3370 3384 3386
= 276 180
refl 2416
law 3389
subst 3388 25 42 2461 3390
subst 3347 3370 3348 3387 3391
subst 3347 3348 2454 3369 3392
subst 3346 2416 2454 3393 3390
subst 2421 2454 2416 3394 2471
subst 3340 25 5 3345 3395
mp 165 3339 3396
intro 3397
mp 3338 346 3398
intro 3399
gen 3400
mp 102 346 3401
intro 3402
dne 3403
intro 3404
gen 3405
gen 3406
mp 171 3334 3407
intro 3408
spec 125 1 346
+ 108 5
= 3411 18
+ 444 1
= 3413 108
= 444 107
imp 3414 3415
+ 289 17
+ 3417 1
= 3418 8
= 3417 5
imp 3419 3420
all 3421
spec 40 108 346
spec 3422 17 3423
spec 3416 5 3424
+ 444 17
= 3426 1
+ 1 3349
+ 128 5
= 1 3429
= 3429 1
+ 17 122
+ 3432 5
= 3433 1
+ 5 1703
spec 554 1 555
spec 32 107 3436
+ 17 444
= 3438 25
refl 552
law 3440
subst 3439 108 1703 3048 3441
+ 3432 1
+ 17 123
= 3443 3444
spec 575 107 576
spec 3445 1 3446
subst 3434 552 3435 3442 3447
subst 3434 3435 3428 3437 3448
= 3429 13
spec 2909 5 2910
refl 154
law 3452
subst 3450 130 3349 3451 3453
subst 3431 3363 3428 3449 3454
subst 3430 154 3428 3455 3453
+ 1703 5
+ 5 122
+ 3458 17
= 3459 1
+ 1 130
+ 5 128
= 3462 8
refl 3461
law 3464
subst 3463 130 3349 3451 3465
+ 3458 1
= 3467 2478
spec 22 107 3365
spec 3468 5 3469
subst 3460 3461 3428 3466 3470
= 3426 42
refl 3411
law 3473
subst 3472 108 1703 3048 3474
subst 3427 3457 3428 3471 3475
subst 3427 3428 154 3456 3476
subst 3427 154 18 346 3477
mp 3412 3425 3478
mp 109 3410 3479
intro 3480
mp 127 346 3481
intro 3482
gen 3483
mp 157 346 3484
intro 3485
dne 3486
intro 3487
gen 3488
gen 3489
gen 3490
mp 162 3409 3491
intro 3492
= 751 141
imp 3494 89
all 3495
imp 3496 89
= 762 435
imp 3498 89
all 3499
imp 3500 89
+ 1016 1223
+ 435 3502
= 3503 141
spec 3499 3502 346
+ 534 64
+ 477 3506
= 3507 711
+ 289 5
= 1 289
+ 354 17
= 1 3511
refl 3509
law 3513
subst 3512 3509 122 346 3514
refl 122
law 3516
subst 3510 122 3509 3515 3517
* 3511 5
+ 534 3519
+ 477 3520
* 3511 1
= 3521 3522
= 1 444
refl 108
law 3525
subst 3524 108 17 346 3526
subst 3026 17 108 3527 3032
= 3521 1
+ 1016 542
+ 605 3530
+ 64 3531
* 3509 108
* 3511 444
= 1 3534
= 3534 1
+ 5 289
* 3537 1703
+ 17 354
* 3539 3458
= 3540 1
+ 64 1016
+ 605 542
+ 3542 3543
+ 979 534
* 5 354
* 122 354
+ 3546 3547
+ 3545 3548
= 3549 1
+ 1016 3543
+ 64 3551
+ 534 3548
+ 979 3553
+ 979 1
= 3554 3555
+ 3546 1
+ 534 3557
+ 3546 2749
= 3558 3559
+ 542 8
+ 5 563
= 3561 3562
all 3563
spec 34 1016 346
spec 3564 605 3565
spec 3560 542 3566
refl 3552
law 3568
subst 3556 3551 3531 3567 3569
+ 3545 1
+ 979 2749
= 3571 3572
+ 985 5
+ 3574 1
+ 985 8
= 3575 3576
all 3577
spec 23 64 346
spec 3578 1016 3579
spec 3573 3543 3580
subst 3550 3552 3532 3570 3581
* 5 1703
* 289 1703
+ 3583 3584
* 17 3458
* 354 3458
+ 3586 3587
= 3588 1
+ 3542 3584
+ 3545 3587
= 3591 3571
= 3587 1
+ 604 435
+ 2250 477
= 3595 1
+ 605 435
+ 3546 477
= 3598 3557
* 354 1
* 1 354
= 3600 3601
spec 66 289 346
spec 3602 107 3603
refl 3597
law 3605
subst 3599 435 542 3604 3606
+ 1 477
= 3595 3608
spec 3602 1 3603
refl 3594
law 3611
subst 3609 604 605 3610 3612
subst 3596 3597 3543 3607 3613
* 354 8
+ 2250 3600
= 3615 3616
* 405 8
* 405 5
* 405 1
+ 3619 3620
= 3618 3621
all 3622
spec 74 289 346
spec 3623 1 3624
spec 3617 107 3625
subst 3593 3594 3543 3614 3626
refl 3590
law 3628
subst 3592 3584 3543 3627 3629
+ 1 3587
= 3588 3631
= 3586 1
+ 59 1016
+ 69 534
= 3635 2750
refl 3634
law 3637
subst 3636 59 64 1065 3638
* 107 8
+ 143 918
= 3640 3641
all 3642
spec 74 5 346
spec 3643 1 3644
spec 72 107 3645
subst 3633 3634 3542 3639 3646
refl 3585
law 3648
subst 3632 3583 3542 3647 3649
subst 3589 3590 3544 3630 3650
* 3539 1
+ 70 3600
= 3652 3653
* 130 1
+ 918 59
= 3655 3656
all 3657
spec 80 5 346
spec 3658 289 3659
spec 3654 1703 3660
subst 3541 3585 3544 3651 3661
subst 3541 3544 3532 3582 3662
* 3537 108
* 3539 444
= 3665 3652
refl 3664
law 3667
subst 3666 108 1703 3048 3668
* 1 444
= 3534 3670
+ 354 1
+ 1 354
= 3672 3673
spec 15 289 346
spec 3674 5 3675
refl 3533
law 3677
subst 3671 3509 3537 3676 3678
subst 3536 3664 3538 3669 3679
subst 3536 3538 3532 3663 3680
subst 3535 3533 3532 3681 3678
+ 605 1016
+ 64 3683
+ 542 3684
+ 3546 534
+ 979 3686
+ 3547 3687
= 3688 1
+ 542 3683
+ 64 3690
+ 3547 3686
+ 979 3692
= 3693 3555
= 3692 1
+ 542 1016
+ 605 3696
+ 3547 534
+ 3546 3698
= 3699 3557
+ 3547 1
+ 1 3547
= 3701 3702
spec 15 542 346
spec 3703 1016 3704
refl 3697
law 3706
subst 3700 3696 3530 3705 3707
+ 3547 3557
+ 3546 3701
= 3709 3710
* 289 405
+ 3712 8
+ 3712 1
+ 5 3714
= 3713 3715
all 3716
spec 34 542 346
spec 3717 605 3718
spec 3711 1016 3719
subst 3695 3697 3531 3708 3720
refl 3691
law 3722
subst 3694 3690 3531 3721 3723
+ 3547 3555
+ 979 3701
= 3725 3726
spec 3717 64 3718
spec 3727 3683 3728
subst 3689 3691 3532 3724 3729
* 3509 1
+ 1016 3731
+ 542 3732
+ 3547 3520
= 3734 3701
= 3520 1
+ 64 605
+ 1016 3737
+ 979 3546
+ 534 3739
= 3740 1
+ 1016 605
+ 64 3742
+ 534 3546
+ 979 3744
= 3745 3555
spec 2751 605 2752
refl 3743
law 3748
subst 3746 3742 3683 3747 3749
+ 534 3555
= 3751 3572
spec 3564 64 3565
spec 3752 605 3753
subst 3741 3743 3684 3750 3754
= 3520 2749
= 3519 1
* 3537 1
* 3539 5
= 3759 1
+ 59 604
+ 69 2250
= 3762 1
+ 64 604
+ 979 2250
= 3765 3555
refl 3764
law 3767
subst 3766 604 605 3610 3768
+ 1 2250
= 3762 3770
refl 3761
law 3772
subst 3771 59 64 1065 3773
subst 3763 3764 3737 3769 3774
spec 3654 1 3660
subst 3760 3761 3737 3775 3776
= 3519 64
refl 3731
law 3779
subst 3778 3509 3537 3676 3780
subst 3757 3758 3737 3777 3781
refl 3732
law 3783
subst 3756 3731 3737 3782 3784
subst 3736 3738 3684 3755 3785
refl 3733
law 3787
subst 3735 3732 3684 3786 3788
+ 1 3520
= 3521 3790
+ 435 3732
refl 3792
law 3793
subst 3791 435 542 3604 3794
subst 3529 3733 3685 3789 3795
subst 3529 3685 3532 3730 3796
subst 3529 3532 3533 3682 3797
subst 3523 108 17 3528 3798
subst 3508 3509 122 3518 3799
mp 3504 3505 3800
intro 3801
mp 3501 346 3802
intro 3803
gen 3804
mp 111 346 3805
intro 3806
dne 3807
mp 3497 346 3808
intro 3809
gen 3810
mp 126 346 3811
intro 3812
dne 3813
intro 3814
intro 3815
gen 3816
gen 3817
gen 3818
gen 3819
mp 153 3493 3820
intro 3821
+ 289 107
+ 3823 1
= 3824 128
imp 3825 89
all 3826
imp 3827 89
+ 354 122
+ 3829 1
= 3830 3823
imp 3831 89
all 3832
imp 3833 89
+ 3823 8
= 3835 128
spec 3832 8 346
+ 3829 18
= 3838 1703
+ 3511 1
= 3838 3840
= 3838 1
+ 107 289
+ 5 3843
+ 1 3844
+ 3509 108
+ 3511 444
= 1 3847
= 3847 1
+ 3537 1703
+ 3539 3458
= 3851 1
+ 1 3843
+ 5 3853
spec 32 3843 3436
+ 289 1703
+ 5 3856
+ 354 3458
+ 17 3858
= 3859 25
= 3858 1
+ 1 3823
+ 5 3829
= 3863 8
spec 3674 107 3675
refl 3862
law 3866
subst 3864 3823 3843 3865 3867
+ 354 8
+ 5 3672
= 3869 3870
+ 405 8
+ 405 1
+ 5 3873
= 3872 3874
all 3875
spec 34 289 346
spec 3876 1 3877
spec 3871 107 3878
subst 3861 3862 3853 3868 3879
refl 3857
law 3881
subst 3860 3856 3853 3880 3882
+ 3539 1
+ 17 3672
= 3884 3885
spec 575 289 576
spec 3886 1703 3887
subst 3852 3857 3854 3883 3888
subst 3852 3854 3845 3855 3889
+ 3537 108
+ 3539 444
= 3892 3884
refl 3891
law 3894
subst 3893 108 1703 3048 3895
+ 1 444
= 3847 3897
refl 3846
law 3899
subst 3898 3509 3537 3676 3900
subst 3849 3891 3850 3896 3901
subst 3849 3850 3845 3890 3902
subst 3848 3846 3845 3903 3900
+ 3843 13
+ 122 354
+ 5 17
+ 3906 3907
= 3908 1
+ 1 3537
+ 107 3910
+ 5 3539
+ 122 3912
= 3913 1
+ 107 3537
+ 1 3915
+ 122 3539
+ 5 3917
= 3918 8
+ 122 25
= 3920 3444
spec 3058 5 3059
spec 3921 289 3922
refl 3916
law 3924
subst 3919 3915 3844 3923 3925
spec 3058 1 3059
spec 2479 3537 3927
subst 3914 3916 3845 3926 3928
+ 289 13
+ 107 3930
+ 354 3907
+ 122 3932
= 3933 123
= 3932 1
+ 1 3509
+ 5 3511
= 3937 8
refl 3936
law 3939
subst 3938 3509 3537 3676 3940
spec 3871 5 3878
subst 3935 3936 3910 3941 3942
refl 3931
law 3944
subst 3934 3930 3910 3943 3945
+ 3906 1
+ 122 3672
= 3947 3948
+ 3509 1
= 3950 3055
all 3951
spec 23 107 346
spec 3952 289 3953
spec 3949 13 3954
subst 3909 3931 3911 3946 3955
subst 3909 3911 3845 3929 3956
+ 3843 8
+ 3906 18
= 3959 3947
refl 3958
law 3961
subst 3960 8 13 3282 3962
+ 1 18
= 3838 3964
refl 3835
law 3966
subst 3965 3823 3843 3865 3967
subst 3842 3958 3905 3963 3968
subst 3842 3905 3845 3957 3969
subst 3842 3845 3846 3904 3970
subst 3841 108 17 3528 3971
subst 3839 3509 122 3518 3972
mp 3836 3837 3973
intro 3974
mp 3834 346 3975
intro 3976
gen 3977
mp 111 346 3978
intro 3979
dne 3980
mp 3828 346 3981
intro 3982
gen 3983
mp 126 346 3984
intro 3985
dne 3986
intro 3987
intro 3988
gen 3989
gen 3990
gen 3991
gen 3992
mp 140 3822 3993
intro 3994
= 123 17
imp 3996 89
all 3997
imp 3998 89
= 2477 17
spec 2317 8 346
+ 289 18
= 4002 1
= 4002 13
= 1 3417
refl 444
law 4006
subst 4005 444 107 346 4007
subst 525 107 444 4008 532
+ 1 3458
+ 3417 5
= 1 4011
= 4011 1
+ 17 289
+ 4014 5
= 4015 1
+ 5 2908
spec 32 122 3436
+ 17 3509
= 4019 25
spec 717 1 718
refl 2478
law 4022
subst 4020 123 2908 4021 4023
+ 4014 1
+ 17 715
= 4025 4026
spec 575 122 576
spec 4027 1 4028
subst 4016 2478 4017 4024 4029
subst 4016 4017 4010 4018 4030
= 4011 13
spec 717 5 718
refl 3413
law 4034
subst 4032 444 3458 4033 4035
subst 4013 3467 4010 4031 4036
subst 4012 3413 4010 4037 4035
+ 122 13
+ 289 3907
= 4040 1
+ 5 3417
= 4042 8
refl 3897
law 4044
subst 4043 444 3458 4033 4045
all 3871
spec 34 122 346
spec 4047 1 4048
spec 3057 5 4049
subst 4041 3897 4010 4046 4050
= 4002 715
refl 2477
law 4053
subst 4052 8 13 3282 4054
subst 4003 4039 4010 4051 4055
subst 4003 4010 3413 4038 4056
subst 4004 444 107 4009 4057
subst 4003 108 17 3528 4058
mp 4000 4001 4059
intro 4060
mp 2319 346 4061
intro 4062
gen 4063
mp 111 346 4064
intro 4065
dne 4066
mp 3999 346 4067
intro 4068
gen 4069
mp 111 346 4070
intro 4071
dne 4072
intro 4073
intro 4074
gen 4075
gen 4076
gen 4077
mp 121 3995 4078
intro 4079
= 2495 1
spec 101 0 346
= 1710 1
subst 4083 5 1 346 3269
mp 4081 4082 4084
intro 4085
intro 4086
gen 4087
gen 4088
mp 106 4080 4089
intro 4090
spec 95 1 346
spec 3 1 346
mp 3 4092 4093
intro 4094
gen 4095
mp 98 4091 4096
intro 4097
= 2493 1
spec 90 0 346
mp 4099 4100 2499
intro 4101
gen 4102
mp 93 4098 4103
intro 4104
* 69 180
* 5 180
* 17 4107
= 4106 4108
imp 84 4109
all 4110
* 59 0
* 1 0
* 5 4113
= 4112 4114
ind 84
* 69 0
= 4117 1
= 0 1
* 5 0
* 17 0
= 4121 70
= 1 4120
mul0 1
law 4124
refl 4113
law 4126
subst 4123 4113 0 4125 4127
refl 4120
law 4129
subst 4122 0 4113 4128 4130
= 1 4121
mul0 5
law 4133
subst 4132 4120 0 4134 4130
subst 4119 4120 4114 4131 4135
mul0 59
law 4137
subst 4118 0 4114 4136 4138
mp 4115 4116 4139
* 319 6
= 4141 1
+ 82 69
+ 888 319
= 4144 1
+ 83 69
* 107 69
+ 4147 319
= 4148 1
+ 59 5
* 17 4150
+ 69 17
* 107 4152
= 4153 918
* 17 6
= 1 4155
mulS 5 1
law 4157
refl 4107
law 4159
subst 4156 4107 4150 4158 4160
refl 4151
law 4162
subst 4154 4150 4107 4161 4163
= 1 4153
* 107 2548
+ 4147 918
= 4166 4167
spec 1919 59 1920
spec 4168 5 4169
subst 4165 4151 4146 4170 4163
subst 4149 4151 4108 4164 4171
+ 1 319
= 4144 4173
refl 4143
law 4175
subst 4174 82 83 346 4176
subst 4145 4146 4108 4172 4177
mulS 69 1
law 4179
subst 4142 4143 4108 4178 4180
intro 4181
gen 4182
mp 4111 4140 4183
gen 4184
gen 4185
mp 87 4105 4186
intro 4187
+ 107 17
* 4189 5
= 4190 1
* 1 18
* 5 4189
= 4193 1
+ 1014 64
+ 1016 979
= 4196 1
+ 70 64
+ 143 979
= 4199 327
spec 66 1 346
spec 65 5 4201
refl 4198
law 4203
subst 4200 64 59 4202 4204
+ 1 979
= 4196 4206
spec 65 17 4201
refl 4195
law 4209
subst 4207 1014 70 4208 4210
subst 4197 4198 77 4205 4211
* 5 108
+ 1016 59
= 4213 4214
spec 73 17 1653
spec 4215 5 4216
subst 4194 4195 77 4212 4217
* 4189 1
* 1 4189
= 4219 4220
spec 66 18 346
spec 4221 1 4222
subst 4191 4192 77 4218 4223
gen 4224
gen 4225
gen 4226
mp 81 4188 4227
intro 4228
* 17 3249
* 17 180
+ 69 4231
= 4230 4232
imp 72 4233
all 4234
* 5 2493
+ 59 4120
= 4236 4237
ind 72
* 17 2495
= 4240 1
= 69 1
+ 59 0
+ 69 0
= 4244 2548
refl 4243
law 4246
subst 4245 0 4120 4135 4247
= 1 4244
add0 59
law 4250
subst 4249 4243 59 4251 4247
subst 4242 4243 4237 4248 4252
= 4240 70
refl 4236
law 4255
subst 4254 2493 1 2499 4256
subst 4241 59 4237 4253 4257
mp 4238 4239 4258
* 107 3263
= 4260 1
* 17 9
s 18
* 107 4263
= 4264 1
+ 68 17
* 107 18
+ 4267 107
= 4268 1
+ 71 17
+ 319 143
+ 4271 107
= 4272 1
+ 70 17
+ 69 4274
+ 143 107
+ 319 4276
= 4277 2557
* 107 6
= 1 4279
mulS 17 1
law 4281
refl 4231
law 4283
subst 4280 4231 4274 4282 4284
refl 4275
law 4286
subst 4278 4274 4231 4285 4287
+ 4271 1
+ 319 327
= 4289 4290
+ 288 1
+ 287 8
= 4292 4293
all 4294
spec 23 69 346
spec 4295 70 4296
spec 4291 17 4297
subst 4273 4275 4232 4288 4298
= 4268 1703
refl 4266
law 4301
subst 4300 68 71 346 4302
subst 4269 4270 4232 4299 4303
mulS 17 8
law 4305
subst 4265 4266 4232 4304 4306
= 4260 918
addS 5 1
law 4309
refl 4230
law 4311
subst 4308 3249 9 4310 4312
subst 4261 4262 4232 4307 4313
intro 4314
gen 4315
mp 4235 4259 4316
gen 4317
gen 4318
mp 75 4229 4319
intro 4320
* 180 5
= 4107 4322
imp 65 4323
all 4324
= 4113 48
ind 65
= 4120 1
* 0 5
= 1 4329
spec 49 1 346
refl 48
law 4332
subst 4330 48 0 4331 4333
subst 4328 0 48 4334 4125
mp 4326 4327 4335
= 4155 1
= 4152 1
+ 64 5
* 6 17
= 1 4340
spec 62 1 346
spec 61 5 4342
refl 4322
law 4344
subst 4341 4322 4339 4343 4345
= 4152 42
refl 4150
law 4348
subst 4347 59 64 346 4349
subst 4338 4339 4322 4346 4350
subst 4337 4150 4322 4351 4158
intro 4352
gen 4353
mp 4325 4336 4354
gen 4355
mp 67 4321 4356
intro 4357
* 6 180
+ 4107 180
= 4359 4360
imp 61 4361
all 4362
* 180 0
+ 4113 0
= 4364 4365
ind 61
* 6 0
= 4368 1
+ 4120 0
= 1 4370
add0 4113
law 4372
refl 4365
law 4374
subst 4371 4365 4113 4373 4375
subst 4119 4113 4365 4376 4128
mul0 180
law 4378
subst 4369 0 4365 4377 4379
mp 4366 4367 4380
* 163 6
= 4382 1
+ 58 6
* 163 5
+ 4385 163
= 4386 1
+ 60 6
+ 69 5
+ 4389 163
= 4390 1
+ 60 5
s 4392
+ 4389 17
s 4394
= 4395 1
+ 4150 1
s 4397
+ 4152 5
s 4399
= 4400 1
+ 4150 180
+ 4152 6
= 4403 3251
refl 4402
law 4405
subst 4404 4150 4107 4161 4406
= 1 4403
addS 4150 1
law 4409
subst 4408 4402 4398 4410 4406
subst 4401 4402 4360 4407 4411
= 4395 180
+ 4389 1
+ 2548 5
= 4414 4415
+ 319 5
+ 4417 1
+ 2557 5
= 4418 4419
all 4420
spec 29 59 346
spec 4421 1 4422
spec 4416 5 4423
refl 4393
law 4425
subst 4413 4392 4397 4424 4426
subst 4396 4398 4360 4412 4427
addS 60 5
law 4429
subst 4391 4393 4360 4428 4430
= 4386 3255
refl 4384
law 4433
subst 4432 58 60 346 4434
subst 4387 4388 4360 4431 4435
mulS 6 1
law 4437
subst 4383 4384 4360 4436 4438
intro 4439
gen 4440
mp 4363 4381 4441
gen 4442
mp 63 4358 4443
intro 4444
* 51 180
= 4446 180
imp 56 4447
all 4448
* 51 0
= 4450 0
ind 56
mul0 51
law 4453
mp 4451 4452 4454
* 51 6
= 4456 1
+ 55 51
+ 1678 51
= 4459 1
+ 55 0
s 4461
+ 1678 0
s 4463
= 4464 1
s 55
s 1678
= 4467 180
refl 4466
law 4469
subst 4468 55 1 346 4470
= 4464 180
add0 55
law 4473
refl 4462
law 4475
subst 4472 4461 55 4474 4476
subst 4465 4466 180 4471 4477
addS 55 0
law 4479
subst 4460 4462 180 4478 4480
mulS 51 1
law 4482
subst 4457 4458 180 4481 4483
intro 4484
gen 4485
mp 4449 4455 4486
mp 57 4445 4487
intro 4488
* 5 51
= 4490 1
+ 4113 1
+ 4120 5
= 4493 1
= 4493 13
refl 4492
law 4496
subst 4495 4113 0 4125 4497
subst 4494 2 1 4093 4498
mulS 1 0
law 4500
subst 4491 4492 1 4499 4501
gen 4502
mp 54 4489 4503
intro 4504
* 0 180
= 4506 0
imp 49 4507
all 4508
* 0 0
= 4510 0
ind 49
mul0 0
law 4513
mp 4511 4512 4514
* 0 6
= 4516 1
+ 48 0
+ 4329 0
= 4519 1
add0 48
law 4521
subst 4520 48 0 346 4522
mulS 0 1
law 4524
subst 4517 4518 0 4523 4525
intro 4526
gen 4527
mp 4509 4515 4528
mp 50 4505 4529
intro 4530
= 108 25
= 107 17
imp 4532 4533
= 123 8
= 122 5
imp 4535 4536
all 4537
spec 40 17 346
spec 4538 5 4539
spec 4534 1 4540
= 130 1
= 3349 1
spec 14 5 2488
subst 4543 13 8 4544 346
subst 4542 42 8 4545 2461
mp 36 4541 4546
intro 4547
gen 4548
gen 4549
gen 4550
mp 47 4531 4551
intro 4552
= 2444 3249
imp 4554 37
imp 38 4555
all 4556
= 2495 2493
imp 4558 99
ind 38
subst 4083 2493 1 2499 346
subst 3006 2495 1 4561 3272
intro 4562
mp 4559 4560 4563
= 2416 9
inj 25 8
law 4566
subst 2453 3249 9 4310 346
= 1 2452
addS 17 1
law 4570
subst 4569 2444 2416 4571 2511
subst 3347 2444 9 4568 4572
mp 4565 4567 4573
mp 36 346 4574
intro 4575
intro 4576
gen 4577
mp 4557 4564 4578
gen 4579
gen 4580
mp 41 4553 4581
intro 4582
+ 107 18
= 4584 1
+ 4189 5
= 4586 1
+ 3907 1
+ 17 107
+ 4589 1
+ 17 108
= 4590 4591
spec 575 17 576
spec 4592 1 4593
= 4586 13
spec 1704 5 1705
refl 19
law 4597
subst 4595 18 3907 4596 4598
subst 4587 4588 31 4594 4599
= 1 4586
+ 4189 1
+ 107 25
= 4602 4603
= 3413 2477
all 4605
spec 23 17 346
spec 4606 5 4607
spec 4604 1 4608
subst 4601 19 20 4609 4598
subst 4585 19 31 4600 4610
gen 4611
gen 4612
gen 4613
mp 35 4583 4614
intro 4615
+ 17 13
+ 130 17
= 1 4618
spec 4606 1 4607
spec 574 5 4620
refl 26
law 4622
subst 4619 26 4617 4621 4623
= 4584 108
refl 20
law 4626
subst 4625 8 13 3282 4627
subst 4585 4617 26 4624 4628
subst 4587 20 26 4629 4609
gen 4630
gen 4631
gen 4632
mp 30 4616 4633
intro 4634
+ 18 180
+ 17 3249
= 4636 4637
imp 21 4638
all 4639
+ 8 0
+ 5 2493
= 4641 4642
ind 21
+ 18 0
= 4645 1
= 18 25
= 1 2495
refl 2493
law 4649
subst 4648 2493 1 2499 4650
refl 8
law 4652
subst 4647 1 2493 4651 4653
add0 8
law 4655
subst 4646 8 4642 4654 4656
mp 4643 4644 4657
+ 4189 6
= 4659 1
s 19
s 4586
= 4662 1
s 20
s 4584
= 4665 1
+ 17 9
+ 107 4263
= 4668 108
= 1 3263
subst 4670 3249 9 4310 3318
refl 4667
law 4672
subst 4669 9 3249 4671 4673
= 1 4668
addS 17 8
law 4676
subst 4675 4667 4664 4677 4673
subst 4666 4667 4637 4674 4678
= 4662 180
refl 4661
law 4681
subst 4680 19 20 346 4682
subst 4663 4664 4637 4679 4683
addS 18 1
law 4685
subst 4660 4661 4637 4684 4686
intro 4687
gen 4688
mp 4640 4658 4689
gen 4690
gen 4691
mp 24 4635 4692
intro 4693
+ 180 5
= 3249 4695
imp 14 4696
all 4697
= 2493 2
ind 14
+ 0 5
= 1 4701
refl 2
law 4703
subst 4702 2 1 4093 4704
subst 4081 1 2 4705 2499
mp 4699 4700 4706
= 4263 1
s 13
+ 6 17
= 1 4710
spec 11 1 346
spec 10 5 4712
refl 4695
law 4714
subst 4711 4695 4709 4713 4715
= 4263 180
refl 9
law 4718
subst 4717 8 13 346 4719
subst 4708 4709 4695 4716 4720
subst 3264 9 4695 4721 4310
intro 4722
gen 4723
mp 4698 4707 4724
gen 4725
mp 16 4694 4726
intro 4727
+ 6 180
s 3249
= 4729 4730
imp 10 4731
all 4732
+ 180 0
= 4734 2494
ind 10
+ 6 0
= 4737 1
subst 3213 1 2493 4651 3238
add0 180
law 4740
subst 4738 180 2494 4739 4741
mp 4735 4736 4742
+ 163 6
= 4744 1
s 7
s 3265
= 4747 1
s 9
s 4263
= 4750 180
refl 4749
law 4752
subst 4751 9 3249 4671 4753
= 4747 180
refl 4746
law 4756
subst 4755 7 9 346 4757
subst 4748 4749 4730 4754 4758
addS 6 1
law 4760
subst 4745 4746 4730 4759 4761
intro 4762
gen 4763
mp 4733 4743 4764
gen 4765
mp 12 4728 4766
intro 4767
+ 0 180
= 4769 180
imp 3 4770
all 4771
+ 0 0
= 4773 0
ind 3
add0 0
law 4776
mp 4774 4775 4777
+ 0 6
= 4779 1
s 2
s 4701
= 4782 180
refl 4781
law 4784
subst 4783 2 1 346 4785
addS 0 1
law 4787
subst 4780 4781 180 4786 4788
intro 4789
gen 4790
mp 4772 4778 4791
mp 4 4768 4792"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n1 * n3) + n5) = n2) → ((((n1 * n2) + n4) = (n0 * n3)) → (((n2 * n2) = (n0 * (n3 * n3))) → ((n4 * n4) = (n0 * (n5 * n5)))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (n1 * n1)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((n2 * n2) = (n0 * (n3 * n3))) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n5) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → (((n4 * n4) = (n0 * (n5 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n1 * n3) + n5) = n2) → ((((n1 * n2) + n4) = (n0 * n3)) → (((n2 * n2) = (n0 * (n3 * n3))) → ((n4 * n4) = (n0 * (n5 * n5)))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (n1 * n1)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n0) + n4) = ((Nat.succ n1) * (Nat.succ n1)))) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) → (((n2 * n2) = (n0 * (n3 * n3))) → (∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n5)) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) ∧ ((n4 * n4) = (n0 * (n5 * n5)))))))))))))))) :=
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
