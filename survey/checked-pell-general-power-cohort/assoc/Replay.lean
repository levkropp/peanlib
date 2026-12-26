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
v n3
* 0 1
v n4
v n2
* 3 4
+ 2 5
v n1
* 6 7
* 3 1
* 0 4
+ 9 10
v n0
* 11 12
+ 8 13
* 1 7
* 4 12
+ 15 16
* 3 17
* 4 7
* 1 12
+ 19 20
* 0 21
+ 18 22
+ 14 23
* 11 7
* 6 12
+ 25 26
* 0 17
* 3 21
+ 28 29
+ 27 30
= 24 31
all 32
all 33
all 34
all 35
all 36
all 37"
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
v n6
v n4
* 69 70
v n5
v n3
* 72 73
+ 71 74
* 75 17
* 72 70
* 69 73
+ 77 78
* 79 5
+ 76 80
* 70 17
* 73 5
+ 82 83
* 72 84
* 73 17
* 70 5
+ 86 87
* 69 88
+ 85 89
+ 81 90
= 91 1
* 17 70
* 1 93
* 17 72
* 1 95
* 73 70
* 1 97
* 73 72
* 1 99
* 5 93
* 5 95
* 5 97
* 5 99
+ 103 104
+ 102 105
+ 101 106
+ 100 107
+ 98 108
+ 96 109
+ 94 110
* 70 73
* 72 17
+ 112 113
* 114 5
+ 74 82
* 116 1
+ 115 117
+ 83 51
* 72 119
* 73 1
+ 50 121
* 70 122
+ 120 123
+ 118 124
* 79 17
* 75 5
+ 126 127
* 69 84
* 72 88
+ 129 130
+ 128 131
= 1 132
= 132 1
+ 102 103
+ 100 135
+ 94 136
+ 101 104
+ 98 138
+ 96 139
+ 137 140
* 70 69
* 5 142
* 73 69
* 17 144
* 70 72
* 17 146
+ 145 147
+ 143 148
+ 104 149
* 5 144
* 5 146
* 17 99
* 17 142
+ 153 154
+ 152 155
+ 151 156
+ 150 157
= 158 1
+ 136 140
+ 94 160
+ 149 157
+ 104 162
+ 104 1
= 163 164
= 162 1
+ 98 107
+ 96 167
+ 100 168
+ 147 154
+ 145 170
+ 153 171
+ 152 172
+ 151 173
+ 143 174
= 175 1
+ 100 167
+ 96 177
+ 143 173
+ 151 179
+ 151 1
= 180 181
+ 152 1
+ 143 183
+ 143 1
+ 152 185
= 184 186
v n7
* 72 188
* 17 189
+ 190 8
+ 190 1
+ 5 192
= 191 193
all 194
hyp
spec 34 100 196
spec 195 98 197
spec 187 107 198
refl 178
law 200
subst 182 177 109 199 201
+ 143 181
+ 151 185
= 203 204
spec 195 96 197
spec 205 167 206
subst 176 178 110 202 207
+ 135 140
+ 100 209
+ 148 157
+ 143 211
= 212 185
= 211 1
+ 101 105
+ 98 215
+ 96 216
+ 102 217
+ 153 170
+ 152 219
+ 151 220
+ 145 221
= 222 1
+ 102 216
+ 96 224
+ 145 220
+ 151 226
= 227 181
= 226 1
+ 102 215
+ 98 230
+ 145 219
+ 152 232
= 233 183
+ 153 1
+ 145 235
+ 145 1
+ 153 237
= 236 238
* 70 188
* 73 240
+ 241 8
+ 241 1
+ 5 243
= 242 244
all 245
spec 34 102 196
spec 246 101 247
spec 239 105 248
refl 231
law 250
subst 234 230 107 249 251
+ 145 183
+ 152 237
= 253 254
spec 246 98 247
spec 255 215 256
subst 229 231 167 252 257
refl 225
law 259
subst 228 224 167 258 260
+ 145 181
+ 151 237
= 262 263
spec 246 96 247
spec 264 216 265
subst 223 225 168 261 266
+ 103 140
+ 102 268
+ 147 157
+ 145 270
= 271 237
= 270 1
+ 103 139
+ 96 274
+ 147 156
+ 151 276
= 277 181
= 276 1
+ 103 138
+ 98 280
+ 147 155
+ 152 282
= 283 183
+ 147 235
+ 147 1
+ 153 286
= 285 287
* 72 69
* 73 289
+ 290 8
+ 290 1
+ 5 292
= 291 293
all 294
spec 34 103 196
spec 295 101 296
spec 288 104 297
refl 281
law 299
subst 284 280 215 298 300
+ 147 183
+ 152 286
= 302 303
spec 295 98 296
spec 304 138 305
subst 279 281 216 301 306
refl 275
law 308
subst 278 274 216 307 309
+ 147 181
+ 151 286
= 311 312
spec 295 96 296
spec 313 139 314
subst 273 275 217 310 315
refl 269
law 317
subst 272 268 217 316 318
+ 148 1
+ 145 286
= 320 321
+ 241 5
+ 323 1
= 324 242
all 325
spec 23 102 196
spec 326 103 327
spec 322 140 328
subst 214 269 218 319 329
subst 214 218 168 267 330
refl 210
law 332
subst 213 209 168 331 333
+ 149 1
+ 143 320
= 335 336
+ 190 5
+ 338 1
= 339 191
all 340
spec 23 100 196
spec 341 135 342
spec 337 140 343
subst 166 210 169 334 344
subst 166 169 110 208 345
refl 161
law 347
subst 165 160 110 346 348
+ 150 1
+ 104 335
= 350 351
+ 154 5
+ 353 1
+ 154 8
= 354 355
all 356
spec 23 94 196
spec 357 136 358
spec 352 140 359
subst 159 161 111 349 360
+ 137 124
+ 150 131
= 363 350
= 131 1
+ 96 104
+ 98 101
+ 366 367
+ 151 154
+ 152 153
+ 369 370
= 371 1
+ 104 367
+ 96 373
+ 154 370
+ 151 375
= 376 181
= 375 1
+ 104 101
+ 98 379
+ 154 153
+ 152 381
= 382 183
+ 154 1
+ 1 154
= 384 385
spec 15 104 196
spec 386 101 387
refl 380
law 389
subst 383 379 138 388 390
+ 154 183
+ 152 384
= 392 393
* 73 189
+ 395 8
+ 395 1
+ 5 397
= 396 398
all 399
spec 34 104 196
spec 400 98 401
spec 394 101 402
subst 378 380 139 391 403
refl 374
law 405
subst 377 373 139 404 406
+ 369 1
+ 151 384
= 408 409
* 17 240
+ 411 5
+ 412 1
+ 411 8
= 413 414
all 415
spec 23 96 196
spec 416 104 417
spec 410 367 418
subst 372 374 140 407 419
+ 366 123
+ 369 130
= 422 408
= 130 1
* 1 73
* 5 17
+ 425 426
* 70 427
* 5 70
* 17 73
+ 429 430
* 72 431
= 432 1
* 70 425
* 70 426
+ 434 435
* 72 429
* 72 430
+ 437 438
= 439 1
+ 98 435
+ 152 438
= 442 183
= 438 1
* 5 82
* 17 74
= 446 51
* 72 1
* 1 72
= 448 449
spec 47 70 196
spec 450 17 451
refl 445
law 453
subst 447 82 93 452 454
* 429 17
* 95 1
* 17 448
= 457 458
* 83 1
* 73 40
= 460 461
all 462
spec 67 5 196
spec 463 70 464
spec 459 17 465
* 87 17
* 113 73
= 468 425
spec 450 5 451
refl 467
law 471
subst 469 87 429 470 472
= 1 468
* 113 1
* 72 51
= 475 476
* 69 5
* 478 1
* 69 40
= 479 480
all 481
spec 67 70 196
spec 482 5 483
spec 477 17 484
subst 474 467 435 485 472
subst 444 467 456 473 486
subst 444 456 445 466 487
subst 444 445 101 455 488
refl 441
law 490
subst 443 435 101 489 491
+ 1 438
= 439 493
= 437 1
* 1 112
* 5 77
= 497 40
spec 450 73 451
refl 496
law 500
subst 498 112 97 499 501
* 1 70
* 503 73
* 5 72
* 505 1
* 5 448
= 506 507
spec 67 1 196
spec 66 70 509
spec 508 73 510
* 70 1
* 512 73
* 72 5
* 514 70
= 515 503
spec 450 1 451
refl 513
law 518
subst 516 512 503 517 519
= 1 515
* 514 1
* 72 40
= 522 523
spec 482 1 483
spec 524 73 525
subst 521 513 434 526 519
subst 495 513 504 520 527
subst 495 504 496 511 528
subst 495 496 98 502 529
refl 436
law 531
subst 494 434 98 530 532
subst 440 441 367 492 533
+ 429 1
* 72 535
+ 437 448
= 536 537
* 69 8
* 69 1
+ 478 540
= 539 541
all 542
spec 55 70 196
spec 543 425 544
spec 538 426 545
subst 433 436 367 534 546
= 130 448
= 88 1
+ 426 425
+ 430 1
+ 1 430
= 551 552
spec 15 426 196
spec 553 425 554
+ 426 121
+ 430 87
= 557 551
= 512 503
spec 47 73 196
spec 559 1 560
refl 556
law 562
subst 558 121 425 561 563
+ 1 87
= 88 565
= 121 425
spec 47 17 196
spec 567 5 568
refl 122
law 570
subst 566 50 426 569 571
subst 549 556 550 564 572
subst 549 550 427 555 573
refl 123
law 575
subst 548 122 427 574 576
subst 424 428 367 547 577
refl 421
law 579
subst 423 123 367 578 580
+ 1 130
= 131 582
= 129 1
* 1 17
* 5 73
+ 585 586
* 72 587
+ 586 93
* 69 589
= 590 1
* 72 585
* 72 586
+ 592 593
* 69 586
* 69 93
+ 595 596
= 597 1
+ 96 593
+ 151 596
= 600 181
= 596 1
* 5 74
* 17 71
= 604 51
* 1 69
= 540 606
spec 47 72 196
spec 607 73 608
refl 603
law 610
subst 605 74 99 609 611
* 505 73
* 17 69
* 614 1
* 17 540
= 615 616
spec 463 72 464
spec 617 73 618
* 514 73
* 69 17
* 621 70
= 622 503
spec 607 5 608
refl 620
law 625
subst 623 514 505 624 626
= 1 622
* 621 1
* 69 51
= 629 630
* 188 5
* 632 1
* 188 40
= 633 634
all 635
spec 67 72 196
spec 636 5 637
spec 631 73 638
subst 628 620 593 639 626
subst 602 620 613 627 640
subst 602 613 603 619 641
subst 602 603 104 612 642
refl 599
law 644
subst 601 593 104 643 645
+ 1 596
= 597 647
= 595 1
* 1 113
* 5 78
= 651 40
spec 607 17 608
refl 650
law 654
subst 652 113 95 653 655
* 449 17
* 5 69
* 658 1
* 5 540
= 659 660
spec 66 72 509
spec 661 17 662
* 448 17
* 478 73
= 665 425
spec 607 1 608
refl 664
law 668
subst 666 448 449 667 669
= 1 665
spec 636 1 637
spec 481 17 672
subst 671 664 592 673 669
subst 649 664 657 670 674
subst 649 657 650 663 675
subst 649 650 96 656 676
refl 594
law 678
subst 648 592 96 677 679
subst 598 599 366 646 680
+ 586 1
* 69 682
+ 595 540
= 683 684
* 188 8
* 188 1
+ 632 687
= 686 688
all 689
spec 55 72 196
spec 690 585 691
spec 685 586 692
subst 591 594 366 681 693
= 129 540
= 84 1
+ 586 585
+ 93 1
+ 1 93
= 698 699
spec 15 586 196
spec 700 585 701
+ 586 51
+ 93 83
= 704 698
spec 567 1 568
refl 703
law 707
subst 705 51 585 706 708
+ 1 83
= 84 710
spec 559 5 560
refl 119
law 713
subst 711 83 586 712 714
subst 696 703 697 709 715
subst 696 697 587 702 716
refl 120
law 718
subst 695 119 587 717 719
subst 584 588 366 694 720
refl 124
law 722
subst 583 120 366 721 723
subst 365 421 368 581 724
subst 365 368 140 420 725
refl 362
law 727
subst 364 124 140 726 728
+ 1 131
= 132 730
= 128 1
+ 94 100
+ 135 733
+ 104 143
+ 148 735
= 736 1
+ 100 103
+ 94 738
+ 102 739
+ 143 147
+ 104 741
+ 145 742
= 743 1
+ 102 738
+ 94 745
+ 145 741
+ 104 747
= 748 164
+ 145 185
+ 143 237
= 750 751
spec 246 100 247
spec 752 103 753
refl 746
law 755
subst 749 745 136 754 756
+ 145 164
+ 104 237
= 758 759
spec 246 94 247
spec 760 738 761
subst 744 746 137 757 762
+ 103 733
+ 102 764
+ 147 735
+ 145 766
= 767 237
= 766 1
+ 103 100
+ 94 770
+ 147 143
+ 104 772
= 773 164
+ 1 147
= 286 775
spec 15 103 196
spec 776 100 777
refl 771
law 779
subst 774 770 738 778 780
+ 147 164
+ 104 286
= 782 783
spec 295 94 296
spec 784 100 785
subst 769 771 739 781 786
refl 765
law 788
subst 768 764 739 787 789
spec 322 733 328
subst 737 765 740 790 791
subst 737 740 137 763 792
+ 135 117
+ 148 127
= 795 320
= 127 1
+ 93 99
* 798 1
+ 99 142
* 800 5
= 801 1
* 93 1
* 99 1
+ 803 804
* 99 5
* 142 5
+ 806 807
= 808 1
+ 94 804
+ 104 807
= 811 164
= 807 1
* 73 449
* 70 658
= 815 1
* 425 72
* 429 1
* 5 512
= 818 819
spec 66 73 509
spec 820 72 821
* 121 72
* 87 69
= 824 606
refl 823
law 826
subst 825 121 425 561 827
= 1 824
* 87 1
* 70 40
= 830 831
all 524
spec 67 73 196
spec 833 1 834
spec 832 72 835
subst 829 823 814 836 827
subst 816 823 817 828 837
subst 816 817 100 822 838
* 73 448
* 70 478
= 841 512
refl 840
law 843
subst 842 448 449 667 844
* 142 1
* 70 540
= 846 847
spec 833 72 834
spec 848 1 849
subst 813 840 814 845 850
subst 813 814 100 839 851
refl 810
law 853
subst 812 804 100 852 854
+ 1 807
= 808 856
= 806 1
* 17 503
* 73 505
= 860 1
* 585 70
* 586 1
* 5 121
= 863 864
spec 66 17 509
spec 865 70 866
* 51 70
* 83 72
= 869 449
refl 868
law 871
subst 870 51 585 706 872
= 1 869
all 832
spec 67 17 196
spec 875 1 876
spec 462 70 877
subst 874 868 859 878 872
subst 861 868 862 873 879
subst 861 862 94 867 880
* 17 512
* 73 514
= 883 121
refl 882
law 885
subst 884 512 503 517 886
= 804 840
spec 875 70 876
spec 888 1 889
subst 858 882 859 887 890
subst 858 859 94 881 891
refl 805
law 893
subst 857 803 94 892 894
subst 809 810 733 855 895
* 800 1
+ 804 846
= 897 898
+ 142 5
* 900 1
+ 846 40
= 901 902
all 903
spec 61 93 196
spec 904 99 905
spec 899 1 906
subst 802 805 733 896 907
= 127 45
= 75 1
+ 99 93
+ 142 1
+ 1 142
= 912 913
spec 15 99 196
spec 914 93 915
+ 99 82
+ 142 74
= 918 912
refl 917
law 920
subst 919 82 93 452 921
+ 1 74
= 75 923
refl 116
law 925
subst 924 74 99 609 926
subst 910 917 911 922 927
subst 910 911 798 916 928
refl 117
law 930
subst 909 116 798 929 931
subst 797 799 733 908 932
refl 794
law 934
subst 796 117 733 933 935
+ 1 127
= 128 937
= 126 1
+ 95 97
* 940 5
+ 144 146
* 942 17
= 943 1
* 95 5
* 97 5
+ 945 946
* 144 17
* 146 17
+ 948 949
= 950 1
+ 102 946
+ 145 949
= 953 237
= 949 1
* 73 429
* 70 95
= 957 1
* 586 70
= 803 882
spec 463 73 464
spec 960 70 961
* 83 70
* 82 72
= 964 449
refl 963
law 966
subst 965 83 586 712 967
= 1 964
* 82 1
* 70 51
= 970 971
spec 833 5 834
spec 972 70 973
subst 969 963 956 974 967
subst 958 963 959 968 975
subst 958 959 103 962 976
* 73 87
* 70 113
= 979 512
refl 978
law 981
subst 980 87 429 470 982
* 146 1
* 70 448
= 984 985
spec 833 70 834
spec 986 5 987
subst 955 978 956 983 988
subst 955 956 103 977 989
refl 952
law 991
subst 954 946 103 990 992
+ 1 949
= 950 994
= 948 1
* 17 505
* 73 614
= 998 1
* 426 72
* 430 1
* 17 121
= 1001 1002
spec 463 17 464
spec 1003 72 1004
* 50 72
* 86 69
= 1007 606
refl 1006
law 1009
subst 1008 50 426 569 1010
= 1 1007
* 86 1
* 73 51
= 1013 1014
spec 875 5 876
spec 1015 72 1016
subst 1012 1006 997 1017 1010
subst 999 1006 1000 1011 1018
subst 999 1000 102 1005 1019
* 17 514
* 73 621
= 1022 121
refl 1021
law 1024
subst 1023 514 505 624 1025
* 144 1
* 73 540
= 1027 1028
spec 875 72 876
spec 1029 5 1030
subst 996 1021 997 1026 1031
subst 996 997 102 1020 1032
refl 947
law 1034
subst 995 945 102 1033 1035
subst 951 952 135 993 1036
* 942 1
+ 1027 984
= 1038 1039
+ 240 5
* 1041 1
* 240 1
+ 1043 40
= 1042 1044
all 1045
spec 61 95 196
spec 1046 97 1047
spec 1040 5 1048
subst 944 947 135 1037 1049
= 126 585
= 79 1
+ 97 95
+ 146 1
+ 1 146
= 1054 1055
spec 15 97 196
spec 1056 95 1057
+ 97 113
+ 146 78
= 1060 1054
refl 1059
law 1062
subst 1061 113 95 653 1063
+ 1 78
= 79 1065
refl 114
law 1067
subst 1066 112 97 499 1068
subst 1052 1059 1053 1064 1069
subst 1052 1053 940 1058 1070
refl 115
law 1072
subst 1051 114 940 1071 1073
subst 939 941 135 1050 1074
refl 118
law 1076
subst 938 115 135 1075 1077
subst 732 794 734 936 1078
subst 732 734 137 793 1079
refl 125
law 1081
subst 731 118 137 1080 1082
subst 134 362 141 729 1083
subst 134 141 111 361 1084
subst 133 125 111 1085 1082
+ 140 137
+ 157 150
= 1088 1
+ 94 109
+ 96 1090
+ 151 164
+ 104 181
= 1092 1093
+ 411 1
+ 5 1095
= 414 1096
all 1097
spec 34 96 196
spec 1098 94 1099
spec 1094 109 1100
+ 139 137
+ 96 1102
+ 156 150
+ 151 1104
= 1105 181
= 1104 1
+ 94 108
+ 98 1108
+ 152 164
+ 104 183
= 1110 1111
* 17 289
+ 1113 8
+ 1113 1
+ 5 1115
= 1114 1116
all 1117
spec 34 98 196
spec 1118 94 1119
spec 1112 108 1120
+ 138 137
+ 98 1122
+ 155 150
+ 152 1124
= 1125 183
= 1124 1
+ 100 106
+ 94 1128
+ 101 1129
+ 143 171
+ 104 1131
+ 153 1132
= 1133 1
+ 101 1128
+ 94 1135
+ 153 1131
+ 104 1137
= 1138 164
+ 153 185
+ 143 235
= 1140 1141
* 73 142
+ 1143 8
+ 1143 1
+ 5 1145
= 1144 1146
all 1147
spec 34 101 196
spec 1148 100 1149
spec 1142 106 1150
refl 1136
law 1152
subst 1139 1135 108 1151 1153
+ 153 164
+ 104 235
= 1155 1156
spec 1148 94 1149
spec 1157 1128 1158
subst 1134 1136 1108 1154 1159
+ 104 137
+ 101 1161
+ 154 150
+ 153 1163
= 1164 235
= 1163 1
+ 104 136
+ 94 1167
+ 154 149
+ 104 1169
= 1170 164
= 1169 1
+ 104 135
+ 100 1173
+ 154 148
+ 143 1175
= 1176 185
= 1175 1
+ 104 103
+ 102 1179
+ 154 147
+ 145 1181
= 1182 237
spec 386 103 387
refl 1180
law 1185
subst 1183 1179 105 1184 1186
+ 154 237
+ 145 384
= 1188 1189
spec 400 102 401
spec 1190 103 1191
subst 1178 1180 106 1187 1192
refl 1174
law 1194
subst 1177 1173 106 1193 1195
+ 154 185
+ 143 384
= 1197 1198
spec 400 100 401
spec 1199 135 1200
subst 1172 1174 1128 1196 1201
refl 1168
law 1203
subst 1171 1167 1128 1202 1204
+ 154 164
+ 104 384
= 1206 1207
spec 400 94 401
spec 1208 136 1209
subst 1166 1168 1129 1205 1210
refl 1162
law 1212
subst 1165 1161 1129 1211 1213
+ 155 1
+ 153 384
= 1215 1216
+ 1143 5
+ 1218 1
= 1219 1144
all 1220
spec 23 101 196
spec 1221 104 1222
spec 1217 137 1223
subst 1127 1162 1130 1214 1224
subst 1127 1130 1108 1160 1225
refl 1123
law 1227
subst 1126 1122 1108 1226 1228
+ 156 1
+ 152 1215
= 1230 1231
+ 1113 5
+ 1233 1
= 1234 1114
all 1235
spec 23 98 196
spec 1236 138 1237
spec 1232 137 1238
subst 1107 1123 1109 1229 1239
subst 1107 1109 1090 1121 1240
refl 1103
law 1242
subst 1106 1102 1090 1241 1243
+ 157 1
+ 151 1230
= 1245 1246
spec 416 139 417
spec 1247 137 1248
subst 1089 1103 1091 1244 1249
subst 1089 1091 111 1101 1250
* 70 119
* 72 122
+ 1252 1253
+ 140 1254
+ 157 90
= 1256 1245
= 90 1
+ 94 103
+ 100 102
+ 1259 1260
+ 104 147
+ 143 145
+ 1262 1263
= 1264 1
+ 103 1260
+ 94 1266
+ 147 1263
+ 104 1268
= 1269 164
= 1268 1
+ 103 102
+ 100 1272
+ 147 145
+ 143 1274
= 1275 185
spec 776 102 777
refl 1273
law 1278
subst 1276 1272 135 1277 1279
+ 147 185
+ 143 286
= 1281 1282
spec 295 100 296
spec 1283 102 1284
subst 1271 1273 136 1280 1285
refl 1267
law 1287
subst 1270 1266 136 1286 1288
+ 1262 1
= 1290 783
spec 357 103 358
spec 1291 1260 1292
subst 1265 1267 137 1289 1293
+ 1259 1253
+ 1262 89
= 1296 1290
= 89 1
* 72 427
* 69 431
= 1300 1
* 72 425
* 72 426
+ 1302 1303
* 69 429
* 69 430
+ 1305 1306
= 1307 1
+ 100 1303
+ 143 1306
= 1310 185
= 1306 1
* 5 113
* 17 78
= 1314 51
refl 1313
law 1316
subst 1315 113 95 653 1317
* 505 17
spec 617 17 618
* 514 17
* 621 73
= 1322 425
refl 1321
law 1324
subst 1323 514 505 624 1325
= 1 1322
spec 631 17 638
subst 1327 1321 1303 1328 1325
subst 1312 1321 1319 1326 1329
subst 1312 1319 1313 1320 1330
subst 1312 1313 102 1318 1331
refl 1309
law 1333
subst 1311 1303 102 1332 1334
+ 1 1306
= 1307 1336
= 1305 1
* 1 74
* 5 71
= 1340 40
refl 1339
law 1342
subst 1341 74 99 609 1343
* 449 73
spec 661 73 662
* 448 73
* 478 70
= 1348 503
refl 1347
law 1350
subst 1349 448 449 667 1351
= 1 1348
spec 481 73 672
subst 1353 1347 1302 1354 1351
subst 1338 1347 1345 1352 1355
subst 1338 1345 1339 1346 1356
subst 1338 1339 100 1344 1357
refl 1304
law 1359
subst 1337 1302 100 1358 1360
subst 1308 1309 1260 1335 1361
* 69 535
+ 1305 540
= 1363 1364
spec 690 425 691
spec 1365 426 1366
subst 1301 1304 1260 1362 1367
= 89 540
refl 1253
law 1370
subst 1369 122 427 574 1371
subst 1298 1299 1260 1368 1372
refl 1295
law 1374
subst 1297 1253 1260 1373 1375
+ 1 89
= 90 1377
= 85 1
* 70 587
* 72 589
= 1381 1
* 70 585
* 70 586
+ 1383 1384
* 72 93
+ 593 1386
= 1387 1
+ 94 1384
+ 104 1386
= 1390 164
= 1386 1
* 5 112
* 17 77
= 1394 51
refl 1393
law 1396
subst 1395 112 97 499 1397
* 429 73
spec 459 73 465
* 87 73
* 113 70
= 1402 503
refl 1401
law 1404
subst 1403 87 429 470 1405
= 1 1402
spec 477 73 484
subst 1407 1401 1384 1408 1405
subst 1392 1401 1399 1406 1409
subst 1392 1399 1393 1400 1410
subst 1392 1393 103 1398 1411
refl 1389
law 1413
subst 1391 1384 103 1412 1414
+ 1 1386
= 1387 1416
= 593 1
* 1 82
= 603 40
refl 1419
law 1421
subst 1420 82 93 452 1422
* 503 17
spec 508 17 510
* 512 17
= 620 425
refl 1426
law 1428
subst 1427 512 503 517 1429
= 1 620
spec 524 17 525
subst 1431 1426 1383 1432 1429
subst 1418 1426 1424 1430 1433
subst 1418 1424 1419 1425 1434
subst 1418 1419 94 1423 1435
refl 1385
law 1437
subst 1417 1383 94 1436 1438
subst 1388 1389 1259 1415 1439
* 72 682
+ 593 448
= 1441 1442
spec 543 585 544
spec 1443 586 1444
subst 1382 1385 1259 1440 1445
= 85 448
refl 1252
law 1448
subst 1447 119 587 717 1449
subst 1379 1380 1259 1446 1450
refl 1254
law 1452
subst 1378 1252 1259 1451 1453
subst 1258 1295 1261 1376 1454
subst 1258 1261 137 1294 1455
refl 1255
law 1457
subst 1257 1254 137 1456 1458
+ 1 90
= 91 1460
* 116 5
* 114 1
+ 1462 1463
= 81 1
+ 96 98
+ 138 1466
+ 151 152
+ 155 1468
= 1469 1
+ 98 104
+ 96 1471
+ 101 1472
+ 152 154
+ 151 1474
+ 153 1475
= 1476 1
+ 101 1471
+ 96 1478
+ 153 1474
+ 151 1480
= 1481 181
+ 153 183
+ 152 235
= 1483 1484
spec 1148 98 1149
spec 1485 104 1486
refl 1479
law 1488
subst 1482 1478 139 1487 1489
+ 153 181
+ 151 235
= 1491 1492
spec 1148 96 1149
spec 1493 1471 1494
subst 1477 1479 140 1490 1495
+ 104 1466
+ 101 1497
+ 154 1468
+ 153 1499
= 1500 235
= 1499 1
+ 104 98
+ 96 1503
+ 154 152
+ 151 1505
= 1506 181
spec 386 98 387
refl 1504
law 1509
subst 1507 1503 1471 1508 1510
+ 154 181
= 1512 409
spec 400 96 401
spec 1513 98 1514
subst 1502 1504 1472 1511 1515
refl 1498
law 1517
subst 1501 1497 1472 1516 1518
spec 1217 1466 1223
subst 1470 1498 1473 1519 1520
subst 1470 1473 140 1496 1521
+ 138 1463
+ 155 80
= 1524 1215
= 80 1
* 940 1
* 942 5
= 1528 1
* 97 1
+ 457 1530
* 144 5
* 146 5
+ 1532 1533
= 1534 1
+ 96 1530
+ 151 1533
= 1537 181
= 1533 1
* 73 503
* 70 505
= 1541 1
* 425 70
spec 820 70 821
* 121 70
* 87 72
= 1546 449
refl 1545
law 1548
subst 1547 121 425 561 1549
= 1 1546
spec 832 70 835
subst 1551 1545 1540 1552 1549
subst 1542 1545 1543 1550 1553
subst 1542 1543 98 1544 1554
* 73 512
* 70 514
= 1557 512
refl 1556
law 1559
subst 1558 512 503 517 1560
spec 986 1 987
subst 1539 1556 1540 1561 1562
subst 1539 1540 98 1555 1563
refl 1536
law 1565
subst 1538 1530 98 1564 1566
+ 1 1533
= 1534 1568
= 1532 1
* 17 449
* 73 658
= 1572 1
* 585 72
spec 865 72 866
* 51 72
* 83 69
= 1577 606
refl 1576
law 1579
subst 1578 51 585 706 1580
= 1 1577
spec 462 72 877
subst 1582 1576 1571 1583 1580
subst 1573 1576 1574 1581 1584
subst 1573 1574 96 1575 1585
* 73 478
= 1587 121
refl 458
law 1589
subst 1588 448 449 667 1590
spec 1029 1 1030
subst 1570 458 1571 1591 1592
subst 1570 1571 96 1586 1593
refl 1531
law 1595
subst 1569 457 96 1594 1596
subst 1535 1536 1466 1567 1597
spec 1040 1 1048
subst 1529 1531 1466 1598 1599
= 80 45
refl 1463
law 1602
subst 1601 114 940 1071 1603
subst 1526 1527 1466 1600 1604
refl 1523
law 1606
subst 1525 1463 1466 1605 1607
+ 1 80
= 81 1609
= 76 1
* 798 5
* 800 17
= 1613 1
* 93 5
+ 1615 806
* 99 17
* 142 17
+ 1617 1618
= 1619 1
+ 101 806
+ 153 1618
= 1622 235
= 1618 1
* 70 614
= 1625 1
* 586 72
spec 960 72 961
* 82 69
= 1629 606
refl 869
law 1631
subst 1630 83 586 712 1632
= 1 1629
spec 972 72 973
subst 1634 869 860 1635 1632
subst 1626 869 1627 1633 1636
subst 1626 1627 104 1628 1637
* 70 621
= 1639 512
refl 883
law 1641
subst 1640 514 505 624 1642
spec 848 5 849
subst 1624 883 860 1643 1644
subst 1624 860 104 1638 1645
refl 1621
law 1647
subst 1623 806 104 1646 1648
+ 1 1618
= 1619 1650
= 1617 1
* 17 429
* 73 95
= 1654 1
* 426 70
spec 1003 70 1004
* 50 70
* 86 72
= 1659 449
refl 1658
law 1661
subst 1660 50 426 569 1662
= 1 1659
spec 1015 70 1016
subst 1664 1658 1653 1665 1662
subst 1655 1658 1656 1663 1666
subst 1655 1656 101 1657 1667
* 17 87
* 73 113
= 1670 121
refl 1669
law 1672
subst 1671 87 429 470 1673
spec 888 5 889
subst 1652 1669 1653 1674 1675
subst 1652 1653 101 1668 1676
refl 1616
law 1678
subst 1651 1615 101 1677 1679
subst 1620 1621 138 1649 1680
spec 899 5 906
subst 1614 1616 138 1681 1682
= 76 585
refl 1462
law 1685
subst 1684 116 798 929 1686
subst 1611 1612 138 1683 1687
refl 1464
law 1689
subst 1610 1462 138 1688 1690
subst 1465 1523 1467 1608 1691
subst 1465 1467 140 1522 1692
+ 1464 1254
refl 1694
law 1695
subst 1461 1464 140 1693 1696
subst 92 1255 1087 1459 1697
subst 92 1087 111 1251 1698
subst 92 111 125 1086 1699
gen 1700
gen 1701
gen 1702
gen 1703
gen 1704
gen 1705
intro 1706
s 1
* 50 1708
* 5 1708
* 17 1710
= 1709 1711
imp 65 1712
all 1713
* 40 0
* 1 0
* 5 1716
= 1715 1717
ind 65
* 50 0
= 1720 1
= 0 1
* 5 0
* 17 0
= 1724 51
= 1 1723
mul0 1
law 1727
refl 1716
law 1729
subst 1726 1716 0 1728 1730
refl 1723
law 1732
subst 1725 0 1716 1731 1733
= 1 1724
mul0 5
law 1736
subst 1735 1723 0 1737 1733
subst 1722 1723 1717 1734 1738
mul0 40
law 1740
subst 1721 0 1717 1739 1741
mp 1718 1719 1742
* 86 6
= 1744 1
+ 63 50
* 86 5
+ 1747 86
= 1748 1
+ 64 50
* 73 50
+ 1751 86
= 1752 1
+ 40 5
* 17 1754
+ 50 17
* 73 1756
= 1757 121
* 17 6
= 1 1759
mulS 5 1
law 1761
refl 1710
law 1763
subst 1760 1710 1754 1762 1764
refl 1755
law 1766
subst 1758 1754 1710 1765 1767
= 1 1757
+ 50 1
* 73 1770
+ 1751 121
= 1771 1772
* 70 8
+ 87 512
= 1774 1775
all 1776
spec 55 17 196
spec 1777 40 1778
spec 1773 5 1779
subst 1769 1755 1750 1780 1767
subst 1753 1755 1711 1768 1781
+ 1 86
= 1748 1783
refl 1746
law 1785
subst 1784 63 64 196 1786
subst 1749 1750 1711 1782 1787
mulS 50 1
law 1789
subst 1745 1746 1711 1788 1790
intro 1791
gen 1792
mp 1714 1743 1793
gen 1794
gen 1795
mp 68 1707 1796
intro 1797
+ 73 17
* 1799 5
= 1800 1
* 1 18
* 5 1799
= 1803 1
+ 585 45
+ 586 426
= 1806 1
+ 51 45
+ 83 426
+ 83 1
= 1809 1810
spec 47 1 196
spec 46 5 1812
refl 1808
law 1814
subst 1811 45 40 1813 1815
+ 1 426
= 1806 1817
spec 46 17 1812
refl 1805
law 1820
subst 1818 585 51 1819 1821
subst 1807 1808 58 1816 1822
+ 73 1
* 5 1824
+ 586 40
= 1825 1826
spec 55 1 196
spec 54 17 1828
spec 1827 5 1829
subst 1804 1805 58 1823 1830
* 1799 1
* 1 1799
= 1832 1833
spec 47 18 196
spec 1834 1 1835
subst 1801 1802 58 1831 1836
gen 1837
gen 1838
gen 1839
mp 62 1798 1840
intro 1841
+ 5 1708
* 17 1843
* 17 1708
+ 50 1845
= 1844 1846
imp 53 1847
all 1848
+ 1 0
* 5 1850
+ 40 1723
= 1851 1852
ind 53
+ 5 0
* 17 1855
= 1856 1
= 50 1
+ 40 0
+ 50 0
= 1860 1770
refl 1859
law 1862
subst 1861 0 1723 1738 1863
= 1 1860
add0 40
law 1866
subst 1865 1859 40 1867 1863
subst 1858 1859 1852 1864 1868
= 1856 51
add0 1
law 1871
refl 1851
law 1873
subst 1870 1850 1 1872 1874
subst 1857 40 1852 1869 1875
mp 1853 1854 1876
+ 17 6
* 73 1878
= 1879 1
* 17 9
s 18
* 73 1882
= 1883 1
+ 49 17
* 73 18
+ 1886 73
= 1887 1
+ 52 17
+ 86 83
+ 1890 73
= 1891 1
+ 51 17
+ 50 1893
+ 83 73
+ 86 1895
+ 86 1
= 1896 1897
* 73 6
= 1 1899
mulS 17 1
law 1901
refl 1845
law 1903
subst 1900 1845 1893 1902 1904
refl 1894
law 1906
subst 1898 1893 1845 1905 1907
+ 1890 1
+ 86 1810
= 1909 1910
+ 112 5
+ 1912 1
+ 112 8
= 1913 1914
all 1915
spec 23 50 196
spec 1916 51 1917
spec 1911 17 1918
subst 1892 1894 1846 1908 1919
+ 1 73
= 1887 1921
refl 1885
law 1923
subst 1922 49 52 196 1924
subst 1888 1889 1846 1920 1925
mulS 17 8
law 1927
subst 1884 1885 1846 1926 1928
= 1879 121
addS 5 1
law 1931
refl 1844
law 1933
subst 1930 1843 9 1932 1934
subst 1880 1881 1846 1929 1935
intro 1936
gen 1937
mp 1849 1877 1938
gen 1939
gen 1940
mp 56 1842 1941
intro 1942
* 1708 5
= 1710 1944
imp 46 1945
all 1946
= 1716 36
ind 46
= 1723 1
* 0 5
= 1 1951
spec 37 1 196
refl 36
law 1954
subst 1952 36 0 1953 1955
subst 1950 0 36 1956 1728
mp 1948 1949 1957
= 1759 1
= 1756 1
+ 45 5
* 6 17
= 1 1962
spec 43 1 196
spec 42 5 1964
refl 1944
law 1966
subst 1963 1944 1961 1965 1967
+ 1 17
= 1756 1969
refl 1754
law 1971
subst 1970 40 45 196 1972
subst 1960 1961 1944 1968 1973
subst 1959 1754 1944 1974 1762
intro 1975
gen 1976
mp 1947 1958 1977
gen 1978
mp 48 1943 1979
intro 1980
* 6 1708
+ 1710 1708
= 1982 1983
imp 42 1984
all 1985
* 1708 0
+ 1716 0
= 1987 1988
ind 42
* 6 0
= 1991 1
+ 1723 0
= 1 1993
add0 1716
law 1995
refl 1988
law 1997
subst 1994 1988 1716 1996 1998
subst 1722 1716 1988 1999 1731
mul0 1708
law 2001
subst 1992 0 1988 2000 2002
mp 1989 1990 2003
s 17
* 2005 6
= 2006 1
+ 39 6
* 2005 5
+ 2009 2005
= 2010 1
+ 41 6
+ 50 5
+ 2013 2005
= 2014 1
+ 41 5
s 2016
+ 2013 17
s 2018
= 2019 1
+ 1754 1
s 2021
+ 1756 5
s 2023
= 2024 1
+ 1754 1708
+ 1756 6
+ 1 6
= 2027 2028
refl 2026
law 2030
subst 2029 1754 1710 1765 2031
= 1 2027
addS 1754 1
law 2034
subst 2033 2026 2022 2035 2031
subst 2025 2026 1983 2032 2036
= 2019 1708
+ 2013 1
+ 1770 5
= 2039 2040
+ 86 5
+ 2042 1
+ 1897 5
= 2043 2044
all 2045
spec 29 40 196
spec 2046 1 2047
spec 2041 5 2048
refl 2017
law 2050
subst 2038 2016 2021 2049 2051
subst 2020 2022 1983 2037 2052
addS 41 5
law 2054
subst 2015 2017 1983 2053 2055
+ 1 2005
= 2010 2057
refl 2008
law 2059
subst 2058 39 41 196 2060
subst 2011 2012 1983 2056 2061
mulS 6 1
law 2063
subst 2007 2008 1983 2062 2064
intro 2065
gen 2066
mp 1986 2004 2067
gen 2068
mp 44 1981 2069
intro 2070
* 0 1708
= 2072 0
imp 37 2073
all 2074
* 0 0
= 2076 0
ind 37
mul0 0
law 2079
mp 2077 2078 2080
* 0 6
= 2082 1
+ 36 0
+ 1951 0
= 2085 1
add0 36
law 2087
subst 2086 36 0 196 2088
mulS 0 1
law 2090
subst 2083 2084 0 2089 2091
intro 2092
gen 2093
mp 2075 2081 2094
mp 38 2071 2095
intro 2096
+ 73 18
= 2098 1
+ 1799 5
= 2100 1
+ 5 17
+ 2102 1
+ 17 73
+ 2104 1
+ 17 1824
= 2105 2106
+ 73 5
+ 2108 1
+ 73 8
= 2109 2110
all 2111
spec 23 5 196
spec 2112 17 2113
spec 2107 1 2114
= 2100 13
= 1824 1921
spec 15 17 196
spec 2117 5 2118
refl 19
law 2120
subst 2116 18 2102 2119 2121
subst 2101 2103 31 2115 2122
= 1 2100
+ 1799 1
+ 73 25
= 2125 2126
+ 70 5
+ 2128 1
+ 70 8
= 2129 2130
all 2131
spec 23 17 196
spec 2132 5 2133
spec 2127 1 2134
subst 2124 19 20 2135 2121
subst 2099 19 31 2123 2136
gen 2137
gen 2138
gen 2139
mp 35 2097 2140
intro 2141
+ 17 13
+ 2108 17
= 1 2144
spec 2132 1 2133
spec 2111 5 2146
refl 26
law 2148
subst 2145 26 2143 2147 2149
= 2098 1824
= 25 1969
spec 15 5 196
spec 2152 1 2153
refl 20
law 2155
subst 2151 8 13 2154 2156
subst 2099 2143 26 2150 2157
subst 2101 20 26 2158 2135
gen 2159
gen 2160
gen 2161
mp 30 2142 2162
intro 2163
+ 18 1708
+ 17 1843
= 2165 2166
imp 21 2167
all 2168
+ 8 0
+ 5 1850
= 2170 2171
ind 21
+ 18 0
= 2174 1
= 18 25
= 1 1855
refl 1850
law 2178
subst 2177 1850 1 1872 2179
refl 8
law 2181
subst 2176 1 1850 2180 2182
add0 8
law 2184
subst 2175 8 2171 2183 2185
mp 2172 2173 2186
+ 1799 6
= 2188 1
s 19
s 2100
= 2191 1
s 20
s 2098
= 2194 1
+ 17 9
+ 73 1882
= 2197 1824
= 1 1878
refl 1843
law 2200
subst 2199 1843 9 1932 2201
refl 2196
law 2203
subst 2198 9 1843 2202 2204
= 1 2197
addS 17 8
law 2207
subst 2206 2196 2193 2208 2204
subst 2195 2196 2166 2205 2209
= 2191 1708
refl 2190
law 2212
subst 2211 19 20 196 2213
subst 2192 2193 2166 2210 2214
addS 18 1
law 2216
subst 2189 2190 2166 2215 2217
intro 2218
gen 2219
mp 2169 2187 2220
gen 2221
gen 2222
mp 24 2164 2223
intro 2224
+ 1708 5
= 1843 2226
imp 14 2227
all 2228
= 1850 2
ind 14
= 1855 1
+ 0 5
= 1 2233
spec 3 1 196
refl 2
law 2236
subst 2234 2 1 2235 2237
subst 2232 1 2 2238 1872
mp 2230 2231 2239
= 1878 1
= 1882 1
s 13
+ 6 17
= 1 2244
spec 11 1 196
spec 10 5 2246
refl 2226
law 2248
subst 2245 2226 2243 2247 2249
= 1882 1708
refl 9
law 2252
subst 2251 8 13 196 2253
subst 2242 2243 2226 2250 2254
subst 2241 9 2226 2255 1932
intro 2256
gen 2257
mp 2229 2240 2258
gen 2259
mp 16 2225 2260
intro 2261
+ 6 1708
s 1843
= 2263 2264
imp 10 2265
all 2266
+ 1708 0
s 1850
= 2268 2269
ind 10
+ 6 0
= 2272 1
= 6 1708
refl 1708
law 2275
subst 2274 1 1850 2180 2276
add0 1708
law 2278
subst 2273 1708 2269 2277 2279
mp 2270 2271 2280
+ 2005 6
= 2282 1
s 7
+ 2005 5
s 2285
= 2286 1
s 9
s 1882
= 2289 1708
refl 2288
law 2291
subst 2290 9 1843 2202 2292
= 2286 1708
refl 2284
law 2295
subst 2294 7 9 196 2296
subst 2287 2288 2264 2293 2297
addS 6 1
law 2299
subst 2283 2284 2264 2298 2300
intro 2301
gen 2302
mp 2267 2281 2303
gen 2304
mp 12 2262 2305
intro 2306
+ 0 1708
= 2308 1708
imp 3 2309
all 2310
+ 0 0
= 2312 0
ind 3
add0 0
law 2315
mp 2313 2314 2316
+ 0 6
= 2318 1
s 2
s 2233
= 2321 1708
refl 2320
law 2323
subst 2322 2 1 196 2324
addS 0 1
law 2326
subst 2319 2320 1708 2325 2327
intro 2328
gen 2329
mp 2311 2317 2330
mp 4 2307 2331"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 * n2) + (n1 * n3)) * n4) + (((n1 * n2) + (n0 * n3)) * n5)) + ((n1 * ((n2 * n4) + (n3 * n5))) + (n0 * ((n3 * n4) + (n2 * n5))))) = (((((n1 * n2) + (n0 * n3)) * n4) + (((n0 * n2) + (n1 * n3)) * n5)) + ((n0 * ((n2 * n4) + (n3 * n5))) + (n1 * ((n3 * n4) + (n2 * n5)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 * n2) + (n1 * n3)) * n4) + (((n1 * n2) + (n0 * n3)) * n5)) + ((n1 * ((n2 * n4) + (n3 * n5))) + (n0 * ((n3 * n4) + (n2 * n5))))) = (((((n1 * n2) + (n0 * n3)) * n4) + (((n0 * n2) + (n1 * n3)) * n5)) + ((n0 * ((n2 * n4) + (n3 * n5))) + (n1 * ((n3 * n4) + (n2 * n5)))))))))))) :=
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
