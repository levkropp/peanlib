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
  peanis_table% "v n9
v n8
* 0 1
z
= 2 3
v n7
v n6
* 5 6
= 7 3
v n5
v n4
* 9 10
= 11 3
v n3
v n2
* 13 14
= 15 3
v n1
v n0
* 17 18
= 19 3
* 5 5
* 6 6
+ 21 22
* 9 9
* 10 10
+ 24 25
* 1 26
* 10 9
+ 28 11
* 0 29
+ 27 30
+ 23 31
+ 32 3
* 6 5
+ 34 7
* 0 26
* 1 29
+ 36 37
+ 35 38
s 3
+ 39 40
= 33 41
* 13 13
* 14 14
+ 43 44
* 17 17
* 18 18
+ 46 47
* 1 48
* 18 17
+ 50 19
* 0 51
+ 49 52
+ 45 53
+ 54 3
* 14 13
+ 56 15
* 0 48
* 1 51
+ 58 59
+ 57 60
+ 61 40
= 55 62
* 5 13
* 6 14
+ 64 65
* 9 17
* 10 18
+ 67 68
* 0 69
* 10 17
* 9 18
+ 71 72
* 1 73
+ 70 74
+ 66 75
* 76 76
* 6 13
* 5 14
+ 78 79
* 1 69
* 0 73
+ 81 82
+ 80 83
* 84 84
+ 77 85
* 5 17
* 6 18
+ 87 88
* 9 13
* 10 14
+ 90 91
+ 89 92
* 93 93
* 6 17
* 5 18
+ 95 96
* 10 13
* 9 14
+ 98 99
+ 97 100
* 101 101
+ 94 102
* 1 103
* 101 93
* 93 101
+ 105 106
* 0 107
+ 104 108
+ 86 109
+ 110 3
* 84 76
* 76 84
+ 112 113
* 0 103
* 1 107
+ 115 116
+ 114 117
+ 118 40
= 111 119
imp 63 120
imp 42 121
imp 20 122
imp 16 123
imp 12 124
imp 8 125
imp 4 126
all 127
all 128
all 129
all 130
all 131
all 132
all 133
all 134
all 135
all 136
+ 40 3
* 138 138
+ 139 40
+ 3 3
* 141 141
+ 142 3
+ 140 143
* 144 144
+ 145 140
s 146
+ 147 18
* 40 17
s 149
= 148 150
bot
imp 151 152
all 153
imp 154 152
* 18 150
+ 156 146
= 14 157
imp 158 152
all 159
imp 160 152
imp 161 152
imp 155 162
imp 163 152
+ 6 9
* 165 165
+ 166 6
+ 10 13
* 168 168
+ 169 10
+ 167 170
* 171 171
+ 172 167
s 173
+ 174 18
= 175 150
imp 176 152
all 177
imp 178 152
+ 156 173
= 14 180
imp 181 152
all 182
imp 183 152
imp 184 152
imp 179 185
imp 186 152
s 13
+ 188 18
= 189 3
imp 190 152
all 191
imp 192 152
s 14
+ 194 18
* 188 10
s 196
= 195 197
imp 198 152
all 199
imp 200 152
* 18 197
+ 202 14
= 9 203
imp 204 152
all 205
imp 206 152
imp 207 152
imp 201 208
imp 209 152
s 17
+ 211 18
s 188
* 213 10
s 214
= 212 215
imp 216 152
all 217
imp 218 152
* 18 215
+ 220 17
= 9 221
imp 222 152
all 223
imp 224 152
imp 225 152
imp 219 226
imp 227 152
+ 5 6
* 229 229
+ 230 5
+ 9 10
* 232 232
+ 233 9
+ 231 234
* 235 235
+ 236 231
= 0 237
+ 13 14
* 239 239
+ 240 13
+ 17 18
* 242 242
+ 243 17
+ 241 244
* 245 245
+ 246 241
= 1 247
v n20
* 5 249
v n19
* 6 251
+ 250 252
v n22
v n18
* 9 255
v n17
* 10 257
+ 256 258
* 254 259
v n21
* 10 255
* 9 257
+ 262 263
* 261 264
+ 260 265
+ 253 266
+ 267 14
* 6 249
* 5 251
+ 269 270
* 261 259
* 254 264
+ 272 273
+ 271 274
+ 275 13
= 268 276
* 5 255
* 6 257
+ 278 279
* 9 249
* 10 251
+ 281 282
+ 280 283
+ 284 18
* 6 255
* 5 257
+ 286 287
* 10 249
* 9 251
+ 289 290
+ 288 291
+ 292 17
= 285 293
imp 294 152
imp 20 295
imp 296 152
imp 297 152
imp 277 298
imp 299 152
imp 300 152
imp 16 301
imp 302 152
imp 303 152
imp 248 304
imp 305 152
imp 306 152
imp 238 307
imp 308 152
imp 309 152
all 310
imp 311 152
imp 312 152
all 313
imp 314 152
imp 315 152
all 316
imp 317 152
imp 318 152
all 319
imp 320 152
imp 321 152
all 322
imp 323 152
imp 324 152
all 325
imp 326 152
imp 327 152
all 328
imp 329 152
imp 330 152
all 331
imp 332 152
imp 228 333
imp 210 334
imp 193 335
all 336
all 337
all 338
imp 339 152
imp 187 340
imp 341 152
imp 342 152
imp 164 343
imp 344 152
imp 345 152
all 346
imp 347 152
imp 348 152
all 349
imp 350 152
= 40 13
= 3 14
= 3 17
= 3 18
imp 355 152
imp 354 356
imp 357 152
imp 358 152
imp 353 359
imp 360 152
imp 361 152
imp 352 362
imp 363 152
imp 351 364
all 365
all 366
all 367
all 368
all 369
all 370
all 371
all 372
all 373
all 374
s 5
s 376
* 377 17
s 378
= 175 379
imp 380 152
all 381
imp 382 152
* 18 379
+ 384 173
= 14 385
imp 386 152
all 387
imp 388 152
imp 389 152
imp 383 390
imp 391 152
v n10
s 393
= 189 394
imp 395 152
all 396
imp 397 152
* 5 261
+ 399 269
v n23
+ 290 262
* 401 402
+ 282 256
* 254 404
+ 403 405
+ 400 406
+ 407 14
* 6 261
+ 409 250
* 254 402
* 401 404
+ 411 412
+ 410 413
+ 414 13
= 408 415
+ 270 286
* 9 261
+ 418 289
+ 417 419
+ 420 18
+ 252 278
* 10 261
+ 423 281
+ 422 424
+ 425 17
= 421 426
imp 427 152
imp 20 428
imp 429 152
imp 430 152
imp 416 431
imp 432 152
imp 433 152
imp 16 434
imp 435 152
imp 436 152
imp 248 437
imp 438 152
imp 439 152
imp 238 440
imp 441 152
imp 442 152
all 443
imp 444 152
imp 445 152
all 446
imp 447 152
imp 448 152
all 449
imp 450 152
imp 451 152
all 452
imp 453 152
imp 454 152
all 455
imp 456 152
imp 457 152
all 458
imp 459 152
imp 460 152
all 461
imp 462 152
imp 463 152
all 464
imp 465 152
imp 228 466
imp 210 467
imp 398 468
all 469
all 470
all 471
imp 472 152
imp 392 473
imp 474 152
imp 475 152
imp 164 476
imp 477 152
imp 478 152
all 479
imp 480 152
imp 481 152
all 482
imp 483 152
v n11
s 485
* 486 17
s 487
= 175 488
imp 489 152
all 490
imp 491 152
* 18 488
+ 493 173
= 14 494
imp 495 152
all 496
imp 497 152
imp 498 152
imp 492 499
imp 500 152
v n14
= 189 502
imp 503 152
all 504
imp 505 152
v n25
* 5 507
v n24
* 6 509
+ 508 510
v n27
* 9 401
* 10 254
+ 513 514
* 512 515
v n26
* 10 401
* 9 254
+ 518 519
* 517 520
+ 516 521
+ 511 522
+ 523 14
* 6 507
* 5 509
+ 525 526
* 517 515
* 512 520
+ 528 529
+ 527 530
+ 531 13
= 524 532
* 5 401
* 6 254
+ 534 535
* 9 507
* 10 509
+ 537 538
+ 536 539
+ 540 18
* 6 401
* 5 254
+ 542 543
* 10 507
* 9 509
+ 545 546
+ 544 547
+ 548 17
= 541 549
imp 550 152
imp 20 551
imp 552 152
imp 553 152
imp 533 554
imp 555 152
imp 556 152
imp 16 557
imp 558 152
imp 559 152
imp 248 560
imp 561 152
imp 562 152
imp 238 563
imp 564 152
imp 565 152
all 566
imp 567 152
imp 568 152
all 569
imp 570 152
imp 571 152
all 572
imp 573 152
imp 574 152
all 575
imp 576 152
imp 577 152
all 578
imp 579 152
imp 580 152
all 581
imp 582 152
imp 583 152
all 584
imp 585 152
imp 586 152
all 587
imp 588 152
imp 228 589
imp 210 590
imp 506 591
all 592
all 593
all 594
imp 595 152
imp 501 596
imp 597 152
imp 598 152
imp 164 599
imp 600 152
imp 601 152
all 602
imp 603 152
imp 604 152
all 605
imp 606 152
v n12
* 13 608
* 14 485
+ 609 610
* 17 393
* 18 0
+ 612 613
* 502 614
v n13
* 18 393
* 17 0
+ 617 618
* 616 619
+ 615 620
+ 611 621
+ 622 6
* 14 608
* 13 485
+ 624 625
* 616 614
* 502 619
+ 627 628
+ 626 629
+ 630 5
= 623 631
* 13 393
* 14 0
+ 633 634
* 17 608
* 18 485
+ 636 637
+ 635 638
+ 639 10
* 14 393
* 13 0
+ 641 642
* 18 608
* 17 485
+ 644 645
+ 643 646
+ 647 9
= 640 648
imp 649 152
imp 12 650
imp 651 152
imp 652 152
imp 632 653
imp 654 152
imp 655 152
imp 8 656
imp 657 152
imp 658 152
imp 607 659
imp 660 152
imp 661 152
all 662
imp 663 152
imp 664 152
all 665
imp 666 152
imp 667 152
all 668
imp 669 152
imp 670 152
all 671
imp 672 152
imp 484 673
all 674
all 675
all 676
all 677
all 678
all 679
all 680
all 681
all 682
all 683
all 684
+ 393 0
* 686 686
+ 687 393
+ 1 5
* 689 689
+ 690 1
+ 688 691
* 692 692
+ 693 688
s 694
+ 695 18
= 696 488
imp 697 152
all 698
imp 699 152
+ 493 694
= 14 701
imp 702 152
all 703
imp 704 152
imp 705 152
imp 700 706
imp 707 152
imp 708 596
imp 709 152
imp 710 152
imp 164 711
imp 712 152
imp 713 152
all 714
imp 715 152
imp 716 152
all 717
imp 718 152
* 5 608
* 6 485
+ 720 721
* 9 393
* 10 0
+ 723 724
* 502 725
* 10 393
* 9 0
+ 727 728
* 616 729
+ 726 730
+ 722 731
+ 732 14
* 6 608
* 5 485
+ 734 735
* 616 725
* 502 729
+ 737 738
+ 736 739
+ 740 13
= 733 741
* 5 393
* 6 0
+ 743 744
* 9 608
* 10 485
+ 746 747
+ 745 748
+ 749 18
* 6 393
* 5 0
+ 751 752
* 10 608
* 9 485
+ 754 755
+ 753 756
+ 757 17
= 750 758
imp 759 152
imp 20 760
imp 761 152
imp 762 152
imp 742 763
imp 764 152
imp 765 152
imp 16 766
imp 767 152
s 486
* 769 17
s 770
= 175 771
imp 772 152
all 773
imp 774 152
* 18 771
+ 776 173
= 14 777
imp 778 152
all 779
imp 780 152
imp 781 152
imp 775 782
imp 783 152
s 502
= 189 785
imp 786 152
all 787
imp 788 152
imp 789 591
all 790
all 791
all 792
imp 793 152
imp 784 794
imp 795 152
imp 796 152
imp 164 797
imp 798 152
imp 799 152
all 800
imp 801 152
imp 802 152
all 803
imp 804 152
imp 768 805
imp 719 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
all 814
all 815
all 816
all 817
all 818
all 819
all 820
all 821
* 376 17
s 823
= 175 824
imp 825 152
all 826
imp 827 152
* 18 824
+ 829 173
= 14 830
imp 831 152
all 832
imp 833 152
imp 834 152
imp 828 835
imp 836 152
= 189 393
imp 838 152
all 839
imp 840 152
imp 841 468
all 842
all 843
all 844
imp 845 152
imp 837 846
imp 847 152
imp 848 152
imp 164 849
imp 850 152
imp 851 152
all 852
imp 853 152
imp 854 152
all 855
imp 856 152
imp 857 152
all 858
imp 859 152
imp 860 152
all 861
imp 862 152
imp 863 152
all 864
imp 865 152
imp 866 152
all 867
imp 868 152
all 869
all 870
all 871
all 872
all 873
all 874
all 875
= 5 13
= 6 14
= 9 17
= 10 18
imp 880 152
imp 879 881
imp 882 152
imp 883 152
imp 878 884
imp 885 152
imp 886 152
imp 877 887
imp 888 152
imp 607 889
imp 719 890
all 891
all 892
all 893
all 894
all 895
all 896
all 897
all 898
all 899
all 900
all 901
all 902
all 903
all 904
all 905
imp 805 768
imp 719 907
all 908
all 909
all 910
all 911
all 912
all 913
all 914
all 915
all 916
all 917
all 918
all 919
all 920
all 921
all 922
imp 923 152
imp 906 924
imp 925 152
imp 926 152
imp 876 927
imp 928 152
imp 929 152
imp 822 930
imp 931 152
imp 932 152
imp 685 933
imp 934 152
imp 935 152
imp 375 936
imp 937 152
* 10 48
* 9 51
+ 939 940
+ 45 941
+ 942 3
* 9 48
* 10 51
+ 944 945
+ 57 946
+ 947 40
= 943 948
* 393 51
+ 58 950
+ 45 951
+ 952 3
* 393 48
+ 954 52
+ 57 955
+ 956 40
= 953 957
imp 958 152
imp 20 959
imp 960 152
imp 961 152
imp 16 962
imp 963 152
imp 857 964
all 965
all 966
all 967
all 968
all 969
imp 949 970
imp 20 971
imp 16 972
imp 12 973
all 974
all 975
all 976
all 977
all 978
all 979
imp 938 980
imp 137 981"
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
s 0
* 45 1
= 46 1
all 47
* 6 1
* 5 1
+ 50 1
= 49 51
all 52
all 53
* 1 5
= 50 55
all 56
all 57
* 17 8
* 17 5
* 17 1
+ 60 61
= 59 62
all 63
all 64
all 65
* 18 1
+ 61 50
= 67 68
all 69
all 70
all 71
+ 45 0
* 73 73
+ 74 45
+ 0 0
* 76 76
+ 77 0
+ 75 78
* 79 79
+ 80 75
s 81
+ 82 1
* 45 5
s 84
= 83 85
bot
imp 86 87
all 88
imp 89 87
* 1 85
+ 91 81
= 17 92
imp 93 87
all 94
imp 95 87
imp 96 87
imp 90 97
imp 98 87
v n6
v n5
+ 100 101
* 102 102
+ 103 100
v n4
v n3
+ 105 106
* 107 107
+ 108 105
+ 104 109
* 110 110
+ 111 104
s 112
+ 113 1
= 114 85
imp 115 87
all 116
imp 117 87
+ 91 112
= 17 119
imp 120 87
all 121
imp 122 87
imp 123 87
imp 118 124
imp 125 87
s 106
+ 127 1
= 128 0
imp 129 87
all 130
imp 131 87
s 17
+ 133 1
* 127 105
s 135
= 134 136
imp 137 87
all 138
imp 139 87
* 1 136
+ 141 17
= 101 142
imp 143 87
all 144
imp 145 87
imp 146 87
imp 140 147
imp 148 87
s 127
* 150 105
s 151
= 7 152
imp 153 87
all 154
imp 155 87
* 1 152
+ 157 5
= 101 158
imp 159 87
all 160
imp 161 87
imp 162 87
imp 156 163
imp 164 87
v n9
v n7
+ 167 100
* 168 168
+ 169 167
+ 101 105
* 171 171
+ 172 101
+ 170 173
* 174 174
+ 175 170
= 166 176
v n8
+ 106 17
* 179 179
+ 180 106
* 8 8
+ 182 5
+ 181 183
* 184 184
+ 185 181
= 178 186
* 106 17
= 188 0
v n20
* 167 190
v n19
* 100 192
+ 191 193
v n22
v n18
* 101 196
v n17
* 105 198
+ 197 199
* 195 200
v n21
* 105 196
* 101 198
+ 203 204
* 202 205
+ 201 206
+ 194 207
+ 208 17
* 100 190
* 167 192
+ 210 211
* 202 200
* 195 205
+ 213 214
+ 212 215
+ 216 106
= 209 217
= 50 0
* 167 196
* 100 198
+ 220 221
* 101 190
* 105 192
+ 223 224
+ 222 225
+ 226 1
* 100 196
* 167 198
+ 228 229
* 105 190
* 101 192
+ 231 232
+ 230 233
+ 234 5
= 227 235
imp 236 87
imp 219 237
imp 238 87
imp 239 87
imp 218 240
imp 241 87
imp 242 87
imp 189 243
imp 244 87
imp 245 87
imp 187 246
imp 247 87
imp 248 87
imp 177 249
imp 250 87
imp 251 87
all 252
imp 253 87
imp 254 87
all 255
imp 256 87
imp 257 87
all 258
imp 259 87
imp 260 87
all 261
imp 262 87
imp 263 87
all 264
imp 265 87
imp 266 87
all 267
imp 268 87
imp 269 87
all 270
imp 271 87
imp 272 87
all 273
imp 274 87
imp 165 275
imp 149 276
imp 132 277
all 278
all 279
all 280
imp 281 87
imp 126 282
imp 283 87
imp 284 87
imp 99 285
imp 286 87
imp 287 87
all 288
imp 289 87
imp 290 87
all 291
imp 292 87
= 45 106
= 0 17
= 0 5
= 0 1
imp 297 87
imp 296 298
imp 299 87
imp 300 87
imp 295 301
imp 302 87
imp 303 87
imp 294 304
imp 305 87
imp 293 306
all 307
all 308
all 309
all 310
all 311
all 312
all 313
all 314
all 315
all 316
s 167
s 318
* 319 5
s 320
= 114 321
imp 322 87
all 323
imp 324 87
* 1 321
+ 326 112
= 17 327
imp 328 87
all 329
imp 330 87
imp 331 87
imp 325 332
imp 333 87
v n10
s 335
= 128 336
imp 337 87
all 338
imp 339 87
* 167 202
+ 341 210
v n23
+ 232 203
* 343 344
+ 224 197
* 195 346
+ 345 347
+ 342 348
+ 349 17
* 100 202
+ 351 191
* 195 344
* 343 346
+ 353 354
+ 352 355
+ 356 106
= 350 357
+ 211 228
* 101 202
+ 360 231
+ 359 361
+ 362 1
+ 193 220
* 105 202
+ 365 223
+ 364 366
+ 367 5
= 363 368
imp 369 87
imp 219 370
imp 371 87
imp 372 87
imp 358 373
imp 374 87
imp 375 87
imp 189 376
imp 377 87
imp 378 87
imp 187 379
imp 380 87
imp 381 87
imp 177 382
imp 383 87
imp 384 87
all 385
imp 386 87
imp 387 87
all 388
imp 389 87
imp 390 87
all 391
imp 392 87
imp 393 87
all 394
imp 395 87
imp 396 87
all 397
imp 398 87
imp 399 87
all 400
imp 401 87
imp 402 87
all 403
imp 404 87
imp 405 87
all 406
imp 407 87
imp 165 408
imp 149 409
imp 340 410
all 411
all 412
all 413
imp 414 87
imp 334 415
imp 416 87
imp 417 87
imp 99 418
imp 419 87
imp 420 87
all 421
imp 422 87
imp 423 87
all 424
imp 425 87
v n11
s 427
* 428 5
s 429
= 114 430
imp 431 87
all 432
imp 433 87
* 1 430
+ 435 112
= 17 436
imp 437 87
all 438
imp 439 87
imp 440 87
imp 434 441
imp 442 87
v n14
= 128 444
imp 445 87
all 446
imp 447 87
v n25
* 167 449
v n24
* 100 451
+ 450 452
v n27
* 101 343
* 105 195
+ 455 456
* 454 457
v n26
* 105 343
* 101 195
+ 460 461
* 459 462
+ 458 463
+ 453 464
+ 465 17
* 100 449
* 167 451
+ 467 468
* 459 457
* 454 462
+ 470 471
+ 469 472
+ 473 106
= 466 474
* 167 343
* 100 195
+ 476 477
* 101 449
* 105 451
+ 479 480
+ 478 481
+ 482 1
* 100 343
* 167 195
+ 484 485
* 105 449
* 101 451
+ 487 488
+ 486 489
+ 490 5
= 483 491
imp 492 87
imp 219 493
imp 494 87
imp 495 87
imp 475 496
imp 497 87
imp 498 87
imp 189 499
imp 500 87
imp 501 87
imp 187 502
imp 503 87
imp 504 87
imp 177 505
imp 506 87
imp 507 87
all 508
imp 509 87
imp 510 87
all 511
imp 512 87
imp 513 87
all 514
imp 515 87
imp 516 87
all 517
imp 518 87
imp 519 87
all 520
imp 521 87
imp 522 87
all 523
imp 524 87
imp 525 87
all 526
imp 527 87
imp 528 87
all 529
imp 530 87
imp 165 531
imp 149 532
imp 448 533
all 534
all 535
all 536
imp 537 87
imp 443 538
imp 539 87
imp 540 87
imp 99 541
imp 542 87
imp 543 87
all 544
imp 545 87
imp 546 87
all 547
imp 548 87
* 167 100
= 550 0
v n12
* 106 552
* 17 427
+ 553 554
* 5 335
* 1 166
+ 556 557
* 444 558
v n13
* 1 335
* 5 166
+ 561 562
* 560 563
+ 559 564
+ 555 565
+ 566 100
* 17 552
* 106 427
+ 568 569
* 560 558
* 444 563
+ 571 572
+ 570 573
+ 574 167
= 567 575
* 101 105
= 577 0
* 106 335
* 17 166
+ 579 580
* 5 552
* 1 427
+ 582 583
+ 581 584
+ 585 105
* 17 335
* 106 166
+ 587 588
* 1 552
* 5 427
+ 590 591
+ 589 592
+ 593 101
= 586 594
imp 595 87
imp 578 596
imp 597 87
imp 598 87
imp 576 599
imp 600 87
imp 601 87
imp 551 602
imp 603 87
imp 604 87
imp 549 605
imp 606 87
imp 607 87
all 608
imp 609 87
imp 610 87
all 611
imp 612 87
imp 613 87
all 614
imp 615 87
imp 616 87
all 617
imp 618 87
imp 426 619
all 620
all 621
all 622
all 623
all 624
all 625
all 626
all 627
all 628
all 629
all 630
+ 335 166
* 632 632
+ 633 335
+ 178 167
* 635 635
+ 636 178
+ 634 637
* 638 638
+ 639 634
s 640
+ 641 1
= 642 430
imp 643 87
all 644
imp 645 87
+ 435 640
= 17 647
imp 648 87
all 649
imp 650 87
imp 651 87
imp 646 652
imp 653 87
imp 654 538
imp 655 87
imp 656 87
imp 99 657
imp 658 87
imp 659 87
all 660
imp 661 87
imp 662 87
all 663
imp 664 87
* 167 552
* 100 427
+ 666 667
* 101 335
* 105 166
+ 669 670
* 444 671
* 105 335
* 101 166
+ 673 674
* 560 675
+ 672 676
+ 668 677
+ 678 17
* 100 552
* 167 427
+ 680 681
* 560 671
* 444 675
+ 683 684
+ 682 685
+ 686 106
= 679 687
* 167 335
* 100 166
+ 689 690
* 101 552
* 105 427
+ 692 693
+ 691 694
+ 695 1
* 100 335
* 167 166
+ 697 698
* 105 552
* 101 427
+ 700 701
+ 699 702
+ 703 5
= 696 704
imp 705 87
imp 219 706
imp 707 87
imp 708 87
imp 688 709
imp 710 87
imp 711 87
imp 189 712
imp 713 87
s 428
* 715 5
s 716
= 114 717
imp 718 87
all 719
imp 720 87
* 1 717
+ 722 112
= 17 723
imp 724 87
all 725
imp 726 87
imp 727 87
imp 721 728
imp 729 87
s 444
= 128 731
imp 732 87
all 733
imp 734 87
imp 735 533
all 736
all 737
all 738
imp 739 87
imp 730 740
imp 741 87
imp 742 87
imp 99 743
imp 744 87
imp 745 87
all 746
imp 747 87
imp 748 87
all 749
imp 750 87
imp 714 751
imp 665 752
all 753
all 754
all 755
all 756
all 757
all 758
all 759
all 760
all 761
all 762
all 763
all 764
all 765
all 766
all 767
* 318 5
s 769
= 114 770
imp 771 87
all 772
imp 773 87
* 1 770
+ 775 112
= 17 776
imp 777 87
all 778
imp 779 87
imp 780 87
imp 774 781
imp 782 87
= 128 335
imp 784 87
all 785
imp 786 87
imp 787 410
all 788
all 789
all 790
imp 791 87
imp 783 792
imp 793 87
imp 794 87
imp 99 795
imp 796 87
imp 797 87
all 798
imp 799 87
imp 800 87
all 801
imp 802 87
imp 803 87
all 804
imp 805 87
imp 806 87
all 807
imp 808 87
imp 809 87
all 810
imp 811 87
imp 812 87
all 813
imp 814 87
all 815
all 816
all 817
all 818
all 819
all 820
all 821
= 167 106
= 100 17
= 101 5
= 105 1
imp 826 87
imp 825 827
imp 828 87
imp 829 87
imp 824 830
imp 831 87
imp 832 87
imp 823 833
imp 834 87
imp 549 835
imp 665 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
all 844
all 845
all 846
all 847
all 848
all 849
all 850
all 851
imp 751 714
imp 665 853
all 854
all 855
all 856
all 857
all 858
all 859
all 860
all 861
all 862
all 863
all 864
all 865
all 866
all 867
all 868
imp 869 87
imp 852 870
imp 871 87
imp 872 87
imp 822 873
imp 874 87
imp 875 87
imp 768 876
imp 877 87
imp 878 87
imp 631 879
imp 880 87
imp 881 87
imp 317 882
imp 883 87
imp 884 317
imp 884 631
+ 101 17
= 887 107
+ 106 1
= 889 18
+ 101 1
+ 105 5
= 891 892
imp 890 893
imp 888 894
all 895
all 896
all 897
all 898
all 899
all 900
+ 167 105
= 902 102
+ 167 106
+ 105 1
+ 904 905
+ 100 17
+ 101 5
+ 907 908
= 906 909
imp 890 910
imp 903 911
all 912
all 913
all 914
all 915
all 916
all 917
all 918
all 919
* 101 5
* 105 1
+ 921 922
* 106 1
+ 60 924
+ 923 925
* 105 5
* 101 1
+ 927 928
* 106 5
+ 930 61
+ 929 931
= 926 932
imp 888 933
all 934
all 935
all 936
all 937
all 938
all 939
* 167 106
* 100 17
+ 941 942
+ 943 929
* 100 106
* 167 17
+ 945 946
+ 947 923
= 944 948
imp 890 949
imp 903 950
all 951
all 952
all 953
all 954
all 955
all 956
all 957
all 958
+ 5 17
+ 1 106
= 960 961
imp 890 962
all 963
all 964
all 965
all 966
= 18 889
imp 890 968
all 969
all 970
all 971
all 972
* 166 178
= 974 0
* 167 167
* 100 100
+ 976 977
* 101 101
* 105 105
+ 979 980
* 178 981
* 105 101
+ 983 577
* 166 984
+ 982 985
+ 978 986
+ 987 0
* 100 167
+ 989 550
* 166 981
* 178 984
+ 991 992
+ 990 993
+ 994 45
= 988 995
* 106 106
* 17 17
+ 997 998
* 5 5
* 1 1
+ 1000 1001
* 178 1002
+ 55 50
* 166 1004
+ 1003 1005
+ 999 1006
+ 1007 0
* 17 106
+ 1009 188
* 166 1002
* 178 1004
+ 1011 1012
+ 1010 1013
+ 1014 45
= 1008 1015
* 166 923
* 178 929
+ 1017 1018
+ 943 1019
* 1020 1020
* 178 923
* 166 929
+ 1022 1023
+ 947 1024
* 1025 1025
+ 1021 1026
* 167 5
* 100 1
+ 1028 1029
* 101 106
* 105 17
+ 1031 1032
+ 1030 1033
* 1034 1034
* 100 5
* 167 1
+ 1036 1037
* 105 106
* 101 17
+ 1039 1040
+ 1038 1041
* 1042 1042
+ 1035 1043
* 178 1044
* 1042 1034
* 1034 1042
+ 1046 1047
* 166 1048
+ 1045 1049
+ 1027 1050
+ 1051 0
* 1025 1020
* 1020 1025
+ 1053 1054
* 166 1044
* 178 1048
+ 1056 1057
+ 1055 1058
+ 1059 45
= 1052 1060
imp 1016 1061
imp 996 1062
imp 219 1063
imp 189 1064
imp 578 1065
imp 551 1066
imp 975 1067
all 1068
all 1069
all 1070
all 1071
all 1072
all 1073
all 1074
all 1075
all 1076
all 1077
imp 1078 1078
* 335 1004
+ 1011 1080
+ 999 1081
+ 1082 0
* 335 1002
+ 1084 1005
+ 1010 1085
+ 1086 45
= 1083 1087
imp 1088 87
imp 219 1089
imp 1090 87
imp 1091 87
imp 189 1092
imp 1093 87
imp 803 1094
all 1095
all 1096
all 1097
all 1098
imp 426 1094
all 1100
all 1101
all 1102
all 1103
imp 1099 1104
all 1105
imp 1016 87
imp 219 1107
imp 1108 87
imp 1109 87
imp 189 1110
imp 1111 87
imp 293 1112
all 1113
all 1114
all 1115
all 1116
ind 1099
= 1039 0
= 61 0
+ 980 997
+ 998 1001
* 166 1122
* 1 17
+ 1124 61
* 335 1125
+ 1123 1126
+ 1121 1127
+ 1128 0
* 106 105
+ 1130 1039
* 335 1122
* 166 1125
+ 1132 1133
+ 1131 1134
+ 1135 45
= 1129 1136
imp 1137 87
imp 1120 1138
imp 1139 87
imp 1140 87
imp 1119 1141
imp 1142 87
hyp
* 1 0
= 1145 0
* 0 0
+ 1001 1147
* 166 1148
+ 42 1145
* 335 1150
+ 1149 1151
+ 1121 1152
+ 1153 0
* 335 1148
* 166 1150
+ 1155 1156
+ 1131 1157
+ 1158 45
= 1154 1159
imp 1160 87
imp 1146 1161
imp 1162 87
imp 1163 87
imp 1119 1164
imp 1165 87
= 922 0
= 1147 0
+ 980 1001
+ 1147 1147
* 166 1170
* 335 1170
+ 1171 1172
+ 1169 1173
+ 1174 0
* 1 105
+ 1176 922
+ 1172 1171
+ 1177 1178
+ 1179 45
= 1175 1180
imp 1181 87
imp 1168 1182
imp 1183 87
imp 1184 87
imp 1167 1185
imp 1186 87
+ 1148 1173
+ 1188 0
+ 1150 1178
+ 1190 45
= 1189 1191
imp 1192 87
imp 1168 1193
imp 1194 87
imp 1195 87
imp 1146 1196
imp 1197 87
* 45 45
+ 1199 1147
* 178 1170
+ 1201 1171
+ 1200 1202
+ 1203 0
* 0 45
* 45 0
+ 1205 1206
+ 1171 1201
+ 1207 1208
+ 1209 45
= 1204 1210
imp 1211 87
imp 1168 1212
imp 1213 87
= 1206 0
mul0 45
law 1216
mp 1215 1144 1217
mul0 0
law 1219
mp 1168 1144 1220
+ 1200 1173
+ 1222 0
= 1223 1
+ 1207 1178
+ 1225 45
= 1 1226
= 1226 1
+ 0 45
spec 3 45 1144
+ 1 45
= 1226 1231
= 1225 1
add0 0
law 1234
+ 0 1208
+ 0 1178
= 1237 2
= 1178 1
+ 0 1201
+ 0 1171
= 1241 2
= 1171 1
* 178 0
mul0 178
law 1245
* 166 1
= 1171 1247
= 1170 1
+ 0 1147
= 1250 2
refl 1250
law 1252
subst 1251 1147 0 1220 1253
+ 1 1147
= 1170 1255
refl 1170
law 1257
subst 1256 1147 0 1220 1258
subst 1249 1250 76 1254 1259
subst 1249 76 0 1235 1260
refl 1201
law 1262
subst 1248 1170 0 1261 1263
subst 1243 1244 0 1246 1264
refl 1240
law 1266
subst 1242 1201 0 1265 1267
+ 1 1171
= 1178 1269
= 1172 1
* 166 0
mul0 166
law 1273
* 335 1
= 1172 1275
refl 1171
law 1277
subst 1276 1170 0 1261 1278
subst 1271 1272 0 1274 1279
refl 1208
law 1281
subst 1270 1171 0 1280 1282
subst 1239 1240 76 1268 1283
subst 1239 76 0 1235 1284
refl 1236
law 1286
subst 1238 1208 0 1285 1287
+ 1 1178
= 1225 1289
= 1207 1
+ 0 1206
= 1292 2
refl 1292
law 1294
subst 1293 1206 0 1217 1295
+ 1 1206
= 1207 1297
spec 43 45 1144
refl 1207
law 1300
subst 1298 1205 0 1299 1301
subst 1291 1292 76 1296 1302
subst 1291 76 0 1235 1303
refl 1209
law 1305
subst 1290 1207 0 1304 1306
subst 1233 1236 76 1288 1307
subst 1233 76 0 1235 1308
refl 1210
law 1310
subst 1232 1209 0 1309 1311
subst 1228 1229 45 1230 1312
subst 1227 1210 45 1313 1311
add0 45
law 1315
+ 1 0
= 1223 1317
= 1222 1
+ 45 1202
+ 45 1173
+ 45 1
= 1321 1322
= 1173 1
+ 0 1172
= 1325 2
refl 1241
law 1327
subst 1326 1171 0 1280 1328
+ 1 1172
= 1173 1330
refl 1202
law 1332
subst 1331 1201 0 1265 1333
subst 1324 1241 76 1329 1334
subst 1324 76 0 1235 1335
refl 1320
law 1337
subst 1323 1202 0 1336 1338
+ 1 1173
= 1222 1340
= 1200 1
+ 45 1147
= 1343 1322
refl 1343
law 1345
subst 1344 1147 0 1220 1346
= 1200 1255
spec 47 45 1144
refl 1200
law 1350
subst 1348 1199 45 1349 1351
subst 1342 1343 73 1347 1352
subst 1342 73 45 1316 1353
refl 1203
law 1355
subst 1341 1200 45 1354 1356
subst 1319 1320 73 1339 1357
subst 1319 73 45 1316 1358
refl 1204
law 1360
subst 1318 1203 45 1359 1361
subst 1224 73 45 1316 1362
subst 1224 45 1210 1314 1363
mp 1211 1221 1364
intro 1365
mp 1214 1218 1366
intro 1367
subst 1198 45 106 1144 1368
subst 1187 0 17 1144 1369
subst 1166 0 5 1144 1370
subst 1143 0 1 1144 1371
intro 1372
mp 297 1144 1144
intro 1374
intro 1375
mp 299 1144 1376
intro 1377
dne 1378
mp 297 1373 1379
intro 1380
mp 296 1144 1144
intro 1382
intro 1383
mp 299 1144 1384
intro 1385
dne 1386
mp 296 1381 1387
intro 1388
mp 300 1144 1144
intro 1390
intro 1391
mp 302 1144 1392
intro 1393
dne 1394
mp 300 1389 1395
intro 1396
mp 295 1144 1144
intro 1398
intro 1399
mp 302 1144 1400
intro 1401
dne 1402
mp 295 1397 1403
intro 1404
mp 303 1144 1144
intro 1406
intro 1407
mp 305 1144 1408
intro 1409
dne 1410
mp 303 1405 1411
intro 1412
mp 294 1144 1144
intro 1414
intro 1415
mp 305 1144 1416
intro 1417
dne 1418
mp 294 1413 1419
intro 1420
+ 101 106
* 1422 1422
+ 1423 101
+ 170 1424
* 1425 1425
+ 1426 170
s 1427
+ 1428 1
= 1429 85
imp 1430 87
all 1431
imp 1432 87
+ 91 1427
= 17 1434
imp 1435 87
all 1436
imp 1437 87
imp 1438 87
imp 1433 1439
imp 1440 87
imp 132 410
all 1442
all 1443
all 1444
imp 1445 87
imp 1441 1446
imp 1447 87
imp 1448 87
imp 99 1449
imp 1450 87
imp 1451 87
all 1452
imp 1453 87
imp 1454 87
all 1455
imp 1456 87
= 45 105
= 0 106
imp 295 298
imp 1460 87
imp 1461 87
imp 1459 1462
imp 1463 87
imp 1464 87
imp 1458 1465
imp 1466 87
imp 1457 1467
+ 637 109
* 1469 1469
+ 1470 637
s 1471
+ 1472 1
= 1473 85
imp 1474 87
all 1475
imp 1476 87
+ 91 1471
= 17 1478
imp 1479 87
all 1480
imp 1481 87
imp 1482 87
imp 1477 1483
imp 1484 87
+ 485 351
* 451 225
* 343 233
+ 1487 1488
+ 1486 1489
+ 1490 17
+ 477 341
* 343 225
* 451 233
+ 1493 1494
+ 1492 1495
+ 1496 106
= 1491 1497
+ 461 365
+ 194 1499
+ 1500 1
+ 456 360
+ 212 1502
+ 1503 5
= 1501 1504
imp 1505 87
imp 219 1506
imp 1507 87
imp 1508 87
imp 1498 1509
imp 1510 87
imp 1511 87
imp 189 1512
imp 1513 87
imp 1514 87
imp 187 1515
imp 1516 87
imp 1517 87
imp 177 1518
imp 1519 87
imp 1520 87
all 1521
imp 1522 87
imp 1523 87
all 1524
imp 1525 87
imp 1526 87
all 1527
imp 1528 87
imp 1529 87
all 1530
imp 1531 87
imp 1532 87
all 1533
imp 1534 87
imp 1535 87
all 1536
imp 1537 87
imp 1538 87
all 1539
imp 1540 87
imp 1541 87
all 1542
imp 1543 87
imp 165 1544
imp 149 1545
imp 132 1546
all 1547
all 1548
all 1549
imp 1550 87
imp 1485 1551
imp 1552 87
imp 1553 87
imp 99 1554
imp 1555 87
imp 1556 87
all 1557
imp 1558 87
imp 1559 87
all 1560
imp 1561 87
= 45 101
= 0 105
imp 1564 301
imp 1565 87
imp 1566 87
imp 1563 1567
imp 1568 87
imp 1562 1569
all 1570
+ 166 101
* 1572 1572
+ 1573 166
+ 1574 109
* 1575 1575
+ 1576 1574
s 1577
+ 1578 1
= 1579 85
imp 1580 87
all 1581
imp 1582 87
+ 91 1577
= 17 1584
imp 1585 87
all 1586
imp 1587 87
imp 1588 87
imp 1583 1589
imp 1590 87
* 449 361
* 451 366
+ 1592 1593
+ 478 1594
+ 1595 17
* 451 361
* 449 366
+ 1597 1598
+ 486 1599
+ 1600 106
= 1596 1601
+ 342 457
+ 1603 1
+ 352 462
+ 1605 5
= 1604 1606
imp 1607 87
imp 219 1608
imp 1609 87
imp 1610 87
imp 1602 1611
imp 1612 87
imp 1613 87
imp 189 1614
imp 1615 87
imp 1616 87
imp 187 1617
imp 1618 87
imp 1619 87
imp 177 1620
imp 1621 87
imp 1622 87
all 1623
imp 1624 87
imp 1625 87
all 1626
imp 1627 87
imp 1628 87
all 1629
imp 1630 87
imp 1631 87
all 1632
imp 1633 87
imp 1634 87
all 1635
imp 1636 87
imp 1637 87
all 1638
imp 1639 87
imp 1640 87
all 1641
imp 1642 87
imp 1643 87
all 1644
imp 1645 87
imp 165 1646
imp 149 1647
imp 132 1648
all 1649
all 1650
all 1651
imp 1652 87
imp 1591 1653
imp 1654 87
imp 1655 87
imp 99 1656
imp 1657 87
imp 1658 87
all 1659
imp 1660 87
imp 1661 87
all 1662
imp 1663 87
= 45 100
imp 1665 304
imp 1666 87
imp 1664 1667
all 1668
all 1669
+ 468 484
* 459 1499
* 449 1502
+ 1672 1673
+ 1671 1674
+ 1675 17
+ 452 476
* 449 1499
* 459 1502
+ 1678 1679
+ 1677 1680
+ 1681 106
= 1676 1682
+ 488 460
+ 1486 1684
+ 1685 1
+ 480 455
+ 1492 1687
+ 1688 5
= 1686 1689
imp 1690 87
imp 219 1691
imp 1692 87
imp 1693 87
imp 1683 1694
imp 1695 87
imp 1696 87
imp 189 1697
imp 1698 87
imp 1699 87
imp 187 1700
imp 1701 87
imp 1702 87
imp 177 1703
imp 1704 87
imp 1705 87
all 1706
imp 1707 87
imp 1708 87
all 1709
imp 1710 87
imp 1711 87
all 1712
imp 1713 87
imp 1714 87
all 1715
imp 1716 87
imp 1717 87
all 1718
imp 1719 87
imp 1720 87
all 1721
imp 1722 87
imp 1723 87
all 1724
imp 1725 87
imp 1726 87
all 1727
imp 1728 87
imp 165 1729
imp 149 1730
imp 132 1731
all 1732
all 1733
all 1734
imp 1735 87
imp 126 1736
imp 1737 87
imp 1738 87
imp 99 1739
imp 1740 87
imp 1741 87
all 1742
imp 1743 87
imp 1744 87
all 1745
imp 1746 87
imp 1747 306
all 1748
all 1749
all 1750
+ 455 199
* 454 1752
+ 460 204
* 459 1754
+ 1753 1755
+ 453 1756
+ 1757 17
* 459 1752
* 454 1754
+ 1759 1760
+ 469 1761
+ 1762 106
= 1758 1763
+ 476 221
+ 1765 481
+ 1766 1
+ 484 229
+ 1768 489
+ 1769 5
= 1767 1770
imp 1771 87
imp 219 1772
imp 1773 87
imp 1774 87
imp 1764 1775
imp 1776 87
imp 1777 87
imp 189 1778
imp 1779 87
imp 1780 87
imp 187 1781
imp 1782 87
imp 1783 87
imp 177 1784
imp 1785 87
imp 1786 87
all 1787
imp 1788 87
imp 1789 87
all 1790
imp 1791 87
imp 1792 87
all 1793
imp 1794 87
imp 1795 87
all 1796
imp 1797 87
imp 1798 87
all 1799
imp 1800 87
imp 1801 87
all 1802
imp 1803 87
imp 1804 87
all 1805
imp 1806 87
imp 1807 87
all 1808
imp 1809 87
imp 165 1810
imp 149 1811
imp 132 1812
all 1813
all 1814
all 1815
imp 1816 87
imp 126 1817
imp 1818 87
imp 1819 87
imp 99 1820
imp 1821 87
imp 1822 87
all 1823
imp 1824 87
imp 1825 87
all 1826
imp 1827 87
imp 1828 306
all 1829
all 1830
all 1831
all 1832
* 167 459
+ 1834 467
v n28
* 1836 200
* 454 205
+ 1837 1838
+ 1835 1839
+ 1840 17
* 100 459
+ 1842 450
* 454 200
* 1836 205
+ 1844 1845
+ 1843 1846
+ 1847 106
= 1841 1848
* 101 459
+ 1850 487
+ 222 1851
+ 1852 1
* 105 459
+ 1854 479
+ 230 1855
+ 1856 5
= 1853 1857
imp 1858 87
imp 219 1859
imp 1860 87
imp 1861 87
imp 1849 1862
imp 1863 87
imp 1864 87
imp 189 1865
imp 1866 87
imp 1867 87
imp 187 1868
imp 1869 87
imp 1870 87
imp 177 1871
imp 1872 87
imp 1873 87
all 1874
imp 1875 87
imp 1876 87
all 1877
imp 1878 87
imp 1879 87
all 1880
imp 1881 87
imp 1882 87
all 1883
imp 1884 87
imp 1885 87
all 1886
imp 1887 87
imp 1888 87
all 1889
imp 1890 87
imp 1891 87
all 1892
imp 1893 87
imp 1894 87
all 1895
imp 1896 87
imp 165 1897
imp 149 1898
imp 132 1899
all 1900
all 1901
all 1902
imp 1903 87
imp 126 1904
imp 1905 87
imp 1906 87
imp 99 1907
imp 1908 87
imp 1909 87
all 1910
imp 1911 87
imp 1912 87
all 1913
imp 1914 87
imp 1915 306
all 1916
all 1917
all 1918
all 1919
all 1920
* 167 454
+ 1922 193
v n29
* 1924 200
+ 1925 1845
+ 1923 1926
+ 1927 17
* 100 454
+ 1929 211
* 1924 205
+ 1837 1931
+ 1930 1932
+ 1933 106
= 1928 1934
* 101 454
+ 1936 224
+ 222 1937
+ 1938 1
* 105 454
+ 1940 232
+ 230 1941
+ 1942 5
= 1939 1943
imp 1944 87
imp 219 1945
imp 1946 87
imp 1947 87
imp 1935 1948
imp 1949 87
imp 1950 87
imp 189 1951
imp 1952 87
imp 1953 87
imp 187 1954
imp 1955 87
imp 1956 87
imp 177 1957
imp 1958 87
imp 1959 87
all 1960
imp 1961 87
imp 1962 87
all 1963
imp 1964 87
imp 1965 87
all 1966
imp 1967 87
imp 1968 87
all 1969
imp 1970 87
imp 1971 87
all 1972
imp 1973 87
imp 1974 87
all 1975
imp 1976 87
imp 1977 87
all 1978
imp 1979 87
imp 1980 87
all 1981
imp 1982 87
imp 165 1983
imp 149 1984
imp 132 1985
all 1986
all 1987
all 1988
imp 1989 87
imp 126 1990
imp 1991 87
imp 1992 87
imp 99 1993
imp 1994 87
imp 1995 87
all 1996
imp 1997 87
imp 1998 87
all 1999
imp 2000 87
imp 2001 306
all 2002
all 2003
all 2004
all 2005
all 2006
all 2007
v n30
* 2009 200
+ 2010 1931
+ 194 2011
+ 2012 17
* 2009 205
+ 1925 2014
+ 212 2015
+ 2016 106
= 2013 2017
imp 2018 240
imp 2019 87
imp 2020 87
imp 189 2021
imp 2022 87
imp 2023 87
imp 187 2024
imp 2025 87
imp 2026 87
imp 177 2027
imp 2028 87
imp 2029 87
all 2030
imp 2031 87
imp 2032 87
all 2033
imp 2034 87
imp 2035 87
all 2036
imp 2037 87
imp 2038 87
all 2039
imp 2040 87
imp 2041 87
all 2042
imp 2043 87
imp 2044 87
all 2045
imp 2046 87
imp 2047 87
all 2048
imp 2049 87
imp 2050 87
all 2051
imp 2052 87
imp 165 2053
imp 149 2054
imp 132 2055
all 2056
all 2057
all 2058
imp 2059 87
imp 126 2060
imp 2061 87
imp 2062 87
imp 99 2063
imp 2064 87
imp 2065 87
all 2066
imp 2067 87
imp 2068 87
all 2069
imp 2070 87
imp 2071 306
all 2072
all 2073
all 2074
all 2075
all 2076
all 2077
all 2078
v n31
* 2080 200
+ 2081 206
+ 194 2082
+ 2083 17
* 2080 205
+ 213 2085
+ 212 2086
+ 2087 106
= 2084 2088
imp 2089 240
imp 2090 87
imp 2091 87
imp 189 2092
imp 2093 87
imp 2094 87
imp 187 2095
imp 2096 87
imp 2097 87
imp 177 2098
imp 2099 87
imp 2100 87
all 2101
imp 2102 87
imp 2103 87
all 2104
imp 2105 87
imp 2106 87
all 2107
imp 2108 87
imp 2109 87
all 2110
imp 2111 87
imp 2112 87
all 2113
imp 2114 87
imp 2115 87
all 2116
imp 2117 87
imp 2118 87
all 2119
imp 2120 87
imp 2121 87
all 2122
imp 2123 87
imp 165 2124
imp 149 2125
imp 132 2126
all 2127
all 2128
all 2129
imp 2130 87
imp 126 2131
imp 2132 87
imp 2133 87
imp 99 2134
imp 2135 87
imp 2136 87
all 2137
imp 2138 87
imp 2139 87
all 2140
imp 2141 87
imp 2142 306
all 2143
all 2144
all 2145
all 2146
all 2147
all 2148
all 2149
all 2150
mp 884 1144 1144
spec 316 166 2152
spec 2151 178 2153
spec 2079 167 2154
spec 2008 100 2155
spec 1921 101 2156
spec 1833 105 2157
spec 1751 106 2158
spec 1670 17 2159
spec 1571 5 2160
spec 1468 1 2161
mp 293 2162 1144
mp 306 1421 2163
intro 2164
gen 2165
gen 2166
gen 2167
gen 2168
mp 1117 1118 2169
s 178
s 2171
* 2172 5
s 2173
= 1429 2174
imp 2175 87
all 2176
imp 2177 87
* 1 2174
+ 2179 1427
= 17 2180
imp 2181 87
all 2182
imp 2183 87
imp 2184 87
imp 2178 2185
imp 2186 87
= 128 428
imp 2188 87
all 2189
imp 2190 87
imp 2191 1546
all 2192
all 2193
all 2194
imp 2195 87
imp 2187 2196
imp 2197 87
imp 2198 87
imp 99 2199
imp 2200 87
imp 2201 87
all 2202
imp 2203 87
imp 2204 87
all 2205
imp 2206 87
s 552
* 2208 5
s 2209
= 114 2210
imp 2211 87
all 2212
imp 2213 87
* 1 2210
+ 2215 112
= 17 2216
imp 2217 87
all 2218
imp 2219 87
imp 2220 87
imp 2214 2221
imp 2222 87
v n15
= 128 2224
imp 2225 87
all 2226
imp 2227 87
* 1836 1684
* 454 1687
+ 2229 2230
+ 1835 2231
+ 2232 17
* 454 1684
* 1836 1687
+ 2234 2235
+ 1843 2236
+ 2237 106
= 2233 2238
+ 1671 1851
+ 2240 1
+ 1677 1855
+ 2242 5
= 2241 2243
imp 2244 87
imp 219 2245
imp 2246 87
imp 2247 87
imp 2239 2248
imp 2249 87
imp 2250 87
imp 189 2251
imp 2252 87
imp 2253 87
imp 187 2254
imp 2255 87
imp 2256 87
imp 177 2257
imp 2258 87
imp 2259 87
all 2260
imp 2261 87
imp 2262 87
all 2263
imp 2264 87
imp 2265 87
all 2266
imp 2267 87
imp 2268 87
all 2269
imp 2270 87
imp 2271 87
all 2272
imp 2273 87
imp 2274 87
all 2275
imp 2276 87
imp 2277 87
all 2278
imp 2279 87
imp 2280 87
all 2281
imp 2282 87
imp 165 2283
imp 149 2284
imp 2228 2285
all 2286
all 2287
all 2288
imp 2289 87
imp 2223 2290
imp 2291 87
imp 2292 87
imp 99 2293
imp 2294 87
imp 2295 87
all 2296
imp 2297 87
imp 2298 87
all 2299
imp 2300 87
* 178 167
= 2302 0
* 106 560
+ 2304 568
+ 591 561
* 2224 2306
+ 583 556
* 444 2308
+ 2307 2309
+ 2305 2310
+ 2311 167
* 17 560
+ 2313 553
* 444 2306
* 2224 2308
+ 2315 2316
+ 2314 2317
+ 2318 178
= 2312 2319
* 100 105
= 2321 0
+ 569 587
* 5 560
+ 2324 590
+ 2323 2325
+ 2326 105
+ 554 579
* 1 560
+ 2329 582
+ 2328 2330
+ 2331 100
= 2327 2332
imp 2333 87
imp 2322 2334
imp 2335 87
imp 2336 87
imp 2320 2337
imp 2338 87
imp 2339 87
imp 2303 2340
imp 2341 87
imp 2342 87
imp 2301 2343
imp 2344 87
imp 2345 87
all 2346
imp 2347 87
imp 2348 87
all 2349
imp 2350 87
imp 2351 87
all 2352
imp 2353 87
imp 2354 87
all 2355
imp 2356 87
imp 2207 2357
s 166
s 2359
* 2360 5
s 2361
= 1473 2362
imp 2363 87
all 2364
imp 2365 87
* 1 2362
+ 2367 1471
= 17 2368
imp 2369 87
all 2370
imp 2371 87
imp 2372 87
imp 2366 2373
imp 2374 87
= 128 2208
imp 2376 87
all 2377
imp 2378 87
imp 2379 1648
all 2380
all 2381
all 2382
imp 2383 87
imp 2375 2384
imp 2385 87
imp 2386 87
imp 99 2387
imp 2388 87
imp 2389 87
all 2390
imp 2391 87
imp 2392 87
all 2393
imp 2394 87
s 560
* 2396 5
s 2397
= 114 2398
imp 2399 87
all 2400
imp 2401 87
* 1 2398
+ 2403 112
= 17 2404
imp 2405 87
all 2406
imp 2407 87
imp 2408 87
imp 2402 2409
imp 2410 87
v n16
= 128 2412
imp 2413 87
all 2414
imp 2415 87
+ 1922 1842
* 1924 481
* 1836 489
+ 2418 2419
+ 2417 2420
+ 2421 17
+ 1929 1834
* 1836 481
* 1924 489
+ 2424 2425
+ 2423 2426
+ 2427 106
= 2422 2428
+ 1936 1854
+ 453 2430
+ 2431 1
+ 1940 1850
+ 469 2433
+ 2434 5
= 2432 2435
imp 2436 87
imp 219 2437
imp 2438 87
imp 2439 87
imp 2429 2440
imp 2441 87
imp 2442 87
imp 189 2443
imp 2444 87
imp 2445 87
imp 187 2446
imp 2447 87
imp 2448 87
imp 177 2449
imp 2450 87
imp 2451 87
all 2452
imp 2453 87
imp 2454 87
all 2455
imp 2456 87
imp 2457 87
all 2458
imp 2459 87
imp 2460 87
all 2461
imp 2462 87
imp 2463 87
all 2464
imp 2465 87
imp 2466 87
all 2467
imp 2468 87
imp 2469 87
all 2470
imp 2471 87
imp 2472 87
all 2473
imp 2474 87
imp 165 2475
imp 149 2476
imp 2416 2477
all 2478
all 2479
all 2480
imp 2481 87
imp 2411 2482
imp 2483 87
imp 2484 87
imp 99 2485
imp 2486 87
imp 2487 87
all 2488
imp 2489 87
imp 2490 87
all 2491
imp 2492 87
* 106 444
+ 2494 2313
* 2412 584
* 2224 592
+ 2496 2497
+ 2495 2498
+ 2499 178
* 17 444
+ 2501 2304
* 2224 584
* 2412 592
+ 2503 2504
+ 2502 2505
+ 2506 166
= 2500 2507
* 5 444
+ 2509 2329
+ 555 2510
+ 2511 105
* 1 444
+ 2513 2324
+ 570 2514
+ 2515 101
= 2512 2516
imp 2517 87
imp 578 2518
imp 2519 87
imp 2520 87
imp 2508 2521
imp 2522 87
imp 2523 87
imp 975 2524
imp 2525 87
imp 2526 87
imp 2493 2527
imp 2528 87
imp 2529 87
all 2530
imp 2531 87
imp 2532 87
all 2533
imp 2534 87
imp 2535 87
all 2536
imp 2537 87
imp 2538 87
all 2539
imp 2540 87
imp 2395 2541
all 2542
s 336
* 2544 5
s 2545
= 1579 2546
imp 2547 87
all 2548
imp 2549 87
* 1 2546
+ 2551 1577
= 17 2552
imp 2553 87
all 2554
imp 2555 87
imp 2556 87
imp 2550 2557
imp 2558 87
= 128 2396
imp 2560 87
all 2561
imp 2562 87
imp 2563 1731
all 2564
all 2565
all 2566
imp 2567 87
imp 2559 2568
imp 2569 87
imp 2570 87
imp 99 2571
imp 2572 87
imp 2573 87
all 2574
imp 2575 87
imp 2576 87
all 2577
imp 2578 87
* 731 5
s 2580
= 114 2581
imp 2582 87
all 2583
imp 2584 87
* 1 2581
+ 2586 112
= 17 2587
imp 2588 87
all 2589
imp 2590 87
imp 2591 87
imp 2585 2592
imp 2593 87
= 128 198
imp 2595 87
all 2596
imp 2597 87
* 167 1836
+ 2599 1929
* 2009 1851
* 1924 1855
+ 2601 2602
+ 2600 2603
+ 2604 17
* 100 1836
+ 2606 1922
* 1924 1851
* 2009 1855
+ 2608 2609
+ 2607 2610
+ 2611 106
= 2605 2612
* 101 1836
+ 2614 1940
+ 1835 2615
+ 2616 1
* 105 1836
+ 2618 1936
+ 1843 2619
+ 2620 5
= 2617 2621
imp 2622 87
imp 219 2623
imp 2624 87
imp 2625 87
imp 2613 2626
imp 2627 87
imp 2628 87
imp 189 2629
imp 2630 87
imp 2631 87
imp 187 2632
imp 2633 87
imp 2634 87
imp 177 2635
imp 2636 87
imp 2637 87
all 2638
imp 2639 87
imp 2640 87
all 2641
imp 2642 87
imp 2643 87
all 2644
imp 2645 87
imp 2646 87
all 2647
imp 2648 87
imp 2649 87
all 2650
imp 2651 87
imp 2652 87
all 2653
imp 2654 87
imp 2655 87
all 2656
imp 2657 87
imp 2658 87
all 2659
imp 2660 87
imp 165 2661
imp 149 2662
imp 2598 2663
all 2664
all 2665
all 2666
imp 2667 87
imp 2594 2668
imp 2669 87
imp 2670 87
imp 99 2671
imp 2672 87
imp 2673 87
all 2674
imp 2675 87
imp 2676 87
all 2677
imp 2678 87
* 335 100
= 2680 0
* 106 2224
+ 2682 2501
* 198 2325
* 2412 2330
+ 2684 2685
+ 2683 2686
+ 2687 100
* 17 2224
+ 2689 2494
* 2412 2325
* 198 2330
+ 2691 2692
+ 2690 2693
+ 2694 335
= 2688 2695
* 5 2224
+ 2697 2513
+ 2305 2698
+ 2699 105
* 1 2224
+ 2701 2509
+ 2314 2702
+ 2703 101
= 2700 2704
imp 2705 87
imp 578 2706
imp 2707 87
imp 2708 87
imp 2696 2709
imp 2710 87
imp 2711 87
imp 2681 2712
imp 2713 87
imp 2714 87
imp 2679 2715
imp 2716 87
imp 2717 87
all 2718
imp 2719 87
imp 2720 87
all 2721
imp 2722 87
imp 2723 87
all 2724
imp 2725 87
imp 2726 87
all 2727
imp 2728 87
imp 2579 2729
all 2730
all 2731
s 2224
* 2733 5
s 2734
= 114 2735
imp 2736 87
all 2737
imp 2738 87
* 1 2735
+ 2740 112
= 17 2741
imp 2742 87
all 2743
imp 2744 87
imp 2745 87
imp 2739 2746
imp 2747 87
= 128 196
imp 2749 87
all 2750
imp 2751 87
* 167 1924
+ 2753 2606
* 2080 2430
* 2009 2433
+ 2755 2756
+ 2754 2757
+ 2758 17
* 100 1924
+ 2760 2599
* 2009 2430
* 2080 2433
+ 2762 2763
+ 2761 2764
+ 2765 106
= 2759 2766
* 101 1924
+ 2768 2618
+ 2417 2769
+ 2770 1
* 105 1924
+ 2772 2614
+ 2423 2773
+ 2774 5
= 2771 2775
imp 2776 87
imp 219 2777
imp 2778 87
imp 2779 87
imp 2767 2780
imp 2781 87
imp 2782 87
imp 189 2783
imp 2784 87
imp 2785 87
imp 187 2786
imp 2787 87
imp 2788 87
imp 177 2789
imp 2790 87
imp 2791 87
all 2792
imp 2793 87
imp 2794 87
all 2795
imp 2796 87
imp 2797 87
all 2798
imp 2799 87
imp 2800 87
all 2801
imp 2802 87
imp 2803 87
all 2804
imp 2805 87
imp 2806 87
all 2807
imp 2808 87
imp 2809 87
all 2810
imp 2811 87
imp 2812 87
all 2813
imp 2814 87
imp 165 2815
imp 149 2816
imp 2752 2817
all 2818
all 2819
all 2820
imp 2821 87
imp 2748 2822
imp 2823 87
imp 2824 87
imp 99 2825
imp 2826 87
imp 2827 87
all 2828
imp 2829 87
imp 2830 87
all 2831
imp 2832 87
* 106 2412
+ 2834 2689
* 196 2510
* 198 2514
+ 2836 2837
+ 2835 2838
+ 2839 100
* 17 2412
+ 2841 2682
* 198 2510
* 196 2514
+ 2843 2844
+ 2842 2845
+ 2846 167
= 2840 2847
* 5 2412
+ 2849 2701
+ 2495 2850
+ 2851 105
* 1 2412
+ 2853 2697
+ 2502 2854
+ 2855 101
= 2852 2856
imp 2857 87
imp 578 2858
imp 2859 87
imp 2860 87
imp 2848 2861
imp 2862 87
imp 2863 87
imp 551 2864
imp 2865 87
imp 2866 87
imp 2833 2867
imp 2868 87
imp 2869 87
all 2870
imp 2871 87
imp 2872 87
all 2873
imp 2874 87
imp 2875 87
all 2876
imp 2877 87
imp 2878 87
all 2879
imp 2880 87
imp 751 2881
all 2882
all 2883
all 2884
imp 340 2285
all 2886
all 2887
all 2888
imp 2889 87
imp 334 2890
imp 2891 87
imp 2892 87
imp 99 2893
imp 2894 87
imp 2895 87
all 2896
imp 2897 87
imp 2898 87
all 2899
imp 2900 87
* 167 2009
+ 2902 2760
v n32
* 2904 2615
* 2080 2619
+ 2905 2906
+ 2903 2907
+ 2908 17
* 100 2009
+ 2910 2753
* 2080 2615
* 2904 2619
+ 2912 2913
+ 2911 2914
+ 2915 106
= 2909 2916
* 101 2009
+ 2918 2772
+ 2600 2919
+ 2920 1
* 105 2009
+ 2922 2768
+ 2607 2923
+ 2924 5
= 2921 2925
imp 2926 87
imp 219 2927
imp 2928 87
imp 2929 87
imp 2917 2930
imp 2931 87
imp 2932 87
imp 189 2933
imp 2934 87
imp 2935 87
imp 187 2936
imp 2937 87
imp 2938 87
imp 177 2939
imp 2940 87
imp 2941 87
all 2942
imp 2943 87
imp 2944 87
all 2945
imp 2946 87
imp 2947 87
all 2948
imp 2949 87
imp 2950 87
all 2951
imp 2952 87
imp 2953 87
all 2954
imp 2955 87
imp 2956 87
all 2957
imp 2958 87
imp 2959 87
all 2960
imp 2961 87
imp 2962 87
all 2963
imp 2964 87
imp 165 2965
imp 149 2966
imp 448 2967
all 2968
all 2969
all 2970
imp 2971 87
imp 443 2972
imp 2973 87
imp 2974 87
imp 99 2975
imp 2976 87
imp 2977 87
all 2978
imp 2979 87
imp 2980 87
all 2981
imp 2982 87
* 106 198
+ 2984 2841
* 192 2698
* 196 2702
+ 2986 2987
+ 2985 2988
+ 2989 100
* 17 198
+ 2991 2834
* 196 2698
* 192 2702
+ 2993 2994
+ 2992 2995
+ 2996 167
= 2990 2997
* 5 198
+ 2999 2853
+ 2683 3000
+ 3001 105
* 1 198
+ 3003 2849
+ 2690 3004
+ 3005 101
= 3002 3006
imp 3007 87
imp 578 3008
imp 3009 87
imp 3010 87
imp 2998 3011
imp 3012 87
imp 3013 87
imp 551 3014
imp 3015 87
imp 3016 87
imp 2983 3017
imp 3018 87
imp 3019 87
all 3020
imp 3021 87
imp 3022 87
all 3023
imp 3024 87
imp 3025 87
all 3026
imp 3027 87
imp 3028 87
all 3029
imp 3030 87
imp 2901 3031
all 3032
all 3033
all 3034
all 3035
+ 479 203
* 1924 3037
+ 487 197
* 1836 3039
+ 3038 3040
+ 2417 3041
+ 3042 17
* 1836 3037
* 1924 3039
+ 3044 3045
+ 2423 3046
+ 3047 106
= 3043 3048
+ 450 228
+ 3050 2430
+ 3051 1
+ 467 220
+ 3053 2433
+ 3054 5
= 3052 3055
imp 3056 87
imp 219 3057
imp 3058 87
imp 3059 87
imp 3049 3060
imp 3061 87
imp 3062 87
imp 189 3063
imp 3064 87
imp 3065 87
imp 187 3066
imp 3067 87
imp 3068 87
imp 177 3069
imp 3070 87
imp 3071 87
all 3072
imp 3073 87
imp 3074 87
all 3075
imp 3076 87
imp 3077 87
all 3078
imp 3079 87
imp 3080 87
all 3081
imp 3082 87
imp 3083 87
all 3084
imp 3085 87
imp 3086 87
all 3087
imp 3088 87
imp 3089 87
all 3090
imp 3091 87
imp 3092 87
all 3093
imp 3094 87
imp 165 3095
imp 149 3096
imp 340 3097
all 3098
all 3099
all 3100
imp 3101 87
imp 334 3102
imp 3103 87
imp 3104 87
imp 99 3105
imp 3106 87
imp 3107 87
all 3108
imp 3109 87
imp 3110 87
all 3111
imp 3112 87
* 167 2080
+ 3114 2910
v n33
+ 2768 456
* 3116 3117
+ 2772 461
* 2904 3119
+ 3118 3120
+ 3115 3121
+ 3122 17
* 100 2080
+ 3124 2902
* 2904 3117
* 3116 3119
+ 3126 3127
+ 3125 3128
+ 3129 106
= 3123 3130
+ 2753 477
* 101 2080
+ 3133 2922
+ 3132 3134
+ 3135 1
+ 2760 485
* 105 2080
+ 3138 2918
+ 3137 3139
+ 3140 5
= 3136 3141
imp 3142 87
imp 219 3143
imp 3144 87
imp 3145 87
imp 3131 3146
imp 3147 87
imp 3148 87
imp 189 3149
imp 3150 87
imp 3151 87
imp 187 3152
imp 3153 87
imp 3154 87
imp 177 3155
imp 3156 87
imp 3157 87
all 3158
imp 3159 87
imp 3160 87
all 3161
imp 3162 87
imp 3163 87
all 3164
imp 3165 87
imp 3166 87
all 3167
imp 3168 87
imp 3169 87
all 3170
imp 3171 87
imp 3172 87
all 3173
imp 3174 87
imp 3175 87
all 3176
imp 3177 87
imp 3178 87
all 3179
imp 3180 87
imp 165 3181
imp 149 3182
imp 448 3183
all 3184
all 3185
all 3186
imp 3187 87
imp 443 3188
imp 3189 87
imp 3190 87
imp 99 3191
imp 3192 87
imp 3193 87
all 3194
imp 3195 87
imp 3196 87
all 3197
imp 3198 87
* 106 196
+ 3200 2991
+ 2849 557
* 190 3202
+ 2853 562
* 192 3204
+ 3203 3205
+ 3201 3206
+ 3207 100
* 17 196
+ 3209 2984
* 192 3202
* 190 3204
+ 3211 3212
+ 3210 3213
+ 3214 167
= 3208 3215
+ 2834 580
* 5 196
+ 3218 3003
+ 3217 3219
+ 3220 105
+ 2841 588
* 1 196
+ 3223 2999
+ 3222 3224
+ 3225 101
= 3221 3226
imp 3227 87
imp 578 3228
imp 3229 87
imp 3230 87
imp 3216 3231
imp 3232 87
imp 3233 87
imp 551 3234
imp 3235 87
imp 3236 87
imp 3199 3237
imp 3238 87
imp 3239 87
all 3240
imp 3241 87
imp 3242 87
all 3243
imp 3244 87
imp 3245 87
all 3246
imp 3247 87
imp 3248 87
all 3249
imp 3250 87
imp 3113 3251
all 3252
all 3253
all 3254
all 3255
all 3256
* 2009 344
* 1924 346
+ 3258 3259
+ 2600 3260
+ 3261 17
* 1924 344
* 2009 346
+ 3263 3264
+ 2607 3265
+ 3266 106
= 3262 3267
+ 359 2615
+ 3269 1
+ 364 2619
+ 3271 5
= 3270 3272
imp 3273 87
imp 219 3274
imp 3275 87
imp 3276 87
imp 3268 3277
imp 3278 87
imp 3279 87
imp 189 3280
imp 3281 87
imp 3282 87
imp 187 3283
imp 3284 87
imp 3285 87
imp 177 3286
imp 3287 87
imp 3288 87
all 3289
imp 3290 87
imp 3291 87
all 3292
imp 3293 87
imp 3294 87
all 3295
imp 3296 87
imp 3297 87
all 3298
imp 3299 87
imp 3300 87
all 3301
imp 3302 87
imp 3303 87
all 3304
imp 3305 87
imp 3306 87
all 3307
imp 3308 87
imp 3309 87
all 3310
imp 3311 87
imp 165 3312
imp 149 3313
imp 340 3314
all 3315
all 3316
all 3317
imp 3318 87
imp 334 3319
imp 3320 87
imp 3321 87
imp 99 3322
imp 3323 87
imp 3324 87
all 3325
imp 3326 87
imp 3327 87
all 3328
imp 3329 87
* 167 2904
+ 3331 3124
v n34
* 3333 457
* 3116 462
+ 3334 3335
+ 3332 3336
+ 3337 17
* 100 2904
+ 3339 3114
* 3116 457
* 3333 462
+ 3341 3342
+ 3340 3343
+ 3344 106
= 3338 3345
* 101 2904
+ 3347 3138
+ 478 3348
+ 3349 1
* 105 2904
+ 3351 3133
+ 486 3352
+ 3353 5
= 3350 3354
imp 3355 87
imp 219 3356
imp 3357 87
imp 3358 87
imp 3346 3359
imp 3360 87
imp 3361 87
imp 189 3362
imp 3363 87
imp 3364 87
imp 187 3365
imp 3366 87
imp 3367 87
imp 177 3368
imp 3369 87
imp 3370 87
all 3371
imp 3372 87
imp 3373 87
all 3374
imp 3375 87
imp 3376 87
all 3377
imp 3378 87
imp 3379 87
all 3380
imp 3381 87
imp 3382 87
all 3383
imp 3384 87
imp 3385 87
all 3386
imp 3387 87
imp 3388 87
all 3389
imp 3390 87
imp 3391 87
all 3392
imp 3393 87
imp 165 3394
imp 149 3395
imp 448 3396
all 3397
all 3398
all 3399
imp 3400 87
imp 443 3401
imp 3402 87
imp 3403 87
imp 99 3404
imp 3405 87
imp 3406 87
all 3407
imp 3408 87
imp 3409 87
all 3410
imp 3411 87
* 106 192
+ 3413 3209
* 202 558
* 190 563
+ 3415 3416
+ 3414 3417
+ 3418 100
* 17 192
+ 3420 3200
* 190 558
* 202 563
+ 3422 3423
+ 3421 3424
+ 3425 167
= 3419 3426
* 5 192
+ 3428 3223
+ 581 3429
+ 3430 105
* 1 192
+ 3432 3218
+ 589 3433
+ 3434 101
= 3431 3435
imp 3436 87
imp 578 3437
imp 3438 87
imp 3439 87
imp 3427 3440
imp 3441 87
imp 3442 87
imp 551 3443
imp 3444 87
imp 3445 87
imp 3412 3446
imp 3447 87
imp 3448 87
all 3449
imp 3450 87
imp 3451 87
all 3452
imp 3453 87
imp 3454 87
all 3455
imp 3456 87
imp 3457 87
all 3458
imp 3459 87
imp 3330 3460
all 3461
all 3462
all 3463
all 3464
all 3465
all 3466
+ 2753 210
* 2080 344
+ 3469 3264
+ 3468 3470
+ 3471 17
+ 2760 191
* 2080 346
+ 3258 3474
+ 3473 3475
+ 3476 106
= 3472 3477
+ 2768 231
+ 359 3479
+ 3480 1
+ 2772 223
+ 364 3482
+ 3483 5
= 3481 3484
imp 3485 87
imp 219 3486
imp 3487 87
imp 3488 87
imp 3478 3489
imp 3490 87
imp 3491 87
imp 189 3492
imp 3493 87
imp 3494 87
imp 187 3495
imp 3496 87
imp 3497 87
imp 177 3498
imp 3499 87
imp 3500 87
all 3501
imp 3502 87
imp 3503 87
all 3504
imp 3505 87
imp 3506 87
all 3507
imp 3508 87
imp 3509 87
all 3510
imp 3511 87
imp 3512 87
all 3513
imp 3514 87
imp 3515 87
all 3516
imp 3517 87
imp 3518 87
all 3519
imp 3520 87
imp 3521 87
all 3522
imp 3523 87
imp 165 3524
imp 149 3525
imp 340 3526
all 3527
all 3528
all 3529
imp 3530 87
imp 334 3531
imp 3532 87
imp 3533 87
imp 99 3534
imp 3535 87
imp 3536 87
all 3537
imp 3538 87
imp 3539 87
all 3540
imp 3541 87
* 167 3116
+ 3543 452
v n35
* 3545 457
+ 3546 3342
+ 3544 3547
+ 3548 17
* 100 3116
+ 3550 468
* 3545 462
+ 3334 3552
+ 3551 3553
+ 3554 106
= 3549 3555
* 101 3116
+ 3557 480
+ 478 3558
+ 3559 1
* 105 3116
+ 3561 488
+ 486 3562
+ 3563 5
= 3560 3564
imp 3565 87
imp 219 3566
imp 3567 87
imp 3568 87
imp 3556 3569
imp 3570 87
imp 3571 87
imp 189 3572
imp 3573 87
imp 3574 87
imp 187 3575
imp 3576 87
imp 3577 87
imp 177 3578
imp 3579 87
imp 3580 87
all 3581
imp 3582 87
imp 3583 87
all 3584
imp 3585 87
imp 3586 87
all 3587
imp 3588 87
imp 3589 87
all 3590
imp 3591 87
imp 3592 87
all 3593
imp 3594 87
imp 3595 87
all 3596
imp 3597 87
imp 3598 87
all 3599
imp 3600 87
imp 3601 87
all 3602
imp 3603 87
imp 165 3604
imp 149 3605
imp 448 3606
all 3607
all 3608
all 3609
imp 3610 87
imp 443 3611
imp 3612 87
imp 3613 87
imp 99 3614
imp 3615 87
imp 3616 87
all 3617
imp 3618 87
imp 3619 87
all 3620
imp 3621 87
* 106 190
+ 3623 554
* 195 558
+ 3625 3423
+ 3624 3626
+ 3627 100
* 17 190
+ 3629 569
* 195 563
+ 3415 3631
+ 3630 3632
+ 3633 167
= 3628 3634
* 5 190
+ 3636 583
+ 581 3637
+ 3638 105
* 1 190
+ 3640 591
+ 589 3641
+ 3642 101
= 3639 3643
imp 3644 87
imp 578 3645
imp 3646 87
imp 3647 87
imp 3635 3648
imp 3649 87
imp 3650 87
imp 551 3651
imp 3652 87
imp 3653 87
imp 3622 3654
imp 3655 87
imp 3656 87
all 3657
imp 3658 87
imp 3659 87
all 3660
imp 3661 87
imp 3662 87
all 3663
imp 3664 87
imp 3665 87
all 3666
imp 3667 87
imp 3542 3668
all 3669
all 3670
all 3671
all 3672
all 3673
all 3674
all 3675
* 2904 344
+ 3677 3474
+ 342 3678
+ 3679 17
* 2904 346
+ 3469 3681
+ 352 3682
+ 3683 106
= 3680 3684
imp 3685 373
imp 3686 87
imp 3687 87
imp 189 3688
imp 3689 87
imp 3690 87
imp 187 3691
imp 3692 87
imp 3693 87
imp 177 3694
imp 3695 87
imp 3696 87
all 3697
imp 3698 87
imp 3699 87
all 3700
imp 3701 87
imp 3702 87
all 3703
imp 3704 87
imp 3705 87
all 3706
imp 3707 87
imp 3708 87
all 3709
imp 3710 87
imp 3711 87
all 3712
imp 3713 87
imp 3714 87
all 3715
imp 3716 87
imp 3717 87
all 3718
imp 3719 87
imp 165 3720
imp 149 3721
imp 340 3722
all 3723
all 3724
all 3725
imp 3726 87
imp 334 3727
imp 3728 87
imp 3729 87
imp 99 3730
imp 3731 87
imp 3732 87
all 3733
imp 3734 87
imp 3735 87
all 3736
imp 3737 87
v n36
* 3739 457
+ 3740 3552
+ 453 3741
+ 3742 17
* 3739 462
+ 3546 3744
+ 469 3745
+ 3746 106
= 3743 3747
imp 3748 496
imp 3749 87
imp 3750 87
imp 189 3751
imp 3752 87
imp 3753 87
imp 187 3754
imp 3755 87
imp 3756 87
imp 177 3757
imp 3758 87
imp 3759 87
all 3760
imp 3761 87
imp 3762 87
all 3763
imp 3764 87
imp 3765 87
all 3766
imp 3767 87
imp 3768 87
all 3769
imp 3770 87
imp 3771 87
all 3772
imp 3773 87
imp 3774 87
all 3775
imp 3776 87
imp 3777 87
all 3778
imp 3779 87
imp 3780 87
all 3781
imp 3782 87
imp 165 3783
imp 149 3784
imp 448 3785
all 3786
all 3787
all 3788
imp 3789 87
imp 443 3790
imp 3791 87
imp 3792 87
imp 99 3793
imp 3794 87
imp 3795 87
all 3796
imp 3797 87
imp 3798 87
all 3799
imp 3800 87
* 343 558
+ 3802 3631
+ 555 3803
+ 3804 100
* 343 563
+ 3625 3806
+ 570 3807
+ 3808 167
= 3805 3809
imp 3810 599
imp 3811 87
imp 3812 87
imp 551 3813
imp 3814 87
imp 3815 87
imp 3801 3816
imp 3817 87
imp 3818 87
all 3819
imp 3820 87
imp 3821 87
all 3822
imp 3823 87
imp 3824 87
all 3825
imp 3826 87
imp 3827 87
all 3828
imp 3829 87
imp 3738 3830
all 3831
all 3832
all 3833
all 3834
all 3835
all 3836
all 3837
all 3838
* 3116 344
+ 3840 347
+ 342 3841
+ 3842 17
* 3116 346
+ 353 3844
+ 352 3845
+ 3846 106
= 3843 3847
imp 3848 373
imp 3849 87
imp 3850 87
imp 189 3851
imp 3852 87
imp 3853 87
imp 187 3854
imp 3855 87
imp 3856 87
imp 177 3857
imp 3858 87
imp 3859 87
all 3860
imp 3861 87
imp 3862 87
all 3863
imp 3864 87
imp 3865 87
all 3866
imp 3867 87
imp 3868 87
all 3869
imp 3870 87
imp 3871 87
all 3872
imp 3873 87
imp 3874 87
all 3875
imp 3876 87
imp 3877 87
all 3878
imp 3879 87
imp 3880 87
all 3881
imp 3882 87
imp 165 3883
imp 149 3884
imp 340 3885
all 3886
all 3887
all 3888
imp 3889 87
imp 334 3890
imp 3891 87
imp 3892 87
imp 99 3893
imp 3894 87
imp 3895 87
all 3896
imp 3897 87
imp 3898 87
all 3899
imp 3900 87
v n37
* 3902 457
+ 3903 463
+ 453 3904
+ 3905 17
* 3902 462
+ 470 3907
+ 469 3908
+ 3909 106
= 3906 3910
imp 3911 496
imp 3912 87
imp 3913 87
imp 189 3914
imp 3915 87
imp 3916 87
imp 187 3917
imp 3918 87
imp 3919 87
imp 177 3920
imp 3921 87
imp 3922 87
all 3923
imp 3924 87
imp 3925 87
all 3926
imp 3927 87
imp 3928 87
all 3929
imp 3930 87
imp 3931 87
all 3932
imp 3933 87
imp 3934 87
all 3935
imp 3936 87
imp 3937 87
all 3938
imp 3939 87
imp 3940 87
all 3941
imp 3942 87
imp 3943 87
all 3944
imp 3945 87
imp 165 3946
imp 149 3947
imp 448 3948
all 3949
all 3950
all 3951
imp 3952 87
imp 443 3953
imp 3954 87
imp 3955 87
imp 99 3956
imp 3957 87
imp 3958 87
all 3959
imp 3960 87
imp 3961 87
all 3962
imp 3963 87
* 451 558
+ 3965 564
+ 555 3966
+ 3967 100
* 451 563
+ 571 3969
+ 570 3970
+ 3971 167
= 3968 3972
imp 3973 599
imp 3974 87
imp 3975 87
imp 551 3976
imp 3977 87
imp 3978 87
imp 3964 3979
imp 3980 87
imp 3981 87
all 3982
imp 3983 87
imp 3984 87
all 3985
imp 3986 87
imp 3987 87
all 3988
imp 3989 87
imp 3990 87
all 3991
imp 3992 87
imp 3901 3993
all 3994
all 3995
all 3996
all 3997
all 3998
all 3999
all 4000
all 4001
all 4002
spec 630 335 2152
spec 4003 166 4004
spec 3839 178 4005
spec 3676 167 4006
spec 3467 100 4007
spec 3257 101 4008
spec 3036 105 4009
spec 2885 106 4010
spec 2732 17 4011
spec 2543 5 4012
spec 2358 1 4013
mp 426 4014 1144
= 60 0
+ 998 1000
* 335 4017
* 5 17
+ 4019 60
* 427 4020
+ 4018 4021
+ 1121 4022
+ 4023 0
* 427 4017
* 335 4020
+ 4025 4026
+ 1131 4027
+ 4028 45
= 4024 4029
imp 4030 87
imp 4016 4031
imp 4032 87
imp 4033 87
imp 1119 4034
imp 4035 87
* 427 999
* 552 1010
+ 4037 4038
+ 981 4039
+ 4040 0
* 552 999
* 427 1010
+ 4042 4043
+ 984 4044
+ 4045 45
= 4041 4046
imp 4047 87
imp 189 4048
imp 4049 87
imp 4050 87
imp 578 4051
imp 4052 87
* 100 101
= 4054 0
+ 977 979
* 552 1121
* 560 1131
+ 4057 4058
+ 4056 4059
+ 4060 0
* 101 100
+ 4062 4054
* 560 1121
* 552 1131
+ 4064 4065
+ 4063 4066
+ 4067 45
= 4061 4068
imp 4069 87
imp 1119 4070
imp 4071 87
imp 4072 87
imp 4055 4073
imp 4074 87
* 560 981
* 444 984
+ 4076 4077
+ 978 4078
+ 4079 0
* 444 981
* 560 984
+ 4081 4082
+ 990 4083
+ 4084 45
= 4080 4085
imp 4086 87
imp 578 4087
imp 4088 87
imp 4089 87
imp 551 4090
imp 4091 87
* 560 1002
* 444 1004
+ 4093 4094
+ 999 4095
+ 4096 0
* 444 1002
* 560 1004
+ 4098 4099
+ 1010 4100
+ 4101 45
= 4097 4102
imp 4103 87
imp 219 4104
imp 4105 87
imp 4106 87
imp 189 4107
imp 4108 87
mp 551 1144 1144
mp 578 1144 1144
* 566 566
* 574 574
+ 4112 4113
* 585 585
* 593 593
+ 4115 4116
* 560 4117
* 593 585
* 585 593
+ 4119 4120
* 444 4121
+ 4118 4122
+ 4114 4123
+ 4124 0
* 574 566
* 566 574
+ 4126 4127
* 444 4117
* 560 4121
+ 4129 4130
+ 4128 4131
+ 4132 45
= 4125 4133
+ 4079 4132
+ 4084 4124
= 4135 4136
* 178 178
+ 4138 976
* 444 4056
* 2224 4063
+ 4140 4141
+ 4139 4142
+ 2304 700
+ 554 556
* 444 4145
+ 591 587
* 2224 4147
+ 4146 4148
+ 4144 4149
* 105 560
+ 4151 553
* 2224 4145
* 444 4147
+ 4153 4154
+ 4152 4155
* 4150 4156
* 4156 4150
+ 4157 4158
+ 693 579
+ 2313 582
+ 4160 4161
* 4162 4162
+ 569 673
+ 2324 568
+ 4164 4165
* 4166 4166
+ 4163 4167
* 2224 4168
* 4166 4162
* 4162 4166
+ 4170 4171
* 444 4172
+ 4169 4173
+ 4159 4174
+ 4143 4175
* 167 178
+ 4177 2302
* 2224 4056
* 444 4063
+ 4179 4180
+ 4178 4181
* 4156 4156
* 4150 4150
+ 4183 4184
* 444 4168
* 2224 4172
+ 4186 4187
+ 4185 4188
+ 4182 4189
= 4176 4190
+ 4189 1
+ 4175 45
= 4192 4193
+ 4143 1
+ 4182 45
= 4195 4196
imp 4194 4197
imp 4191 4198
* 166 166
+ 4200 4138
* 2224 978
* 2412 990
+ 4202 4203
+ 4201 4204
* 105 444
* 101 560
+ 4206 4207
* 2224 555
* 2412 570
+ 4209 4210
+ 4208 4211
* 101 444
+ 4213 4151
* 2412 555
* 2224 570
+ 4215 4216
+ 4214 4217
* 4212 4218
* 4218 4212
+ 4219 4220
+ 694 2495
* 4222 4222
+ 702 2502
* 4224 4224
+ 4223 4225
* 2412 4226
* 4224 4222
* 4222 4224
+ 4228 4229
* 2224 4230
+ 4227 4231
+ 4221 4232
+ 4205 4233
* 178 166
+ 4235 974
* 2412 978
* 2224 990
+ 4237 4238
+ 4236 4239
* 4218 4218
* 4212 4212
+ 4241 4242
* 2224 4226
* 2412 4230
+ 4244 4245
+ 4243 4246
+ 4240 4247
= 4234 4248
+ 4247 1
+ 4233 5
= 4250 4251
+ 4205 1
+ 4240 5
= 4253 4254
imp 4252 4255
imp 4249 4256
all 4257
* 335 335
+ 4259 4200
* 2412 4139
* 198 4178
+ 4261 4262
+ 4260 4263
+ 4264 17
* 166 335
* 335 166
+ 4266 4267
* 198 4139
* 2412 4178
+ 4269 4270
+ 4268 4271
* 100 2224
+ 4273 4213
* 198 4152
* 2412 4144
+ 4275 4276
+ 4274 4277
* 4278 4278
* 101 2224
* 100 444
+ 4280 4281
* 2412 4152
* 198 4144
+ 4283 4284
+ 4282 4285
* 4286 4286
+ 4279 4287
* 100 560
+ 4289 692
* 105 2224
+ 4291 2494
+ 4290 4292
* 4293 4293
+ 4207 680
+ 2682 4206
+ 4295 4296
* 4297 4297
+ 4294 4298
* 2412 4299
* 4297 4293
* 4293 4297
+ 4301 4302
* 198 4303
+ 4300 4304
+ 4288 4305
+ 4272 4306
= 4265 4307
+ 4306 1
= 4309 18
+ 4264 1
+ 4272 5
= 4311 4312
imp 4310 4313
imp 4308 4314
all 4315
all 4316
* 427 427
+ 4318 4259
* 198 4201
* 196 4236
+ 4320 4321
+ 4319 4322
+ 4323 17
* 335 427
* 427 335
+ 4325 4326
* 196 4201
* 198 4236
+ 4328 4329
+ 4327 4330
+ 4331 106
= 4324 4332
+ 4323 1
+ 4331 5
= 4334 4335
imp 890 4336
imp 4333 4337
all 4338
all 4339
all 4340
* 552 552
+ 4342 4318
* 196 4260
* 192 4268
+ 4344 4345
+ 4343 4346
+ 4347 17
= 4348 107
+ 4347 1
= 4350 892
imp 890 4351
imp 4349 4352
all 4353
all 4354
all 4355
all 4356
spec 900 4079 1144
spec 4357 4084 4358
spec 4341 4124 4359
spec 4317 4132 4360
spec 4258 45 4361
spec 4199 0 4362
+ 4078 4131
+ 4083 4123
= 4364 4365
+ 978 4128
+ 990 4114
= 4367 4368
+ 4139 4159
+ 4178 4185
= 4370 4371
+ 4142 1
+ 4181 4188
= 4373 4374
+ 4159 1
+ 4143 4376
= 4377 4190
imp 4375 4378
imp 4372 4379
+ 4201 4221
+ 4236 4243
= 4381 4382
+ 4204 1
+ 4239 5
= 4384 4385
+ 4221 1
+ 4205 4387
+ 4243 5
+ 4240 4389
= 4388 4390
imp 4386 4391
imp 4383 4392
all 4393
* 4286 4278
* 4278 4286
+ 4395 4396
+ 4260 4397
+ 4268 4288
= 4398 4399
+ 4263 1
= 4401 18
+ 4397 1
+ 4264 4403
+ 4268 17
+ 4288 5
+ 4405 4406
= 4404 4407
imp 4402 4408
imp 4400 4409
all 4410
all 4411
* 100 2412
* 167 2224
+ 4413 4414
* 198 4214
* 196 4208
+ 4416 4417
+ 4415 4418
* 167 2412
+ 4420 4273
* 196 4214
* 198 4208
+ 4422 4423
+ 4421 4424
* 4419 4425
* 4425 4419
+ 4426 4427
+ 4319 4428
* 4425 4425
* 4419 4419
+ 4430 4431
+ 4327 4432
= 4429 4433
+ 4319 106
+ 4428 1
+ 4435 4436
+ 4327 17
+ 4432 5
+ 4438 4439
= 4437 4440
imp 890 4441
imp 4434 4442
all 4443
all 4444
all 4445
+ 4343 105
* 427 552
* 552 427
+ 4448 4449
* 178 198
+ 4451 4420
* 192 4274
* 196 4282
+ 4453 4454
+ 4452 4455
* 4456 4456
* 178 2412
+ 229 4458
* 196 4274
* 192 4282
+ 4460 4461
+ 4459 4462
* 4463 4463
+ 4457 4464
+ 4450 4465
= 4447 4466
+ 4343 106
+ 4468 905
+ 4450 17
+ 4465 5
+ 4470 4471
= 4469 4472
imp 890 4473
imp 4467 4474
all 4475
all 4476
all 4477
all 4478
* 560 560
+ 4480 4342
+ 4481 105
* 552 560
* 560 552
+ 4483 4484
+ 4485 101
= 4482 4486
+ 4481 106
+ 4488 905
+ 4485 17
+ 4490 908
= 4489 4491
imp 890 4492
imp 4487 4493
all 4494
all 4495
all 4496
all 4497
all 4498
* 444 444
+ 4500 4480
+ 4501 105
= 4502 102
+ 4501 106
+ 4504 905
= 4505 909
imp 890 4506
imp 4503 4507
all 4508
all 4509
all 4510
all 4511
all 4512
all 4513
spec 919 978 1144
spec 4514 990 4515
spec 4499 4114 4516
spec 4479 4128 4517
spec 4446 4078 4518
spec 4412 4083 4519
spec 4394 4123 4520
spec 4380 4131 4521
+ 167 574
+ 100 566
= 4523 4524
+ 178 4150
+ 167 4156
= 4526 4527
+ 178 1
= 4529 4527
* 4156 1
+ 4157 4531
+ 4139 4532
* 4150 1
+ 4183 4534
+ 4178 4535
= 4533 4536
imp 4530 4537
imp 4528 4538
+ 166 4212
+ 178 4218
= 4540 4541
+ 166 1
+ 178 5
= 4543 4544
* 4212 5
* 4218 1
+ 4546 4547
+ 4201 4548
* 4218 5
* 4212 1
+ 4550 4551
+ 4236 4552
= 4549 4553
imp 4545 4554
imp 4542 4555
all 4556
+ 335 4286
+ 166 4278
= 4558 4559
+ 335 1
= 4561 18
* 166 17
+ 4259 4563
* 4286 5
* 4278 1
+ 4565 4566
+ 4564 4567
* 335 17
+ 4266 4569
* 4278 5
* 4286 1
+ 4571 4572
+ 4570 4573
= 4568 4574
imp 4562 4575
imp 4560 4576
all 4577
all 4578
+ 427 4419
+ 335 4425
= 4580 4581
* 427 106
+ 4583 4569
* 4419 5
* 4425 1
+ 4585 4586
+ 4584 4587
* 335 106
* 427 17
+ 4589 4590
* 4425 5
* 4419 1
+ 4592 4593
+ 4591 4594
= 4588 4595
imp 890 4596
imp 4582 4597
all 4598
all 4599
all 4600
+ 552 105
+ 427 4456
= 4602 4603
* 552 106
+ 4605 4590
* 4456 1
+ 927 4607
+ 4606 4608
* 552 17
+ 4583 4610
* 4456 5
+ 4612 922
+ 4611 4613
= 4609 4614
imp 890 4615
imp 4604 4616
all 4617
all 4618
all 4619
all 4620
+ 560 105
+ 552 101
= 4622 4623
* 560 106
+ 4625 4610
+ 4626 929
* 560 17
+ 4605 4628
+ 4629 923
= 4627 4630
imp 890 4631
imp 4624 4632
all 4633
all 4634
all 4635
all 4636
all 4637
+ 444 105
= 4639 102
* 444 106
+ 4641 942
+ 4642 929
* 444 17
+ 945 4644
+ 4645 923
= 4643 4646
imp 890 4647
imp 4640 4648
all 4649
all 4650
all 4651
all 4652
all 4653
all 4654
spec 958 167 1144
spec 4655 100 4656
spec 4638 566 4657
spec 4621 574 4658
spec 4601 167 4659
spec 4579 100 4660
spec 4557 566 4661
spec 4539 574 4662
+ 4156 1
+ 4150 178
= 4664 4665
+ 1 4156
= 4526 4667
imp 4666 4668
+ 4218 1
+ 4212 5
= 4670 4671
+ 5 4212
+ 1 4218
= 4673 4674
imp 4672 4675
all 4676
+ 4278 1
= 4678 18
+ 1 4278
= 960 4680
imp 4679 4681
all 4682
all 4683
spec 966 566 1144
spec 4684 574 4685
spec 4677 167 4686
spec 4669 100 4687
mp 576 4688 1144
mp 4525 4663 4689
mp 4525 4690 4689
mp 4369 4522 4691
= 4365 4364
+ 4181 1
+ 4142 4174
= 4694 4695
= 4695 4694
imp 4696 4697
+ 4239 1
+ 4204 5
= 4699 4700
= 4700 4699
imp 4701 4702
all 4703
+ 4271 1
= 4705 18
= 18 4705
imp 4706 4707
all 4708
all 4709
spec 972 4083 1144
spec 4710 4078 4711
spec 4704 4131 4712
spec 4698 4123 4713
+ 981 4121
+ 984 4117
= 4715 4716
+ 444 560
+ 560 444
= 4718 4719
+ 2224 444
+ 444 2224
= 4721 4722
+ 4056 1
+ 4063 4168
= 4724 4725
* 2224 1
+ 4186 4727
+ 4181 4728
* 444 1
+ 4169 4730
+ 4142 4731
= 4729 4732
imp 4726 4733
imp 4723 4734
+ 2412 2224
+ 2224 2412
= 4736 4737
+ 978 1
+ 990 5
= 4739 4740
* 2224 5
* 2412 1
+ 4742 4743
+ 4239 4744
* 2412 5
+ 4746 4727
+ 4204 4747
= 4745 4748
imp 4741 4749
imp 4738 4750
all 4751
+ 198 2412
+ 2412 198
= 4753 4754
+ 4139 1
= 4756 18
* 2412 17
+ 4269 4758
* 198 1
+ 4746 4760
+ 4759 4761
* 198 17
+ 4261 4763
* 198 5
+ 4765 4743
+ 4764 4766
= 4762 4767
imp 4757 4768
imp 4755 4769
all 4770
all 4771
+ 196 198
+ 198 196
= 4773 4774
* 196 106
+ 4776 4763
* 196 1
+ 4765 4778
+ 4777 4779
* 198 106
* 196 17
+ 4781 4782
* 196 5
+ 4784 4760
+ 4783 4785
= 4780 4786
imp 890 4787
imp 4775 4788
all 4789
all 4790
all 4791
+ 192 105
+ 196 192
= 4793 4794
* 192 106
+ 4796 4782
* 192 1
+ 927 4798
+ 4797 4799
* 192 17
+ 4776 4801
* 192 5
+ 4803 922
+ 4802 4804
= 4800 4805
imp 890 4806
imp 4795 4807
all 4808
all 4809
all 4810
all 4811
+ 190 105
+ 192 101
= 4813 4814
* 190 106
+ 4816 4801
+ 4817 929
* 190 17
+ 4796 4819
+ 4820 923
= 4818 4821
imp 890 4822
imp 4815 4823
all 4824
all 4825
all 4826
all 4827
all 4828
+ 202 105
= 4830 102
* 202 106
+ 4832 942
+ 4833 929
* 202 17
+ 945 4835
+ 4836 923
= 4834 4837
imp 890 4838
imp 4831 4839
all 4840
all 4841
all 4842
all 4843
all 4844
all 4845
spec 958 444 1144
spec 4846 560 4847
spec 4829 444 4848
spec 4812 560 4849
spec 4792 981 4850
spec 4772 984 4851
spec 4752 4117 4852
spec 4735 4121 4853
+ 2224 1
+ 1 2224
= 4855 4856
spec 15 444 1144
spec 4857 560 4858
mp 4720 4854 4859
+ 101 593
+ 105 585
= 4861 4862
+ 100 4166
+ 101 4162
= 4864 4865
+ 100 1
= 4867 4865
* 4162 1
+ 4170 4869
+ 4056 4870
* 4166 1
+ 4163 4872
+ 4063 4873
= 4871 4874
imp 4868 4875
imp 4866 4876
+ 167 4224
+ 100 4222
= 4878 4879
+ 167 1
+ 100 5
= 4881 4882
* 4224 5
* 4222 1
+ 4884 4885
+ 978 4886
* 4222 5
* 4224 1
+ 4888 4889
+ 990 4890
= 4887 4891
imp 4883 4892
imp 4880 4893
all 4894
+ 178 4297
+ 167 4293
= 4896 4897
= 4529 18
+ 4138 946
* 4297 5
* 4293 1
+ 4901 4902
+ 4900 4903
* 178 17
+ 4177 4905
* 4293 5
* 4297 1
+ 4907 4908
+ 4906 4909
= 4904 4910
imp 4899 4911
imp 4898 4912
all 4913
all 4914
* 167 560
+ 4281 4916
* 105 2412
+ 4918 4280
+ 4917 4919
+ 166 4920
* 167 444
+ 4922 4289
* 101 2412
+ 4924 4291
+ 4923 4925
+ 178 4926
= 4921 4927
* 166 106
+ 4929 4905
* 4920 5
* 4926 1
+ 4931 4932
+ 4930 4933
* 178 106
+ 4935 4563
* 4926 5
* 4920 1
+ 4937 4938
+ 4936 4939
= 4934 4940
imp 890 4941
imp 4928 4942
all 4943
all 4944
all 4945
+ 335 105
* 178 2224
+ 4948 4922
+ 221 4924
+ 4949 4950
+ 166 4951
= 4947 4952
+ 4589 4563
* 4951 1
+ 927 4955
+ 4954 4956
+ 4929 4569
* 4951 5
+ 4959 922
+ 4958 4960
= 4957 4961
imp 890 4962
imp 4953 4963
all 4964
all 4965
all 4966
all 4967
+ 427 105
+ 335 101
= 4969 4970
+ 4584 929
+ 4591 923
= 4972 4973
imp 890 4974
imp 4971 4975
all 4976
all 4977
all 4978
all 4979
all 4980
= 4602 102
+ 4605 942
+ 4983 929
+ 945 4610
+ 4985 923
= 4984 4986
imp 890 4987
imp 4982 4988
all 4989
all 4990
all 4991
all 4992
all 4993
all 4994
spec 958 101 1144
spec 4995 105 4996
spec 4981 585 4997
spec 4968 593 4998
spec 4946 101 4999
spec 4915 105 5000
spec 4895 585 5001
spec 4877 593 5002
+ 4162 1
+ 4166 100
= 5004 5005
+ 1 4162
= 4864 5007
imp 5006 5008
+ 4222 1
+ 4224 5
= 5010 5011
+ 5 4224
+ 1 4222
= 5013 5014
imp 5012 5015
all 5016
+ 4293 1
= 5018 18
+ 1 4293
= 960 5020
imp 5019 5021
all 5022
all 5023
spec 966 585 1144
spec 5024 593 5025
spec 5017 101 5026
spec 5009 105 5027
mp 595 5028 1144
mp 4863 5003 5029
mp 4863 5030 5029
mp 4717 4860 5031
mp 4693 4714 5032
mp 4366 4692 5033
mp 4137 4363 5034
* 560 4260
* 444 4268
+ 5036 5037
+ 4343 5038
+ 5039 0
* 444 4260
* 560 4268
+ 5041 5042
+ 4450 5043
+ 5044 45
= 5040 5045
= 4267 0
= 4449 0
* 444 560
= 5049 0
* 2224 444
= 5051 0
= 4484 0
* 427 1
= 5054 0
* 444 4017
* 2224 4020
+ 5056 5057
+ 1121 5058
+ 5059 0
* 2224 4017
* 444 4020
+ 5061 5062
+ 1131 5063
+ 5064 45
= 5060 5065
+ 4318 1001
* 444 5067
+ 583 5054
* 2224 5069
+ 5068 5070
+ 4481 5071
+ 5072 0
* 2224 5067
* 444 5069
+ 5074 5075
+ 4485 5076
+ 5077 45
= 5073 5078
+ 554 50
* 2224 5080
+ 591 61
* 444 5082
+ 5081 5083
+ 4152 5084
* 5085 5085
* 444 5080
* 2224 5082
+ 5087 5088
+ 4144 5089
* 5090 5090
+ 5086 5091
+ 693 924
+ 5093 4161
* 5094 5094
+ 569 922
+ 5096 4165
* 5097 5097
+ 5095 5098
* 444 5099
* 5097 5094
* 5094 5097
+ 5101 5102
* 2224 5103
+ 5100 5104
+ 5092 5105
+ 5106 0
* 5090 5085
* 5085 5090
+ 5108 5109
* 2224 5099
* 444 5103
+ 5111 5112
+ 5110 5113
+ 5114 45
= 5107 5115
imp 5079 5116
imp 5066 5117
imp 5055 5118
imp 5053 5119
imp 4016 5120
imp 1119 5121
imp 5052 5122
* 2412 2224
= 5124 0
* 2224 999
* 2412 1010
+ 5126 5127
+ 981 5128
+ 5129 0
* 2412 999
* 2224 1010
+ 5131 5132
+ 984 5133
+ 5134 45
= 5130 5135
* 2224 1002
* 2412 1004
+ 5137 5138
+ 4501 5139
+ 5140 0
* 560 444
+ 5142 5049
* 2412 1002
* 2224 1004
+ 5144 5145
+ 5143 5146
+ 5147 45
= 5141 5148
* 2412 931
* 2224 925
+ 5150 5151
+ 4214 5152
* 5153 5153
* 2224 931
* 2412 925
+ 5155 5156
+ 4208 5157
* 5158 5158
+ 5154 5159
+ 923 2495
* 5161 5161
+ 929 2502
* 5163 5163
+ 5162 5164
* 2224 5165
* 5163 5161
* 5161 5163
+ 5167 5168
* 2412 5169
+ 5166 5170
+ 5160 5171
+ 5172 0
* 5158 5153
* 5153 5158
+ 5174 5175
* 2412 5165
* 2224 5169
+ 5177 5178
+ 5176 5179
+ 5180 45
= 5173 5181
imp 5149 5182
imp 5136 5183
imp 219 5184
imp 5050 5185
imp 189 5186
imp 578 5187
imp 5125 5188
all 5189
* 198 2412
= 5191 0
* 2224 17
= 5193 0
* 2412 1121
* 198 1131
+ 5195 5196
+ 4056 5197
+ 5198 0
* 198 1121
* 2412 1131
+ 5200 5201
+ 4063 5202
+ 5203 45
= 5199 5204
* 2224 2224
+ 5206 998
* 198 1004
+ 5144 5208
+ 5207 5209
+ 5210 0
+ 2689 5193
* 198 1002
+ 5213 5138
+ 5212 5214
+ 5215 45
= 5211 5216
+ 4273 1040
+ 927 924
* 198 5219
+ 930 922
* 2412 5221
+ 5220 5222
+ 5218 5223
* 5224 5224
+ 4280 942
* 2412 5219
* 198 5221
+ 5227 5228
+ 5226 5229
* 5230 5230
+ 5225 5231
+ 1036 928
+ 4291 188
+ 5233 5234
* 5235 5235
+ 921 1029
+ 2682 1032
+ 5237 5238
* 5239 5239
+ 5236 5240
* 2412 5241
* 5239 5235
* 5235 5239
+ 5243 5244
* 198 5245
+ 5242 5246
+ 5232 5247
+ 5248 0
* 5230 5224
* 5224 5230
+ 5250 5251
* 198 5241
* 2412 5245
+ 5253 5254
+ 5252 5255
+ 5256 45
= 5249 5257
imp 5217 5258
imp 5205 5259
imp 219 5260
imp 5194 5261
imp 1119 5262
imp 4055 5263
imp 5192 5264
all 5265
all 5266
* 196 198
= 5268 0
* 198 981
* 196 984
+ 5270 5271
+ 978 5272
+ 5273 0
* 196 981
* 198 984
+ 5275 5276
+ 990 5277
+ 5278 45
= 5274 5279
* 196 1004
+ 5213 5281
+ 999 5282
+ 5283 0
* 196 1002
+ 5285 5208
+ 1010 5286
+ 5287 45
= 5284 5288
* 196 923
* 198 929
+ 5290 5291
+ 943 5292
* 5293 5293
* 198 923
* 196 929
+ 5295 5296
+ 947 5297
* 5298 5298
+ 5294 5299
* 198 1044
* 196 1048
+ 5301 5302
+ 5300 5303
+ 5304 0
* 5298 5293
* 5293 5298
+ 5306 5307
* 196 1044
* 198 1048
+ 5309 5310
+ 5308 5311
+ 5312 45
= 5305 5313
imp 5289 5314
imp 5280 5315
imp 219 5316
imp 189 5317
imp 578 5318
imp 551 5319
imp 5269 5320
all 5321
all 5322
all 5323
* 192 196
= 5325 0
+ 977 980
* 196 5327
* 105 100
+ 5329 2321
* 192 5330
+ 5328 5331
+ 4139 5332
+ 5333 0
* 192 5327
* 196 5330
+ 5335 5336
+ 4178 5337
+ 5338 45
= 5334 5339
* 192 1004
+ 5285 5341
+ 999 5342
+ 5343 0
* 192 1002
+ 5345 5281
+ 1010 5346
+ 5347 45
= 5344 5348
+ 4935 946
+ 1036 922
* 192 5351
+ 927 1029
* 196 5353
+ 5352 5354
+ 5350 5355
* 5356 5356
+ 941 4905
* 196 5351
* 192 5353
+ 5359 5360
+ 5358 5361
* 5362 5362
+ 5357 5363
* 178 5
+ 5365 1037
+ 945 1032
+ 5366 5367
* 5368 5368
* 178 1
+ 1028 5370
+ 1039 942
+ 5371 5372
* 5373 5373
+ 5369 5374
* 196 5375
* 5373 5368
* 5368 5373
+ 5377 5378
* 192 5379
+ 5376 5380
+ 5364 5381
+ 5382 0
* 5362 5356
* 5356 5362
+ 5384 5385
* 192 5375
* 196 5379
+ 5387 5388
+ 5386 5389
+ 5390 45
= 5383 5391
imp 5349 5392
imp 5340 5393
imp 219 5394
imp 189 5395
imp 2322 5396
imp 2303 5397
imp 5326 5398
all 5399
all 5400
all 5401
all 5402
* 190 192
= 5404 0
* 192 981
* 190 984
+ 5406 5407
+ 4201 5408
+ 5409 0
* 190 981
* 192 984
+ 5411 5412
+ 4236 5413
+ 5414 45
= 5410 5415
* 190 1004
+ 5345 5417
+ 999 5418
+ 5419 0
* 190 1002
+ 5421 5341
+ 1010 5422
+ 5423 45
= 5420 5424
* 190 923
* 192 929
+ 5426 5427
+ 4930 5428
* 5429 5429
* 192 923
* 190 929
+ 5431 5432
+ 4936 5433
* 5434 5434
+ 5430 5435
* 166 5
+ 5437 5370
+ 5438 1033
* 5439 5439
+ 5365 1247
+ 5441 1041
* 5442 5442
+ 5440 5443
* 192 5444
* 5442 5439
* 5439 5442
+ 5446 5447
* 190 5448
+ 5445 5449
+ 5436 5450
+ 5451 0
* 5434 5429
* 5429 5434
+ 5453 5454
* 190 5444
* 192 5448
+ 5456 5457
+ 5455 5458
+ 5459 45
= 5452 5460
imp 5425 5461
imp 5416 5462
imp 219 5463
imp 189 5464
imp 578 5465
imp 975 5466
imp 5405 5467
all 5468
all 5469
all 5470
all 5471
all 5472
* 202 190
= 5474 0
+ 4259 977
* 202 984
+ 5411 5477
+ 5476 5478
+ 5479 0
+ 697 2680
* 202 981
+ 5482 5407
+ 5481 5483
+ 5484 45
= 5480 5485
* 202 1004
+ 5421 5487
+ 999 5488
+ 5489 0
* 202 1002
+ 5491 5417
+ 1010 5492
+ 5493 45
= 5490 5494
+ 4589 942
* 202 923
+ 5497 5432
+ 5496 5498
* 5499 5499
+ 945 4569
* 202 929
+ 5426 5502
+ 5501 5503
* 5504 5504
+ 5500 5505
* 335 5
+ 5507 1029
+ 5508 1033
* 5509 5509
+ 1036 1275
+ 5511 1041
* 5512 5512
+ 5510 5513
* 190 5514
* 5512 5509
* 5509 5512
+ 5516 5517
* 202 5518
+ 5515 5519
+ 5506 5520
+ 5521 0
* 5504 5499
* 5499 5504
+ 5523 5524
* 202 5514
* 190 5518
+ 5526 5527
+ 5525 5528
+ 5529 45
= 5522 5530
imp 5495 5531
imp 5486 5532
imp 219 5533
imp 189 5534
imp 578 5535
imp 2681 5536
imp 5475 5537
all 5538
all 5539
all 5540
all 5541
all 5542
all 5543
* 195 202
= 5545 0
* 195 984
+ 5482 5547
+ 978 5548
+ 5549 0
* 195 981
+ 5551 5477
+ 990 5552
+ 5553 45
= 5550 5554
* 195 1004
+ 5491 5556
+ 999 5557
+ 5558 0
* 195 1002
+ 5560 5487
+ 1010 5561
+ 5562 45
= 5559 5563
* 195 923
+ 5565 5502
+ 943 5566
* 5567 5567
* 195 929
+ 5497 5569
+ 947 5570
* 5571 5571
+ 5568 5572
* 202 1044
* 195 1048
+ 5574 5575
+ 5573 5576
+ 5577 0
* 5571 5567
* 5567 5571
+ 5579 5580
* 195 1044
* 202 1048
+ 5582 5583
+ 5581 5584
+ 5585 45
= 5578 5586
imp 5564 5587
imp 5555 5588
imp 219 5589
imp 189 5590
imp 578 5591
imp 551 5592
imp 5546 5593
all 5594
all 5595
all 5596
all 5597
all 5598
all 5599
all 5600
* 343 178
= 5602 0
* 343 984
+ 982 5604
+ 978 5605
+ 5606 0
* 343 981
+ 5608 992
+ 990 5609
+ 5610 45
= 5607 5611
* 343 1004
+ 1003 5613
+ 999 5614
+ 5615 0
* 343 1002
+ 5617 1012
+ 1010 5618
+ 5619 45
= 5616 5620
* 343 923
+ 5622 1018
+ 943 5623
* 5624 5624
* 343 929
+ 1022 5626
+ 947 5627
* 5628 5628
+ 5625 5629
* 343 1048
+ 1045 5631
+ 5630 5632
+ 5633 0
* 5628 5624
* 5624 5628
+ 5635 5636
* 343 1044
+ 5638 1057
+ 5637 5639
+ 5640 45
= 5634 5641
imp 5621 5642
imp 5612 5643
imp 219 5644
imp 189 5645
imp 578 5646
imp 551 5647
imp 5603 5648
all 5649
all 5650
all 5651
all 5652
all 5653
all 5654
all 5655
all 5656
mp 1078 1144 1144
spec 1077 444 5658
spec 5657 560 5659
spec 5601 106 5660
spec 5544 17 5661
spec 5473 5 5662
spec 5403 1 5663
spec 5324 552 5664
spec 5267 427 5665
spec 5190 335 5666
spec 5123 166 5667
mp 5050 5668 1144
mp 189 5669 1144
mp 219 5670 1144
mp 5048 5671 1144
mp 5047 5672 1144
mp 4103 5673 1144
mp 5046 5674 1144
mp 4134 5035 5675
mp 4086 4111 5676
intro 5677
mp 4089 4110 5678
intro 5679
intro 5680
mp 595 1144 1144
intro 5682
intro 5683
mp 597 1144 5684
intro 5685
dne 5686
mp 595 5681 5687
intro 5688
intro 4111
intro 5690
mp 597 1144 5691
intro 5692
dne 5693
mp 578 5689 5694
intro 5695
mp 598 1144 1144
intro 5697
intro 5698
mp 600 1144 5699
intro 5700
dne 5701
mp 598 5696 5702
intro 5703
mp 576 1144 1144
intro 5705
intro 5706
mp 600 1144 5707
intro 5708
dne 5709
mp 576 5704 5710
intro 5711
mp 601 1144 1144
intro 5713
intro 5714
mp 603 1144 5715
intro 5716
dne 5717
mp 601 5712 5718
intro 5719
intro 4110
intro 5721
mp 603 1144 5722
intro 5723
dne 5724
mp 551 5720 5725
intro 5726
mp 604 5727 1144
intro 5728
mp 4103 1144 1144
intro 5730
intro 5731
mp 4105 1144 5732
intro 5733
dne 5734
mp 4103 5729 5735
intro 5736
mp 219 1144 1144
intro 5738
intro 5739
mp 4105 1144 5740
intro 5741
dne 5742
mp 219 5737 5743
intro 5744
mp 4106 1144 1144
intro 5746
intro 5747
mp 4108 1144 5748
intro 5749
dne 5750
mp 4106 5745 5751
intro 5752
mp 189 1144 1144
intro 5754
intro 5755
mp 4108 1144 5756
intro 5757
dne 5758
mp 189 5753 5759
intro 5760
= 1429 2210
imp 5762 87
all 5763
imp 5764 87
+ 2215 1427
= 17 5766
imp 5767 87
all 5768
imp 5769 87
imp 5770 87
imp 5765 5771
imp 5772 87
imp 5773 2290
imp 5774 87
imp 5775 87
imp 99 5776
imp 5777 87
imp 5778 87
all 5779
imp 5780 87
imp 5781 87
all 5782
imp 5783 87
* 444 1122
* 2224 1125
+ 5785 5786
+ 1121 5787
+ 5788 0
* 2224 1122
* 444 1125
+ 5790 5791
+ 1131 5792
+ 5793 45
= 5789 5794
imp 5795 87
imp 1120 5796
imp 5797 87
imp 5798 87
imp 1119 5799
imp 5800 87
imp 5784 5801
= 1473 2398
imp 5803 87
all 5804
imp 5805 87
+ 2403 1471
= 17 5807
imp 5808 87
all 5809
imp 5810 87
imp 5811 87
imp 5806 5812
imp 5813 87
imp 5814 2482
imp 5815 87
imp 5816 87
imp 99 5817
imp 5818 87
imp 5819 87
all 5820
imp 5821 87
imp 5822 87
all 5823
imp 5824 87
+ 981 5139
+ 5826 0
+ 984 5146
+ 5828 45
= 5827 5829
imp 5830 87
imp 219 5831
imp 5832 87
imp 5833 87
imp 578 5834
imp 5835 87
imp 5825 5836
all 5837
= 1579 2581
imp 5839 87
all 5840
imp 5841 87
+ 2586 1577
= 17 5843
imp 5844 87
all 5845
imp 5846 87
imp 5847 87
imp 5842 5848
imp 5849 87
imp 5850 2668
imp 5851 87
imp 5852 87
imp 99 5853
imp 5854 87
imp 5855 87
all 5856
imp 5857 87
imp 5858 87
all 5859
imp 5860 87
= 942 0
+ 977 998
+ 5863 5209
+ 5864 0
* 17 100
+ 5866 942
+ 5867 5214
+ 5868 45
= 5865 5869
imp 5870 87
imp 219 5871
imp 5872 87
imp 5873 87
imp 5862 5874
imp 5875 87
imp 5861 5876
all 5877
all 5878
imp 5289 87
imp 219 5880
imp 5881 87
imp 5882 87
imp 189 5883
imp 5884 87
imp 2833 5885
all 5886
all 5887
all 5888
spec 5889 106 1144
spec 5879 17 5890
spec 5838 5 5891
spec 5802 1 5892
mp 549 5893 1144
mp 4109 5761 5894
intro 5895
mp 604 1144 1144
intro 5897
intro 5898
mp 606 1144 5899
intro 5900
dne 5901
mp 604 5896 5902
intro 5903
mp 549 1144 1144
intro 5905
intro 5906
mp 606 1144 5907
intro 5908
dne 5909
mp 549 5904 5910
intro 5911
mp 607 5912 1144
mp 4092 1144 5913
intro 5914
gen 5915
mp 609 1144 5916
intro 5917
dne 5918
mp 4075 1144 5919
intro 5920
gen 5921
mp 612 1144 5922
intro 5923
dne 5924
mp 4053 1144 5925
intro 5926
gen 5927
mp 615 1144 5928
intro 5929
dne 5930
mp 4036 1144 5931
intro 5932
gen 5933
mp 618 4015 5934
intro 5935
dne 5936
intro 5937
gen 5938
gen 5939
gen 5940
gen 5941
intro 5942
gen 5943
mp 1106 2170 5944
intro 5945
intro 5946
intro 5947
intro 5948
gen 5949
gen 5950
gen 5951
gen 5952
gen 5953
gen 5954
intro 5955
intro 5956
intro 5957
intro 1144
mp 1079 5958 5959
intro 5960
= 179 1
refl 889
law 5963
= 1 892
subst 5965 889 18 1144 5964
subst 5962 889 889 5964 5966
refl 18
law 5968
subst 5962 18 889 5967 5969
intro 5970
gen 5971
gen 5972
gen 5973
gen 5974
mp 973 5961 5975
intro 5976
+ 17 106
= 5978 1
+ 1 105
= 905 5980
spec 15 106 1144
spec 5981 1 5982
subst 5962 889 961 5983 5966
= 1 179
= 889 961
spec 15 17 1144
spec 5986 5 5987
subst 5985 18 960 5988 5969
subst 5979 18 961 5984 5989
intro 5990
gen 5991
gen 5992
gen 5993
gen 5994
mp 967 5977 5995
intro 5996
+ 1033 929
+ 1041 923
= 5998 5999
+ 943 1041
+ 947 1033
= 6001 6002
* 178 105
+ 6004 941
+ 577 945
+ 6005 6006
* 167 105
+ 6008 4935
+ 2321 1031
+ 6009 6010
= 6007 6011
+ 6010 1
+ 942 921
+ 6006 6014
= 6013 6015
+ 6005 1
+ 6009 6014
= 6017 6018
imp 6016 6019
imp 6012 6020
* 166 101
+ 6022 6004
+ 4054 6008
+ 6023 6024
* 178 101
* 166 105
+ 6026 6027
* 167 101
+ 6029 2321
+ 6028 6030
= 6025 6031
+ 6030 1
+ 6024 5
= 6033 6034
+ 6023 1
+ 6028 5
= 6036 6037
imp 6035 6038
imp 6032 6039
all 6040
+ 2680 6022
+ 6042 17
* 166 100
* 335 101
+ 6044 6045
* 178 100
+ 6047 6029
+ 6046 6048
= 6043 6049
+ 6048 1
= 6051 18
+ 6042 1
+ 6046 5
= 6053 6054
imp 6052 6055
imp 6050 6056
all 6057
all 6058
* 427 167
+ 6060 2680
+ 6061 17
* 335 167
* 427 100
+ 6063 6064
+ 6065 106
= 6062 6066
+ 6061 1
+ 6065 5
= 6068 6069
imp 890 6070
imp 6067 6071
all 6072
all 6073
all 6074
* 552 178
+ 6076 6060
+ 6077 17
= 6078 107
+ 6077 1
= 6080 892
imp 890 6081
imp 6079 6082
all 6083
all 6084
all 6085
all 6086
spec 900 943 1144
spec 6087 947 6088
spec 6075 1033 6089
spec 6059 1041 6090
spec 6041 923 6091
spec 6021 929 6092
+ 178 101
= 6094 168
+ 6004 1037
+ 577 1029
+ 6096 6097
+ 6008 5370
+ 2321 928
+ 6099 6100
= 6098 6101
imp 6095 6102
+ 166 100
= 6104 635
+ 5438 1038
+ 5441 1030
= 6106 6107
imp 6105 6108
all 6109
+ 335 17
+ 166 178
= 6111 6112
+ 5507 1247
+ 60 5370
+ 6114 6115
+ 5437 1275
+ 5365 61
+ 6117 6118
= 6116 6119
imp 6113 6120
all 6121
all 6122
+ 427 17
+ 335 106
= 6124 6125
* 427 5
+ 6127 1275
+ 6128 925
+ 5507 5054
+ 6130 931
= 6129 6131
imp 6126 6132
all 6133
all 6134
all 6135
+ 552 17
= 6137 107
* 552 5
+ 6139 922
+ 6140 925
* 552 1
+ 927 6142
+ 6143 931
= 6141 6144
imp 6138 6145
all 6146
all 6147
all 6148
all 6149
spec 939 167 1144
spec 6150 100 6151
spec 6136 101 6152
spec 6123 105 6153
spec 6110 106 6154
spec 6103 17 6155
mp 903 6156 1144
mp 6003 6093 6157
* 106 101
* 17 105
+ 6159 6160
+ 6161 929
* 17 101
+ 6163 1130
+ 6164 923
= 6162 6165
+ 1033 6164
+ 1041 6161
= 6167 6168
* 106 100
+ 6170 983
+ 6010 6171
+ 5329 6159
+ 6006 6173
= 6172 6174
+ 6173 1
+ 6171 6014
= 6176 6177
imp 6178 6016
imp 6175 6179
* 105 167
+ 6181 4062
+ 6030 6182
* 101 167
+ 6184 5329
+ 6024 6185
= 6183 6186
+ 6185 1
+ 6182 5
= 6188 6189
imp 6190 6035
imp 6187 6191
all 6192
+ 6048 17
+ 550 6026
* 100 178
+ 6196 6184
+ 6195 6197
= 6194 6198
+ 6197 1
= 6200 18
+ 6195 5
= 6051 6202
imp 6201 6203
imp 6199 6204
all 6205
all 6206
* 166 167
+ 6208 6047
+ 6209 17
+ 2302 6044
+ 6211 106
= 6210 6212
+ 6209 1
+ 6211 5
= 6214 6215
imp 890 6216
imp 6213 6217
all 6218
all 6219
all 6220
* 335 178
+ 6222 6208
+ 6223 17
= 6224 107
+ 6223 1
= 6226 892
imp 890 6227
imp 6225 6228
all 6229
all 6230
all 6231
all 6232
spec 900 1033 1144
spec 6233 1041 6234
spec 6221 6161 6235
spec 6207 6164 6236
spec 6193 923 6237
spec 6180 929 6238
= 6172 1
+ 1130 6159
+ 6163 6241
+ 6160 6242
= 1 6174
= 6174 1
+ 6160 6159
+ 6164 6246
+ 6159 5329
+ 6171 6248
= 6249 1
+ 6160 6241
+ 6163 6251
+ 6159 1
+ 6170 6253
+ 6170 1
+ 6159 6255
= 6254 6256
+ 6181 8
+ 6181 1
+ 5 6259
= 6258 6260
all 6261
spec 34 6163 1144
spec 6262 6160 6263
spec 6257 6241 6264
+ 1130 6246
+ 6163 6266
+ 983 6248
+ 6170 6268
= 6269 6255
+ 983 6253
+ 983 1
+ 6159 6272
= 6271 6273
+ 4062 8
+ 4062 1
+ 5 6276
= 6275 6277
all 6278
spec 34 1130 1144
spec 6279 6160 6280
spec 6274 6159 6281
refl 6267
law 6283
subst 6270 6266 6251 6282 6284
+ 6171 1
+ 6170 6272
= 6286 6287
+ 6181 5
+ 6289 1
= 6290 6258
all 6291
spec 23 6163 1144
spec 6292 1130 6293
spec 6288 6246 6294
subst 6250 6267 6252 6285 6295
subst 6250 6252 6243 6265 6296
+ 6164 6161
+ 6171 6173
= 6299 6286
+ 5329 1
+ 1 5329
= 6301 6302
spec 15 6159 1144
spec 6303 6160 6304
refl 6298
law 6306
subst 6300 6161 6246 6305 6307
+ 1 6173
= 6174 6309
= 6006 1
+ 1130 6163
+ 1 983
= 6272 6313
spec 15 1130 1144
spec 6314 6163 6315
+ 1130 1040
+ 983 945
= 6318 6272
* 1 100
= 1029 6320
spec 57 101 1144
spec 6321 17 6322
refl 6317
law 6324
subst 6319 1040 6163 6323 6325
+ 1 945
= 6006 6327
* 1 101
= 928 6329
spec 57 105 1144
spec 6330 106 6331
refl 1041
law 6333
subst 6328 1039 1130 6332 6334
subst 6311 6317 6312 6326 6335
subst 6311 6312 6164 6316 6336
refl 6168
law 6338
subst 6310 1041 6164 6337 6339
subst 6245 6298 6247 6308 6340
subst 6245 6247 6243 6297 6341
subst 6244 6168 6243 6342 6339
+ 6246 6164
+ 6248 6171
= 6345 1
+ 6159 6164
+ 6160 6347
+ 5329 6171
+ 6159 6349
= 6350 6253
= 6349 1
+ 6159 1130
+ 6163 6353
+ 5329 983
+ 6170 6355
= 6356 6255
spec 6303 1130 6304
refl 6354
law 6359
subst 6357 6353 6241 6358 6360
+ 5329 6255
+ 6170 6301
= 6362 6363
+ 6184 8
+ 6184 1
+ 5 6366
= 6365 6367
all 6368
spec 34 6159 1144
spec 6369 6163 6370
spec 6364 1130 6371
subst 6352 6354 6242 6361 6372
refl 6348
law 6374
subst 6351 6347 6242 6373 6375
+ 6248 1
+ 6159 6301
= 6377 6378
+ 5329 5
+ 6380 1
+ 5329 8
= 6381 6382
all 6383
spec 23 6160 1144
spec 6384 6159 6385
spec 6379 6164 6386
subst 6346 6348 6243 6376 6387
+ 1 6171
= 6172 6389
= 6010 1
+ 6159 1032
+ 5329 1031
= 6393 6301
spec 6330 17 6331
refl 6392
law 6396
subst 6394 1032 6160 6395 6397
+ 1 1031
= 6010 6399
spec 6321 106 6322
refl 1033
law 6402
subst 6400 1031 6159 6401 6403
subst 6391 6392 6161 6398 6404
subst 6391 6161 6246 6305 6405
refl 6167
law 6407
subst 6390 1033 6246 6406 6408
subst 6240 6344 6243 6388 6409
subst 6240 6243 6168 6343 6410
mp 6169 6239 6411
* 5 101
+ 6413 1176
+ 6414 929
* 5 105
+ 6329 6416
+ 6417 923
= 6415 6418
+ 6161 6417
+ 6164 6414
= 6420 6421
* 5 100
+ 6423 6163
+ 6173 6424
+ 5866 6413
+ 6171 6426
= 6425 6427
+ 6426 1
+ 6424 6014
= 6429 6430
imp 6431 6178
imp 6428 6432
* 17 167
+ 6434 6170
+ 6185 6435
* 106 167
+ 6437 5866
+ 6182 6438
= 6436 6439
+ 6438 1
+ 6435 5
= 6441 6442
imp 6443 6190
imp 6440 6444
all 6445
+ 6197 17
* 101 178
+ 6448 989
* 105 178
+ 6450 6437
+ 6449 6451
= 6447 6452
+ 6451 1
= 6454 18
+ 6449 5
= 6200 6456
imp 6455 6457
imp 6453 6458
all 6459
all 6460
+ 698 6196
+ 6462 17
+ 690 4177
+ 6464 106
= 6463 6465
+ 6462 1
+ 6464 5
= 6467 6468
imp 890 6469
imp 6466 6470
all 6471
all 6472
all 6473
* 178 335
+ 6475 698
+ 6476 17
= 6477 107
+ 6476 1
= 6479 892
imp 890 6480
imp 6478 6481
all 6482
all 6483
all 6484
all 6485
spec 900 6161 1144
spec 6486 6164 6487
spec 6474 6414 6488
spec 6461 6417 6489
spec 6446 923 6490
spec 6433 929 6491
= 892 179
+ 5329 924
+ 6423 61
+ 6494 6495
+ 6170 922
+ 5866 50
+ 6497 6498
= 6496 6499
imp 6493 6500
= 907 171
+ 60 922
+ 5233 6503
+ 927 61
+ 5237 6505
= 6504 6506
imp 6502 6507
all 6508
all 6509
+ 167 17
+ 100 106
= 6511 6512
+ 1030 925
+ 1038 931
= 6514 6515
imp 6513 6516
all 6517
all 6518
all 6519
+ 178 17
= 6521 107
+ 5365 922
+ 6523 925
+ 927 5370
+ 6525 931
= 6524 6526
imp 6522 6527
all 6528
all 6529
all 6530
all 6531
spec 939 106 1144
spec 6532 17 6533
spec 6520 5 6534
spec 6510 1 6535
spec 935 101 6536
spec 6501 105 6537
mp 890 6538 1144
mp 6422 6492 6539
+ 1040 1036
+ 6426 6541
= 6542 1
+ 6416 6413
+ 6329 6544
+ 1176 6545
= 1 6430
= 6430 1
+ 1176 6413
+ 6417 6549
+ 6413 5866
+ 6424 6551
= 6552 1
+ 1176 6544
+ 6329 6554
+ 6413 1
+ 6423 6556
+ 6423 1
+ 6413 6558
= 6557 6559
+ 6434 8
+ 6434 1
+ 5 6562
= 6561 6563
all 6564
spec 34 6329 1144
spec 6565 1176 6566
spec 6560 6544 6567
+ 6416 6549
+ 6329 6569
+ 6163 6551
+ 6423 6571
= 6572 6558
+ 6163 6556
+ 6163 1
+ 6413 6575
= 6574 6576
+ 6170 8
+ 5 6255
= 6578 6579
all 6580
spec 34 6416 1144
spec 6581 1176 6582
spec 6577 6413 6583
refl 6570
law 6585
subst 6573 6569 6554 6584 6586
+ 6424 1
+ 6423 6575
= 6588 6589
+ 6434 5
+ 6591 1
= 6592 6561
all 6593
spec 23 6329 1144
spec 6594 6416 6595
spec 6590 6549 6596
subst 6553 6570 6555 6587 6597
subst 6553 6555 6546 6568 6598
= 6430 6588
= 6014 1
+ 5866 1
+ 1 5866
= 6602 6603
spec 15 6413 1144
spec 6604 1176 6605
+ 6413 922
+ 5866 921
= 6608 6602
spec 6330 1 6331
refl 6607
law 6611
subst 6609 922 1176 6610 6612
+ 1 921
= 6014 6614
spec 6321 5 6322
refl 923
law 6617
subst 6615 921 6413 6616 6618
subst 6601 6607 6414 6613 6619
subst 6601 6414 6549 6606 6620
refl 6418
law 6622
subst 6600 923 6549 6621 6623
subst 6548 6550 6546 6599 6624
subst 6547 6418 6546 6625 6623
+ 6549 6417
+ 6551 6424
= 6628 1
+ 6413 6417
+ 1176 6630
+ 5866 6424
+ 6413 6632
= 6633 6556
= 6632 1
+ 6413 6416
+ 6329 6636
+ 5866 6163
+ 6423 6638
= 6639 6558
spec 6604 6416 6605
refl 6637
law 6642
subst 6640 6636 6544 6641 6643
+ 5866 6558
+ 6423 6602
= 6645 6646
+ 6437 8
+ 6437 1
+ 5 6649
= 6648 6650
all 6651
spec 34 6413 1144
spec 6652 6329 6653
spec 6647 6416 6654
subst 6635 6637 6545 6644 6655
refl 6631
law 6657
subst 6634 6630 6545 6656 6658
+ 6551 1
+ 6413 6602
= 6660 6661
+ 5866 5
+ 6663 1
+ 5866 8
= 6664 6665
all 6666
spec 23 1176 1144
spec 6667 6413 6668
spec 6662 6417 6669
subst 6629 6631 6546 6659 6670
+ 6549 929
+ 6551 6541
= 6673 6660
= 6541 1
+ 6416 6329
+ 1 6163
= 6575 6677
spec 15 6416 1144
spec 6678 6329 6679
+ 6416 928
+ 6163 1036
= 6682 6575
spec 6321 1 6322
refl 6681
law 6685
subst 6683 928 6329 6684 6686
+ 1 1036
= 6541 6688
spec 6330 5 6331
refl 929
law 6691
subst 6689 927 6416 6690 6692
subst 6675 6681 6676 6687 6693
subst 6675 6676 6417 6680 6694
refl 6672
law 6696
subst 6674 929 6417 6695 6697
+ 1 6541
= 6542 6699
refl 6415
law 6701
subst 6700 6414 6549 6606 6702
subst 6543 6672 6627 6698 6703
subst 6543 6627 6546 6671 6704
subst 6543 6546 6418 6626 6705
mp 6419 6540 6706
mp 6166 6412 6707
mp 6000 6158 6708
intro 6709
intro 6710
gen 6711
gen 6712
gen 6713
gen 6714
gen 6715
gen 6716
gen 6717
gen 6718
mp 959 5997 6719
intro 6720
+ 188 927
+ 6014 6722
= 6723 1
* 887 5
* 107 1
+ 6725 6726
* 6512 17
* 171 5
+ 6728 6729
= 6730 1
* 107 5
+ 6732 6726
* 171 17
+ 6734 6729
= 6735 1
* 887 1
+ 6732 6737
* 6512 5
+ 6734 6739
= 6740 1
* 5 106
+ 6742 6416
+ 6329 6743
+ 1124 6744
+ 1032 930
+ 6541 6746
= 1 6747
= 6747 1
+ 1124 6742
+ 6417 6750
+ 6742 6160
+ 6424 6752
= 6753 1
+ 1124 6743
+ 6329 6755
+ 6742 1
+ 6423 6757
+ 6742 6558
= 6758 6759
spec 6565 1124 6566
spec 6760 6743 6761
+ 6416 6750
+ 6329 6763
+ 6163 6752
+ 6423 6765
= 6766 6558
= 6765 1
+ 6416 6742
+ 1124 6769
+ 6163 6160
+ 6742 6771
= 6772 6757
spec 6678 6742 6679
refl 6770
law 6775
subst 6773 6769 6743 6774 6776
+ 6163 6757
+ 6742 6575
= 6778 6779
spec 6581 1124 6582
spec 6780 6742 6781
subst 6768 6770 6755 6777 6782
refl 6764
law 6784
subst 6767 6763 6755 6783 6785
spec 6590 6750 6596
subst 6754 6764 6756 6786 6787
subst 6754 6756 6745 6762 6788
+ 6417 931
+ 6424 6746
= 6791 6588
= 6746 1
+ 6742 1124
+ 6160 1
+ 1 6160
= 6795 6796
spec 15 6742 1144
spec 6797 1124 6798
+ 6742 61
+ 6160 930
= 6801 6795
* 1 106
= 924 6803
spec 57 17 1144
spec 6804 1 6805
refl 6800
law 6807
subst 6802 61 1124 6806 6808
+ 1 930
= 6746 6810
= 922 1176
spec 57 106 1144
spec 6812 5 6813
refl 931
law 6815
subst 6811 930 6742 6814 6816
subst 6793 6800 6794 6809 6817
subst 6793 6794 6750 6799 6818
refl 6790
law 6820
subst 6792 931 6750 6819 6821
+ 1 6746
= 6747 6823
refl 932
law 6825
subst 6824 929 6417 6695 6826
subst 6749 6790 6751 6822 6827
subst 6749 6751 6745 6789 6828
subst 6748 932 6745 6829 6826
+ 1124 6329
+ 6743 6831
+ 6160 6163
+ 6742 6423
+ 6833 6834
= 6835 1
+ 1124 6417
+ 6742 6837
+ 6742 6424
+ 6160 6839
= 6840 1
+ 6742 6417
+ 1124 6842
+ 6160 6424
+ 6742 6844
= 6845 6757
+ 6160 6558
+ 6423 6795
= 6847 6848
+ 6159 8
+ 5 6253
= 6850 6851
all 6852
spec 34 6742 1144
spec 6853 6329 6854
spec 6849 6416 6855
refl 6843
law 6857
subst 6846 6842 6744 6856 6858
+ 6160 6757
+ 6742 6795
= 6860 6861
spec 6853 1124 6854
spec 6862 6417 6863
subst 6841 6843 6745 6859 6864
+ 6416 6831
+ 6742 6866
+ 6163 6834
+ 6160 6868
= 6869 6795
= 6868 1
+ 1124 6676
+ 6163 6423
+ 6742 6873
= 6874 6757
refl 6872
law 6876
subst 6875 6676 6417 6680 6877
spec 6780 6329 6781
subst 6871 6872 6837 6878 6879
refl 6867
law 6881
subst 6870 6866 6837 6880 6882
+ 6833 1
+ 6160 6575
= 6884 6885
+ 6159 5
+ 6887 1
= 6888 6850
all 6889
spec 23 6742 1144
spec 6890 6416 6891
spec 6886 6831 6892
subst 6836 6867 6838 6883 6893
subst 6836 6838 6745 6865 6894
+ 6743 6737
+ 6833 6739
= 6897 6884
= 6739 1
+ 17 101
* 6900 1
+ 106 100
* 6902 5
= 6903 1
+ 61 928
+ 930 1036
= 6906 1
+ 1124 928
+ 6742 1036
= 6909 6757
refl 6908
law 6911
subst 6910 928 6329 6684 6912
= 6906 6688
refl 6905
law 6915
subst 6914 61 1124 6806 6916
subst 6907 6908 6831 6913 6917
* 6902 1
+ 924 1029
= 6919 6920
* 892 1
+ 922 50
= 6922 6923
all 6924
spec 71 17 1144
spec 6925 101 6926
spec 6921 1 6927
subst 6904 6905 6831 6918 6928
= 6739 55
+ 1 100
= 4867 6931
spec 15 101 1144
spec 6932 17 6933
refl 6737
law 6935
subst 6930 887 6900 6934 6936
subst 6899 6901 6831 6929 6937
refl 6896
law 6939
subst 6898 6737 6831 6938 6940
+ 1 6739
= 6740 6942
= 6734 1
+ 106 105
* 6945 5
+ 105 101
* 6947 17
= 6948 1
+ 930 927
+ 1032 1040
= 6951 1
+ 6742 927
+ 6160 1040
= 6954 6795
refl 6953
law 6956
subst 6955 927 6416 6690 6957
+ 1 1040
= 6951 6959
refl 6950
law 6961
subst 6960 930 6742 6814 6962
subst 6952 6953 6743 6958 6963
* 6947 1
+ 922 928
= 6965 6966
* 908 1
+ 928 50
= 6968 6969
all 6970
spec 71 106 1144
spec 6971 105 6972
spec 6967 5 6973
subst 6949 6950 6743 6964 6974
= 6734 1124
+ 1 101
= 891 6977
spec 15 105 1144
spec 6978 106 6979
refl 6732
law 6981
subst 6976 107 6945 6980 6982
subst 6944 6946 6743 6975 6983
refl 6738
law 6985
subst 6943 6732 6743 6984 6986
subst 6741 6896 6832 6941 6987
subst 6741 6832 6745 6895 6988
subst 6741 6745 932 6830 6989
+ 6734 55
= 6735 6991
= 1 6512
refl 887
law 6994
subst 6993 887 107 1144 6995
refl 6733
law 6997
subst 6992 107 887 6996 6998
subst 6736 6738 932 6990 6999
+ 1124 6729
= 6730 7001
refl 6727
law 7003
subst 7002 887 107 1144 7004
subst 6731 6733 932 7000 7005
+ 4019 6413
+ 1176 7007
+ 6803 7008
= 1 6730
+ 6803 1176
+ 7007 7011
+ 1009 5866
+ 7013 6544
= 7014 1
+ 6803 6549
+ 4019 7016
+ 6416 6551
+ 1009 7018
= 7019 1
+ 4019 6549
+ 6803 7021
+ 1009 6551
+ 6416 7023
+ 6416 1
= 7024 7025
+ 1009 6556
+ 1009 1
+ 6413 7028
= 7027 7029
+ 1130 8
+ 1130 1
+ 5 7032
= 7031 7033
all 7034
spec 34 4019 1144
spec 7035 1176 7036
spec 7030 6413 7037
refl 7022
law 7039
subst 7026 7021 7008 7038 7040
+ 1009 7025
+ 6416 7028
= 7042 7043
spec 7035 6803 7036
spec 7044 6549 7045
subst 7020 7022 7009 7041 7046
+ 6413 7011
+ 4019 7048
+ 5866 6544
+ 1009 7050
= 7051 7028
= 7050 1
+ 6803 6414
+ 6416 6426
= 7055 7025
refl 7054
law 7057
subst 7056 6414 6549 6606 7058
+ 5866 7025
+ 6416 6602
= 7060 7061
spec 6652 6803 6653
spec 7062 1176 7063
subst 7053 7054 7016 7059 7064
refl 7049
law 7066
subst 7052 7048 7016 7065 7067
+ 7013 1
+ 1009 6602
= 7069 7070
+ 1130 5
+ 7072 1
= 7073 7031
all 7074
spec 23 4019 1144
spec 7075 6413 7076
spec 7071 7011 7077
subst 7015 7049 7017 7068 7078
subst 7015 7017 7009 7047 7079
+ 7007 6726
+ 7013 6729
= 7082 7069
= 6729 1
* 6945 1
* 6947 5
= 7086 1
+ 924 922
+ 927 921
= 7089 1
+ 6803 922
+ 6416 921
= 7092 7025
refl 7091
law 7094
subst 7093 922 1176 6610 7095
= 7089 6614
spec 6812 1 6813
refl 7088
law 7099
subst 7097 924 6803 7098 7100
subst 7090 7091 7011 7096 7101
spec 6967 1 6973
subst 7087 7088 7011 7102 7103
= 6729 55
refl 6726
law 7106
subst 7105 107 6945 6980 7107
subst 7084 7085 7011 7104 7108
refl 7081
law 7110
subst 7083 6726 7011 7109 7111
+ 1 6729
= 6730 7113
= 6728 1
* 6900 5
* 6902 17
= 7117 1
+ 60 921
+ 188 942
= 7120 1
+ 4019 921
+ 1009 942
= 7123 7028
refl 7122
law 7125
subst 7124 921 6413 6616 7126
+ 1 942
= 7120 7128
spec 6804 5 6805
refl 7119
law 7131
subst 7129 60 4019 7130 7132
subst 7121 7122 7007 7127 7133
spec 6921 5 6927
subst 7118 7119 7007 7134 7135
= 6728 1124
refl 6725
law 7138
subst 7137 887 6900 6934 7139
subst 7115 7116 7007 7136 7140
subst 7114 6725 7007 7141 7004
subst 6731 7081 7012 7112 7142
subst 6731 7012 7009 7080 7143
subst 7010 6727 7009 7144 7004
+ 6803 4019
+ 6549 7146
+ 6416 1009
+ 6551 7148
= 7149 1
+ 6803 7007
+ 1176 7151
+ 6413 7025
+ 6416 6556
= 7153 7154
+ 5 6602
= 6665 7156
all 7157
spec 34 1176 1144
spec 7158 6803 7159
spec 7155 7007 7160
+ 6413 7146
+ 1176 7162
+ 5866 7148
+ 6413 7164
= 7165 6556
= 7164 1
+ 6413 4019
+ 6803 7168
+ 5866 1009
+ 6416 7170
= 7171 7025
spec 6604 4019 6605
refl 7169
law 7174
subst 7172 7168 7007 7173 7175
spec 7062 4019 7063
subst 7167 7169 7151 7176 7177
refl 7163
law 7179
subst 7166 7162 7151 7178 7180
spec 6662 7146 6669
subst 7150 7163 7152 7181 7182
subst 7150 7152 7009 7161 7183
+ 6549 925
+ 6551 6722
= 7186 6660
= 6722 1
+ 4019 6803
+ 1 1009
= 7028 7190
spec 15 4019 1144
spec 7191 6803 7192
+ 4019 924
+ 1009 927
= 7195 7028
refl 7194
law 7197
subst 7196 924 6803 7098 7198
+ 1 927
= 6722 7200
refl 925
law 7202
subst 7201 60 4019 7130 7203
subst 7188 7194 7189 7199 7204
subst 7188 7189 7146 7193 7205
refl 7185
law 7207
subst 7187 925 7146 7206 7208
+ 1 6722
= 6723 7210
refl 926
law 7212
subst 7211 923 6549 6621 7213
subst 6724 7185 7147 7209 7214
subst 6724 7147 7009 7184 7215
subst 6724 7009 6727 7145 7216
subst 6724 6727 932 7006 7217
intro 7218
gen 7219
gen 7220
gen 7221
gen 7222
gen 7223
gen 7224
mp 940 6721 7225
intro 7226
+ 178 105
+ 7228 908
= 7229 1
+ 902 889
+ 6094 892
= 7232 1
+ 102 889
+ 168 892
= 7235 1
+ 102 18
+ 168 179
= 7238 1
+ 101 100
+ 17 7240
+ 5 7241
+ 904 907
= 1 7243
= 7243 1
+ 17 100
+ 5 101
+ 7246 7247
+ 106 167
+ 7249 7246
= 7250 1
+ 5 7240
+ 17 7252
+ 106 25
+ 17 889
= 7254 7255
+ 105 8
+ 5 905
= 7257 7258
all 7259
spec 34 17 1144
spec 7260 5 7261
spec 7256 7240 7262
+ 100 7247
+ 17 7264
+ 167 7246
+ 106 7266
= 7267 889
= 7266 1
+ 5 102
+ 17 168
= 7271 25
+ 1 167
= 4881 7273
spec 15 100 1144
spec 7274 101 7275
refl 7270
law 7277
subst 7272 102 7240 7276 7278
+ 167 25
+ 17 4881
= 7280 7281
+ 178 8
+ 5 4529
= 7283 7284
all 7285
spec 34 100 1144
spec 7286 5 7287
spec 7282 101 7288
subst 7269 7270 7252 7279 7289
refl 7265
law 7291
subst 7268 7264 7252 7290 7292
+ 7249 1
+ 106 4881
= 7294 7295
+ 892 1
= 7297 7257
all 7298
spec 23 17 1144
spec 7299 100 7300
spec 7296 7247 7301
subst 7251 7265 7253 7293 7302
subst 7251 7253 7242 7263 7303
+ 7246 908
+ 7249 907
= 7306 7294
spec 6932 5 6933
refl 7305
law 7309
subst 7307 908 7247 7308 7310
+ 1 907
= 7243 7312
spec 7274 17 7275
refl 909
law 7315
subst 7313 907 7246 7314 7316
subst 7245 7305 7248 7311 7317
subst 7245 7248 7242 7304 7318
subst 7244 909 7242 7319 7316
+ 7240 960
+ 100 167
+ 7322 5978
= 7323 1
+ 5 7246
+ 101 7325
+ 17 7249
+ 100 7327
= 7328 1
+ 101 7246
+ 5 7330
+ 100 7249
+ 17 7332
= 7333 25
+ 100 889
+ 106 4867
= 7335 7336
+ 167 8
+ 5 4881
= 7338 7339
all 7340
spec 34 101 1144
spec 7341 17 7342
spec 7337 100 7343
refl 7331
law 7345
subst 7334 7330 7241 7344 7346
+ 100 25
+ 17 4867
= 7348 7349
spec 7341 5 7342
spec 7350 7246 7351
subst 7329 7331 7242 7347 7352
+ 100 960
+ 101 7354
+ 167 5978
+ 100 7356
= 7357 4867
= 7356 1
+ 5 907
+ 17 904
= 7361 25
refl 7360
law 7363
subst 7362 907 7246 7314 7364
spec 7282 17 7288
subst 7359 7360 7325 7365 7366
refl 7355
law 7368
subst 7358 7354 7325 7367 7369
+ 7322 1
+ 100 4881
= 7371 7372
+ 167 5
+ 7374 1
= 7375 7338
all 7376
spec 23 101 1144
spec 7377 100 7378
spec 7373 960 7379
subst 7324 7355 7326 7370 7380
subst 7324 7326 7242 7353 7381
+ 7240 18
+ 7322 179
= 7384 7371
refl 7383
law 7386
subst 7385 18 960 5988 7387
+ 1 179
= 7238 7389
refl 7237
law 7391
subst 7390 102 7240 7276 7392
subst 7239 7383 7321 7388 7393
subst 7239 7321 7242 7382 7394
subst 7239 7242 909 7320 7395
+ 168 1
= 7397 7238
subst 7398 18 889 5966 7392
subst 7236 7237 909 7396 7399
+ 1 892
= 7401 7235
= 1 6094
refl 902
law 7404
subst 7403 902 102 1144 7405
refl 7234
law 7407
subst 7402 102 902 7406 7408
subst 7233 7234 909 7400 7409
+ 105 167
+ 106 7411
+ 1 7412
= 1 7232
+ 7411 961
+ 101 178
+ 5 105
+ 7416 7417
= 7418 1
+ 1 7249
+ 105 7420
+ 105 178
+ 5 7422
+ 101 7423
= 7424 1
+ 105 7249
+ 1 7426
+ 101 7422
+ 5 7428
= 7429 8
+ 101 905
+ 105 891
= 7431 7432
+ 100 8
+ 5 4867
= 7434 7435
all 7436
spec 34 105 1144
spec 7437 106 7438
spec 7433 167 7439
refl 7427
law 7441
subst 7430 7426 7412 7440 7442
+ 101 8
+ 5 891
= 7444 7445
spec 7437 1 7438
spec 7446 7249 7447
subst 7425 7427 7413 7443 7448
+ 167 961
+ 105 7450
+ 178 7417
+ 101 7452
= 7453 891
= 7452 1
+ 1 904
+ 5 7228
= 7457 8
+ 1 178
= 4529 7459
spec 15 167 1144
spec 7460 106 7461
refl 7456
law 7463
subst 7458 904 7249 7462 7464
+ 166 8
+ 5 4543
= 7466 7467
all 7468
spec 34 167 1144
spec 7469 1 7470
spec 7285 106 7471
subst 7455 7456 7420 7465 7472
refl 7451
law 7474
subst 7454 7450 7420 7473 7475
+ 7416 1
+ 101 4529
= 7477 7478
+ 4882 1
= 7480 7434
all 7481
spec 23 105 1144
spec 7482 167 7483
spec 7479 961 7484
subst 7419 7451 7421 7476 7485
subst 7419 7421 7413 7449 7486
+ 7411 889
+ 7416 892
= 7489 7477
refl 7488
law 7491
subst 7490 889 961 5983 7492
= 7232 7401
spec 7460 105 7461
refl 7231
law 7496
subst 7494 902 7411 7495 7497
subst 7233 7488 7415 7493 7498
subst 7233 7415 7413 7487 7499
subst 7414 7231 7413 7500 7497
+ 7249 5980
+ 7422 7247
= 7503 1
+ 1 7411
+ 106 7505
all 7446
spec 34 106 1144
spec 7507 1 7508
spec 7259 7411 7509
+ 167 5980
+ 106 7511
+ 178 7247
+ 105 7513
= 7514 905
= 7513 1
+ 1 902
+ 5 6094
= 7518 8
refl 7517
law 7520
subst 7519 902 7411 7495 7521
spec 7285 105 7471
subst 7516 7517 7505 7522 7523
refl 7512
law 7525
subst 7515 7511 7505 7524 7526
+ 7422 1
+ 105 4529
= 7528 7529
+ 908 1
= 7531 7444
all 7532
spec 23 106 1144
spec 7533 167 7534
spec 7530 5980 7535
subst 7504 7512 7506 7527 7536
subst 7504 7506 7413 7510 7537
+ 7249 905
+ 7422 908
= 7540 7528
spec 6978 1 6979
refl 7539
law 7543
subst 7541 905 5980 7542 7544
+ 1 908
= 7229 7546
refl 906
law 7548
subst 7547 904 7249 7462 7549
subst 7230 7539 7502 7545 7550
subst 7230 7502 7413 7538 7551
subst 7230 7413 7231 7501 7552
subst 7230 7231 909 7410 7553
intro 7554
intro 7555
gen 7556
gen 7557
gen 7558
gen 7559
gen 7560
gen 7561
gen 7562
gen 7563
mp 920 7227 7564
intro 7565
+ 891 179
+ 892 179
= 7567 7568
+ 887 1
= 7480 7570
= 4882 887
imp 7571 7572
+ 6511 1
= 7574 8
= 6511 5
imp 7575 7576
all 7577
spec 40 891 1144
spec 7578 892 7579
spec 7573 179 7580
mp 7569 7581 1144
intro 7582
+ 4882 107
= 7584 1
+ 887 889
+ 6512 892
= 7587 1
+ 107 18
+ 171 179
= 7590 1
+ 17 6945
+ 5 7592
+ 887 107
= 1 7594
= 7594 1
+ 7417 5978
+ 6900 6945
= 7598 1
+ 105 5978
+ 5 7600
+ 101 6945
+ 17 7602
= 7603 25
= 7602 1
+ 17 107
+ 106 171
= 7607 889
refl 7606
law 7609
subst 7608 107 6945 6980 7610
+ 101 889
+ 106 891
= 7612 7613
spec 7437 17 7438
spec 7614 106 7615
subst 7605 7606 7592 7611 7616
refl 7601
law 7618
subst 7604 7600 7592 7617 7619
+ 6900 1
+ 17 891
= 7621 7622
+ 106 5
+ 7624 1
+ 106 8
= 7625 7626
all 7627
spec 23 5 1144
spec 7628 105 7629
spec 7623 5978 7630
subst 7599 7601 7593 7620 7631
+ 7417 179
+ 6900 107
= 7634 7621
spec 5981 17 5982
refl 7633
law 7637
subst 7635 179 5978 7636 7638
+ 1 107
= 7594 7640
spec 6978 5 6979
refl 7568
law 7643
subst 7641 892 7417 7642 7644
subst 7596 7633 7597 7639 7645
subst 7596 7597 7593 7632 7646
subst 7595 7568 7593 7647 7644
+ 6945 960
+ 6947 5978
= 7650 1
+ 17 105
+ 5 7652
+ 106 7653
+ 106 101
+ 17 7655
+ 105 7656
= 7657 1
+ 106 7652
+ 5 7659
+ 105 7655
+ 17 7661
= 7662 25
+ 105 889
+ 106 905
= 7664 7665
spec 7507 17 7508
spec 7666 105 7667
refl 7660
law 7669
subst 7663 7659 7592 7668 7670
+ 105 25
+ 17 905
= 7672 7673
spec 7507 5 7508
spec 7674 7652 7675
subst 7658 7660 7593 7671 7676
+ 105 960
+ 106 7678
+ 101 5978
+ 105 7680
= 7681 905
= 7680 1
+ 105 17
+ 5 7684
+ 17 1422
= 7686 25
spec 6978 17 6979
refl 7685
law 7689
subst 7687 7684 7652 7688 7690
+ 101 25
= 7692 7622
spec 7437 5 7438
spec 7693 17 7694
subst 7683 7685 7653 7691 7695
refl 7679
law 7697
subst 7682 7678 7653 7696 7698
+ 6947 1
= 7700 7432
spec 7533 105 7534
spec 7701 960 7702
subst 7651 7679 7654 7699 7703
subst 7651 7654 7593 7677 7704
+ 6945 18
+ 6947 179
= 7707 7700
refl 7706
law 7709
subst 7708 18 960 5988 7710
= 7590 7389
refl 7589
law 7713
subst 7712 107 6945 6980 7714
subst 7591 7706 7649 7711 7715
subst 7591 7649 7593 7705 7716
subst 7591 7593 7568 7648 7717
= 7401 7590
+ 171 1
= 7720 7590
subst 7721 18 889 5966 7714
subst 7719 107 887 6996 7722
subst 7588 7589 7568 7718 7723
+ 1 7656
= 1 7587
+ 6900 961
+ 6902 7417
= 7728 1
+ 1 7655
+ 17 7730
+ 5 889
= 7626 7732
spec 7260 1 7261
spec 7733 7655 7734
+ 101 961
+ 17 7736
+ 100 7417
+ 106 7738
= 7739 889
= 7738 1
+ 1 1422
+ 100 105
+ 5 7743
= 7744 8
spec 6932 106 6933
refl 7742
law 7747
subst 7745 1422 7655 7746 7748
spec 7341 1 7342
spec 7436 106 7750
subst 7741 7742 7730 7749 7751
refl 7737
law 7753
subst 7740 7736 7730 7752 7754
+ 6902 1
= 7756 7336
spec 7299 101 7300
spec 7757 961 7758
subst 7729 7737 7731 7755 7759
subst 7729 7731 7725 7735 7760
+ 6900 889
+ 6902 892
= 7763 7756
refl 7762
law 7765
subst 7764 889 961 5983 7766
= 7587 7401
refl 7586
law 7769
subst 7768 887 6900 6934 7770
subst 7588 7762 7727 7767 7771
subst 7588 7727 7725 7761 7772
subst 7726 7586 7725 7773 7770
+ 6977 5978
+ 5 100
+ 7776 6945
= 7777 1
+ 1 7680
+ 100 6945
+ 5 7780
= 7781 8
= 7780 1
+ 106 7743
= 7784 889
refl 7686
law 7786
subst 7785 1422 7655 7746 7787
spec 7337 106 7343
subst 7783 7686 7656 7788 7789
refl 7779
law 7791
subst 7782 7680 7656 7790 7792
+ 7776 1
= 7794 7435
spec 23 1 1144
spec 22 101 7796
spec 7795 5978 7797
subst 7778 7779 7725 7793 7798
+ 6977 179
+ 7776 107
= 7801 7794
refl 7800
law 7803
subst 7802 179 5978 7636 7804
= 7584 7640
spec 6932 1 6933
refl 7567
law 7808
subst 7806 891 6977 7807 7809
subst 7585 7800 7775 7805 7810
subst 7585 7775 7725 7799 7811
subst 7585 7725 7586 7774 7812
subst 7585 7586 7568 7724 7813
mp 7569 7583 7814
intro 7815
intro 7816
gen 7817
gen 7818
gen 7819
gen 7820
gen 7821
gen 7822
mp 901 7566 7823
intro 7824
mp 881 1144 1144
intro 7826
intro 7827
mp 883 1144 7828
intro 7829
dne 7830
mp 631 1144 1144
intro 7832
intro 7833
mp 880 7831 7834
intro 7835
dne 7836
intro 7837
mp 886 7825 7838
intro 7839
mp 317 1144 1144
intro 7841
intro 7842
mp 883 1144 7843
intro 7844
dne 7845
intro 7846
mp 885 7840 7847
intro 7848
* 179 5
= 7850 1
* 1 18
* 5 179
= 7853 1
+ 1124 55
+ 6742 4019
= 7856 1
+ 61 55
+ 930 4019
+ 930 1
= 7859 7860
spec 57 1 1144
spec 56 5 7862
refl 7858
law 7864
subst 7861 55 50 7863 7865
+ 1 4019
= 7856 7867
spec 56 17 7862
refl 7855
law 7870
subst 7868 1124 61 7869 7871
subst 7857 7858 68 7866 7872
* 5 889
+ 6742 50
= 7874 7875
spec 65 1 1144
spec 64 17 7877
spec 7876 5 7878
subst 7854 7855 68 7873 7879
* 179 1
* 1 179
= 7881 7882
spec 57 18 1144
spec 7883 1 7884
subst 7851 7852 68 7880 7885
gen 7886
gen 7887
gen 7888
mp 72 7849 7889
intro 7890
s 1
+ 5 7892
* 17 7893
* 17 7892
+ 60 7895
= 7894 7896
imp 63 7897
all 7898
* 5 1317
* 5 0
+ 50 7901
= 7900 7902
ind 63
+ 5 0
* 17 7905
= 7906 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 7910 7911
* 17 0
= 1 7913
mul0 5
law 7915
refl 7901
law 7917
subst 7914 7901 0 7916 7918
refl 7909
law 7920
subst 7912 0 7901 7919 7921
= 1 7910
add0 50
law 7924
subst 7923 7909 50 7925 7921
subst 7908 7909 7902 7922 7926
= 7906 61
add0 1
law 7929
refl 7900
law 7931
subst 7928 1317 1 7930 7932
subst 7907 50 7902 7927 7933
mp 7903 7904 7934
+ 17 6
* 106 7936
= 7937 1
* 17 9
s 18
* 106 7940
= 7941 1
+ 59 17
* 106 18
+ 7944 106
= 7945 1
+ 62 17
+ 188 930
+ 7948 106
= 7949 1
+ 61 17
+ 60 7951
+ 930 106
+ 188 7953
+ 188 1
= 7954 7955
* 106 6
= 1 7957
mulS 17 1
law 7959
refl 7895
law 7961
subst 7958 7895 7951 7960 7962
refl 7952
law 7964
subst 7956 7951 7895 7963 7965
+ 7948 1
+ 188 7860
= 7967 7968
+ 1039 5
+ 7970 1
+ 1039 8
= 7971 7972
all 7973
spec 23 60 1144
spec 7974 61 7975
spec 7969 17 7976
subst 7950 7952 7896 7966 7977
= 7945 961
refl 7943
law 7980
subst 7979 59 62 1144 7981
subst 7946 7947 7896 7978 7982
mulS 17 8
law 7984
subst 7942 7943 7896 7983 7985
= 7937 924
addS 5 1
law 7988
refl 7894
law 7990
subst 7987 7893 9 7989 7991
subst 7938 7939 7896 7986 7992
intro 7993
gen 7994
mp 7899 7935 7995
gen 7996
gen 7997
mp 66 7891 7998
intro 7999
* 5 7892
* 7892 5
= 8001 8002
imp 56 8003
all 8004
= 1145 42
ind 56
= 7901 1
* 0 5
= 1 8009
spec 43 1 1144
refl 42
law 8012
subst 8010 42 0 8011 8013
mul0 1
law 8015
subst 8008 0 42 8014 8016
mp 8006 8007 8017
* 17 6
= 8019 1
+ 50 5
+ 60 17
= 8022 1
+ 55 5
* 6 17
= 1 8025
spec 53 1 1144
spec 52 5 8027
refl 8002
law 8029
subst 8026 8002 8024 8028 8030
+ 1 17
= 8022 8032
refl 8021
law 8034
subst 8033 50 55 1144 8035
subst 8023 8024 8002 8031 8036
mulS 5 1
law 8038
subst 8020 8021 8002 8037 8039
intro 8040
gen 8041
mp 8005 8018 8042
gen 8043
mp 58 8000 8044
intro 8045
* 6 7892
+ 8001 7892
= 8047 8048
imp 52 8049
all 8050
* 7892 0
+ 1145 0
= 8052 8053
ind 52
* 6 0
= 8056 1
+ 7901 0
= 1 8058
add0 1145
law 8060
refl 8053
law 8062
subst 8059 8053 1145 8061 8063
= 1 7901
refl 1145
law 8066
subst 8065 1145 0 8016 8067
subst 297 1145 8053 8064 8068
mul0 7892
law 8070
subst 8057 0 8053 8069 8071
mp 8054 8055 8072
* 133 6
= 8074 1
+ 49 6
* 133 5
+ 8077 133
= 8078 1
+ 51 6
+ 60 5
+ 8081 133
= 8082 1
+ 51 5
s 8084
+ 8081 17
s 8086
= 8087 1
+ 8021 1
s 8089
+ 8022 5
s 8091
= 8092 1
+ 8021 7892
+ 8022 6
+ 1 6
= 8095 8096
= 1 8019
refl 8001
law 8099
subst 8098 8001 8021 8039 8100
refl 8094
law 8102
subst 8097 8021 8001 8101 8103
= 1 8095
addS 8021 1
law 8106
subst 8105 8094 8090 8107 8103
subst 8093 8094 8048 8104 8108
= 8087 7892
+ 8081 1
+ 7911 5
= 8111 8112
+ 188 5
+ 8114 1
+ 7955 5
= 8115 8116
all 8117
spec 29 50 1144
spec 8118 1 8119
spec 8113 5 8120
refl 8085
law 8122
subst 8110 8084 8089 8121 8123
subst 8088 8090 8048 8109 8124
addS 51 5
law 8126
subst 8083 8085 8048 8125 8127
+ 1 133
= 8078 8129
refl 8076
law 8131
subst 8130 49 51 1144 8132
subst 8079 8080 8048 8128 8133
mulS 6 1
law 8135
subst 8075 8076 8048 8134 8136
intro 8137
gen 8138
mp 8051 8073 8139
gen 8140
mp 54 8046 8141
intro 8142
* 45 7892
= 8144 7892
imp 47 8145
all 8146
ind 47
mp 1215 8148 1217
* 45 6
= 8150 1
+ 46 45
+ 84 45
= 8153 1
+ 46 0
s 8155
+ 84 0
s 8157
= 8158 1
s 46
= 85 7892
refl 8160
law 8162
subst 8161 46 1 1144 8163
= 8158 7892
add0 46
law 8166
refl 8156
law 8168
subst 8165 8155 46 8167 8169
subst 8159 8160 7892 8164 8170
addS 46 0
law 8172
subst 8154 8156 7892 8171 8173
mulS 45 1
law 8175
subst 8151 8152 7892 8174 8176
intro 8177
gen 8178
mp 8147 8149 8179
mp 48 8143 8180
intro 8181
* 0 7892
= 8183 0
imp 43 8184
all 8185
ind 43
mp 1168 8187 1220
* 0 6
= 8189 1
+ 42 0
+ 8009 0
= 8192 1
add0 42
law 8194
subst 8193 42 0 1144 8195
mulS 0 1
law 8197
subst 8190 8191 0 8196 8198
intro 8199
gen 8200
mp 8186 8188 8201
mp 44 8182 8202
intro 8203
+ 17 7892
= 8205 7893
imp 8206 37
imp 38 8207
all 8208
= 7905 1317
= 5 1
imp 8210 8211
ind 38
= 17 1
+ 17 0
= 8215 1
subst 8216 1317 1 7930 1144
= 1 8215
add0 5
law 8219
refl 7905
law 8221
subst 8218 7905 5 8220 8222
subst 8214 7905 1 8217 8223
intro 8224
mp 8212 8213 8225
s 25
= 8227 9
inj 25 8
law 8229
s 7624
= 8231 1
+ 106 6
= 8233 1
subst 8234 7893 9 7989 1144
= 1 8233
addS 17 1
law 8237
refl 8205
law 8239
subst 8236 8205 8227 8238 8240
subst 8232 8205 9 8235 8241
mp 8228 8230 8242
mp 36 1144 8243
intro 8244
intro 8245
gen 8246
mp 8209 8226 8247
gen 8248
gen 8249
mp 41 8204 8250
intro 8251
+ 106 18
= 8253 1
+ 179 5
= 8255 1
+ 960 1
+ 5978 1
= 8258 7255
spec 7628 17 7629
spec 8259 1 8260
= 8255 13
refl 19
law 8263
subst 8262 18 960 5988 8264
subst 8256 8257 31 8261 8265
= 1 8255
+ 179 1
= 8268 7254
spec 7299 5 7300
spec 8269 1 8270
subst 8267 19 20 8271 8264
subst 8254 19 31 8266 8272
gen 8273
gen 8274
gen 8275
mp 35 8252 8276
intro 8277
+ 17 13
+ 7624 17
= 1 8280
spec 7299 1 7300
spec 7627 5 8282
refl 26
law 8284
subst 8281 26 8279 8283 8285
= 8253 889
= 25 8032
spec 15 5 1144
spec 8288 1 8289
refl 20
law 8291
subst 8287 8 13 8290 8292
subst 8254 8279 26 8286 8293
subst 8256 20 26 8294 8271
gen 8295
gen 8296
gen 8297
mp 30 8278 8298
intro 8299
+ 18 7892
+ 17 7893
= 8301 8302
imp 21 8303
all 8304
+ 8 0
+ 5 1317
= 8306 8307
ind 21
+ 18 0
= 8310 1
= 18 25
= 1 7905
refl 1317
law 8314
subst 8313 1317 1 7930 8315
refl 8
law 8317
subst 8312 1 1317 8316 8318
add0 8
law 8320
subst 8311 8 8307 8319 8321
mp 8308 8309 8322
+ 179 6
= 8324 1
s 19
s 8255
= 8327 1
s 20
s 8253
= 8330 1
+ 17 9
+ 106 7940
= 8333 889
= 1 7936
refl 7893
law 8336
subst 8335 7893 9 7989 8337
refl 8332
law 8339
subst 8334 9 7893 8338 8340
= 1 8333
addS 17 8
law 8343
subst 8342 8332 8329 8344 8340
subst 8331 8332 8302 8341 8345
= 8327 7892
refl 8326
law 8348
subst 8347 19 20 1144 8349
subst 8328 8329 8302 8346 8350
addS 18 1
law 8352
subst 8325 8326 8302 8351 8353
intro 8354
gen 8355
mp 8305 8323 8356
gen 8357
gen 8358
mp 24 8300 8359
intro 8360
+ 7892 5
= 7893 8362
imp 14 8363
all 8364
= 1317 2
ind 14
= 7905 1
+ 0 5
= 1 8369
spec 3 1 1144
refl 2
law 8372
subst 8370 2 1 8371 8373
subst 8368 1 2 8374 7930
mp 8366 8367 8375
= 7936 1
= 7940 1
s 13
+ 6 17
= 1 8380
spec 11 1 1144
spec 10 5 8382
refl 8362
law 8384
subst 8381 8362 8379 8383 8385
= 7940 7892
refl 9
law 8388
subst 8387 8 13 1144 8389
subst 8378 8379 8362 8386 8390
subst 8377 9 8362 8391 7989
intro 8392
gen 8393
mp 8365 8376 8394
gen 8395
mp 16 8361 8396
intro 8397
+ 6 7892
s 7893
= 8399 8400
imp 10 8401
all 8402
+ 7892 0
s 1317
= 8404 8405
ind 10
+ 6 0
= 8408 1
= 6 7892
refl 7892
law 8411
subst 8410 1 1317 8316 8412
add0 7892
law 8414
subst 8409 7892 8405 8413 8415
mp 8406 8407 8416
+ 133 6
= 8418 1
s 7
+ 133 5
s 8421
= 8422 1
s 9
s 7940
= 8425 7892
refl 8424
law 8427
subst 8426 9 7893 8338 8428
= 8422 7892
refl 8420
law 8431
subst 8430 7 9 1144 8432
subst 8423 8424 8400 8429 8433
addS 6 1
law 8435
subst 8419 8420 8400 8434 8436
intro 8437
gen 8438
mp 8403 8417 8439
gen 8440
mp 12 8398 8441
intro 8442
+ 0 7892
= 8444 7892
imp 3 8445
all 8446
= 76 0
ind 3
mp 8448 8449 1235
+ 0 6
= 8451 1
s 2
s 8369
= 8454 7892
refl 8453
law 8456
subst 8455 2 1 1144 8457
addS 0 1
law 8459
subst 8452 8453 7892 8458 8460
intro 8461
gen 8462
mp 8447 8450 8463
mp 4 8443 8464"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((((((((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9))))) * (((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9)))))) + ((((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9))))) * (((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9))))))) + ((n1 * (((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + ((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))) + (n0 * (((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + ((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))))) + 0) = (((((((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9))))) * (((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9)))))) + ((((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9))))) * (((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9))))))) + ((n0 * (((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + ((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))) + (n1 * (((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + ((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))))) + (Nat.succ 0)))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = 0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, ((((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) → ((((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) → (((((n19 * n20) = 0) → ((((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) → (((((n21 * n22) = 0) → ((((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((Nat.succ 0) = n6) → ((((0 = n7) → ((((0 = n8) → ((0 = n9) → False)) → False) → False)) → False) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ n6)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 * n8) = 0) → ((((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) → (((((n9 * n10) = 0) → ((((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 = n11) → ((((n8 = n12) → ((((n9 = n13) → ((n10 = n14) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) = 0) → (((((n9 * n10) = 0) → ((((((n7 * n7) + (n8 * n8)) + ((n1 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (n1 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0))) → False)) → False) → False)) → False))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((((((((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9))))) * (((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9)))))) + ((((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9))))) * (((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9))))))) + ((n1 * (((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + ((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))) + (n0 * (((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + ((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))))) + 0) = (((((((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9))))) * (((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9)))))) + ((((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9))))) * (((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9))))))) + ((n0 * (((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + ((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))) + (n1 * (((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + ((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))))) + (Nat.succ 0)))))))))))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n12 : Nat, (((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = 0)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) ∧ ((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) ∧ (((n19 * n20) = 0) ∧ ((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) ∧ (((n21 * n22) = 0) ∧ (((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21))))))))))))))))))))))))) → (((Nat.succ 0) = n6) ∧ ((0 = n7) ∧ ((0 = n8) ∧ (0 = n9))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ n6))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) ∧ (((n7 * n8) = 0) ∧ ((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) ∧ (((n9 * n10) = 0) ∧ (((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)))))))))))))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)))))))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((n7 = n11) ∧ ((n8 = n12) ∧ ((n9 = n13) ∧ (n10 = n14))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → (((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (((n7 * n8) = 0) ∧ (((n9 * n10) = 0) ∧ (((((n7 * n7) + (n8 * n8)) + ((n1 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (n1 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0))))))))))))))))))))))) :=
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
