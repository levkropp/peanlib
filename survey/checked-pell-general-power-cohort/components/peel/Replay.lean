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
+ 1 0
* 2 2
+ 3 1
+ 0 0
* 5 5
+ 6 0
+ 4 7
* 8 8
+ 9 4
s 10
v n0
+ 11 12
v n1
* 1 14
s 15
= 13 16
bot
imp 17 18
all 19
imp 20 18
v n2
* 12 16
+ 23 10
= 22 24
imp 25 18
all 26
imp 27 18
imp 28 18
imp 21 29
imp 30 18
v n6
v n5
+ 32 33
* 34 34
+ 35 32
v n4
v n3
+ 37 38
* 39 39
+ 40 37
+ 36 41
* 42 42
+ 43 36
s 44
+ 45 12
v n7
s 47
s 48
* 49 14
s 50
= 46 51
imp 52 18
all 53
imp 54 18
* 12 51
+ 56 44
= 22 57
imp 58 18
all 59
imp 60 18
imp 61 18
imp 55 62
imp 63 18
s 38
+ 65 12
v n10
s 67
= 66 68
imp 69 18
all 70
imp 71 18
s 22
+ 73 12
* 65 37
s 75
= 74 76
imp 77 18
all 78
imp 79 18
* 12 76
+ 81 22
= 33 82
imp 83 18
all 84
imp 85 18
imp 86 18
imp 80 87
imp 88 18
s 14
+ 90 12
s 65
* 92 37
s 93
= 91 94
imp 95 18
all 96
imp 97 18
* 12 94
+ 99 14
= 33 100
imp 101 18
all 102
imp 103 18
imp 104 18
imp 98 105
imp 106 18
v n9
+ 47 32
* 109 109
+ 110 47
+ 33 37
* 112 112
+ 113 33
+ 111 114
* 115 115
+ 116 111
= 108 117
v n8
+ 38 22
* 120 120
+ 121 38
+ 14 12
* 123 123
+ 124 14
+ 122 125
* 126 126
+ 127 122
= 119 128
* 38 22
= 130 0
v n21
* 47 132
v n20
* 32 134
+ 133 135
v n23
v n19
* 33 138
v n18
* 37 140
+ 139 141
* 137 142
v n22
* 37 138
* 33 140
+ 145 146
* 144 147
+ 143 148
+ 136 149
+ 150 22
* 32 132
* 47 134
+ 152 153
* 144 142
* 137 147
+ 155 156
+ 154 157
+ 158 38
= 151 159
* 14 12
= 161 0
* 47 138
* 32 140
+ 163 164
* 33 132
* 37 134
+ 166 167
+ 165 168
+ 169 12
* 32 138
* 47 140
+ 171 172
* 37 132
* 33 134
+ 174 175
+ 173 176
+ 177 14
= 170 178
imp 179 18
imp 162 180
imp 181 18
imp 182 18
imp 160 183
imp 184 18
imp 185 18
imp 131 186
imp 187 18
imp 188 18
imp 129 189
imp 190 18
imp 191 18
imp 118 192
imp 193 18
imp 194 18
all 195
imp 196 18
imp 197 18
all 198
imp 199 18
imp 200 18
all 201
imp 202 18
imp 203 18
all 204
imp 205 18
imp 206 18
all 207
imp 208 18
imp 209 18
all 210
imp 211 18
imp 212 18
all 213
imp 214 18
imp 215 18
all 216
imp 217 18
imp 107 218
imp 89 219
imp 72 220
all 221
all 222
all 223
imp 224 18
imp 64 225
imp 226 18
imp 227 18
imp 31 228
imp 229 18
imp 230 18
all 231
imp 232 18
imp 233 18
all 234
imp 235 18
v n11
s 237
* 238 14
s 239
= 46 240
imp 241 18
all 242
imp 243 18
* 12 240
+ 245 44
= 22 246
imp 247 18
all 248
imp 249 18
imp 250 18
imp 244 251
imp 252 18
v n14
= 66 254
imp 255 18
all 256
imp 257 18
v n25
* 47 259
v n24
* 32 261
+ 260 262
v n27
* 33 137
* 37 144
+ 265 266
* 264 267
v n26
* 37 137
* 33 144
+ 270 271
* 269 272
+ 268 273
+ 263 274
+ 275 22
* 32 259
* 47 261
+ 277 278
* 269 267
* 264 272
+ 280 281
+ 279 282
+ 283 38
= 276 284
* 47 137
* 32 144
+ 286 287
* 33 259
* 37 261
+ 289 290
+ 288 291
+ 292 12
* 32 137
* 47 144
+ 294 295
* 37 259
* 33 261
+ 297 298
+ 296 299
+ 300 14
= 293 301
imp 302 18
imp 162 303
imp 304 18
imp 305 18
imp 285 306
imp 307 18
imp 308 18
imp 131 309
imp 310 18
imp 311 18
imp 129 312
imp 313 18
imp 314 18
imp 118 315
imp 316 18
imp 317 18
all 318
imp 319 18
imp 320 18
all 321
imp 322 18
imp 323 18
all 324
imp 325 18
imp 326 18
all 327
imp 328 18
imp 329 18
all 330
imp 331 18
imp 332 18
all 333
imp 334 18
imp 335 18
all 336
imp 337 18
imp 338 18
all 339
imp 340 18
imp 107 341
imp 89 342
imp 258 343
all 344
all 345
all 346
imp 347 18
imp 253 348
imp 349 18
imp 350 18
imp 31 351
imp 352 18
imp 353 18
all 354
imp 355 18
imp 356 18
all 357
imp 358 18
* 47 32
= 360 0
v n12
* 38 362
* 22 237
+ 363 364
* 14 67
* 12 108
+ 366 367
* 254 368
v n13
* 12 67
* 14 108
+ 371 372
* 370 373
+ 369 374
+ 365 375
+ 376 32
* 22 362
* 38 237
+ 378 379
* 370 368
* 254 373
+ 381 382
+ 380 383
+ 384 47
= 377 385
* 33 37
= 387 0
* 38 67
* 22 108
+ 389 390
* 14 362
* 12 237
+ 392 393
+ 391 394
+ 395 37
* 22 67
* 38 108
+ 397 398
* 12 362
* 14 237
+ 400 401
+ 399 402
+ 403 33
= 396 404
imp 405 18
imp 388 406
imp 407 18
imp 408 18
imp 386 409
imp 410 18
imp 411 18
imp 361 412
imp 413 18
imp 414 18
imp 359 415
imp 416 18
imp 417 18
all 418
imp 419 18
imp 420 18
all 421
imp 422 18
imp 423 18
all 424
imp 425 18
imp 426 18
all 427
imp 428 18
imp 236 429
all 430
all 431
all 432
all 433
all 434
all 435
all 436
all 437
all 438
all 439
all 440"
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
= 25 18
imp 99 89
all 100
imp 101 89
all 102
all 103
= 8 6
imp 105 89
all 106
imp 107 89
all 108
= 5 1
= 25 5
imp 111 89
all 112
imp 113 89
imp 110 114
all 115
all 116
v n3
+ 118 1
= 119 17
imp 120 89
all 121
imp 122 89
= 119 5
imp 124 89
all 125
imp 126 89
imp 114 127
imp 123 128
all 129
all 130
all 131
v n4
+ 133 1
= 134 118
imp 135 89
all 136
imp 137 89
+ 133 17
+ 139 1
+ 118 5
= 140 141
imp 142 89
all 143
imp 144 89
imp 114 145
imp 138 146
all 147
all 148
all 149
all 150
* 133 17
+ 152 1
* 118 5
= 153 154
imp 155 89
all 156
imp 157 89
imp 114 158
imp 138 159
all 160
all 161
all 162
all 163
s 17
+ 165 1
= 166 6
imp 167 89
all 168
imp 169 89
imp 114 170
all 171
all 172
= 7 5
imp 174 89
all 175
imp 176 89
imp 177 89
all 178
= 166 5
imp 180 89
all 181
imp 182 89
imp 110 89
imp 183 184
all 185
all 186
= 1 0
imp 188 89
s 1
= 5 190
imp 191 89
all 192
imp 193 89
imp 189 194
all 195
imp 114 89
= 8 17
imp 198 89
all 199
imp 200 89
imp 197 201
all 202
all 203
imp 184 183
imp 114 205
all 206
all 207
+ 133 118
s 209
+ 210 1
= 211 18
imp 212 89
all 213
imp 214 89
* 209 209
+ 216 133
s 217
+ 218 1
* 18 18
+ 220 17
= 219 221
imp 222 89
all 223
imp 224 89
imp 215 225
all 226
all 227
all 228
all 229
+ 118 17
* 231 231
+ 232 118
* 8 8
+ 234 5
= 233 235
= 231 8
imp 236 237
all 238
all 239
all 240
all 241
= 118 5
= 17 1
imp 244 89
imp 243 245
imp 246 89
imp 236 247
all 248
all 249
all 250
all 251
+ 51 1
= 253 6
imp 254 89
all 255
imp 256 89
all 257
s 118
= 7 259
imp 260 89
all 261
imp 262 89
* 259 1
+ 264 5
= 265 17
imp 266 89
all 267
imp 268 89
imp 269 89
imp 263 270
imp 271 89
imp 272 89
all 273
imp 274 89
all 275
all 276
* 165 118
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 279 1
+ 284 5
= 285 133
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 1 279
+ 293 5
= 133 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
imp 301 89
all 307
imp 308 89
all 309
all 310
all 311
v n5
s 313
+ 314 1
* 51 5
s 316
= 315 317
imp 318 89
all 319
imp 320 89
* 1 317
+ 322 313
= 17 323
imp 324 89
all 325
imp 326 89
imp 327 89
imp 321 328
imp 329 89
s 133
+ 331 1
s 259
* 333 5
s 334
= 332 335
imp 336 89
all 337
imp 338 89
* 1 335
+ 340 133
= 17 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 339 346
imp 347 89
+ 259 1
v n6
s 350
= 349 351
imp 352 89
all 353
imp 354 89
* 259 133
s 356
= 166 357
imp 358 89
all 359
imp 360 89
* 1 357
+ 362 17
= 313 363
imp 364 89
all 365
imp 366 89
imp 367 89
imp 361 368
imp 369 89
* 333 133
s 371
= 7 372
imp 373 89
all 374
imp 375 89
* 1 372
+ 377 5
= 313 378
imp 379 89
all 380
imp 381 89
imp 382 89
imp 376 383
imp 384 89
v n9
v n7
+ 387 350
* 388 388
+ 389 387
+ 313 133
* 391 391
+ 392 313
+ 390 393
* 394 394
+ 395 390
= 386 396
v n8
+ 233 235
* 399 399
+ 400 233
= 398 401
* 118 17
= 403 0
v n19
* 387 405
v n18
* 350 407
+ 406 408
v n21
v n17
* 313 411
v n16
* 133 413
+ 412 414
* 410 415
v n20
* 133 411
* 313 413
+ 418 419
* 417 420
+ 416 421
+ 409 422
+ 423 17
* 350 405
* 387 407
+ 425 426
* 417 415
* 410 420
+ 428 429
+ 427 430
+ 431 118
= 424 432
= 59 0
* 387 411
* 350 413
+ 435 436
* 313 405
* 133 407
+ 438 439
+ 437 440
+ 441 1
* 350 411
* 387 413
+ 443 444
* 133 405
* 313 407
+ 446 447
+ 445 448
+ 449 5
= 442 450
imp 451 89
imp 434 452
imp 453 89
imp 454 89
imp 433 455
imp 456 89
imp 457 89
imp 404 458
imp 459 89
imp 460 89
imp 402 461
imp 462 89
imp 463 89
imp 397 464
imp 465 89
imp 466 89
all 467
imp 468 89
imp 469 89
all 470
imp 471 89
imp 472 89
all 473
imp 474 89
imp 475 89
all 476
imp 477 89
imp 478 89
all 479
imp 480 89
imp 481 89
all 482
imp 483 89
imp 484 89
all 485
imp 486 89
imp 487 89
all 488
imp 489 89
imp 385 490
imp 370 491
imp 355 492
all 493
all 494
all 495
imp 496 89
imp 348 497
imp 498 89
imp 499 89
imp 330 500
imp 501 89
imp 502 89
all 503
imp 504 89
imp 505 89
all 506
imp 507 89
+ 351 1
= 509 317
imp 510 89
all 511
imp 512 89
+ 322 350
= 17 514
imp 515 89
all 516
imp 517 89
imp 518 89
imp 513 519
imp 520 89
* 331 5
s 522
= 349 523
imp 524 89
all 525
imp 526 89
* 1 523
+ 528 118
= 17 529
imp 530 89
all 531
imp 532 89
imp 533 89
imp 527 534
imp 535 89
= 349 387
imp 537 89
all 538
imp 539 89
* 387 417
+ 541 425
v n22
+ 447 418
* 543 544
+ 439 412
* 410 546
+ 545 547
+ 542 548
+ 549 17
* 350 417
+ 551 406
* 410 544
* 543 546
+ 553 554
+ 552 555
+ 556 118
= 550 557
+ 426 443
* 313 417
+ 560 446
+ 559 561
+ 562 1
+ 408 435
* 133 417
+ 565 438
+ 564 566
+ 567 5
= 563 568
imp 569 89
imp 434 570
imp 571 89
imp 572 89
imp 558 573
imp 574 89
imp 575 89
imp 404 576
imp 577 89
imp 578 89
imp 402 579
imp 580 89
imp 581 89
imp 397 582
imp 583 89
imp 584 89
all 585
imp 586 89
imp 587 89
all 588
imp 589 89
imp 590 89
all 591
imp 592 89
imp 593 89
all 594
imp 595 89
imp 596 89
all 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 602 89
all 603
imp 604 89
imp 605 89
all 606
imp 607 89
imp 385 608
imp 370 609
imp 540 610
all 611
all 612
all 613
imp 614 89
imp 536 615
imp 616 89
imp 617 89
imp 521 618
imp 619 89
imp 620 89
all 621
imp 622 89
imp 623 89
all 624
imp 625 89
= 398 396
v n10
= 628 401
v n15
* 387 630
v n14
* 350 632
+ 631 633
v n13
* 313 635
v n12
* 133 637
+ 636 638
* 411 639
* 133 635
* 313 637
+ 641 642
* 413 643
+ 640 644
+ 634 645
+ 646 17
* 350 630
* 387 632
+ 648 649
* 413 639
* 411 643
+ 651 652
+ 650 653
+ 654 118
= 647 655
* 387 635
* 350 637
+ 657 658
* 313 630
* 133 632
+ 660 661
+ 659 662
+ 663 1
* 350 635
* 387 637
+ 665 666
* 133 630
* 313 632
+ 668 669
+ 667 670
+ 671 5
= 664 672
imp 673 89
imp 434 674
imp 675 89
imp 676 89
imp 656 677
imp 678 89
imp 679 89
imp 404 680
imp 681 89
imp 682 89
imp 629 683
imp 684 89
imp 685 89
imp 627 686
imp 687 89
imp 688 89
all 689
imp 690 89
imp 691 89
all 692
imp 693 89
imp 694 89
all 695
imp 696 89
imp 697 89
all 698
imp 699 89
imp 700 89
all 701
imp 702 89
imp 703 89
all 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
imp 712 89
imp 626 713
imp 714 89
imp 715 89
all 716
imp 717 89
imp 508 718
all 719
all 720
all 721
all 722
all 723
all 724
all 725
all 726
all 727
+ 51 0
* 729 729
+ 730 51
+ 0 0
* 732 732
+ 733 0
+ 731 734
* 735 735
+ 736 731
s 737
+ 738 1
= 739 317
imp 740 89
all 741
imp 742 89
+ 322 737
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 743 749
imp 750 89
s 398
* 752 5
s 753
= 349 754
imp 755 89
all 756
imp 757 89
* 1 754
+ 759 118
= 17 760
imp 761 89
all 762
imp 763 89
imp 764 89
imp 758 765
imp 766 89
v n11
= 349 768
imp 769 89
all 770
imp 771 89
* 387 543
* 350 410
+ 773 774
v n24
* 776 561
v n23
* 778 566
+ 777 779
+ 775 780
+ 781 17
* 350 543
* 387 410
+ 783 784
* 778 561
* 776 566
+ 786 787
+ 785 788
+ 789 118
= 782 790
* 313 543
* 133 410
+ 792 793
+ 542 794
+ 795 1
* 133 543
* 313 410
+ 797 798
+ 552 799
+ 800 5
= 796 801
imp 802 89
imp 434 803
imp 804 89
imp 805 89
imp 791 806
imp 807 89
imp 808 89
imp 404 809
imp 810 89
imp 811 89
imp 402 812
imp 813 89
imp 814 89
imp 397 815
imp 816 89
imp 817 89
all 818
imp 819 89
imp 820 89
all 821
imp 822 89
imp 823 89
all 824
imp 825 89
imp 826 89
all 827
imp 828 89
imp 829 89
all 830
imp 831 89
imp 832 89
all 833
imp 834 89
imp 835 89
all 836
imp 837 89
imp 838 89
all 839
imp 840 89
imp 385 841
imp 370 842
imp 772 843
all 844
all 845
all 846
imp 847 89
imp 767 848
imp 849 89
imp 850 89
imp 751 851
imp 852 89
imp 853 89
all 854
imp 855 89
imp 856 89
all 857
imp 858 89
+ 637 768
* 860 860
+ 861 637
+ 628 386
* 863 863
+ 864 628
+ 862 865
* 866 866
+ 867 862
= 868 401
* 405 662
* 407 670
+ 870 871
+ 437 872
+ 873 17
* 407 662
* 405 670
+ 875 876
+ 445 877
+ 878 118
= 874 879
+ 634 415
+ 881 1
+ 650 420
+ 883 5
= 882 884
imp 885 89
imp 434 886
imp 887 89
imp 888 89
imp 880 889
imp 890 89
imp 891 89
imp 404 892
imp 893 89
imp 894 89
imp 869 895
imp 896 89
imp 897 89
imp 627 898
imp 899 89
imp 900 89
all 901
imp 902 89
imp 903 89
all 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 909 89
all 910
imp 911 89
imp 912 89
all 913
imp 914 89
imp 915 89
all 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 924 89
imp 859 925
imp 926 89
imp 927 89
all 928
+ 350 313
* 930 930
+ 931 350
+ 932 217
* 933 933
+ 934 932
s 935
+ 936 1
s 387
s 938
* 939 5
s 940
= 937 941
imp 942 89
all 943
imp 944 89
* 1 941
+ 946 935
= 17 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 945 952
imp 953 89
s 628
= 349 955
imp 956 89
all 957
imp 958 89
+ 784 551
* 778 440
* 543 448
+ 961 962
+ 960 963
+ 964 17
+ 774 541
* 543 440
* 778 448
+ 967 968
+ 966 969
+ 970 118
= 965 971
+ 798 565
+ 409 973
+ 974 1
+ 793 560
+ 427 976
+ 977 5
= 975 978
imp 979 89
imp 434 980
imp 981 89
imp 982 89
imp 972 983
imp 984 89
imp 985 89
imp 404 986
imp 987 89
imp 988 89
imp 402 989
imp 990 89
imp 991 89
imp 397 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 997 89
all 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
imp 385 1018
imp 370 1019
imp 959 1020
all 1021
all 1022
all 1023
imp 1024 89
imp 954 1025
imp 1026 89
imp 1027 89
imp 751 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
s 396
+ 1037 1
= 1038 335
imp 1039 89
all 1040
imp 1041 89
+ 340 396
= 17 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1042 1048
imp 1049 89
imp 355 843
all 1051
all 1052
all 1053
imp 1054 89
imp 1050 1055
imp 1056 89
imp 1057 89
imp 751 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
* 387 778
+ 1067 783
v n25
* 1069 973
* 776 976
+ 1070 1071
+ 1068 1072
+ 1073 17
* 350 778
+ 1075 773
* 776 973
* 1069 976
+ 1077 1078
+ 1076 1079
+ 1080 118
= 1074 1081
* 313 778
+ 1083 797
+ 960 1084
+ 1085 1
* 133 778
+ 1087 792
+ 966 1088
+ 1089 5
= 1086 1090
imp 1091 89
imp 434 1092
imp 1093 89
imp 1094 89
imp 1082 1095
imp 1096 89
imp 1097 89
imp 404 1098
imp 1099 89
imp 1100 89
imp 402 1101
imp 1102 89
imp 1103 89
imp 397 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
imp 385 1130
imp 370 1131
imp 540 1132
all 1133
all 1134
all 1135
imp 1136 89
imp 536 1137
imp 1138 89
imp 1139 89
imp 751 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
+ 635 637
* 1149 1149
+ 1150 635
+ 768 628
* 1152 1152
+ 1153 768
+ 1151 1154
* 1155 1155
+ 1156 1151
= 1157 401
+ 419 668
* 417 1159
+ 414 660
* 405 1161
+ 1160 1162
+ 559 1163
+ 1164 17
* 405 1159
* 417 1161
+ 1166 1167
+ 564 1168
+ 1169 118
= 1165 1170
+ 444 648
+ 1172 544
+ 1173 1
+ 436 631
+ 1175 546
+ 1176 5
= 1174 1177
imp 1178 89
imp 434 1179
imp 1180 89
imp 1181 89
imp 1171 1182
imp 1183 89
imp 1184 89
imp 404 1185
imp 1186 89
imp 1187 89
imp 1158 1188
imp 1189 89
imp 1190 89
imp 627 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1148 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1066 1223
imp 355 1132
all 1225
all 1226
all 1227
imp 1228 89
imp 348 1229
imp 1230 89
imp 1231 89
imp 751 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
* 387 776
+ 1241 1075
v n26
* 1243 794
* 1069 799
+ 1244 1245
+ 1242 1246
+ 1247 17
* 350 776
+ 1249 1067
* 1069 794
* 1243 799
+ 1251 1252
+ 1250 1253
+ 1254 118
= 1248 1255
* 313 776
+ 1257 1087
+ 775 1258
+ 1259 1
* 133 776
+ 1261 1083
+ 785 1262
+ 1263 5
= 1260 1264
imp 1265 89
imp 434 1266
imp 1267 89
imp 1268 89
imp 1256 1269
imp 1270 89
imp 1271 89
imp 404 1272
imp 1273 89
imp 1274 89
imp 402 1275
imp 1276 89
imp 1277 89
imp 397 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 385 1304
imp 370 1305
imp 540 1306
all 1307
all 1308
all 1309
imp 1310 89
imp 536 1311
imp 1312 89
imp 1313 89
imp 751 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 629 461
imp 1323 89
imp 1324 89
imp 627 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
imp 1322 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1240 1357
all 1358
imp 355 1306
all 1360
all 1361
all 1362
imp 1363 89
imp 348 1364
imp 1365 89
imp 1366 89
imp 330 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
* 387 1069
+ 1376 1249
v n27
* 1378 1084
* 1243 1088
+ 1379 1380
+ 1377 1381
+ 1382 17
* 350 1069
+ 1384 1241
* 1243 1084
* 1378 1088
+ 1386 1387
+ 1385 1388
+ 1389 118
= 1383 1390
* 313 1069
+ 1392 1261
+ 1068 1393
+ 1394 1
* 133 1069
+ 1396 1257
+ 1076 1397
+ 1398 5
= 1395 1399
imp 1400 89
imp 434 1401
imp 1402 89
imp 1403 89
imp 1391 1404
imp 1405 89
imp 1406 89
imp 404 1407
imp 1408 89
imp 1409 89
imp 402 1410
imp 1411 89
imp 1412 89
imp 397 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 385 1439
imp 370 1440
imp 540 1441
all 1442
all 1443
all 1444
imp 1445 89
imp 536 1446
imp 1447 89
imp 1448 89
imp 521 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 629 579
imp 1458 89
imp 1459 89
imp 627 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
imp 1457 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1375 1492
all 1493
all 1494
+ 1083 414
* 1378 1496
+ 1087 419
* 1243 1498
+ 1497 1499
+ 1377 1500
+ 1501 17
* 1243 1496
* 1378 1498
+ 1503 1504
+ 1385 1505
+ 1506 118
= 1502 1507
+ 1067 436
+ 1509 1393
+ 1510 1
+ 1075 444
+ 1512 1397
+ 1513 5
= 1511 1514
imp 1515 89
imp 434 1516
imp 1517 89
imp 1518 89
imp 1508 1519
imp 1520 89
imp 1521 89
imp 404 1522
imp 1523 89
imp 1524 89
imp 402 1525
imp 1526 89
imp 1527 89
imp 397 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 385 1554
imp 370 1555
imp 355 1556
all 1557
all 1558
all 1559
imp 1560 89
imp 348 1561
imp 1562 89
imp 1563 89
imp 330 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
* 387 1243
+ 1573 1384
v n28
+ 1257 418
* 1575 1576
+ 1261 412
* 1378 1578
+ 1577 1579
+ 1574 1580
+ 1581 17
* 350 1243
+ 1583 1376
* 1378 1576
* 1575 1578
+ 1585 1586
+ 1584 1587
+ 1588 118
= 1582 1589
+ 1241 443
* 313 1243
+ 1592 1396
+ 1591 1593
+ 1594 1
+ 1249 435
* 133 1243
+ 1597 1392
+ 1596 1598
+ 1599 5
= 1595 1600
imp 1601 89
imp 434 1602
imp 1603 89
imp 1604 89
imp 1590 1605
imp 1606 89
imp 1607 89
imp 404 1608
imp 1609 89
imp 1610 89
imp 402 1611
imp 1612 89
imp 1613 89
imp 397 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 385 1640
imp 370 1641
imp 540 1642
all 1643
all 1644
all 1645
imp 1646 89
imp 536 1647
imp 1648 89
imp 1649 89
imp 521 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
+ 438 638
* 778 1659
+ 446 642
* 543 1661
+ 1660 1662
+ 960 1663
+ 1664 17
* 543 1659
* 778 1661
+ 1666 1667
+ 966 1668
+ 1669 118
= 1665 1670
+ 406 658
+ 1672 973
+ 1673 1
+ 425 666
+ 1675 976
+ 1676 5
= 1674 1677
imp 1678 89
imp 434 1679
imp 1680 89
imp 1681 89
imp 1671 1682
imp 1683 89
imp 1684 89
imp 404 1685
imp 1686 89
imp 1687 89
imp 629 1688
imp 1689 89
imp 1690 89
imp 627 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
imp 1658 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1572 1723
all 1724
all 1725
all 1726
* 1575 415
* 1378 420
+ 1728 1729
+ 1574 1730
+ 1731 17
* 1378 415
* 1575 420
+ 1733 1734
+ 1584 1735
+ 1736 118
= 1732 1737
+ 437 1593
+ 1739 1
+ 445 1598
+ 1741 5
= 1740 1742
imp 1743 89
imp 434 1744
imp 1745 89
imp 1746 89
imp 1738 1747
imp 1748 89
imp 1749 89
imp 404 1750
imp 1751 89
imp 1752 89
imp 402 1753
imp 1754 89
imp 1755 89
imp 397 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 385 1782
imp 370 1783
imp 355 1784
all 1785
all 1786
all 1787
imp 1788 89
imp 348 1789
imp 1790 89
imp 1791 89
imp 330 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
* 387 1378
+ 1801 1583
v n29
* 1803 544
* 1575 546
+ 1804 1805
+ 1802 1806
+ 1807 17
* 350 1378
+ 1809 1573
* 1575 544
* 1803 546
+ 1811 1812
+ 1810 1813
+ 1814 118
= 1808 1815
* 313 1378
+ 1817 1597
+ 559 1818
+ 1819 1
* 133 1378
+ 1821 1592
+ 564 1822
+ 1823 5
= 1820 1824
imp 1825 89
imp 434 1826
imp 1827 89
imp 1828 89
imp 1816 1829
imp 1830 89
imp 1831 89
imp 404 1832
imp 1833 89
imp 1834 89
imp 402 1835
imp 1836 89
imp 1837 89
imp 397 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 385 1864
imp 370 1865
imp 540 1866
all 1867
all 1868
all 1869
imp 1870 89
imp 536 1871
imp 1872 89
imp 1873 89
imp 521 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
* 776 639
* 778 643
+ 1883 1884
+ 775 1885
+ 1886 17
* 778 639
* 776 643
+ 1888 1889
+ 785 1890
+ 1891 118
= 1887 1892
+ 659 794
+ 1894 1
+ 667 799
+ 1896 5
= 1895 1897
imp 1898 89
imp 434 1899
imp 1900 89
imp 1901 89
imp 1893 1902
imp 1903 89
imp 1904 89
imp 404 1905
imp 1906 89
imp 1907 89
imp 629 1908
imp 1909 89
imp 1910 89
imp 627 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
imp 1882 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1800 1943
all 1944
all 1945
all 1946
all 1947
+ 1801 408
* 1803 415
+ 1950 1734
+ 1949 1951
+ 1952 17
+ 1809 426
* 1803 420
+ 1728 1955
+ 1954 1956
+ 1957 118
= 1953 1958
+ 1817 439
+ 437 1960
+ 1961 1
+ 1821 447
+ 445 1963
+ 1964 5
= 1962 1965
imp 1966 89
imp 434 1967
imp 1968 89
imp 1969 89
imp 1959 1970
imp 1971 89
imp 1972 89
imp 404 1973
imp 1974 89
imp 1975 89
imp 402 1976
imp 1977 89
imp 1978 89
imp 397 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 385 2005
imp 370 2006
imp 355 2007
all 2008
all 2009
all 2010
imp 2011 89
imp 348 2012
imp 2013 89
imp 2014 89
imp 330 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
* 387 1575
+ 2024 425
v n30
* 2026 544
+ 2027 1812
+ 2025 2028
+ 2029 17
* 350 1575
+ 2031 406
* 2026 546
+ 1804 2033
+ 2032 2034
+ 2035 118
= 2030 2036
* 313 1575
+ 2038 446
+ 559 2039
+ 2040 1
* 133 1575
+ 2042 438
+ 564 2043
+ 2044 5
= 2041 2045
imp 2046 89
imp 434 2047
imp 2048 89
imp 2049 89
imp 2037 2050
imp 2051 89
imp 2052 89
imp 404 2053
imp 2054 89
imp 2055 89
imp 402 2056
imp 2057 89
imp 2058 89
imp 397 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 385 2085
imp 370 2086
imp 540 2087
all 2088
all 2089
all 2090
imp 2091 89
imp 536 2092
imp 2093 89
imp 2094 89
imp 521 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
+ 1067 633
* 1069 639
+ 2105 1889
+ 2104 2106
+ 2107 17
+ 1075 649
* 1069 643
+ 1883 2110
+ 2109 2111
+ 2112 118
= 2108 2113
+ 1083 661
+ 659 2115
+ 2116 1
+ 1087 669
+ 667 2118
+ 2119 5
= 2117 2120
imp 2121 89
imp 434 2122
imp 2123 89
imp 2124 89
imp 2114 2125
imp 2126 89
imp 2127 89
imp 404 2128
imp 2129 89
imp 2130 89
imp 629 2131
imp 2132 89
imp 2133 89
imp 627 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2103 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2023 2166
all 2167
all 2168
all 2169
all 2170
all 2171
* 2026 415
+ 2173 1955
+ 409 2174
+ 2175 17
* 2026 420
+ 1950 2177
+ 427 2178
+ 2179 118
= 2176 2180
imp 2181 455
imp 2182 89
imp 2183 89
imp 404 2184
imp 2185 89
imp 2186 89
imp 402 2187
imp 2188 89
imp 2189 89
imp 397 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 385 2216
imp 370 2217
imp 355 2218
all 2219
all 2220
all 2221
imp 2222 89
imp 348 2223
imp 2224 89
imp 2225 89
imp 330 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
v n31
* 2235 544
+ 2236 2033
+ 542 2237
+ 2238 17
* 2235 546
+ 2027 2240
+ 552 2241
+ 2242 118
= 2239 2243
imp 2244 573
imp 2245 89
imp 2246 89
imp 404 2247
imp 2248 89
imp 2249 89
imp 402 2250
imp 2251 89
imp 2252 89
imp 397 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 385 2279
imp 370 2280
imp 540 2281
all 2282
all 2283
all 2284
imp 2285 89
imp 536 2286
imp 2287 89
imp 2288 89
imp 521 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
* 1243 639
+ 2298 2110
+ 634 2299
+ 2300 17
* 1243 643
+ 2105 2302
+ 650 2303
+ 2304 118
= 2301 2305
imp 2306 677
imp 2307 89
imp 2308 89
imp 404 2309
imp 2310 89
imp 2311 89
imp 629 2312
imp 2313 89
imp 2314 89
imp 627 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
imp 2297 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2234 2347
all 2348
all 2349
all 2350
all 2351
all 2352
all 2353
* 2235 415
+ 2355 421
+ 409 2356
+ 2357 17
* 2235 420
+ 428 2359
+ 427 2360
+ 2361 118
= 2358 2362
imp 2363 455
imp 2364 89
imp 2365 89
imp 404 2366
imp 2367 89
imp 2368 89
imp 402 2369
imp 2370 89
imp 2371 89
imp 397 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 385 2398
imp 370 2399
imp 355 2400
all 2401
all 2402
all 2403
imp 2404 89
imp 348 2405
imp 2406 89
imp 2407 89
imp 330 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
v n32
* 2417 544
+ 2418 547
+ 542 2419
+ 2420 17
* 2417 546
+ 553 2422
+ 552 2423
+ 2424 118
= 2421 2425
imp 2426 573
imp 2427 89
imp 2428 89
imp 404 2429
imp 2430 89
imp 2431 89
imp 402 2432
imp 2433 89
imp 2434 89
imp 397 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 385 2461
imp 370 2462
imp 540 2463
all 2464
all 2465
all 2466
imp 2467 89
imp 536 2468
imp 2469 89
imp 2470 89
imp 521 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
* 1378 639
+ 2480 644
+ 634 2481
+ 2482 17
* 1378 643
+ 651 2484
+ 650 2485
+ 2486 118
= 2483 2487
imp 2488 677
imp 2489 89
imp 2490 89
imp 404 2491
imp 2492 89
imp 2493 89
imp 629 2494
imp 2495 89
imp 2496 89
imp 627 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
imp 2479 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2416 2529
all 2530
all 2531
all 2532
all 2533
all 2534
all 2535
all 2536
hyp
spec 727 628 2538
spec 2537 386 2539
spec 2354 398 2540
spec 2172 387 2541
spec 1948 350 2542
spec 1727 313 2543
spec 1495 737 2544
spec 1359 401 2545
spec 1224 133 2546
mp 1036 2547 2538
s 637
* 2549 5
s 2550
= 937 2551
imp 2552 89
all 2553
imp 2554 89
* 1 2551
+ 2556 935
= 17 2557
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
imp 2555 2562
imp 2563 89
= 349 630
imp 2565 89
all 2566
imp 2567 89
* 1575 1258
* 1378 1262
+ 2569 2570
+ 1574 2571
+ 2572 17
* 1378 1258
* 1575 1262
+ 2574 2575
+ 1584 2576
+ 2577 118
= 2573 2578
+ 1242 1593
+ 2580 1
+ 1250 1598
+ 2582 5
= 2581 2583
imp 2584 89
imp 434 2585
imp 2586 89
imp 2587 89
imp 2579 2588
imp 2589 89
imp 2590 89
imp 404 2591
imp 2592 89
imp 2593 89
imp 402 2594
imp 2595 89
imp 2596 89
imp 397 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 385 2623
imp 370 2624
imp 2568 2625
all 2626
all 2627
all 2628
imp 2629 89
imp 2564 2630
imp 2631 89
imp 2632 89
imp 751 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
* 398 387
= 2642 0
* 118 635
* 17 637
+ 2644 2645
* 5 768
* 1 628
+ 2647 2648
* 630 2649
* 1 768
* 5 628
+ 2651 2652
* 632 2653
+ 2650 2654
+ 2646 2655
+ 2656 387
* 17 635
* 118 637
+ 2658 2659
* 632 2649
* 630 2653
+ 2661 2662
+ 2660 2663
+ 2664 398
= 2657 2665
* 350 313
= 2667 0
* 118 768
* 17 628
+ 2669 2670
* 5 635
* 1 637
+ 2672 2673
+ 2671 2674
+ 2675 313
* 17 768
* 118 628
+ 2677 2678
* 1 635
* 5 637
+ 2680 2681
+ 2679 2682
+ 2683 350
= 2676 2684
imp 2685 89
imp 2668 2686
imp 2687 89
imp 2688 89
imp 2666 2689
imp 2690 89
imp 2691 89
imp 2643 2692
imp 2693 89
imp 2694 89
imp 2641 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
s 635
* 2710 5
s 2711
= 937 2712
imp 2713 89
all 2714
imp 2715 89
* 1 2712
+ 2717 935
= 17 2718
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
imp 2716 2723
imp 2724 89
= 349 413
imp 2726 89
all 2727
imp 2728 89
* 1803 1393
* 1575 1397
+ 2730 2731
+ 1802 2732
+ 2733 17
* 1575 1393
* 1803 1397
+ 2735 2736
+ 1810 2737
+ 2738 118
= 2734 2739
+ 1377 1818
+ 2741 1
+ 1385 1822
+ 2743 5
= 2742 2744
imp 2745 89
imp 434 2746
imp 2747 89
imp 2748 89
imp 2740 2749
imp 2750 89
imp 2751 89
imp 404 2752
imp 2753 89
imp 2754 89
imp 402 2755
imp 2756 89
imp 2757 89
imp 397 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 385 2784
imp 370 2785
imp 2729 2786
all 2787
all 2788
all 2789
imp 2790 89
imp 2725 2791
imp 2792 89
imp 2793 89
imp 751 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
* 386 398
= 2803 0
* 118 632
+ 2805 2658
+ 2681 2651
* 413 2807
+ 2673 2647
* 630 2809
+ 2808 2810
+ 2806 2811
+ 2812 398
* 17 632
+ 2814 2644
* 630 2807
* 413 2809
+ 2816 2817
+ 2815 2818
+ 2819 386
= 2813 2820
* 387 350
= 2822 0
+ 2659 2677
* 5 632
+ 2825 2680
+ 2824 2826
+ 2827 350
+ 2645 2669
* 1 632
+ 2830 2672
+ 2829 2831
+ 2832 387
= 2828 2833
imp 2834 89
imp 2823 2835
imp 2836 89
imp 2837 89
imp 2821 2838
imp 2839 89
imp 2840 89
imp 2804 2841
imp 2842 89
imp 2843 89
imp 2802 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
s 632
* 2859 5
s 2860
= 937 2861
imp 2862 89
all 2863
imp 2864 89
* 1 2861
+ 2866 935
= 17 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2865 2872
imp 2873 89
= 349 411
imp 2875 89
all 2876
imp 2877 89
+ 2024 1809
* 2026 1593
* 1803 1598
+ 2880 2881
+ 2879 2882
+ 2883 17
+ 2031 1801
* 1803 1593
* 2026 1598
+ 2886 2887
+ 2885 2888
+ 2889 118
= 2884 2890
+ 2038 1821
+ 1574 2892
+ 2893 1
+ 2042 1817
+ 1584 2895
+ 2896 5
= 2894 2897
imp 2898 89
imp 434 2899
imp 2900 89
imp 2901 89
imp 2891 2902
imp 2903 89
imp 2904 89
imp 404 2905
imp 2906 89
imp 2907 89
imp 402 2908
imp 2909 89
imp 2910 89
imp 397 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 385 2937
imp 370 2938
imp 2878 2939
all 2940
all 2941
all 2942
imp 2943 89
imp 2874 2944
imp 2945 89
imp 2946 89
imp 751 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
* 628 386
= 2956 0
* 118 630
+ 2958 2814
* 411 2674
* 413 2682
+ 2960 2961
+ 2959 2962
+ 2963 386
* 17 630
+ 2965 2805
* 413 2674
* 411 2682
+ 2967 2968
+ 2966 2969
+ 2970 628
= 2964 2971
* 5 630
+ 2973 2830
+ 2646 2974
+ 2975 387
* 1 630
+ 2977 2825
+ 2660 2978
+ 2979 398
= 2976 2980
imp 2981 89
imp 2643 2982
imp 2983 89
imp 2984 89
imp 2972 2985
imp 2986 89
imp 2987 89
imp 2957 2988
imp 2989 89
imp 2990 89
imp 2955 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
s 630
* 3006 5
s 3007
= 937 3008
imp 3009 89
all 3010
imp 3011 89
* 1 3008
+ 3013 935
= 17 3014
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
imp 3012 3019
imp 3020 89
= 349 407
imp 3022 89
all 3023
imp 3024 89
* 387 1803
+ 3026 2031
* 2235 1818
* 2026 1822
+ 3028 3029
+ 3027 3030
+ 3031 17
* 350 1803
+ 3033 2024
* 2026 1818
* 2235 1822
+ 3035 3036
+ 3034 3037
+ 3038 118
= 3032 3039
* 313 1803
+ 3041 2042
+ 1802 3042
+ 3043 1
* 133 1803
+ 3045 2038
+ 1810 3046
+ 3047 5
= 3044 3048
imp 3049 89
imp 434 3050
imp 3051 89
imp 3052 89
imp 3040 3053
imp 3054 89
imp 3055 89
imp 404 3056
imp 3057 89
imp 3058 89
imp 402 3059
imp 3060 89
imp 3061 89
imp 397 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 385 3088
imp 370 3089
imp 3025 3090
all 3091
all 3092
all 3093
imp 3094 89
imp 3021 3095
imp 3096 89
imp 3097 89
imp 751 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
* 768 628
= 3107 0
* 118 413
+ 3109 2965
* 407 2826
* 411 2831
+ 3111 3112
+ 3110 3113
+ 3114 628
* 17 413
+ 3116 2958
* 411 2826
* 407 2831
+ 3118 3119
+ 3117 3120
+ 3121 768
= 3115 3122
* 5 413
+ 3124 2977
+ 2806 3125
+ 3126 398
* 1 413
+ 3128 2973
+ 2815 3129
+ 3130 386
= 3127 3131
imp 3132 89
imp 2804 3133
imp 3134 89
imp 3135 89
imp 3123 3136
imp 3137 89
imp 3138 89
imp 3108 3139
imp 3140 89
imp 3141 89
imp 3106 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
s 413
* 3157 5
s 3158
= 937 3159
imp 3160 89
all 3161
imp 3162 89
* 1 3159
+ 3164 935
= 17 3165
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
imp 3163 3170
imp 3171 89
= 349 405
imp 3173 89
all 3174
imp 3175 89
* 387 2026
+ 3177 3033
* 2417 2892
* 2235 2895
+ 3179 3180
+ 3178 3181
+ 3182 17
* 350 2026
+ 3184 3026
* 2235 2892
* 2417 2895
+ 3186 3187
+ 3185 3188
+ 3189 118
= 3183 3190
* 313 2026
+ 3192 3045
+ 2879 3193
+ 3194 1
* 133 2026
+ 3196 3041
+ 2885 3197
+ 3198 5
= 3195 3199
imp 3200 89
imp 434 3201
imp 3202 89
imp 3203 89
imp 3191 3204
imp 3205 89
imp 3206 89
imp 404 3207
imp 3208 89
imp 3209 89
imp 402 3210
imp 3211 89
imp 3212 89
imp 397 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 385 3239
imp 370 3240
imp 3176 3241
all 3242
all 3243
all 3244
imp 3245 89
imp 3172 3246
imp 3247 89
imp 3248 89
imp 751 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
* 637 768
= 3258 0
* 118 411
+ 3260 3116
* 405 2974
* 407 2978
+ 3262 3263
+ 3261 3264
+ 3265 768
* 17 411
+ 3267 3109
* 407 2974
* 405 2978
+ 3269 3270
+ 3268 3271
+ 3272 637
= 3266 3273
* 5 411
+ 3275 3128
+ 2959 3276
+ 3277 386
* 1 411
+ 3279 3124
+ 2966 3280
+ 3281 628
= 3278 3282
imp 3283 89
imp 2957 3284
imp 3285 89
imp 3286 89
imp 3274 3287
imp 3288 89
imp 3289 89
imp 3259 3290
imp 3291 89
imp 3292 89
imp 3257 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
s 411
* 3308 5
s 3309
= 937 3310
imp 3311 89
all 3312
imp 3313 89
* 1 3310
+ 3315 935
= 17 3316
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
imp 3314 3321
imp 3322 89
= 349 417
imp 3324 89
all 3325
imp 3326 89
* 387 2235
+ 3328 3184
v n33
* 3330 3042
* 2417 3046
+ 3331 3332
+ 3329 3333
+ 3334 17
* 350 2235
+ 3336 3177
* 2417 3042
* 3330 3046
+ 3338 3339
+ 3337 3340
+ 3341 118
= 3335 3342
* 313 2235
+ 3344 3196
+ 3027 3345
+ 3346 1
* 133 2235
+ 3348 3192
+ 3034 3349
+ 3350 5
= 3347 3351
imp 3352 89
imp 434 3353
imp 3354 89
imp 3355 89
imp 3343 3356
imp 3357 89
imp 3358 89
imp 404 3359
imp 3360 89
imp 3361 89
imp 402 3362
imp 3363 89
imp 3364 89
imp 397 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 385 3391
imp 370 3392
imp 3327 3393
all 3394
all 3395
all 3396
imp 3397 89
imp 3323 3398
imp 3399 89
imp 3400 89
imp 751 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
* 635 637
= 3410 0
* 118 407
+ 3412 3267
* 417 3125
* 405 3129
+ 3414 3415
+ 3413 3416
+ 3417 637
* 17 407
+ 3419 3260
* 405 3125
* 417 3129
+ 3421 3422
+ 3420 3423
+ 3424 635
= 3418 3425
* 5 407
+ 3427 3279
+ 3110 3428
+ 3429 628
* 1 407
+ 3431 3275
+ 3117 3432
+ 3433 768
= 3430 3434
imp 3435 89
imp 3108 3436
imp 3437 89
imp 3438 89
imp 3426 3439
imp 3440 89
imp 3441 89
imp 3411 3442
imp 3443 89
imp 3444 89
imp 3409 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
s 407
* 3460 5
s 3461
= 937 3462
imp 3463 89
all 3464
imp 3465 89
* 1 3462
+ 3467 935
= 17 3468
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 3466 3473
imp 3474 89
= 349 410
imp 3476 89
all 3477
imp 3478 89
* 387 2417
+ 3480 3336
v n34
* 3482 3193
* 3330 3197
+ 3483 3484
+ 3481 3485
+ 3486 17
* 350 2417
+ 3488 3328
* 3330 3193
* 3482 3197
+ 3490 3491
+ 3489 3492
+ 3493 118
= 3487 3494
* 313 2417
+ 3496 3348
+ 3178 3497
+ 3498 1
* 133 2417
+ 3500 3344
+ 3185 3501
+ 3502 5
= 3499 3503
imp 3504 89
imp 434 3505
imp 3506 89
imp 3507 89
imp 3495 3508
imp 3509 89
imp 3510 89
imp 404 3511
imp 3512 89
imp 3513 89
imp 402 3514
imp 3515 89
imp 3516 89
imp 397 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 385 3543
imp 370 3544
imp 3479 3545
all 3546
all 3547
all 3548
imp 3549 89
imp 3475 3550
imp 3551 89
imp 3552 89
imp 751 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
* 632 635
= 3562 0
* 118 405
+ 3564 3419
* 410 3276
* 417 3280
+ 3566 3567
+ 3565 3568
+ 3569 635
* 17 405
+ 3571 3412
* 417 3276
* 410 3280
+ 3573 3574
+ 3572 3575
+ 3576 632
= 3570 3577
* 5 405
+ 3579 3431
+ 3261 3580
+ 3581 768
* 1 405
+ 3583 3427
+ 3268 3584
+ 3585 637
= 3582 3586
imp 3587 89
imp 3259 3588
imp 3589 89
imp 3590 89
imp 3578 3591
imp 3592 89
imp 3593 89
imp 3563 3594
imp 3595 89
imp 3596 89
imp 3561 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
s 405
* 3612 5
s 3613
= 937 3614
imp 3615 89
all 3616
imp 3617 89
* 1 3614
+ 3619 935
= 17 3620
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 3618 3625
imp 3626 89
= 349 543
imp 3628 89
all 3629
imp 3630 89
* 387 3330
+ 3632 3488
v n35
* 3634 3345
* 3482 3349
+ 3635 3636
+ 3633 3637
+ 3638 17
* 350 3330
+ 3640 3480
* 3482 3345
* 3634 3349
+ 3642 3643
+ 3641 3644
+ 3645 118
= 3639 3646
* 313 3330
+ 3648 3500
+ 3329 3649
+ 3650 1
* 133 3330
+ 3652 3496
+ 3337 3653
+ 3654 5
= 3651 3655
imp 3656 89
imp 434 3657
imp 3658 89
imp 3659 89
imp 3647 3660
imp 3661 89
imp 3662 89
imp 404 3663
imp 3664 89
imp 3665 89
imp 402 3666
imp 3667 89
imp 3668 89
imp 397 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 385 3695
imp 370 3696
imp 3631 3697
all 3698
all 3699
all 3700
imp 3701 89
imp 3627 3702
imp 3703 89
imp 3704 89
imp 751 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
* 630 632
= 3714 0
* 118 417
+ 3716 3571
* 543 3428
* 410 3432
+ 3718 3719
+ 3717 3720
+ 3721 632
* 17 417
+ 3723 3564
* 410 3428
* 543 3432
+ 3725 3726
+ 3724 3727
+ 3728 630
= 3722 3729
* 5 417
+ 3731 3583
+ 3413 3732
+ 3733 637
* 1 417
+ 3735 3579
+ 3420 3736
+ 3737 635
= 3734 3738
imp 3739 89
imp 3411 3740
imp 3741 89
imp 3742 89
imp 3730 3743
imp 3744 89
imp 3745 89
imp 3715 3746
imp 3747 89
imp 3748 89
imp 3713 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
s 417
* 3764 5
s 3765
= 937 3766
imp 3767 89
all 3768
imp 3769 89
* 1 3766
+ 3771 935
= 17 3772
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
imp 3770 3777
imp 3778 89
= 349 778
imp 3780 89
all 3781
imp 3782 89
* 387 3482
+ 3784 3640
v n36
* 3786 3497
* 3634 3501
+ 3787 3788
+ 3785 3789
+ 3790 17
* 350 3482
+ 3792 3632
* 3634 3497
* 3786 3501
+ 3794 3795
+ 3793 3796
+ 3797 118
= 3791 3798
* 313 3482
+ 3800 3652
+ 3481 3801
+ 3802 1
* 133 3482
+ 3804 3648
+ 3489 3805
+ 3806 5
= 3803 3807
imp 3808 89
imp 434 3809
imp 3810 89
imp 3811 89
imp 3799 3812
imp 3813 89
imp 3814 89
imp 404 3815
imp 3816 89
imp 3817 89
imp 402 3818
imp 3819 89
imp 3820 89
imp 397 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 385 3847
imp 370 3848
imp 3783 3849
all 3850
all 3851
all 3852
imp 3853 89
imp 3779 3854
imp 3855 89
imp 3856 89
imp 751 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
* 413 630
= 3866 0
* 118 410
+ 3868 3723
* 778 3580
* 543 3584
+ 3870 3871
+ 3869 3872
+ 3873 630
* 17 410
+ 3875 3716
* 543 3580
* 778 3584
+ 3877 3878
+ 3876 3879
+ 3880 413
= 3874 3881
* 5 410
+ 3883 3735
+ 3565 3884
+ 3885 635
* 1 410
+ 3887 3731
+ 3572 3888
+ 3889 632
= 3886 3890
imp 3891 89
imp 3563 3892
imp 3893 89
imp 3894 89
imp 3882 3895
imp 3896 89
imp 3897 89
imp 3867 3898
imp 3899 89
imp 3900 89
imp 3865 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
= 637 118
= 768 17
= 628 5
= 386 1
imp 3919 89
imp 3918 3920
imp 3921 89
imp 3922 89
imp 3917 3923
imp 3924 89
imp 3925 89
imp 3916 3926
imp 3927 89
+ 635 313
* 3929 3929
+ 3930 635
+ 3931 217
* 3932 3932
+ 3933 3931
s 3934
+ 3935 1
= 3936 3614
imp 3937 89
all 3938
imp 3939 89
+ 3619 3934
= 17 3941
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
imp 3940 3946
imp 3947 89
imp 3948 3702
imp 3949 89
imp 3950 89
imp 751 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
* 628 417
+ 3960 3571
+ 3961 3720
+ 3962 632
* 628 405
+ 3723 3964
+ 3965 3727
+ 3966 630
= 3963 3967
* 628 407
+ 3969 3267
+ 3970 3732
+ 3971 637
* 628 411
+ 3419 3973
+ 3974 3736
+ 3975 635
= 3972 3976
imp 3977 89
imp 3411 3978
imp 3979 89
imp 3980 89
imp 3968 3981
imp 3982 89
imp 3983 89
imp 3715 3984
imp 3985 89
imp 3986 89
imp 3959 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
spec 3913 387 2538
+ 862 217
* 4000 4000
+ 4001 862
s 4002
+ 4003 1
= 4004 3462
imp 4005 89
all 4006
imp 4007 89
+ 3467 4002
= 17 4009
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 4008 4014
imp 4015 89
imp 4016 3550
imp 4017 89
imp 4018 89
imp 751 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
* 386 405
* 398 407
+ 4028 4029
+ 4030 3568
+ 4031 635
* 398 405
* 386 407
+ 4033 4034
+ 4035 3575
+ 4036 632
= 4032 4037
* 386 411
* 398 413
+ 4039 4040
+ 4041 3580
+ 4042 768
* 398 411
* 386 413
+ 4044 4045
+ 4046 3584
+ 4047 637
= 4043 4048
imp 4049 89
imp 3259 4050
imp 4051 89
imp 4052 89
imp 4038 4053
imp 4054 89
imp 4055 89
imp 3563 4056
imp 4057 89
imp 4058 89
imp 4027 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
spec 3996 350 2538
+ 386 118
* 4069 4069
+ 4070 386
+ 1154 4071
* 4072 4072
+ 4073 1154
s 4074
+ 4075 1
= 4076 3310
imp 4077 89
all 4078
imp 4079 89
+ 3315 4074
= 17 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4080 4086
imp 4087 89
imp 4088 3398
imp 4089 89
imp 4090 89
imp 751 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
+ 4029 435
+ 436 2977
* 417 4101
+ 3128 648
* 405 4103
+ 4102 4104
+ 4100 4105
+ 4106 637
+ 426 4044
* 405 4101
* 417 4103
+ 4109 4110
+ 4108 4111
+ 4112 635
= 4107 4113
+ 4040 631
+ 408 3279
+ 4115 4116
+ 4117 628
* 398 630
+ 444 4119
+ 3431 443
+ 4120 4121
+ 4122 768
= 4118 4123
imp 4124 89
imp 3108 4125
imp 4126 89
imp 4127 89
imp 4114 4128
imp 4129 89
imp 4130 89
imp 3411 4131
imp 4132 89
imp 4133 89
imp 4099 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
spec 4065 313 2538
+ 398 387
* 4141 4141
+ 4142 398
+ 865 4143
* 4144 4144
+ 4145 865
s 4146
+ 4147 1
= 4148 3159
imp 4149 89
all 4150
imp 4151 89
+ 3164 4146
= 17 4153
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
imp 4152 4158
imp 4159 89
imp 4160 3246
imp 4161 89
imp 4162 89
imp 751 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
+ 873 768
+ 878 637
= 4172 4173
+ 881 386
+ 883 628
= 4175 4176
imp 4177 89
imp 2957 4178
imp 4179 89
imp 4180 89
imp 4174 4181
imp 4182 89
imp 4183 89
imp 3259 4184
imp 4185 89
imp 4186 89
imp 4171 4187
imp 4188 89
spec 4137 133 2538
= 349 3310
imp 4191 89
all 4192
imp 4193 89
+ 3315 118
= 17 4195
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 4194 4200
imp 4201 89
imp 4202 3398
imp 4203 89
imp 4204 89
imp 751 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
subst 4213 398 396 2538 2538
mp 4171 2538 4214
+ 436 660
* 417 4216
+ 419 648
* 405 4218
+ 4217 4219
+ 4100 4220
+ 4221 637
* 405 4216
* 417 4218
+ 4223 4224
+ 4108 4225
+ 4226 635
= 4222 4227
* 768 1
= 4229 0
+ 408 412
+ 4115 4231
+ 4232 1
+ 447 443
+ 4120 4234
+ 4235 768
= 4233 4236
imp 4237 89
imp 4230 4238
imp 4239 89
imp 4240 89
imp 4228 4241
imp 4242 89
imp 4243 89
imp 3411 4244
imp 4245 89
= 1 628
refl 386
law 4248
subst 4247 386 1 2538 4249
= 64 0
+ 4232 5
+ 4235 1
= 4252 4253
imp 4254 89
imp 4251 4255
imp 4256 89
imp 4257 89
imp 4228 4258
imp 4259 89
imp 4260 89
imp 3411 4261
imp 4262 89
= 1 768
refl 628
law 4265
subst 4264 628 5 2538 4266
* 635 1
= 4268 0
+ 4221 1
= 4270 4227
= 69 0
+ 4235 17
= 4252 4273
imp 4274 89
imp 4272 4275
imp 4276 89
imp 4277 89
imp 4271 4278
imp 4279 89
imp 4280 89
imp 4269 4281
imp 4282 89
= 1 637
refl 768
law 4285
subst 4284 768 17 2538 4286
* 1 118
= 4288 0
+ 4221 118
+ 4226 1
= 4290 4291
imp 4292 4278
imp 4293 89
imp 4294 89
imp 4289 4295
imp 4296 89
= 1 635
refl 637
law 4299
subst 4298 637 118 2538 4300
subst 4297 118 637 4301 2538
subst 4283 17 768 4287 4302
subst 4263 5 628 4267 4303
subst 4246 1 386 4250 4304
mp 4186 4215 4305
intro 4306
mp 4189 4190 4307
intro 4308
mp 4139 4140 4309
intro 4310
mp 4067 4068 4311
intro 4312
mp 3998 3999 4313
intro 4314
intro 4315
mp 3919 2538 2538
intro 4317
intro 4318
mp 3921 2538 4319
intro 4320
dne 4321
mp 3919 4316 4322
intro 4323
mp 3918 2538 2538
intro 4325
intro 4326
mp 3921 2538 4327
intro 4328
dne 4329
mp 3918 4324 4330
intro 4331
mp 3922 2538 2538
intro 4333
intro 4334
mp 3924 2538 4335
intro 4336
dne 4337
mp 3922 4332 4338
intro 4339
mp 3917 2538 2538
intro 4341
intro 4342
mp 3924 2538 4343
intro 4344
dne 4345
mp 3917 4340 4346
intro 4347
mp 3925 2538 2538
intro 4349
intro 4350
mp 3927 2538 4351
intro 4352
dne 4353
mp 3925 4348 4354
intro 4355
mp 3916 2538 2538
intro 4357
intro 4358
mp 3927 2538 4359
intro 4360
dne 4361
mp 3916 4356 4362
intro 4363
imp 3917 89
imp 3916 4365
= 862 233
* 134 134
+ 4368 133
= 1151 4369
= 635 133
= 637 1
imp 4372 89
imp 4371 4373
imp 4374 89
imp 4370 4375
+ 632 635
* 4377 4377
+ 4378 632
= 4379 235
= 632 5
= 635 1
imp 4382 89
imp 4381 4383
imp 4384 89
imp 4380 4385
all 4386
+ 630 17
* 4388 4388
+ 4389 630
= 4390 235
= 630 5
imp 4392 245
imp 4393 89
imp 4391 4394
all 4395
all 4396
spec 251 637 2538
spec 4397 768 4398
spec 4387 118 4399
spec 4376 17 4400
= 865 235
imp 4402 89
imp 4367 4403
+ 217 1
* 4405 4405
+ 4406 217
= 1157 4407
= 1151 217
= 1154 1
imp 4410 89
imp 4409 4411
imp 4412 89
imp 4408 4413
+ 4379 862
* 4415 4415
+ 4416 4379
= 4417 235
= 4379 5
= 862 1
imp 4420 89
imp 4419 4421
imp 4422 89
imp 4418 4423
all 4424
+ 630 632
* 4426 4426
+ 4427 630
+ 4428 17
* 4429 4429
+ 4430 4428
= 4431 235
= 4428 5
imp 4433 245
imp 4434 89
imp 4432 4435
all 4436
all 4437
spec 251 862 2538
spec 4438 865 4439
spec 4425 233 4440
spec 4414 235 4441
mp 869 4442 2538
mp 4367 2538 2538
intro 4444
intro 4445
mp 4404 4443 4446
intro 4447
dne 4448
mp 4367 4401 4449
mp 4366 4450 4359
intro 4451
dne 4452
mp 3916 2538 4453
mp 4366 4450 4343
intro 4455
dne 4456
mp 3917 2538 4457
* 25 25
+ 4459 17
= 1154 4460
= 628 1
imp 4462 89
imp 3917 4463
imp 4464 89
imp 4461 4465
= 862 235
= 637 5
= 768 1
imp 4469 89
imp 4468 4470
imp 4471 89
imp 4467 4472
all 4473
+ 635 17
* 4475 4475
+ 4476 635
= 4477 235
= 635 5
imp 4479 245
imp 4480 89
imp 4478 4481
all 4482
all 4483
spec 251 628 2538
spec 4484 386 4485
spec 4474 5 4486
spec 4466 1 4487
mp 4402 2538 2538
intro 4489
intro 4490
mp 4404 4443 4491
intro 4492
dne 4493
mp 4402 4488 4494
mp 3921 4495 4327
intro 4496
dne 4497
mp 3918 2538 4498
mp 3921 4495 4319
intro 4500
dne 4501
mp 3919 4499 4502
intro 4503
mp 3922 4458 4504
intro 4505
mp 3925 4454 4506
intro 4507
mp 3928 4364 4508
intro 4509
mp 894 2538 2538
intro 4511
intro 4512
mp 896 2538 4513
intro 4514
dne 4515
mp 894 4510 4516
intro 4517
mp 869 2538 2538
intro 4519
intro 4520
mp 896 2538 4521
intro 4522
dne 4523
mp 869 4518 4524
intro 4525
mp 897 2538 2538
intro 4527
intro 4528
mp 899 2538 4529
intro 4530
dne 4531
mp 897 4526 4532
intro 4533
mp 627 2538 2538
intro 4535
intro 4536
mp 899 2538 4537
intro 4538
dne 4539
mp 627 4534 4540
intro 4541
mp 900 4542 2538
mp 3915 2538 4543
intro 4544
gen 4545
mp 902 2538 4546
intro 4547
dne 4548
mp 3763 2538 4549
intro 4550
gen 4551
mp 905 2538 4552
intro 4553
dne 4554
mp 3611 2538 4555
intro 4556
gen 4557
mp 908 2538 4558
intro 4559
dne 4560
mp 3459 2538 4561
intro 4562
gen 4563
mp 911 2538 4564
intro 4565
dne 4566
mp 3307 2538 4567
intro 4568
gen 4569
mp 914 2538 4570
intro 4571
dne 4572
mp 3156 2538 4573
intro 4574
gen 4575
mp 917 2538 4576
intro 4577
dne 4578
mp 3005 2538 4579
intro 4580
gen 4581
mp 920 2538 4582
intro 4583
dne 4584
mp 2858 2538 4585
intro 4586
gen 4587
mp 923 2538 4588
intro 4589
dne 4590
intro 4591
mp 924 2538 2538
intro 4593
intro 4594
mp 926 2538 4595
intro 4596
dne 4597
mp 924 4592 4598
intro 4599
mp 859 2538 2538
intro 4601
intro 4602
mp 926 2538 4603
intro 4604
dne 4605
mp 859 4600 4606
intro 4607
mp 927 4608 2538
mp 2709 2538 4609
intro 4610
gen 4611
mp 929 2548 4612
intro 4613
dne 4614
intro 4615
gen 4616
gen 4617
gen 4618
gen 4619
gen 4620
gen 4621
gen 4622
gen 4623
gen 4624
gen 4625
gen 4626
intro 4627
+ 938 1
= 4629 317
imp 4630 89
all 4631
imp 4632 89
+ 322 387
= 17 4634
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
imp 4633 4639
imp 4640 89
* 314 5
s 4642
= 349 4643
imp 4644 89
all 4645
imp 4646 89
* 1 4643
+ 4648 118
= 17 4649
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
imp 4647 4654
imp 4655 89
= 349 398
imp 4657 89
all 4658
imp 4659 89
imp 4660 1020
all 4661
all 4662
all 4663
imp 4664 89
imp 4656 4665
imp 4666 89
imp 4667 89
imp 4641 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
= 768 401
+ 669 641
* 407 4678
+ 661 636
* 411 4680
+ 4679 4681
+ 1172 4682
+ 4683 17
* 411 4678
* 407 4680
+ 4685 4686
+ 1175 4687
+ 4688 118
= 4684 4689
+ 649 665
+ 4691 1159
+ 4692 1
+ 633 657
+ 4694 1161
+ 4695 5
= 4693 4696
imp 4697 89
imp 434 4698
imp 4699 89
imp 4700 89
imp 4690 4701
imp 4702 89
imp 4703 89
imp 404 4704
imp 4705 89
imp 4706 89
imp 4677 4707
imp 4708 89
imp 4709 89
imp 627 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 4676 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
+ 752 1
= 4743 317
imp 4744 89
all 4745
imp 4746 89
+ 322 398
= 17 4748
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
imp 4747 4753
imp 4754 89
* 351 5
s 4756
= 349 4757
imp 4758 89
all 4759
imp 4760 89
* 1 4757
+ 4762 118
= 17 4763
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
imp 4761 4768
imp 4769 89
= 349 386
imp 4771 89
all 4772
imp 4773 89
imp 4774 843
all 4775
all 4776
all 4777
imp 4778 89
imp 4770 4779
imp 4780 89
imp 4781 89
imp 4755 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
= 637 401
imp 4791 895
imp 4792 89
imp 4793 89
imp 627 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
imp 4790 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
* 331 17
s 4827
= 7 4828
imp 4829 89
all 4830
imp 4831 89
* 1 4828
+ 4833 5
= 118 4834
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 4832 4839
imp 4840 89
imp 4841 89
all 4842
= 313 294
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
imp 283 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
all 4853
spec 311 5 2538
spec 4854 1 4855
spec 309 17 4856
s 386
+ 4858 1
= 4859 317
imp 4860 89
all 4861
imp 4862 89
+ 322 386
= 17 4864
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
imp 4863 4869
imp 4870 89
* 938 5
s 4872
= 349 4873
imp 4874 89
all 4875
imp 4876 89
* 1 4873
+ 4878 118
= 17 4879
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
imp 4877 4884
imp 4885 89
= 349 628
imp 4887 89
all 4888
imp 4889 89
imp 4890 1132
all 4891
all 4892
all 4893
imp 4894 89
imp 4886 4895
imp 4896 89
imp 4897 89
imp 4871 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
= 635 401
imp 4907 1188
imp 4908 89
imp 4909 89
imp 627 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
imp 4906 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
spec 4940 1 2538
= 133 4634
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
imp 4633 4948
imp 4949 89
= 166 4643
imp 4951 89
all 4952
imp 4953 89
+ 4648 17
= 133 4955
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
imp 4954 4960
imp 4961 89
= 387 363
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
imp 361 4967
imp 4968 89
= 387 378
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
imp 376 4974
imp 4975 89
imp 4976 1018
imp 4969 4977
imp 4660 4978
all 4979
all 4980
all 4981
imp 4982 89
imp 4962 4983
imp 4984 89
imp 4985 89
imp 4950 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
spec 4788 17 2538
* 51 17
s 4993
= 509 4994
imp 4995 89
all 4996
imp 4997 89
* 1 4994
+ 4999 350
= 118 5000
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
imp 4998 5005
imp 5006 89
* 259 313
s 5008
= 166 5009
imp 5010 89
all 5011
imp 5012 89
* 1 5009
+ 5014 17
= 350 5015
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
imp 5013 5020
imp 5021 89
* 333 313
s 5023
= 7 5024
imp 5025 89
all 5026
imp 5027 89
* 1 5024
+ 5029 5
= 350 5030
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
imp 5028 5035
imp 5036 89
imp 5037 608
imp 5022 5038
imp 540 5039
all 5040
all 5041
all 5042
imp 5043 89
imp 4841 5044
imp 5045 89
imp 5046 89
imp 5007 5047
imp 5048 89
spec 4989 5 2538
mp 5007 2538 2538
mp 4841 2538 2538
= 349 938
imp 5053 89
all 5054
imp 5055 89
= 332 752
imp 5057 89
all 5058
imp 5059 89
* 331 350
s 5061
= 349 5062
imp 5063 89
all 5064
imp 5065 89
* 1 5062
+ 5067 118
= 387 5068
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 5066 5073
imp 5074 89
s 331
* 5076 350
s 5077
= 7 5078
imp 5079 89
all 5080
imp 5081 89
* 1 5078
+ 5083 5
= 387 5084
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
imp 5082 5089
imp 5090 89
= 628 396
imp 5092 992
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5091 5118
imp 5075 5119
imp 5060 5120
= 315 4858
imp 5122 89
all 5123
imp 5124 89
* 314 387
s 5126
= 166 5127
imp 5128 89
all 5129
imp 5130 89
* 1 5127
+ 5132 17
= 398 5133
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 5131 5138
imp 5139 89
s 314
* 5141 387
s 5142
= 7 5143
imp 5144 89
all 5145
imp 5146 89
* 1 5143
+ 5148 5
= 398 5149
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
imp 5147 5154
imp 5155 89
imp 5156 841
imp 5140 5157
imp 5125 5158
all 5159
* 259 398
s 5161
= 166 5162
imp 5163 89
all 5164
imp 5165 89
* 1 5162
+ 5167 17
= 386 5168
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
imp 5166 5173
imp 5174 89
* 333 398
s 5176
= 7 5177
imp 5178 89
all 5179
imp 5180 89
* 1 5177
+ 5182 5
= 386 5183
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
imp 5181 5188
imp 5189 89
imp 5190 1130
imp 5175 5191
imp 959 5192
all 5193
all 5194
spec 5195 17 2538
spec 5160 5 5196
spec 5121 1 5197
+ 387 1
= 5199 938
imp 5200 89
all 5201
imp 5202 89
= 332 398
imp 5204 89
all 5205
imp 5206 89
+ 398 1
= 5208 5
imp 5209 89
all 5210
imp 5211 89
= 332 5
imp 5213 89
all 5214
imp 5215 89
imp 5212 5216
imp 5207 5217
= 315 17
imp 5219 89
all 5220
imp 5221 89
= 315 5
imp 5223 89
all 5224
imp 5225 89
imp 114 5226
imp 5222 5227
all 5228
spec 131 165 2538
spec 5229 350 5230
spec 5218 351 5231
mp 540 5232 2538
spec 108 350 2538
mp 5203 5233 5234
mp 5056 5198 5235
mp 5022 5236 2538
mp 5037 5237 2538
intro 5238
intro 5239
intro 5240
gen 5241
gen 5242
gen 5243
mp 5043 5052 5244
intro 5245
mp 5046 5051 5246
intro 5247
mp 5049 5050 5248
intro 5249
mp 4991 4992 5250
intro 5251
mp 4790 2538 5252
* 5076 17
s 5254
= 315 5255
imp 5256 89
all 5257
imp 5258 89
* 1 5255
+ 5260 313
= 118 5261
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
imp 5259 5266
imp 5267 89
= 332 331
imp 5269 89
all 5270
imp 5271 89
= 315 314
imp 5273 89
all 5274
imp 5275 89
* 314 118
s 5277
= 166 5278
imp 5279 89
all 5280
imp 5281 89
* 1 5278
+ 5283 17
= 133 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 5282 5289
imp 5290 89
* 5141 118
s 5292
= 7 5293
imp 5294 89
all 5295
imp 5296 89
* 1 5293
+ 5298 5
= 133 5299
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
imp 5297 5304
imp 5305 89
imp 402 1188
imp 5307 89
imp 5308 89
imp 397 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 5306 5335
imp 5291 5336
imp 5276 5337
= 509 351
imp 5339 89
all 5340
imp 5341 89
* 351 133
s 5343
= 166 5344
imp 5345 89
all 5346
imp 5347 89
* 1 5344
+ 5349 17
= 313 5350
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
imp 5348 5355
imp 5356 89
s 351
* 5358 133
s 5359
= 7 5360
imp 5361 89
all 5362
imp 5363 89
* 1 5360
+ 5365 5
= 313 5366
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
imp 5364 5371
imp 5372 89
imp 5373 490
imp 5357 5374
imp 5342 5375
all 5376
imp 5056 5039
all 5378
all 5379
spec 5380 118 2538
spec 5377 1 5381
spec 5338 133 5382
spec 92 259 2538
mp 5272 5383 5384
mp 4841 5385 2538
mp 5268 5386 2538
mp 4820 5253 5387
intro 5388
mp 4823 4943 5389
intro 5390
mp 4942 2538 5391
intro 5392
gen 5393
mp 4843 4857 5394
intro 5395
dne 5396
intro 5397
mp 496 2538 2538
intro 5399
intro 5400
mp 498 2538 5401
intro 5402
dne 5403
mp 496 5398 5404
intro 5405
mp 348 2538 2538
intro 5407
intro 5408
mp 498 2538 5409
intro 5410
dne 5411
mp 348 5406 5412
intro 5413
mp 499 2538 2538
intro 5415
intro 5416
mp 501 2538 5417
intro 5418
dne 5419
mp 499 5414 5420
intro 5421
mp 330 2538 2538
intro 5423
intro 5424
mp 501 2538 5425
intro 5426
dne 5427
mp 330 5422 5428
intro 5429
mp 502 5430 2538
mp 4826 2538 5431
intro 5432
gen 5433
mp 504 2538 5434
intro 5435
dne 5436
mp 4742 2538 5437
intro 5438
gen 5439
mp 507 2538 5440
intro 5441
dne 5442
intro 5443
gen 5444
gen 5445
gen 5446
gen 5447
gen 5448
gen 5449
gen 5450
gen 5451
gen 5452
mp 728 4628 5453
intro 5454
imp 292 89
all 5456
= 7 357
imp 5458 89
all 5459
imp 5460 89
* 357 1
+ 5462 5
= 5463 17
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
imp 5461 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
* 190 5
spec 276 5474 2538
spec 5473 17 5475
+ 362 5
= 313 5477
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
imp 5461 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
spec 5485 1 2538
= 5463 313
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
imp 5461 5493
imp 5494 89
imp 5495 5484
* 165 313
s 5497
= 7 5498
imp 5499 89
all 5500
imp 5501 89
* 5498 1
+ 5503 5
= 5504 350
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 5502 5509
imp 5510 89
* 1 5498
+ 5512 5
= 350 5513
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
imp 5502 5518
imp 5519 89
imp 5511 5520
all 5521
= 285 387
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
imp 283 5527
imp 5528 89
= 387 294
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
imp 283 5534
imp 5535 89
imp 5529 5536
all 5537
all 5538
spec 305 118 2538
spec 5539 17 5540
spec 5522 5 5541
spec 5496 1 5542
mp 292 5543 2538
mp 301 5488 5544
intro 5545
mp 5487 2538 5546
intro 5547
gen 5548
mp 5457 5476 5549
intro 5550
dne 5551
gen 5552
gen 5553
gen 5554
mp 312 5455 5555
intro 5556
mp 283 2538 2538
intro 5558
intro 5559
mp 291 2538 5560
intro 5561
dne 5562
mp 283 2538 5563
mp 289 2538 2538
intro 5565
intro 5566
mp 291 2538 5567
intro 5568
dne 5569
spec 365 1 2538
= 313 1
* 357 5
+ 5573 17
= 5574 42
= 5462 362
spec 66 279 2538
spec 5576 1 5577
refl 285
law 5579
subst 5575 284 293 5578 5580
= 1 5574
subst 5582 285 133 2538 5580
subst 5572 285 294 5581 5583
mp 295 5571 5584
intro 5585
mp 367 2538 5586
intro 5587
gen 5588
mp 288 5570 5589
intro 5590
dne 5591
mp 298 5564 5592
intro 5593
intro 5594
gen 5595
gen 5596
gen 5597
gen 5598
mp 306 5557 5599
intro 5600
= 265 165
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
imp 263 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
imp 275 5611
all 5612
= 7 165
imp 5614 89
all 5615
imp 5616 89
* 165 1
+ 5618 5
= 5619 0
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
imp 5617 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
ind 275
+ 58 0
= 5631 0
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
imp 257 5636
imp 5637 89
spec 5627 0 2538
spec 257 1 2538
mp 257 2538 5640
* 190 0
+ 5642 0
= 5643 0
spec 5633 0 2538
* 6 0
+ 5646 0
= 5647 1
mul0 190
law 5649
add0 5642
law 5651
subst 5648 5642 0 5650 5652
mp 5644 5645 5653
intro 5654
mp 5635 5641 5655
intro 5656
mp 5638 5639 5657
intro 5658
mp 5629 5630 5659
= 7 331
imp 5661 89
all 5662
imp 5663 89
* 331 1
+ 5665 5
= 5666 259
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
imp 5664 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
mp 269 2538 2538
intro 5677
intro 5678
mp 271 2538 5679
intro 5680
dne 5681
= 7 314
imp 5683 89
all 5684
imp 5685 89
* 314 1
+ 5687 5
= 5688 331
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
imp 5686 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
= 6 259
imp 5699 89
s 165
+ 5701 1
= 5702 331
imp 5703 89
all 5704
imp 5705 89
+ 5665 165
= 5707 259
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
imp 5706 5712
imp 5713 89
spec 5696 6 2538
= 166 331
imp 5716 89
all 5717
imp 5718 89
= 349 5
imp 5720 89
all 5721
imp 5722 89
= 165 1
imp 5724 89
+ 333 1
= 5726 5
imp 5727 89
all 5728
imp 5729 89
imp 5725 5730
imp 5723 5731
spec 207 6 2538
spec 5732 259 5733
mp 5719 5734 2538
mp 5700 5735 2538
mp 5706 2538 5736
+ 264 6
= 5738 165
spec 5709 1 2538
+ 522 165
= 5741 1
s 265
+ 522 17
s 5744
= 5745 190
refl 5743
law 5747
subst 5746 265 17 2538 5748
addS 264 5
law 5750
subst 5742 5743 165 5749 5751
mp 5739 5740 5752
intro 5753
mp 5711 5737 5754
intro 5755
mp 5714 5715 5756
intro 5757
mp 5698 2538 5758
intro 5759
= 253 331
imp 5761 89
all 5762
imp 5763 89
+ 5665 0
= 5765 259
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
imp 5764 5770
imp 5771 89
spec 5696 0 2538
spec 257 118 2538
mp 5764 2538 5774
* 259 190
+ 5776 0
= 5777 165
spec 5767 190 2538
* 331 6
+ 5780 0
= 5781 1
+ 264 259
+ 522 331
= 5784 1
+ 64 1
+ 64 165
= 5786 5787
= 1 331
= 1 165
refl 6
law 5791
subst 5790 6 259 2538 5792
refl 259
law 5794
subst 5789 259 6 5793 5795
+ 58 6
refl 5797
law 5798
subst 5788 6 259 5796 5799
subst 5785 5738 165 5752 5800
mulS 259 1
law 5802
add0 5776
law 5804
subst 5782 5776 5783 5803 5805
subst 5782 5783 165 5801 5806
mp 5778 5779 5807
intro 5808
mp 5769 5775 5809
intro 5810
mp 5772 5773 5811
intro 5812
mp 5698 2538 5813
intro 5814
mp 5700 5760 5815
intro 5816
dne 5817
mp 5698 2538 5818
intro 5819
gen 5820
mp 268 5682 5821
intro 5822
dne 5823
intro 5824
mp 263 2538 2538
intro 5826
intro 5827
mp 271 2538 5828
intro 5829
dne 5830
mp 263 5825 5831
mp 5676 2538 5832
intro 5833
gen 5834
mp 274 2538 5835
intro 5836
dne 5837
intro 5838
gen 5839
mp 5613 5660 5840
gen 5841
mp 277 5601 5842
intro 5843
imp 97 257
spec 172 0 2538
spec 5845 1 5846
spec 97 1 2538
mp 97 5847 5848
gen 5849
mp 258 5844 5850
intro 5851
mp 243 2538 2538
= 231 119
+ 1 118
= 5855 13
imp 5856 243
+ 1 133
= 5858 13
= 133 5
imp 5859 5860
all 5861
spec 46 17 2538
spec 5862 1 5863
spec 5857 118 5864
= 209 1
+ 133 5
= 13 5867
= 1 17
= 1 133
refl 118
law 5871
subst 5870 118 5 2538 5872
refl 5
law 5874
subst 5869 5 118 5873 5875
refl 119
law 5877
subst 5868 118 5 5876 5878
subst 5866 8 119 5879 2538
mp 5854 5865 5880
mp 244 5853 5881
intro 5882
intro 5883
+ 232 5
= 233 5885
= 5858 42
= 133 17
imp 5887 5888
+ 1 313
= 5890 13
= 313 5
imp 5891 5892
all 5893
spec 46 118 2538
spec 5894 5 5895
spec 5889 232 5896
= 217 1
* 1 1
+ 5899 17
+ 216 17
= 5900 5901
= 1 18
= 1 209
refl 231
law 5905
subst 5904 231 8 2538 5906
refl 8
law 5908
subst 5903 8 231 5907 5909
refl 5885
law 5911
subst 5902 231 8 5910 5912
subst 5898 235 5885 5913 2538
mp 5886 5897 5914
mp 243 5884 5915
intro 5916
= 217 4460
= 209 25
imp 5918 5919
= 393 235
= 391 8
imp 5921 5922
all 5923
+ 350 17
* 5925 5925
+ 5926 350
= 5927 235
= 5925 8
imp 5928 5929
all 5930
all 5931
spec 241 118 2538
spec 5932 17 5933
spec 5924 5 5934
spec 5920 1 5935
mp 236 5936 2538
mp 237 5917 5937
intro 5938
gen 5939
gen 5940
gen 5941
gen 5942
mp 252 5852 5943
intro 5944
+ 209 1
= 5946 18
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
= 235 233
s 221
+ 5953 1
= 5954 217
imp 5955 89
all 5956
imp 5957 89
s 233
+ 5959 1
= 5960 5
imp 5961 89
all 5962
imp 5963 89
= 221 1
imp 5965 89
imp 5964 5966
spec 186 235 2538
spec 5967 233 5968
s 18
+ 5970 1
= 5971 209
imp 5972 89
all 5973
imp 5974 89
s 231
+ 5976 1
+ 313 5
= 5977 5978
imp 5979 89
all 5980
imp 5981 89
* 5978 5978
+ 5983 313
= 5960 5984
imp 5985 89
all 5986
imp 5987 89
imp 5982 5988
+ 313 118
s 5990
+ 5991 1
= 5992 18
imp 5993 89
all 5994
imp 5995 89
* 5990 5990
+ 5997 313
s 5998
+ 5999 1
= 6000 221
imp 6001 89
all 6002
imp 6003 89
imp 5996 6004
all 6005
all 6006
spec 229 5 2538
spec 6007 1 6008
spec 227 118 6009
spec 5989 17 6010
= 8 231
imp 6012 89
= 19 209
imp 6014 89
all 6015
imp 6016 89
+ 231 1
= 6018 5
imp 6019 89
all 6020
imp 6021 89
= 18 1
imp 6023 89
= 5977 5
imp 6025 89
all 6026
imp 6027 89
imp 6024 6028
imp 6022 6029
spec 207 8 2538
spec 6030 231 6031
+ 391 1
= 6033 5
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
= 8 391
imp 6039 89
all 6040
imp 6041 89
imp 6038 6042
spec 203 231 2538
spec 6043 8 6044
mp 5951 6045 2538
mp 6017 6032 6046
subst 5903 8 231 2538 5909
mp 237 2538 6048
intro 6049
mp 6013 6047 6050
mp 5975 6011 6051
mp 5958 5969 6052
= 1 217
refl 233
law 6055
subst 6054 233 235 2538 6056
mp 5952 6053 6057
mp 89 2538 6058
intro 6059
s 393
+ 6061 1
= 6062 5
imp 6063 89
all 6064
imp 6065 89
imp 5898 89
imp 6066 6067
spec 186 233 2538
spec 6068 235 6069
s 391
+ 6071 1
= 6072 141
imp 6073 89
all 6074
imp 6075 89
* 141 141
+ 6077 118
= 6062 6078
imp 6079 89
all 6080
imp 6081 89
imp 6076 6082
s 930
+ 6084 1
= 6085 18
imp 6086 89
all 6087
imp 6088 89
s 932
+ 6090 1
= 6091 221
imp 6092 89
all 6093
imp 6094 89
imp 6089 6095
all 6096
+ 387 118
s 6098
+ 6099 1
= 6100 18
imp 6101 89
all 6102
imp 6103 89
* 6098 6098
+ 6105 387
s 6106
+ 6107 1
= 6108 221
imp 6109 89
all 6110
imp 6111 89
imp 6104 6112
all 6113
all 6114
spec 229 118 2538
spec 6115 17 6116
spec 6097 5 6117
spec 6083 1 6118
imp 237 89
imp 5866 89
= 6072 5
imp 6122 89
all 6123
imp 6124 89
imp 6121 6125
imp 6037 6126
spec 207 231 2538
spec 6127 8 6128
mp 5950 6129 2538
mp 6120 6130 2538
mp 215 6119 6131
mp 225 6070 6132
mp 236 6133 2538
mp 89 2538 6134
intro 6135
mp 5951 6060 6136
intro 6137
dne 6138
intro 6139
dne 6140
intro 6141
gen 6142
gen 6143
gen 6144
gen 6145
mp 242 5945 6146
intro 6147
+ 216 209
s 6149
+ 6150 1
= 6151 221
imp 6152 89
all 6153
imp 6154 89
= 219 6150
imp 6156 89
all 6157
imp 6158 89
+ 392 391
s 6160
= 6062 6161
imp 6162 89
all 6163
imp 6164 89
+ 6161 1
= 6166 5
imp 6167 89
all 6168
imp 6169 89
imp 6170 6066
imp 6165 6171
= 6091 17
imp 6173 89
all 6174
imp 6175 89
= 6091 5
imp 6177 89
all 6178
imp 6179 89
imp 114 6180
imp 6176 6181
all 6182
+ 232 231
s 6184
spec 131 5959 2538
spec 6183 6185 6186
spec 6172 235 6187
= 4405 6149
imp 6189 89
all 6190
imp 6191 89
+ 393 1
= 6193 5
imp 6194 89
all 6195
imp 6196 89
= 6062 6
imp 6198 89
all 6199
imp 6200 89
imp 6197 6201
spec 172 233 2538
spec 6202 6184 6203
= 134 209
imp 6205 89
all 6206
imp 6207 89
+ 216 1
= 6209 216
imp 6210 89
all 6211
imp 6212 89
+ 392 1
= 6214 392
imp 6215 89
all 6216
imp 6217 89
+ 313 1
= 6219 5
imp 6220 89
all 6221
imp 6222 89
+ 392 5
= 6193 6224
imp 6225 89
all 6226
imp 6227 89
imp 6223 6228
imp 6218 6229
+ 931 1
= 6231 931
imp 6232 89
all 6233
imp 6234 89
+ 931 17
+ 6236 1
+ 931 5
= 6237 6238
imp 6239 89
all 6240
imp 6241 89
imp 114 6242
imp 6235 6243
all 6244
+ 389 1
= 6246 118
imp 6247 89
all 6248
imp 6249 89
+ 389 17
+ 6251 1
= 6252 141
imp 6253 89
all 6254
imp 6255 89
imp 114 6256
imp 6250 6257
all 6258
all 6259
spec 150 232 2538
spec 6260 232 6261
spec 6245 118 6262
spec 6230 231 6263
spec 92 232 2538
mp 6213 6264 6265
= 6219 5978
imp 6267 89
all 6268
imp 6269 89
spec 103 118 2538
spec 6270 17 6271
mp 6208 6266 6272
mp 6192 6204 6273
mp 6159 6188 6274
* 210 210
+ 6276 1
= 6277 221
imp 6278 89
all 6279
imp 6280 89
= 6151 6276
imp 6282 89
all 6283
imp 6284 89
* 6071 6071
= 6166 6286
imp 6287 89
all 6288
imp 6289 89
+ 6286 1
= 6291 5
imp 6292 89
all 6293
imp 6294 89
imp 6295 6170
imp 6290 6296
+ 931 930
s 6298
+ 6299 1
= 6300 17
imp 6301 89
all 6302
imp 6303 89
= 6300 5
imp 6305 89
all 6306
imp 6307 89
imp 114 6308
imp 6304 6309
all 6310
* 5976 5976
spec 131 6185 2538
spec 6311 6312 6313
spec 6297 235 6314
+ 6185 231
= 6316 6312
spec 6283 231 2538
+ 6150 209
= 6319 1
* 17 17
* 17 118
* 118 118
+ 118 6323
+ 118 6324
+ 6322 6325
+ 6322 6326
+ 6321 6327
+ 17 6328
+ 17 6329
+ 51 6330
= 1 6276
= 6276 1
+ 17 118
+ 51 6334
* 6335 6335
+ 118 133
+ 51 6337
* 6338 6338
= 6339 1
+ 6322 6324
+ 6322 6341
+ 6321 6342
+ 17 6343
+ 6335 6344
* 118 133
* 133 133
+ 133 6347
+ 6346 6348
+ 6346 6349
+ 6323 6350
+ 118 6351
+ 6338 6352
= 6353 1
+ 6334 6344
+ 51 6355
+ 6337 6352
+ 51 6357
= 6358 253
= 6357 1
+ 118 6344
+ 17 6361
+ 133 6352
+ 118 6363
= 6364 119
= 6363 1
+ 118 6343
+ 17 6367
+ 133 6351
+ 118 6369
= 6370 119
= 6369 1
+ 118 6342
+ 6321 6373
+ 133 6350
+ 6323 6375
+ 6323 1
= 6376 6377
= 6375 1
+ 118 6341
+ 6322 6380
+ 133 6349
+ 6346 6382
+ 6346 1
= 6383 6384
+ 133 6384
+ 6346 134
= 6386 6387
+ 313 8
+ 5 6219
= 6389 6390
all 6391
spec 34 118 2538
spec 6392 6322 6393
spec 6388 6324 6394
refl 6381
law 6396
subst 6385 6380 6326 6395 6397
spec 6388 6341 6394
subst 6379 6381 6327 6398 6399
refl 6374
law 6401
subst 6378 6373 6327 6400 6402
+ 133 6377
+ 6323 134
= 6404 6405
spec 6392 6321 6393
spec 6406 6342 6407
subst 6372 6374 6328 6403 6408
refl 6368
law 6410
subst 6371 6367 6328 6409 6411
+ 133 119
+ 118 134
= 6413 6414
spec 6392 17 6393
spec 6415 6343 6416
subst 6366 6368 6329 6412 6417
refl 6362
law 6419
subst 6365 6361 6329 6418 6420
+ 6337 1
= 6422 6414
+ 5867 1
+ 133 8
= 6424 6425
all 6426
spec 23 17 2538
spec 6427 118 6428
spec 6423 6344 6429
subst 6360 6362 6330 6421 6430
refl 6356
law 6432
subst 6359 6355 6330 6431 6433
+ 6338 1
+ 51 6422
= 6435 6436
+ 51 5
+ 6438 1
+ 51 8
= 6439 6440
all 6441
spec 23 51 2538
spec 6442 6334 6443
spec 6437 6344 6444
subst 6354 6356 6331 6434 6445
* 51 6335
* 6334 6335
+ 6447 6448
* 51 6338
* 6337 6338
+ 6450 6451
= 6452 1
+ 6335 6448
+ 6338 6451
= 6455 6435
= 6451 1
+ 6321 6322
+ 17 6458
+ 6459 6341
+ 6323 6346
+ 118 6461
+ 6462 6349
= 6463 1
+ 6458 6341
+ 17 6465
+ 6461 6349
+ 118 6467
= 6468 119
+ 6461 1
+ 6323 6384
= 6470 6471
+ 6347 5
+ 6473 1
+ 6347 8
= 6474 6475
all 6476
spec 23 6321 2538
spec 6477 6322 6478
spec 6472 6341 6479
refl 6466
law 6481
subst 6469 6465 6343 6480 6482
+ 6462 1
+ 118 6470
= 6484 6485
spec 6427 6458 6428
spec 6486 6341 6487
subst 6464 6466 6344 6483 6488
* 17 6335
* 118 6335
+ 6490 6491
* 118 6338
* 133 6338
+ 6493 6494
= 6495 1
+ 6459 6491
+ 6462 6494
= 6498 6484
= 6494 1
+ 6322 6323
+ 118 6501
spec 6388 6323 6394
* 118 51
* 118 6334
+ 6504 6505
* 133 51
* 133 6337
+ 6507 6508
= 6509 1
+ 118 6505
+ 133 6508
= 6512 134
= 6508 1
+ 403 6323
* 133 118
+ 6516 6347
+ 1 6347
= 6517 6518
* 133 1
* 1 133
= 6520 6521
spec 66 118 2538
spec 6522 17 6523
refl 6515
law 6525
subst 6519 403 6322 6524 6526
* 133 119
+ 6516 6520
= 6528 6529
* 313 8
* 313 5
* 313 1
+ 6532 6533
= 6531 6534
all 6535
spec 74 118 2538
spec 6536 17 6537
spec 6530 118 6538
subst 6514 6515 6501 6527 6539
refl 6511
law 6541
subst 6513 6505 6501 6540 6542
+ 1 6508
= 6509 6544
spec 53 118 2538
refl 6506
law 6547
subst 6545 6504 118 6546 6548
subst 6510 6511 6502 6543 6549
* 133 253
+ 6507 6520
= 6551 6552
spec 6536 51 6537
spec 6553 6334 6554
subst 6500 6506 6502 6550 6555
subst 6500 6502 6341 6503 6556
refl 6497
law 6558
subst 6499 6491 6341 6557 6559
+ 1 6494
= 6495 6561
= 6493 1
* 17 51
* 17 6334
+ 6564 6565
* 118 6337
+ 6504 6567
= 6568 1
+ 17 6565
+ 118 6567
= 6571 119
* 118 119
* 118 1
+ 6323 6574
= 6573 6575
* 133 8
* 133 5
+ 6578 6520
= 6577 6579
all 6580
spec 74 17 2538
spec 6581 17 6582
spec 6576 118 6583
refl 6570
law 6585
subst 6572 6565 6458 6584 6586
+ 1 6567
= 6568 6588
spec 53 17 2538
refl 6566
law 6591
subst 6589 6564 17 6590 6592
subst 6569 6570 6459 6587 6593
* 118 253
+ 6504 6574
= 6595 6596
spec 6581 51 6582
spec 6597 6334 6598
subst 6563 6566 6459 6594 6599
refl 6492
law 6601
subst 6562 6490 6459 6600 6602
subst 6496 6497 6460 6560 6603
* 6337 1
+ 6574 6520
= 6605 6606
* 5867 1
+ 6520 59
= 6608 6609
all 6610
spec 80 17 2538
spec 6611 118 6612
spec 6607 6335 6613
subst 6457 6492 6460 6604 6614
subst 6457 6460 6344 6489 6615
refl 6454
law 6617
subst 6456 6448 6344 6616 6618
+ 1 6451
= 6452 6620
= 6450 1
* 51 51
* 51 6334
+ 6623 6624
* 51 6337
+ 6623 6626
= 6627 1
+ 51 6624
+ 51 6626
= 6630 253
= 6626 1
* 51 118
+ 4993 6633
* 51 133
+ 6633 6635
= 6636 1
+ 17 6633
+ 118 6635
= 6639 119
spec 56 118 2538
refl 6638
law 6642
subst 6640 6633 118 6641 6643
+ 1 6635
= 6636 6645
spec 56 17 2538
refl 6634
law 6648
subst 6646 4993 17 6647 6649
subst 6637 6638 6334 6644 6650
* 51 119
+ 6633 55
= 6652 6653
* 51 8
+ 316 55
= 6655 6656
all 6657
spec 74 51 2538
spec 6658 17 6659
spec 6654 118 6660
subst 6632 6634 6334 6651 6661
refl 6629
law 6663
subst 6631 6624 6334 6662 6664
+ 1 6626
= 6627 6666
spec 56 51 2538
refl 6625
law 6669
subst 6667 6623 51 6668 6670
subst 6628 6629 6335 6665 6671
* 51 253
+ 6623 55
= 6673 6674
spec 6658 51 6659
spec 6675 6334 6676
subst 6622 6625 6335 6672 6677
refl 6449
law 6679
subst 6621 6447 6335 6678 6680
subst 6453 6454 6345 6619 6681
* 6338 1
+ 55 6605
= 6683 6684
* 6438 1
+ 55 59
= 6686 6687
all 6688
spec 80 51 2538
spec 6689 6334 6690
spec 6685 6335 6691
subst 6340 6449 6345 6682 6692
subst 6340 6345 6331 6446 6693
* 6335 5976
* 6338 210
= 6696 6683
= 210 1
+ 6334 51
+ 6337 51
= 6700 1
+ 51 118
+ 17 6702
+ 118 253
+ 51 119
= 6704 6705
+ 5 134
= 6425 6707
all 6708
spec 34 17 2538
spec 6709 51 6710
spec 6706 118 6711
+ 118 51
+ 17 6713
+ 133 51
+ 118 6715
= 6716 119
= 134 5858
spec 15 118 2538
spec 6718 51 6719
refl 6714
law 6721
subst 6717 6713 6702 6720 6722
spec 6423 51 6429
subst 6701 6714 6703 6723 6724
subst 6701 6703 6335 6712 6725
s 6334
= 1 6700
+ 6334 0
s 6729
+ 6337 0
s 6731
= 6732 190
add0 6334
law 6734
refl 6730
law 6736
subst 6733 6729 6334 6735 6737
addS 6334 0
law 6739
subst 6701 6730 6727 6738 6740
refl 6699
law 6742
subst 6728 6699 6727 6741 6743
= 210 190
spec 6718 17 6719
refl 5976
law 6747
subst 6745 231 6334 6746 6748
subst 6698 6727 6699 6744 6749
subst 6698 6699 6335 6726 6750
refl 6695
law 6752
subst 6697 5976 6335 6751 6753
* 1 210
= 6276 6755
refl 6312
law 6757
subst 6756 5976 6335 6751 6758
subst 6333 6695 6336 6754 6759
subst 6333 6336 6331 6694 6760
subst 6332 6312 6331 6761 6758
+ 51 6344
+ 6763 6334
+ 51 6352
+ 6765 6337
= 6766 1
+ 6344 6334
+ 51 6768
+ 6352 6337
+ 51 6770
= 6771 253
= 6770 1
+ 6343 6334
+ 17 6774
+ 6351 6337
+ 118 6776
= 6777 119
= 6776 1
+ 17 6327
+ 6321 6780
+ 6323 119
+ 118 6377
= 6782 6783
+ 6347 1
+ 5 6785
= 6475 6786
all 6787
spec 34 6321 2538
spec 6788 17 6789
spec 6784 6327 6790
+ 6342 6334
+ 6321 6792
+ 6350 6337
+ 6323 6794
= 6795 6377
= 6794 1
+ 17 6326
+ 6322 6798
+ 6346 119
+ 118 6384
= 6800 6801
* 133 313
+ 6803 8
+ 6803 1
+ 5 6805
= 6804 6806
all 6807
spec 34 6322 2538
spec 6808 17 6809
spec 6802 6326 6810
+ 6341 6334
+ 6322 6812
+ 6349 6337
+ 6346 6814
= 6815 6384
= 6814 1
+ 17 6325
+ 6322 6818
spec 6802 6325 6810
+ 6324 6334
+ 6322 6821
+ 6348 6337
+ 6346 6823
= 6824 6384
= 6823 1
+ 17 6324
+ 118 6827
spec 6415 6324 6416
+ 6323 6334
+ 118 6830
+ 6347 6337
+ 133 6832
= 6833 134
= 6832 1
+ 6323 118
+ 17 6836
+ 6347 133
+ 118 6838
= 6839 119
= 6785 6518
spec 15 6323 2538
spec 6841 118 6842
refl 6837
law 6844
subst 6840 6836 6324 6843 6845
+ 6347 119
+ 118 6785
= 6847 6848
* 313 313
+ 6850 8
+ 6850 1
+ 5 6852
= 6851 6853
all 6854
spec 34 6323 2538
spec 6855 17 6856
spec 6849 118 6857
subst 6835 6837 6827 6846 6858
refl 6831
law 6860
subst 6834 6830 6827 6859 6861
+ 6348 1
+ 133 6785
= 6863 6864
+ 5978 1
= 6866 6389
all 6867
spec 23 118 2538
spec 6868 6323 6869
spec 6865 6334 6870
subst 6826 6831 6828 6862 6871
subst 6826 6828 6818 6829 6872
refl 6822
law 6874
subst 6825 6821 6818 6873 6875
+ 6349 1
+ 6346 6863
= 6877 6878
+ 6803 5
+ 6880 1
= 6881 6804
all 6882
spec 23 6322 2538
spec 6883 6324 6884
spec 6879 6334 6885
subst 6817 6822 6819 6876 6886
subst 6817 6819 6798 6820 6887
refl 6813
law 6889
subst 6816 6812 6798 6888 6890
+ 6350 1
+ 6346 6877
= 6892 6893
spec 6883 6341 6884
spec 6894 6334 6895
subst 6797 6813 6799 6891 6896
subst 6797 6799 6780 6811 6897
refl 6793
law 6899
subst 6796 6792 6780 6898 6900
+ 6351 1
+ 6323 6892
= 6902 6903
spec 6477 6342 6478
spec 6904 6334 6905
subst 6779 6793 6781 6901 6906
subst 6779 6781 6329 6791 6907
refl 6775
law 6909
subst 6778 6774 6329 6908 6910
+ 6352 1
+ 118 6902
= 6912 6913
spec 6427 6343 6428
spec 6914 6334 6915
subst 6773 6775 6330 6911 6916
refl 6769
law 6918
subst 6772 6768 6330 6917 6919
+ 6765 1
+ 51 6912
= 6921 6922
spec 6442 6344 6443
spec 6923 6334 6924
subst 6767 6769 6331 6920 6925
+ 6763 231
+ 6765 209
= 6928 6921
refl 6927
law 6930
subst 6929 231 6334 6746 6931
+ 1 209
= 6319 6933
= 6150 1
+ 6344 51
+ 6352 51
= 6937 1
+ 51 6343
+ 17 6939
spec 6706 6343 6711
+ 6343 51
+ 17 6942
+ 6351 51
+ 118 6944
= 6945 119
= 6944 1
+ 51 6342
+ 6321 6948
+ 6323 253
+ 51 6377
= 6950 6951
spec 6788 51 6789
spec 6952 6342 6953
+ 6342 51
+ 6321 6955
+ 6350 51
+ 6323 6957
= 6958 6377
= 6957 1
+ 51 6341
+ 6322 6961
+ 6346 253
+ 51 6384
= 6963 6964
spec 6808 51 6809
spec 6965 6341 6966
+ 6341 51
+ 6322 6968
+ 6349 51
+ 6346 6970
= 6971 6384
= 6970 1
+ 51 6324
+ 6322 6974
spec 6965 6324 6966
+ 6324 51
+ 6322 6977
+ 6348 51
+ 6346 6979
= 6980 6384
= 6979 1
+ 51 6323
+ 118 6983
+ 133 253
+ 51 134
= 6985 6986
spec 6392 51 6393
spec 6987 6323 6988
+ 6323 51
+ 118 6990
+ 6347 51
+ 133 6992
= 6993 134
spec 6841 51 6842
refl 6991
law 6996
subst 6994 6990 6983 6995 6997
spec 6865 51 6870
subst 6982 6991 6984 6998 6999
subst 6982 6984 6974 6989 7000
refl 6978
law 7002
subst 6981 6977 6974 7001 7003
spec 6879 51 6885
subst 6973 6978 6975 7004 7005
subst 6973 6975 6961 6976 7006
refl 6969
law 7008
subst 6972 6968 6961 7007 7009
spec 6894 51 6895
subst 6960 6969 6962 7010 7011
subst 6960 6962 6948 6967 7012
refl 6956
law 7014
subst 6959 6955 6948 7013 7015
spec 6904 51 6905
subst 6947 6956 6949 7016 7017
subst 6947 6949 6939 6954 7018
refl 6943
law 7020
subst 6946 6942 6939 7019 7021
spec 6914 51 6915
subst 6938 6943 6940 7022 7023
subst 6938 6940 6763 6941 7024
s 6344
= 1 6937
+ 6344 0
s 7028
+ 6352 0
s 7030
= 7031 190
add0 6344
law 7033
refl 7029
law 7035
subst 7032 7028 6344 7034 7036
addS 6344 0
law 7038
subst 6938 7029 7026 7037 7039
refl 6936
law 7041
subst 7027 6936 7026 7040 7042
= 6150 190
= 6149 1
+ 6322 6501
+ 6321 7046
+ 7047 6334
+ 6346 6347
+ 6346 7049
+ 6323 7050
+ 7051 6337
= 7052 1
+ 17 6342
+ 6321 7054
spec 6784 6342 6790
+ 7046 6334
+ 6321 7057
+ 7050 6337
+ 6323 7059
= 7060 6377
= 7059 1
+ 17 6341
+ 6322 7063
spec 6802 6341 6810
+ 6501 6334
+ 6322 7066
+ 7049 6337
+ 6346 7068
= 7069 6384
= 7068 1
+ 6322 6827
spec 6802 6324 6810
+ 6322 6830
+ 6346 6832
= 7075 6384
refl 7074
law 7077
subst 7076 6830 6827 6859 7078
+ 7049 1
+ 6346 6785
= 7080 7081
spec 6883 6323 6884
spec 7082 6334 7083
subst 7071 7074 7072 7079 7084
subst 7071 7072 7063 7073 7085
refl 7067
law 7087
subst 7070 7066 7063 7086 7088
+ 7050 1
+ 6346 7080
= 7090 7091
spec 6883 6501 6884
spec 7092 6334 7093
subst 7062 7067 7064 7089 7094
subst 7062 7064 7054 7065 7095
refl 7058
law 7097
subst 7061 7057 7054 7096 7098
+ 7051 1
+ 6323 7090
= 7100 7101
spec 6477 7046 6478
spec 7102 6334 7103
subst 7053 7058 7055 7099 7104
subst 7053 7055 6344 7056 7105
+ 7047 231
+ 7051 209
= 7108 7100
refl 7107
law 7110
subst 7109 231 6334 6746 7111
= 6149 6933
= 216 1
* 6334 6334
* 6337 6337
= 7116 1
+ 6458 6501
spec 6472 6501 6479
+ 6565 6505
+ 6567 6508
= 7121 1
+ 6458 6505
+ 6461 6508
= 7124 6470
refl 7123
law 7126
subst 7125 6505 6501 6540 7127
= 7121 6544
refl 7120
law 7130
subst 7129 6565 6458 6584 7131
subst 7122 7123 7118 7128 7132
spec 6607 6334 6613
subst 7117 7120 7118 7133 7134
subst 7117 7118 7047 7119 7135
* 6334 231
* 6337 209
= 7138 6605
refl 7137
law 7140
subst 7139 231 6334 6746 7141
* 1 209
= 216 7143
refl 232
law 7145
subst 7144 231 6334 6746 7146
subst 7114 7137 7115 7142 7147
subst 7114 7115 7047 7136 7148
refl 6184
law 7150
subst 7113 232 7047 7149 7151
subst 7045 7107 7048 7112 7152
subst 7045 7048 6344 7106 7153
refl 6185
law 7155
subst 7044 6184 6344 7154 7156
subst 6935 7026 6936 7043 7157
subst 6935 6936 6763 7025 7158
refl 6316
law 7160
subst 6934 6185 6763 7159 7161
subst 6320 6927 6764 6932 7162
subst 6320 6764 6331 6926 7163
subst 6320 6331 6312 6762 7164
mp 6317 6318 7165
intro 7166
mp 6285 6315 7167
+ 220 1
= 7169 221
imp 7170 89
all 7171
imp 7172 89
= 6277 220
imp 7174 89
all 7175
imp 7176 89
= 6291 232
imp 7178 89
all 7179
imp 7180 89
+ 232 1
= 7182 5
imp 7183 89
all 7184
imp 7185 89
imp 7186 6295
imp 7181 7187
* 6084 6084
+ 7189 1
= 7190 17
imp 7191 89
all 7192
imp 7193 89
= 7190 5
imp 7195 89
all 7196
imp 7197 89
imp 114 7198
imp 7194 7199
all 7200
spec 131 6312 2538
spec 7201 234 7202
spec 7188 235 7203
= 6072 231
imp 7205 89
all 7206
imp 7207 89
* 231 5
= 6291 7209
imp 7210 89
all 7211
imp 7212 89
imp 6125 7213
imp 7208 7214
= 6085 209
imp 7216 89
all 7217
imp 7218 89
* 6084 17
+ 7220 1
* 209 5
= 7221 7222
imp 7223 89
all 7224
imp 7225 89
imp 114 7226
imp 7219 7227
all 7228
s 388
+ 7230 1
= 7231 118
imp 7232 89
all 7233
imp 7234 89
* 7230 17
+ 7236 1
= 7237 154
imp 7238 89
all 7239
imp 7240 89
imp 114 7241
imp 7235 7242
all 7243
all 7244
spec 163 5976 2538
spec 7245 8 7246
spec 7229 5976 7247
spec 7215 8 7248
mp 215 7249 2538
mp 215 7250 2538
mp 7177 7204 7251
= 7182 5885
imp 7253 89
all 7254
imp 7255 89
spec 103 234 2538
spec 7256 5 7257
mp 7173 7252 7258
mp 6281 7168 7259
mp 6155 6275 7260
intro 7261
gen 7262
gen 7263
gen 7264
gen 7265
mp 230 6148 7266
intro 7267
= 349 17
imp 7269 89
all 7270
imp 7271 89
spec 195 1 2538
mp 189 7273 2538
= 332 118
imp 7275 89
all 7276
imp 7277 89
spec 7276 1 2538
+ 331 5
= 7280 1
= 1 118
= 1 139
refl 141
law 7284
subst 7283 141 17 2538 7285
refl 17
law 7287
subst 7282 17 141 7286 7288
= 7280 134
subst 5869 5 190 2538 5875
+ 51 5855
+ 118 190
+ 133 6
= 1 7294
= 7294 1
+ 133 6438
= 7297 1
+ 51 5867
= 7299 253
spec 6718 1 6719
refl 6705
law 7302
subst 7300 119 5855 7301 7303
spec 6987 1 6988
subst 7298 6705 7292 7304 7305
= 7294 134
= 6 1
+ 1 51
spec 15 1 2538
spec 14 51 7310
+ 5 51
= 1 7312
= 7312 1
+ 1 0
s 7315
+ 5 0
s 7317
= 7318 190
add0 1
law 7320
refl 7316
law 7322
subst 7319 7315 1 7321 7323
addS 1 0
law 7325
subst 7314 7316 190 7324 7326
refl 7309
law 7328
subst 7313 7309 190 7327 7329
subst 7308 7309 253 7311 7330
refl 7293
law 7332
subst 7307 190 253 7331 7333
subst 7296 6704 7292 7306 7334
subst 7295 7293 7292 7335 7333
+ 6702 1
+ 51 133
+ 7338 5
= 7339 1
+ 7338 1
= 7341 6986
spec 6442 118 6443
spec 7342 1 7343
subst 7340 6705 7292 7304 7344
= 7280 13
= 331 1
= 1 6715
= 6715 1
+ 118 0
s 7350
+ 133 0
s 7352
= 7353 190
add0 118
law 7355
refl 7351
law 7357
subst 7354 7350 118 7356 7358
addS 118 0
law 7360
subst 7349 7351 259 7359 7361
refl 6713
law 7363
subst 7348 6713 259 7362 7364
subst 7347 6713 6702 6720 7365
refl 349
law 7367
subst 7346 259 6702 7366 7368
subst 7281 7337 7292 7345 7369
subst 7281 7292 7293 7336 7370
subst 7290 190 5 7291 7371
subst 7281 141 17 7289 7372
mp 7269 7279 7373
intro 7374
mp 7278 2538 7375
intro 7376
gen 7377
mp 193 7274 7378
intro 7379
dne 7380
mp 7272 2538 7381
intro 7382
= 118 1
= 118 119
= 1 5
refl 1
law 7387
subst 7386 1 0 2538 7388
= 1 7350
+ 17 0
add0 17
law 7392
refl 7391
law 7394
subst 7390 7391 17 7393 7395
subst 7385 0 1 7389 7396
subst 7384 25 5 2538 7397
mp 37 2538 7398
intro 7399
dne 7400
mp 7272 2538 7401
intro 7402
mp 189 7383 7403
intro 7404
dne 7405
mp 7272 2538 7406
intro 7407
gen 7408
mp 113 2538 7409
intro 7410
dne 7411
intro 7412
intro 7413
gen 7414
gen 7415
mp 208 7268 7416
intro 7417
imp 183 89
= 8 165
imp 7420 89
all 7421
imp 7422 89
imp 7419 7423
all 7424
imp 203 7425
all 7426
imp 97 89
= 8 0
imp 7429 89
all 7430
imp 7431 89
imp 7428 7432
all 7433
ind 203
mp 97 2538 5848
intro 7436
dne 7437
intro 7438
gen 7439
mp 7434 7435 7440
= 25 259
imp 7442 89
all 7443
imp 7444 89
= 8 331
imp 7446 89
all 7447
imp 7448 89
= 8 118
imp 7450 89
all 7451
imp 7452 89
spec 172 1 2538
spec 171 17 7454
imp 127 89
= 134 5
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
= 8 133
imp 7462 89
all 7463
imp 7464 89
imp 7461 7465
spec 7466 1 2538
= 332 6
imp 7468 89
all 7469
imp 7470 89
imp 7460 7471
spec 172 17 2538
spec 7472 1 7473
mp 127 7474 2538
subst 5216 190 5 7291 7475
mp 7272 2538 7476
intro 7477
mp 7456 7467 7478
mp 7453 7455 7479
subst 7449 190 5 7291 7480
mp 7445 2538 7481
intro 7482
gen 7483
mp 193 7274 7484
intro 7485
dne 7486
mp 7423 2538 7487
intro 7488
= 8 259
imp 7490 89
all 7491
imp 7492 89
spec 97 6 2538
subst 7493 0 1 7389 7494
mp 7423 2538 7495
intro 7496
mp 189 7489 7497
intro 7498
dne 7499
intro 7500
gen 7501
intro 7502
gen 7503
mp 7427 7441 7504
mp 204 7418 7505
intro 7506
= 190 0
imp 7508 89
= 6 190
imp 7510 89
all 7511
imp 7512 89
imp 7509 7513
imp 195 7514
all 7515
= 0 0
imp 7517 89
= 0 190
imp 7519 89
all 7520
imp 7521 89
imp 7518 7522
ind 195
refl 0
law 7525
mp 7517 2538 7526
intro 7527
dne 7528
intro 7529
mp 7523 7524 7530
= 190 190
spec 7511 1 2538
refl 190
law 7534
mp 7532 7533 7535
intro 7536
intro 7537
intro 7538
gen 7539
mp 7516 7531 7540
mp 196 7507 7541
intro 7542
= 166 17
imp 7544 89
all 7545
imp 7546 89
spec 178 5 2538
imp 114 5723
imp 7272 7549
= 332 17
imp 7551 89
all 7552
imp 7553 89
imp 114 5216
imp 7554 7555
all 7556
spec 131 6 2538
spec 7557 1 7558
spec 7550 5 7559
mp 183 7560 2538
spec 116 1 2538
spec 115 5 7562
subst 5869 5 1 2538 5875
mp 7386 7563 7564
mp 201 7561 7565
mp 7547 7548 7566
intro 7567
intro 7568
gen 7569
gen 7570
mp 187 7543 7571
intro 7572
nz 1
law 7574
+ 5 190
= 7576 7317
+ 1 6
= 7578 7315
= 6 0
imp 7579 7580
+ 1 165
= 7582 13
= 165 5
imp 7583 7584
all 7585
spec 46 190 2538
spec 7586 0 7587
spec 7581 5 7588
+ 17 6
= 7590 1
+ 165 5
= 7592 1
= 1 7391
add0 5
law 7595
refl 7317
law 7597
subst 7594 7317 5 7596 7598
subst 7593 5 7317 7599 2538
+ 51 13
= 1 7592
+ 51 17
+ 7603 5
= 7604 1
+ 51 18
= 7606 253
= 25 42
spec 15 5 2538
spec 7608 1 7609
refl 6440
law 7611
subst 7607 8 13 7610 7612
+ 7603 1
+ 51 25
= 7614 7615
spec 6442 5 6443
spec 7616 1 7617
subst 7605 6440 7601 7613 7618
= 7592 13
spec 7608 51 7609
+ 17 51
= 1 7622
= 7622 1
s 7391
= 7625 190
refl 7318
law 7627
subst 7626 7317 5 7596 7628
addS 5 0
law 7630
subst 7624 7318 6 7629 7631
refl 7312
law 7633
subst 7623 7312 6 7632 7634
subst 5724 7312 6438 7621 7635
refl 7
law 7637
subst 7620 6 6438 7636 7638
subst 7593 6439 7601 7619 7639
subst 7602 7 7601 7640 7638
+ 5 253
+ 17 6438
= 7643 1
+ 17 253
= 7645 7615
+ 118 8
+ 5 119
= 7647 7648
all 7649
spec 34 5 2538
spec 7650 51 7651
spec 7646 1 7652
subst 7644 6440 7601 7613 7653
= 7590 25
refl 7576
law 7656
subst 7655 190 253 7331 7657
subst 7591 7642 7601 7654 7658
subst 7591 7601 7 7641 7659
subst 7591 7 7317 7600 7660
mp 7577 7589 7661
mp 7508 7575 7662
mp 89 2538 7663
intro 7664
gen 7665
mp 176 2538 7666
intro 7667
dne 7668
intro 7669
gen 7670
mp 179 7573 7671
intro 7672
= 349 165
imp 7674 89
all 7675
imp 7676 89
spec 7675 1 2538
+ 259 5
= 7679 190
= 1 141
refl 25
law 7682
subst 7681 25 5 2538 7683
subst 5869 5 25 7684 5875
= 7679 1
+ 51 42
s 25
s 141
= 1 7689
= 7689 1
+ 42 51
+ 5 118
+ 7693 51
= 7694 1
+ 1 7603
= 7642 6440
spec 34 1 2538
spec 33 51 7698
spec 7697 17 7699
+ 1 7622
+ 5 6713
= 7702 8
= 119 5855
spec 15 17 2538
spec 7704 51 7705
refl 7701
law 7707
subst 7703 7622 7603 7706 7708
+ 7693 1
= 7710 7648
spec 23 1 2538
spec 22 17 7712
spec 7711 51 7713
subst 7695 7701 7696 7709 7714
subst 7695 7696 7687 7700 7715
s 42
= 1 7694
+ 42 0
s 7719
+ 7693 0
s 7721
= 7722 190
add0 42
law 7724
refl 7720
law 7726
subst 7723 7719 42 7725 7727
addS 42 0
law 7729
subst 7695 7720 7717 7728 7730
refl 7692
law 7732
subst 7718 7692 7717 7731 7733
= 7689 190
spec 7704 1 7705
refl 7688
law 7737
subst 7735 25 42 7736 7738
subst 7691 7717 7692 7734 7739
subst 7691 7692 7687 7716 7740
subst 7690 7688 7687 7741 7738
+ 6702 5
= 7743 1
+ 51 141
= 7745 253
refl 7615
law 7747
subst 7746 25 42 7736 7748
= 7337 6705
spec 6442 17 6443
spec 7750 1 7751
subst 7744 7615 7687 7749 7752
= 7679 13
= 259 1
= 1 6713
= 6713 1
= 7351 190
refl 7625
law 7759
subst 7758 7391 17 7393 7760
addS 17 0
law 7762
subst 7757 7625 165 7761 7763
refl 7622
law 7765
subst 7756 7622 165 7764 7766
subst 7755 7622 7603 7706 7767
refl 166
law 7769
subst 7754 165 7603 7768 7770
subst 7686 7614 7687 7753 7771
subst 7686 7687 7688 7742 7772
subst 7680 25 5 7685 7773
mp 167 7678 7774
intro 7775
mp 7677 2538 7776
intro 7777
gen 7778
mp 113 2538 7779
intro 7780
dne 7781
intro 7782
gen 7783
gen 7784
mp 173 7673 7785
intro 7786
* 313 118
+ 7788 1
= 7789 152
imp 7790 89
all 7791
imp 7792 89
* 350 133
+ 7794 1
= 7795 7788
imp 7796 89
all 7797
imp 7798 89
* 5 118
+ 7800 6520
+ 7788 7801
= 7802 152
spec 7797 7801 2538
* 17 133
+ 7805 64
+ 7794 7806
= 7807 4288
= 1 313
= 1 5925
refl 5978
law 7811
subst 7810 5978 133 2538 7812
refl 133
law 7814
subst 7809 133 5978 7813 7815
* 5925 5
+ 7805 7817
+ 7794 7818
* 5925 1
= 7819 7820
= 1 5867
subst 7822 119 17 2538 5878
subst 7282 17 119 7823 7288
= 7819 1
* 1 313
* 118 313
+ 7800 7827
+ 7826 7828
+ 64 7829
* 5978 119
* 5925 5867
= 1 7832
= 7832 1
+ 5 313
* 7835 5855
+ 17 350
+ 5 133
* 7837 7838
= 7839 1
+ 64 7800
+ 7826 7827
+ 7841 7842
* 5 17
+ 7844 7805
* 5 350
* 133 350
+ 7846 7847
+ 7845 7848
= 7849 1
+ 7800 7842
+ 64 7851
+ 7805 7848
+ 7844 7853
+ 7844 1
= 7854 7855
+ 7846 1
+ 7805 7857
+ 7805 1
+ 7846 7859
= 7858 7860
+ 7827 8
+ 7827 1
+ 5 7863
= 7862 7864
all 7865
spec 34 7800 2538
spec 7866 7826 7867
spec 7861 7827 7868
refl 7852
law 7870
subst 7856 7851 7829 7869 7871
+ 7845 1
+ 7844 7859
= 7873 7874
+ 6322 5
+ 7876 1
+ 6322 8
= 7877 7878
all 7879
spec 23 64 2538
spec 7880 7800 7881
spec 7875 7842 7882
subst 7850 7852 7830 7872 7883
* 5 5855
* 313 5855
+ 7885 7886
* 17 7838
* 350 7838
+ 7888 7889
= 7890 1
+ 7841 7886
+ 7845 7889
= 7893 7873
= 7889 1
+ 6533 7788
* 350 5
+ 7897 7794
= 7898 1
+ 7826 7788
+ 7846 7794
= 7901 7857
* 350 1
* 1 350
= 7903 7904
spec 66 313 2538
spec 7905 118 7906
refl 7900
law 7908
subst 7902 7788 7827 7907 7909
+ 1 7794
= 7898 7911
spec 7905 1 7906
refl 7896
law 7914
subst 7912 6533 7826 7913 7915
subst 7899 7900 7842 7910 7916
* 350 8
+ 7897 7903
= 7918 7919
* 387 8
* 387 5
* 387 1
+ 7922 7923
= 7921 7924
all 7925
spec 74 313 2538
spec 7926 1 7927
spec 7920 118 7928
subst 7895 7896 7842 7917 7929
refl 7892
law 7931
subst 7894 7886 7842 7930 7932
+ 1 7889
= 7890 7934
= 7888 1
+ 59 7800
+ 69 7805
+ 1 7805
= 7938 7939
* 1 17
= 70 7941
spec 66 5 2538
spec 7942 1 7943
refl 7937
law 7945
subst 7940 59 64 7944 7946
* 118 8
+ 154 6574
= 7948 7949
all 7950
spec 74 5 2538
spec 7951 1 7952
spec 72 118 7953
subst 7936 7937 7841 7947 7954
refl 7887
law 7956
subst 7935 7885 7841 7955 7957
subst 7891 7892 7843 7933 7958
* 7837 1
+ 70 7903
= 7960 7961
* 141 1
+ 6574 59
= 7963 7964
all 7965
spec 80 5 2538
spec 7966 313 7967
spec 7962 5855 7968
subst 7840 7887 7843 7959 7969
subst 7840 7843 7830 7884 7970
* 7835 119
* 7837 5867
= 7973 7960
refl 7972
law 7975
subst 7974 119 5855 7301 7976
* 1 5867
= 7832 7978
+ 350 1
+ 1 350
= 7980 7981
spec 15 313 2538
spec 7982 5 7983
refl 7831
law 7985
subst 7979 5978 7835 7984 7986
subst 7834 7972 7836 7977 7987
subst 7834 7836 7830 7971 7988
subst 7833 7831 7830 7989 7986
+ 7826 7800
+ 64 7991
+ 7827 7992
+ 7846 7805
+ 7844 7994
+ 7847 7995
= 7996 1
+ 7827 7991
+ 64 7998
+ 7847 7994
+ 7844 8000
= 8001 7855
= 8000 1
+ 7827 7800
+ 7826 8004
+ 7847 7805
+ 7846 8006
= 8007 7857
+ 7847 1
+ 1 7847
= 8009 8010
spec 15 7827 2538
spec 8011 7800 8012
refl 8005
law 8014
subst 8008 8004 7828 8013 8015
+ 7847 7857
+ 7846 8009
= 8017 8018
* 313 387
+ 8020 8
+ 8020 1
+ 5 8022
= 8021 8023
all 8024
spec 34 7827 2538
spec 8025 7826 8026
spec 8019 7800 8027
subst 8003 8005 7829 8016 8028
refl 7999
law 8030
subst 8002 7998 7829 8029 8031
+ 7847 7855
+ 7844 8009
= 8033 8034
spec 8025 64 8026
spec 8035 7991 8036
subst 7997 7999 7830 8032 8037
* 5978 1
+ 7800 8039
+ 7827 8040
+ 7847 7818
= 8042 8009
= 7818 1
+ 64 7826
+ 7800 8045
+ 7844 7846
+ 7805 8047
= 8048 1
+ 7800 7826
+ 64 8050
+ 7805 7846
+ 7844 8052
= 8053 7855
= 7859 7939
spec 15 7800 2538
spec 8055 7826 8056
refl 8051
law 8058
subst 8054 8050 7991 8057 8059
+ 7805 7855
= 8061 7874
spec 7866 64 7867
spec 8062 7826 8063
subst 8049 8051 7992 8060 8064
= 7818 7859
= 7817 1
* 7835 1
* 7837 5
= 8069 1
+ 59 6533
+ 69 7897
= 8072 1
+ 64 6533
+ 7844 7897
= 8075 7855
refl 8074
law 8077
subst 8076 6533 7826 7913 8078
+ 1 7897
= 8072 8080
refl 8071
law 8082
subst 8081 59 64 7944 8083
subst 8073 8074 8045 8079 8084
spec 7962 1 7968
subst 8070 8071 8045 8085 8086
= 7817 64
refl 8039
law 8089
subst 8088 5978 7835 7984 8090
subst 8067 8068 8045 8087 8091
refl 8040
law 8093
subst 8066 8039 8045 8092 8094
subst 8044 8046 7992 8065 8095
refl 8041
law 8097
subst 8043 8040 7992 8096 8098
+ 1 7818
= 7819 8100
+ 7788 8040
refl 8102
law 8103
subst 8101 7788 7827 7907 8104
subst 7825 8041 7993 8099 8105
subst 7825 7993 7830 8038 8106
subst 7825 7830 7831 7990 8107
subst 7821 119 17 7824 8108
subst 7808 5978 133 7816 8109
mp 7803 7804 8110
intro 8111
mp 7799 2538 8112
intro 8113
gen 8114
mp 122 2538 8115
intro 8116
dne 8117
mp 7793 2538 8118
intro 8119
gen 8120
mp 137 2538 8121
intro 8122
dne 8123
intro 8124
intro 8125
gen 8126
gen 8127
gen 8128
gen 8129
mp 164 7787 8130
intro 8131
+ 5990 1
= 8133 139
imp 8134 89
all 8135
imp 8136 89
+ 350 133
+ 8138 1
= 8139 5990
imp 8140 89
all 8141
imp 8142 89
+ 5990 8
= 8144 139
spec 8141 8 2538
+ 8138 18
= 8147 5855
+ 5925 1
= 8147 8149
= 8147 1
+ 118 313
+ 5 8152
+ 1 8153
+ 5978 119
+ 5925 5867
= 1 8156
= 8156 1
+ 7835 5855
+ 7837 7838
= 8160 1
+ 1 8152
+ 5 8162
spec 7650 1 7651
spec 32 8152 8164
+ 313 5855
+ 5 8166
+ 350 7838
+ 17 8168
= 8169 25
= 8168 1
+ 1 5990
+ 5 8138
= 8173 8
spec 7982 118 7983
refl 8172
law 8176
subst 8174 5990 8152 8175 8177
+ 350 8
+ 5 7980
= 8179 8180
+ 387 8
+ 5 5199
= 8182 8183
all 8184
spec 34 313 2538
spec 8185 1 8186
spec 8181 118 8187
subst 8171 8172 8162 8178 8188
refl 8167
law 8190
subst 8170 8166 8162 8189 8191
+ 7837 1
+ 17 7980
= 8193 8194
+ 141 1
= 8196 7647
all 8197
spec 23 5 2538
spec 8198 313 8199
spec 8195 5855 8200
subst 8161 8167 8163 8192 8201
subst 8161 8163 8154 8165 8202
+ 7835 119
+ 7837 5867
= 8205 8193
refl 8204
law 8207
subst 8206 119 5855 7301 8208
+ 1 5867
= 8156 8210
refl 8155
law 8212
subst 8211 5978 7835 7984 8213
subst 8158 8204 8159 8209 8214
subst 8158 8159 8154 8203 8215
subst 8157 8155 8154 8216 8213
+ 8152 13
+ 133 350
+ 5 17
+ 8219 8220
= 8221 1
+ 1 7835
+ 118 8223
+ 5 7837
+ 133 8225
= 8226 1
+ 118 7835
+ 1 8228
+ 133 7837
+ 5 8230
= 8231 8
+ 133 25
+ 17 134
= 8233 8234
spec 6392 5 6393
spec 8235 313 8236
refl 8229
law 8238
subst 8232 8228 8153 8237 8239
spec 6392 1 6393
spec 6708 7835 8241
subst 8227 8229 8154 8240 8242
+ 313 13
+ 118 8244
+ 350 8220
+ 133 8246
= 8247 134
= 8246 1
+ 1 5978
+ 5 5925
= 8251 8
refl 8250
law 8253
subst 8252 5978 7835 7984 8254
spec 8181 5 8187
subst 8249 8250 8223 8255 8256
refl 8245
law 8258
subst 8248 8244 8223 8257 8259
+ 8219 1
+ 133 7980
= 8261 8262
spec 6868 313 6869
spec 8263 13 8264
subst 8222 8245 8224 8260 8265
subst 8222 8224 8154 8243 8266
+ 8152 8
+ 8219 18
= 8269 8261
refl 8268
law 8271
subst 8270 8 13 7610 8272
+ 1 18
= 8147 8274
refl 8144
law 8276
subst 8275 5990 8152 8175 8277
subst 8151 8268 8218 8273 8278
subst 8151 8218 8154 8267 8279
subst 8151 8154 8155 8217 8280
subst 8150 119 17 7824 8281
subst 8148 5978 133 7816 8282
mp 8145 8146 8283
intro 8284
mp 8143 2538 8285
intro 8286
gen 8287
mp 122 2538 8288
intro 8289
dne 8290
mp 8137 2538 8291
intro 8292
gen 8293
mp 137 2538 8294
intro 8295
dne 8296
intro 8297
intro 8298
gen 8299
gen 8300
gen 8301
gen 8302
mp 151 8132 8303
intro 8304
= 134 17
imp 8306 89
all 8307
imp 8308 89
= 6219 118
imp 8310 89
all 8311
imp 8312 89
= 6425 17
spec 8311 8 2538
+ 313 18
= 8316 1
= 8316 13
+ 313 17
= 1 8319
refl 5867
law 8321
subst 8320 5867 118 2538 8322
subst 5870 118 5867 8323 5872
+ 1 7838
+ 8319 5
= 1 8326
= 8326 1
+ 7838 1
+ 17 313
+ 8330 5
= 8331 1
+ 5 5858
spec 32 133 8164
+ 17 5978
= 8335 25
= 6219 5890
spec 15 133 2538
spec 8337 1 8338
refl 6707
law 8340
subst 8336 134 5858 8339 8341
+ 8330 1
+ 17 6219
= 8343 8344
spec 8198 133 8199
spec 8345 1 8346
subst 8332 6707 8333 8342 8347
subst 8332 8333 8325 8334 8348
= 8326 13
spec 8337 5 8338
refl 6424
law 8352
subst 8350 5867 7838 8351 8353
subst 8328 8329 8325 8349 8354
subst 8327 6424 8325 8355 8353
+ 133 13
+ 313 8220
= 8358 1
+ 5 8319
= 8360 8
refl 8210
law 8362
subst 8361 5867 7838 8351 8363
all 8181
spec 34 133 2538
spec 8365 1 8366
spec 6391 5 8367
subst 8359 8210 8325 8364 8368
= 8316 6219
refl 6425
law 8371
subst 8370 8 13 7610 8372
subst 8317 8357 8325 8369 8373
subst 8317 8325 6424 8356 8374
subst 8318 5867 118 8324 8375
subst 8317 119 17 7824 8376
mp 8314 8315 8377
intro 8378
mp 8313 2538 8379
intro 8380
gen 8381
mp 122 2538 8382
intro 8383
dne 8384
mp 8309 2538 8385
intro 8386
gen 8387
mp 122 2538 8388
intro 8389
dne 8390
intro 8391
intro 8392
gen 8393
gen 8394
gen 8395
mp 132 8305 8396
intro 8397
= 7317 1
spec 112 0 2538
= 7391 1
subst 8401 5 1 2538 7596
mp 8399 8400 8402
intro 8403
intro 8404
gen 8405
gen 8406
mp 117 8398 8407
intro 8408
= 7309 190
spec 106 51 2538
= 1 6
subst 8412 190 253 7331 7535
subst 7314 253 190 8413 7311
mp 8410 8411 8414
intro 8415
gen 8416
mp 109 8409 8417
intro 8418
= 8 8
spec 100 1 2538
mp 8420 8421 5909
intro 8422
gen 8423
gen 8424
mp 104 8419 8425
intro 8426
spec 95 1 2538
spec 3 1 2538
mp 3 8428 8429
intro 8430
gen 8431
mp 98 8427 8432
intro 8433
= 7315 1
spec 90 0 2538
mp 8435 8436 7321
intro 8437
gen 8438
mp 93 8434 8439
intro 8440
* 69 190
* 5 190
* 17 8443
= 8442 8444
imp 84 8445
all 8446
* 59 0
* 1 0
* 5 8449
= 8448 8450
ind 84
* 69 0
= 8453 1
= 0 1
* 5 0
* 17 0
= 8457 70
= 1 8456
mul0 1
law 8460
refl 8449
law 8462
subst 8459 8449 0 8461 8463
refl 8456
law 8465
subst 8458 0 8449 8464 8466
= 1 8457
mul0 5
law 8469
subst 8468 8456 0 8470 8466
subst 8455 8456 8450 8467 8471
mul0 59
law 8473
subst 8454 0 8450 8472 8474
mp 8451 8452 8475
* 403 6
= 8477 1
+ 82 69
* 403 5
+ 8480 403
= 8481 1
+ 83 69
* 118 69
+ 8484 403
= 8485 1
+ 59 5
* 17 8487
+ 69 17
* 118 8489
= 8490 6574
* 17 6
= 1 8492
mulS 5 1
law 8494
refl 8443
law 8496
subst 8493 8443 8487 8495 8497
refl 8488
law 8499
subst 8491 8487 8443 8498 8500
= 1 8490
+ 69 1
* 118 8503
+ 8484 6574
= 8504 8505
spec 6581 59 6582
spec 8506 5 8507
subst 8502 8488 8483 8508 8500
subst 8486 8488 8444 8501 8509
+ 1 403
= 8481 8511
refl 8479
law 8513
subst 8512 82 83 2538 8514
subst 8482 8483 8444 8510 8515
mulS 69 1
law 8517
subst 8478 8479 8444 8516 8518
intro 8519
gen 8520
mp 8447 8476 8521
gen 8522
gen 8523
mp 87 8441 8524
intro 8525
= 7209 1
* 1 18
* 5 231
= 8529 1
+ 7941 64
+ 7800 7844
= 8532 1
+ 70 64
+ 154 7844
+ 154 1
= 8535 8536
spec 66 1 2538
spec 65 5 8538
refl 8534
law 8540
subst 8537 64 59 8539 8541
+ 1 7844
= 8532 8543
spec 65 17 8538
refl 8531
law 8546
subst 8544 7941 70 8545 8547
subst 8533 8534 77 8542 8548
* 5 119
+ 7800 59
= 8550 8551
spec 74 1 2538
spec 73 17 8553
spec 8552 5 8554
subst 8530 8531 77 8549 8555
* 231 1
* 1 231
= 8557 8558
spec 66 18 2538
spec 8559 1 8560
subst 8527 8528 77 8556 8561
gen 8562
gen 8563
gen 8564
mp 81 8526 8565
intro 8566
* 17 7576
* 17 190
+ 69 8569
= 8568 8570
imp 72 8571
all 8572
* 5 7315
+ 59 8456
= 8574 8575
ind 72
* 17 7317
= 8578 1
= 69 1
+ 59 0
+ 69 0
= 8582 8503
refl 8581
law 8584
subst 8583 0 8456 8471 8585
= 1 8582
add0 59
law 8588
subst 8587 8581 59 8589 8585
subst 8580 8581 8575 8586 8590
= 8578 70
refl 8574
law 8593
subst 8592 7315 1 7321 8594
subst 8579 59 8575 8591 8595
mp 8576 8577 8596
* 118 7590
= 8598 1
* 17 9
* 118 5970
= 8601 1
+ 68 17
* 118 18
+ 8604 118
= 8605 1
+ 71 17
+ 403 154
+ 8608 118
= 8609 1
+ 70 17
+ 69 8611
+ 154 118
+ 403 8613
+ 403 1
= 8614 8615
* 118 6
= 1 8617
mulS 17 1
law 8619
refl 8569
law 8621
subst 8618 8569 8611 8620 8622
refl 8612
law 8624
subst 8616 8611 8569 8623 8625
+ 8608 1
+ 403 8536
= 8627 8628
+ 6516 5
+ 8630 1
+ 6516 8
= 8631 8632
all 8633
spec 23 69 2538
spec 8634 70 8635
spec 8629 17 8636
subst 8610 8612 8570 8626 8637
= 8605 5855
refl 8603
law 8640
subst 8639 68 71 2538 8641
subst 8606 8607 8570 8638 8642
mulS 17 8
law 8644
subst 8602 8603 8570 8643 8645
= 8598 6574
addS 5 1
law 8648
refl 8568
law 8650
subst 8647 7576 9 8649 8651
subst 8599 8600 8570 8646 8652
intro 8653
gen 8654
mp 8573 8597 8655
gen 8656
gen 8657
mp 75 8567 8658
intro 8659
= 8443 5474
imp 65 8661
all 8662
= 8449 48
ind 65
= 8456 1
* 0 5
= 1 8667
spec 49 1 2538
refl 48
law 8670
subst 8668 48 0 8669 8671
subst 8666 0 48 8672 8461
mp 8664 8665 8673
= 8492 1
= 8489 1
+ 64 5
* 6 17
= 1 8678
spec 62 1 2538
spec 61 5 8680
refl 5474
law 8682
subst 8679 5474 8677 8681 8683
= 8489 42
refl 8487
law 8686
subst 8685 59 64 2538 8687
subst 8676 8677 5474 8684 8688
subst 8675 8487 5474 8689 8495
intro 8690
gen 8691
mp 8663 8674 8692
gen 8693
mp 67 8660 8694
intro 8695
* 6 190
+ 8443 190
= 8697 8698
imp 61 8699
all 8700
+ 8449 0
= 5642 8702
ind 61
= 5646 1
+ 8456 0
= 1 8706
add0 8449
law 8708
refl 8702
law 8710
subst 8707 8702 8449 8709 8711
subst 8455 8449 8702 8712 8464
subst 8705 0 8702 8713 5650
mp 8703 8704 8714
* 165 6
= 8716 1
* 165 5
+ 8718 165
= 8719 1
+ 60 6
+ 69 5
+ 8722 165
= 8723 1
+ 60 5
s 8725
+ 8722 17
s 8727
= 8728 1
+ 8487 1
s 8730
+ 8489 5
s 8732
= 8733 1
+ 8487 190
+ 8489 6
= 8736 7578
refl 8735
law 8738
subst 8737 8487 8443 8498 8739
= 1 8736
addS 8487 1
law 8742
subst 8741 8735 8731 8743 8739
subst 8734 8735 8698 8740 8744
= 8728 190
+ 8722 1
+ 8503 5
= 8747 8748
+ 403 5
+ 8750 1
+ 8615 5
= 8751 8752
all 8753
spec 29 59 2538
spec 8754 1 8755
spec 8749 5 8756
refl 8726
law 8758
subst 8746 8725 8730 8757 8759
subst 8729 8731 8698 8745 8760
addS 60 5
law 8762
subst 8724 8726 8698 8761 8763
= 8719 7582
subst 8765 58 60 2538 5799
subst 8720 8721 8698 8764 8766
mulS 6 1
law 8768
subst 8717 5797 8698 8767 8769
intro 8770
gen 8771
mp 8701 8715 8772
gen 8773
mp 63 8696 8774
intro 8775
* 51 190
= 8777 190
imp 56 8778
all 8779
* 51 0
= 8781 0
ind 56
mul0 51
law 8784
mp 8782 8783 8785
* 51 6
= 8787 1
+ 55 51
+ 316 51
= 8790 1
+ 55 0
s 8792
+ 316 0
s 8794
= 8795 1
s 55
= 317 190
refl 8797
law 8799
subst 8798 55 1 2538 8800
= 8795 190
add0 55
law 8803
refl 8793
law 8805
subst 8802 8792 55 8804 8806
subst 8796 8797 190 8801 8807
addS 55 0
law 8809
subst 8791 8793 190 8808 8810
mulS 51 1
law 8812
subst 8788 8789 190 8811 8813
intro 8814
gen 8815
mp 8780 8786 8816
mp 57 8776 8817
intro 8818
* 5 51
= 8820 1
+ 8449 1
+ 8456 5
= 8823 1
= 8823 13
refl 8822
law 8826
subst 8825 8449 0 8461 8827
subst 8824 2 1 8429 8828
mulS 1 0
law 8830
subst 8821 8822 1 8829 8831
gen 8832
mp 54 8819 8833
intro 8834
* 0 190
= 8836 0
imp 49 8837
all 8838
* 0 0
= 8840 0
ind 49
mul0 0
law 8843
mp 8841 8842 8844
* 0 6
= 8846 1
+ 48 0
+ 8667 0
= 8849 1
add0 48
law 8851
subst 8850 48 0 2538 8852
mulS 0 1
law 8854
subst 8847 8848 0 8853 8855
intro 8856
gen 8857
mp 8839 8845 8858
mp 50 8835 8859
intro 8860
= 119 25
= 118 17
imp 8862 8863
= 134 8
imp 8865 5860
all 8866
spec 40 17 2538
spec 8867 5 8868
spec 8864 1 8869
= 141 1
= 7693 1
spec 14 5 7310
subst 8872 13 8 8873 2538
subst 8871 42 8 8874 7736
mp 36 8870 8875
intro 8876
gen 8877
gen 8878
gen 8879
mp 47 8861 8880
intro 8881
+ 17 190
= 8883 7576
imp 8884 37
imp 38 8885
all 8886
= 7317 7315
imp 8888 110
ind 38
subst 8401 7315 1 7321 2538
subst 244 7317 1 8891 7599
intro 8892
mp 8889 8890 8893
= 7688 9
inj 25 8
law 8896
+ 118 6
= 8898 1
subst 8899 7576 9 8649 2538
= 1 8898
addS 17 1
law 8902
refl 8883
law 8904
subst 8901 8883 7688 8903 8905
subst 7691 8883 9 8900 8906
mp 8895 8897 8907
mp 36 2538 8908
intro 8909
intro 8910
gen 8911
mp 8887 8894 8912
gen 8913
gen 8914
mp 41 8882 8915
intro 8916
+ 118 18
= 8918 1
+ 231 5
= 8920 1
+ 8220 1
+ 6334 1
+ 17 119
= 8923 8924
spec 8198 17 8199
spec 8925 1 8926
= 8920 13
spec 7704 5 7705
refl 19
law 8930
subst 8928 18 8220 8929 8931
subst 8921 8922 31 8927 8932
= 1 8920
+ 118 25
= 6018 8935
spec 6427 5 6428
spec 8936 1 8937
subst 8934 19 20 8938 8931
subst 8919 19 31 8933 8939
gen 8940
gen 8941
gen 8942
mp 35 8917 8943
intro 8944
+ 17 13
+ 141 17
= 1 8947
spec 6427 1 6428
spec 8197 5 8949
refl 26
law 8951
subst 8948 26 8946 8950 8952
= 8918 119
refl 20
law 8955
subst 8954 8 13 7610 8956
subst 8919 8946 26 8953 8957
subst 8921 20 26 8958 8938
gen 8959
gen 8960
gen 8961
mp 30 8945 8962
intro 8963
+ 18 190
+ 17 7576
= 8965 8966
imp 21 8967
all 8968
+ 8 0
+ 5 7315
= 8970 8971
ind 21
+ 18 0
= 8974 1
= 18 25
= 1 7317
refl 7315
law 8978
subst 8977 7315 1 7321 8979
subst 8976 1 7315 8980 5909
add0 8
law 8982
subst 8975 8 8971 8981 8983
mp 8972 8973 8984
+ 231 6
= 8986 1
s 19
s 8920
= 8989 1
s 20
s 8918
= 8992 1
+ 17 9
+ 118 5970
= 8995 119
= 1 7590
subst 8997 7576 9 8649 7657
refl 8994
law 8999
subst 8996 9 7576 8998 9000
= 1 8995
addS 17 8
law 9003
subst 9002 8994 8991 9004 9000
subst 8993 8994 8966 9001 9005
= 8989 190
refl 8988
law 9008
subst 9007 19 20 2538 9009
subst 8990 8991 8966 9006 9010
addS 18 1
law 9012
subst 8987 8988 8966 9011 9013
intro 9014
gen 9015
mp 8969 8985 9016
gen 9017
gen 9018
mp 24 8964 9019
intro 9020
+ 190 5
= 7576 9022
imp 14 9023
all 9024
= 7315 2
ind 14
+ 0 5
= 1 9028
refl 2
law 9030
subst 9029 2 1 8429 9031
subst 8399 1 2 9032 7321
mp 9026 9027 9033
= 5970 1
s 13
+ 6 17
= 1 9037
spec 11 1 2538
spec 10 5 9039
refl 9022
law 9041
subst 9038 9022 9036 9040 9042
= 5970 190
refl 9
law 9045
subst 9044 8 13 2538 9046
subst 9035 9036 9022 9043 9047
subst 7591 9 9022 9048 8649
intro 9049
gen 9050
mp 9025 9034 9051
gen 9052
mp 16 9021 9053
intro 9054
+ 6 190
s 7576
= 9056 9057
imp 10 9058
all 9059
+ 190 0
= 9061 7316
ind 10
+ 6 0
= 9064 1
subst 7510 1 7315 8980 7535
add0 190
law 9067
subst 9065 190 7316 9066 9068
mp 9062 9063 9069
+ 165 6
= 9071 1
s 7
s 7592
= 9074 1
s 9
s 5970
= 9077 190
refl 9076
law 9079
subst 9078 9 7576 8998 9080
= 9074 190
refl 9073
law 9083
subst 9082 7 9 2538 9084
subst 9075 9076 9057 9081 9085
addS 6 1
law 9087
subst 9072 9073 9057 9086 9088
intro 9089
gen 9090
mp 9060 9070 9091
gen 9092
mp 12 9055 9093
intro 9094
+ 0 190
= 9096 190
imp 3 9097
all 9098
= 732 0
ind 3
add0 0
law 9102
mp 9100 9101 9103
+ 0 6
= 9105 1
s 2
s 9028
= 9108 190
refl 9107
law 9110
subst 9109 2 1 2538 9111
addS 0 1
law 9113
subst 9106 9107 190 9112 9114
intro 9115
gen 9116
mp 9099 9104 9117
mp 4 9095 9118"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ n6)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 * n8) = 0) → ((((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) → (((((n9 * n10) = 0) → ((((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ n6))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) ∧ (((n7 * n8) = 0) ∧ ((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) ∧ (((n9 * n10) = 0) ∧ (((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)))))))))))))))))))))) :=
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
