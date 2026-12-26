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
= 46 16
imp 47 18
all 48
imp 49 18
+ 23 44
= 22 51
imp 52 18
all 53
imp 54 18
imp 55 18
imp 50 56
imp 57 18
s 38
+ 59 12
= 60 0
imp 61 18
all 62
imp 63 18
s 22
+ 65 12
* 59 37
s 67
= 66 68
imp 69 18
all 70
imp 71 18
* 12 68
+ 73 22
= 33 74
imp 75 18
all 76
imp 77 18
imp 78 18
imp 72 79
imp 80 18
s 14
+ 82 12
s 59
* 84 37
s 85
= 83 86
imp 87 18
all 88
imp 89 18
* 12 86
+ 91 14
= 33 92
imp 93 18
all 94
imp 95 18
imp 96 18
imp 90 97
imp 98 18
v n9
v n7
+ 101 32
* 102 102
+ 103 101
+ 33 37
* 105 105
+ 106 33
+ 104 107
* 108 108
+ 109 104
= 100 110
v n8
+ 38 22
* 113 113
+ 114 38
+ 14 12
* 116 116
+ 117 14
+ 115 118
* 119 119
+ 120 115
= 112 121
* 38 22
= 123 0
v n20
* 101 125
v n19
* 32 127
+ 126 128
v n22
v n18
* 33 131
v n17
* 37 133
+ 132 134
* 130 135
v n21
* 37 131
* 33 133
+ 138 139
* 137 140
+ 136 141
+ 129 142
+ 143 22
* 32 125
* 101 127
+ 145 146
* 137 135
* 130 140
+ 148 149
+ 147 150
+ 151 38
= 144 152
* 14 12
= 154 0
* 101 131
* 32 133
+ 156 157
* 33 125
* 37 127
+ 159 160
+ 158 161
+ 162 12
* 32 131
* 101 133
+ 164 165
* 37 125
* 33 127
+ 167 168
+ 166 169
+ 170 14
= 163 171
imp 172 18
imp 155 173
imp 174 18
imp 175 18
imp 153 176
imp 177 18
imp 178 18
imp 124 179
imp 180 18
imp 181 18
imp 122 182
imp 183 18
imp 184 18
imp 111 185
imp 186 18
imp 187 18
all 188
imp 189 18
imp 190 18
all 191
imp 192 18
imp 193 18
all 194
imp 195 18
imp 196 18
all 197
imp 198 18
imp 199 18
all 200
imp 201 18
imp 202 18
all 203
imp 204 18
imp 205 18
all 206
imp 207 18
imp 208 18
all 209
imp 210 18
imp 99 211
imp 81 212
imp 64 213
all 214
all 215
all 216
imp 217 18
imp 58 218
imp 219 18
imp 220 18
imp 31 221
imp 222 18
imp 223 18
all 224
imp 225 18
imp 226 18
all 227
imp 228 18
= 1 38
= 0 22
= 0 14
= 0 12
imp 233 18
imp 232 234
imp 235 18
imp 236 18
imp 231 237
imp 238 18
imp 239 18
imp 230 240
imp 241 18
imp 229 242
all 243
all 244
all 245
all 246
all 247
all 248
all 249
all 250
all 251
all 252
s 101
s 254
* 255 14
s 256
= 46 257
imp 258 18
all 259
imp 260 18
* 12 257
+ 262 44
= 22 263
imp 264 18
all 265
imp 266 18
imp 267 18
imp 261 268
imp 269 18
v n10
s 271
= 60 272
imp 273 18
all 274
imp 275 18
* 101 137
+ 277 145
v n23
+ 168 138
* 279 280
+ 160 132
* 130 282
+ 281 283
+ 278 284
+ 285 22
* 32 137
+ 287 126
* 130 280
* 279 282
+ 289 290
+ 288 291
+ 292 38
= 286 293
+ 146 164
* 33 137
+ 296 167
+ 295 297
+ 298 12
+ 128 156
* 37 137
+ 301 159
+ 300 302
+ 303 14
= 299 304
imp 305 18
imp 155 306
imp 307 18
imp 308 18
imp 294 309
imp 310 18
imp 311 18
imp 124 312
imp 313 18
imp 314 18
imp 122 315
imp 316 18
imp 317 18
imp 111 318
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
imp 341 18
all 342
imp 343 18
imp 99 344
imp 81 345
imp 276 346
all 347
all 348
all 349
imp 350 18
imp 270 351
imp 352 18
imp 353 18
imp 31 354
imp 355 18
imp 356 18
all 357
imp 358 18
imp 359 18
all 360
imp 361 18
v n11
s 363
* 364 14
s 365
= 46 366
imp 367 18
all 368
imp 369 18
* 12 366
+ 371 44
= 22 372
imp 373 18
all 374
imp 375 18
imp 376 18
imp 370 377
imp 378 18
v n14
= 60 380
imp 381 18
all 382
imp 383 18
v n25
* 101 385
v n24
* 32 387
+ 386 388
v n27
* 33 279
* 37 130
+ 391 392
* 390 393
v n26
* 37 279
* 33 130
+ 396 397
* 395 398
+ 394 399
+ 389 400
+ 401 22
* 32 385
* 101 387
+ 403 404
* 395 393
* 390 398
+ 406 407
+ 405 408
+ 409 38
= 402 410
* 101 279
* 32 130
+ 412 413
* 33 385
* 37 387
+ 415 416
+ 414 417
+ 418 12
* 32 279
* 101 130
+ 420 421
* 37 385
* 33 387
+ 423 424
+ 422 425
+ 426 14
= 419 427
imp 428 18
imp 155 429
imp 430 18
imp 431 18
imp 411 432
imp 433 18
imp 434 18
imp 124 435
imp 436 18
imp 437 18
imp 122 438
imp 439 18
imp 440 18
imp 111 441
imp 442 18
imp 443 18
all 444
imp 445 18
imp 446 18
all 447
imp 448 18
imp 449 18
all 450
imp 451 18
imp 452 18
all 453
imp 454 18
imp 455 18
all 456
imp 457 18
imp 458 18
all 459
imp 460 18
imp 461 18
all 462
imp 463 18
imp 464 18
all 465
imp 466 18
imp 99 467
imp 81 468
imp 384 469
all 470
all 471
all 472
imp 473 18
imp 379 474
imp 475 18
imp 476 18
imp 31 477
imp 478 18
imp 479 18
all 480
imp 481 18
imp 482 18
all 483
imp 484 18
* 101 32
= 486 0
v n12
* 38 488
* 22 363
+ 489 490
* 14 271
* 12 100
+ 492 493
* 380 494
v n13
* 12 271
* 14 100
+ 497 498
* 496 499
+ 495 500
+ 491 501
+ 502 32
* 22 488
* 38 363
+ 504 505
* 496 494
* 380 499
+ 507 508
+ 506 509
+ 510 101
= 503 511
* 33 37
= 513 0
* 38 271
* 22 100
+ 515 516
* 14 488
* 12 363
+ 518 519
+ 517 520
+ 521 37
* 22 271
* 38 100
+ 523 524
* 12 488
* 14 363
+ 526 527
+ 525 528
+ 529 33
= 522 530
imp 531 18
imp 514 532
imp 533 18
imp 534 18
imp 512 535
imp 536 18
imp 537 18
imp 487 538
imp 539 18
imp 540 18
imp 485 541
imp 542 18
imp 543 18
all 544
imp 545 18
imp 546 18
all 547
imp 548 18
imp 549 18
all 550
imp 551 18
imp 552 18
all 553
imp 554 18
imp 362 555
all 556
all 557
all 558
all 559
all 560
all 561
all 562
all 563
all 564
all 565
all 566
+ 271 100
* 568 568
+ 569 271
+ 112 101
* 571 571
+ 572 112
+ 570 573
* 574 574
+ 575 570
s 576
+ 577 12
= 578 366
imp 579 18
all 580
imp 581 18
+ 371 576
= 22 583
imp 584 18
all 585
imp 586 18
imp 587 18
imp 582 588
imp 589 18
imp 590 474
imp 591 18
imp 592 18
imp 31 593
imp 594 18
imp 595 18
all 596
imp 597 18
imp 598 18
all 599
imp 600 18
* 101 488
* 32 363
+ 602 603
* 33 271
* 37 100
+ 605 606
* 380 607
* 37 271
* 33 100
+ 609 610
* 496 611
+ 608 612
+ 604 613
+ 614 22
* 32 488
* 101 363
+ 616 617
* 496 607
* 380 611
+ 619 620
+ 618 621
+ 622 38
= 615 623
* 101 271
* 32 100
+ 625 626
* 33 488
* 37 363
+ 628 629
+ 627 630
+ 631 12
* 32 271
* 101 100
+ 633 634
* 37 488
* 33 363
+ 636 637
+ 635 638
+ 639 14
= 632 640
imp 641 18
imp 155 642
imp 643 18
imp 644 18
imp 624 645
imp 646 18
imp 647 18
imp 124 648
imp 649 18
s 364
* 651 14
s 652
= 46 653
imp 654 18
all 655
imp 656 18
* 12 653
+ 658 44
= 22 659
imp 660 18
all 661
imp 662 18
imp 663 18
imp 657 664
imp 665 18
s 380
= 60 667
imp 668 18
all 669
imp 670 18
imp 671 469
all 672
all 673
all 674
imp 675 18
imp 666 676
imp 677 18
imp 678 18
imp 31 679
imp 680 18
imp 681 18
all 682
imp 683 18
imp 684 18
all 685
imp 686 18
imp 650 687
imp 601 688
all 689
all 690
all 691
all 692
all 693
all 694
all 695
all 696
all 697
all 698
all 699
all 700
all 701
all 702
all 703
imp 704 18
imp 567 705
imp 706 18
imp 707 18
imp 253 708
imp 709 18
= 101 38
= 32 22
= 33 14
= 37 12
imp 714 18
imp 713 715
imp 716 18
imp 717 18
imp 712 718
imp 719 18
imp 720 18
imp 711 721
imp 722 18
imp 485 723
imp 601 724
all 725
all 726
all 727
all 728
all 729
all 730
all 731
all 732
all 733
all 734
all 735
all 736
all 737
all 738
all 739
imp 687 650
imp 601 741
all 742
all 743
all 744
all 745
all 746
all 747
all 748
all 749
all 750
all 751
all 752
all 753
all 754
all 755
all 756
imp 740 757
imp 710 758"
noncomputable def certificate : Peanis.Proof :=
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
= 46 16
imp 47 18
all 48
imp 49 18
+ 23 44
= 22 51
imp 52 18
all 53
imp 54 18
imp 55 18
imp 50 56
imp 57 18
s 38
+ 59 12
= 60 0
imp 61 18
all 62
imp 63 18
s 22
+ 65 12
* 59 37
s 67
= 66 68
imp 69 18
all 70
imp 71 18
* 12 68
+ 73 22
= 33 74
imp 75 18
all 76
imp 77 18
imp 78 18
imp 72 79
imp 80 18
s 14
+ 82 12
s 59
* 84 37
s 85
= 83 86
imp 87 18
all 88
imp 89 18
* 12 86
+ 91 14
= 33 92
imp 93 18
all 94
imp 95 18
imp 96 18
imp 90 97
imp 98 18
v n9
v n7
+ 101 32
* 102 102
+ 103 101
+ 33 37
* 105 105
+ 106 33
+ 104 107
* 108 108
+ 109 104
= 100 110
v n8
+ 38 22
* 113 113
+ 114 38
+ 14 12
* 116 116
+ 117 14
+ 115 118
* 119 119
+ 120 115
= 112 121
* 38 22
= 123 0
v n20
* 101 125
v n19
* 32 127
+ 126 128
v n22
v n18
* 33 131
v n17
* 37 133
+ 132 134
* 130 135
v n21
* 37 131
* 33 133
+ 138 139
* 137 140
+ 136 141
+ 129 142
+ 143 22
* 32 125
* 101 127
+ 145 146
* 137 135
* 130 140
+ 148 149
+ 147 150
+ 151 38
= 144 152
* 14 12
= 154 0
* 101 131
* 32 133
+ 156 157
* 33 125
* 37 127
+ 159 160
+ 158 161
+ 162 12
* 32 131
* 101 133
+ 164 165
* 37 125
* 33 127
+ 167 168
+ 166 169
+ 170 14
= 163 171
imp 172 18
imp 155 173
imp 174 18
imp 175 18
imp 153 176
imp 177 18
imp 178 18
imp 124 179
imp 180 18
imp 181 18
imp 122 182
imp 183 18
imp 184 18
imp 111 185
imp 186 18
imp 187 18
all 188
imp 189 18
imp 190 18
all 191
imp 192 18
imp 193 18
all 194
imp 195 18
imp 196 18
all 197
imp 198 18
imp 199 18
all 200
imp 201 18
imp 202 18
all 203
imp 204 18
imp 205 18
all 206
imp 207 18
imp 208 18
all 209
imp 210 18
imp 99 211
imp 81 212
imp 64 213
all 214
all 215
all 216
imp 217 18
imp 58 218
imp 219 18
imp 220 18
imp 31 221
imp 222 18
imp 223 18
all 224
imp 225 18
imp 226 18
all 227
imp 228 18
= 1 38
= 0 22
= 0 14
= 0 12
imp 233 18
imp 232 234
imp 235 18
imp 236 18
imp 231 237
imp 238 18
imp 239 18
imp 230 240
imp 241 18
imp 229 242
all 243
all 244
all 245
all 246
all 247
all 248
all 249
all 250
all 251
all 252
s 101
s 254
* 255 14
s 256
= 46 257
imp 258 18
all 259
imp 260 18
* 12 257
+ 262 44
= 22 263
imp 264 18
all 265
imp 266 18
imp 267 18
imp 261 268
imp 269 18
v n10
s 271
= 60 272
imp 273 18
all 274
imp 275 18
* 101 137
+ 277 145
v n23
+ 168 138
* 279 280
+ 160 132
* 130 282
+ 281 283
+ 278 284
+ 285 22
* 32 137
+ 287 126
* 130 280
* 279 282
+ 289 290
+ 288 291
+ 292 38
= 286 293
+ 146 164
* 33 137
+ 296 167
+ 295 297
+ 298 12
+ 128 156
* 37 137
+ 301 159
+ 300 302
+ 303 14
= 299 304
imp 305 18
imp 155 306
imp 307 18
imp 308 18
imp 294 309
imp 310 18
imp 311 18
imp 124 312
imp 313 18
imp 314 18
imp 122 315
imp 316 18
imp 317 18
imp 111 318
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
imp 341 18
all 342
imp 343 18
imp 99 344
imp 81 345
imp 276 346
all 347
all 348
all 349
imp 350 18
imp 270 351
imp 352 18
imp 353 18
imp 31 354
imp 355 18
imp 356 18
all 357
imp 358 18
imp 359 18
all 360
imp 361 18
v n11
s 363
* 364 14
s 365
= 46 366
imp 367 18
all 368
imp 369 18
* 12 366
+ 371 44
= 22 372
imp 373 18
all 374
imp 375 18
imp 376 18
imp 370 377
imp 378 18
v n14
= 60 380
imp 381 18
all 382
imp 383 18
v n25
* 101 385
v n24
* 32 387
+ 386 388
v n27
* 33 279
* 37 130
+ 391 392
* 390 393
v n26
* 37 279
* 33 130
+ 396 397
* 395 398
+ 394 399
+ 389 400
+ 401 22
* 32 385
* 101 387
+ 403 404
* 395 393
* 390 398
+ 406 407
+ 405 408
+ 409 38
= 402 410
* 101 279
* 32 130
+ 412 413
* 33 385
* 37 387
+ 415 416
+ 414 417
+ 418 12
* 32 279
* 101 130
+ 420 421
* 37 385
* 33 387
+ 423 424
+ 422 425
+ 426 14
= 419 427
imp 428 18
imp 155 429
imp 430 18
imp 431 18
imp 411 432
imp 433 18
imp 434 18
imp 124 435
imp 436 18
imp 437 18
imp 122 438
imp 439 18
imp 440 18
imp 111 441
imp 442 18
imp 443 18
all 444
imp 445 18
imp 446 18
all 447
imp 448 18
imp 449 18
all 450
imp 451 18
imp 452 18
all 453
imp 454 18
imp 455 18
all 456
imp 457 18
imp 458 18
all 459
imp 460 18
imp 461 18
all 462
imp 463 18
imp 464 18
all 465
imp 466 18
imp 99 467
imp 81 468
imp 384 469
all 470
all 471
all 472
imp 473 18
imp 379 474
imp 475 18
imp 476 18
imp 31 477
imp 478 18
imp 479 18
all 480
imp 481 18
imp 482 18
all 483
imp 484 18
* 101 32
= 486 0
v n12
* 38 488
* 22 363
+ 489 490
* 14 271
* 12 100
+ 492 493
* 380 494
v n13
* 12 271
* 14 100
+ 497 498
* 496 499
+ 495 500
+ 491 501
+ 502 32
* 22 488
* 38 363
+ 504 505
* 496 494
* 380 499
+ 507 508
+ 506 509
+ 510 101
= 503 511
* 33 37
= 513 0
* 38 271
* 22 100
+ 515 516
* 14 488
* 12 363
+ 518 519
+ 517 520
+ 521 37
* 22 271
* 38 100
+ 523 524
* 12 488
* 14 363
+ 526 527
+ 525 528
+ 529 33
= 522 530
imp 531 18
imp 514 532
imp 533 18
imp 534 18
imp 512 535
imp 536 18
imp 537 18
imp 487 538
imp 539 18
imp 540 18
imp 485 541
imp 542 18
imp 543 18
all 544
imp 545 18
imp 546 18
all 547
imp 548 18
imp 549 18
all 550
imp 551 18
imp 552 18
all 553
imp 554 18
imp 362 555
all 556
all 557
all 558
all 559
all 560
all 561
all 562
all 563
all 564
all 565
all 566
+ 271 100
* 568 568
+ 569 271
+ 112 101
* 571 571
+ 572 112
+ 570 573
* 574 574
+ 575 570
s 576
+ 577 12
= 578 366
imp 579 18
all 580
imp 581 18
+ 371 576
= 22 583
imp 584 18
all 585
imp 586 18
imp 587 18
imp 582 588
imp 589 18
imp 590 474
imp 591 18
imp 592 18
imp 31 593
imp 594 18
imp 595 18
all 596
imp 597 18
imp 598 18
all 599
imp 600 18
* 101 488
* 32 363
+ 602 603
* 33 271
* 37 100
+ 605 606
* 380 607
* 37 271
* 33 100
+ 609 610
* 496 611
+ 608 612
+ 604 613
+ 614 22
* 32 488
* 101 363
+ 616 617
* 496 607
* 380 611
+ 619 620
+ 618 621
+ 622 38
= 615 623
* 101 271
* 32 100
+ 625 626
* 33 488
* 37 363
+ 628 629
+ 627 630
+ 631 12
* 32 271
* 101 100
+ 633 634
* 37 488
* 33 363
+ 636 637
+ 635 638
+ 639 14
= 632 640
imp 641 18
imp 155 642
imp 643 18
imp 644 18
imp 624 645
imp 646 18
imp 647 18
imp 124 648
imp 649 18
s 364
* 651 14
s 652
= 46 653
imp 654 18
all 655
imp 656 18
* 12 653
+ 658 44
= 22 659
imp 660 18
all 661
imp 662 18
imp 663 18
imp 657 664
imp 665 18
s 380
= 60 667
imp 668 18
all 669
imp 670 18
imp 671 469
all 672
all 673
all 674
imp 675 18
imp 666 676
imp 677 18
imp 678 18
imp 31 679
imp 680 18
imp 681 18
all 682
imp 683 18
imp 684 18
all 685
imp 686 18
imp 650 687
imp 601 688
all 689
all 690
all 691
all 692
all 693
all 694
all 695
all 696
all 697
all 698
all 699
all 700
all 701
all 702
all 703
imp 704 18
imp 567 705
imp 706 18
imp 707 18
imp 253 708
imp 709 18
imp 710 567
= 101 38
= 32 22
= 33 14
= 37 12
imp 715 18
imp 714 716
imp 717 18
imp 718 18
imp 713 719
imp 720 18
imp 721 18
imp 712 722
imp 723 18
imp 485 724
imp 601 725
all 726
all 727
all 728
all 729
all 730
all 731
all 732
all 733
all 734
all 735
all 736
all 737
all 738
all 739
all 740
imp 741 741
v n15
s 743
* 744 14
s 745
= 46 746
imp 747 18
all 748
imp 749 18
* 12 746
+ 751 44
= 22 752
imp 753 18
all 754
imp 755 18
imp 756 18
imp 750 757
imp 758 18
= 60 131
imp 760 18
all 761
imp 762 18
v n29
* 101 764
v n28
* 32 766
+ 765 767
v n31
* 33 390
* 37 395
+ 770 771
* 769 772
v n30
* 37 390
* 33 395
+ 775 776
* 774 777
+ 773 778
+ 768 779
+ 780 22
* 32 764
* 101 766
+ 782 783
* 774 772
* 769 777
+ 785 786
+ 784 787
+ 788 38
= 781 789
* 101 390
* 32 395
+ 791 792
* 33 764
* 37 766
+ 794 795
+ 793 796
+ 797 12
* 32 390
* 101 395
+ 799 800
* 37 764
* 33 766
+ 802 803
+ 801 804
+ 805 14
= 798 806
imp 807 18
imp 155 808
imp 809 18
imp 810 18
imp 790 811
imp 812 18
imp 813 18
imp 124 814
imp 815 18
imp 816 18
imp 122 817
imp 818 18
imp 819 18
imp 111 820
imp 821 18
imp 822 18
all 823
imp 824 18
imp 825 18
all 826
imp 827 18
imp 828 18
all 829
imp 830 18
imp 831 18
all 832
imp 833 18
imp 834 18
all 835
imp 836 18
imp 837 18
all 838
imp 839 18
imp 840 18
all 841
imp 842 18
imp 843 18
all 844
imp 845 18
imp 99 846
imp 81 847
imp 763 848
all 849
all 850
all 851
imp 852 18
imp 759 853
imp 854 18
imp 855 18
imp 31 856
imp 857 18
imp 858 18
all 859
imp 860 18
imp 861 18
all 862
imp 863 18
v n16
* 38 865
* 22 743
+ 866 867
* 14 380
* 12 496
+ 869 870
* 131 871
* 12 380
* 14 496
+ 873 874
* 133 875
+ 872 876
+ 868 877
+ 878 32
* 22 865
* 38 743
+ 880 881
* 133 871
* 131 875
+ 883 884
+ 882 885
+ 886 101
= 879 887
* 38 380
* 22 496
+ 889 890
* 14 865
* 12 743
+ 892 893
+ 891 894
+ 895 37
* 22 380
* 38 496
+ 897 898
* 12 865
* 14 743
+ 900 901
+ 899 902
+ 903 33
= 896 904
imp 905 18
imp 514 906
imp 907 18
imp 908 18
imp 888 909
imp 910 18
imp 911 18
imp 487 912
imp 913 18
imp 914 18
imp 864 915
imp 916 18
imp 917 18
all 918
imp 919 18
imp 920 18
all 921
imp 922 18
imp 923 18
all 924
imp 925 18
imp 926 18
all 927
+ 33 38
* 929 929
+ 930 33
+ 104 931
* 932 932
+ 933 104
s 934
+ 935 12
s 488
s 937
* 938 14
s 939
= 936 940
imp 941 18
all 942
imp 943 18
* 12 940
+ 945 934
= 22 946
imp 947 18
all 948
imp 949 18
imp 950 18
imp 944 951
imp 952 18
= 60 744
imp 954 18
all 955
imp 956 18
+ 800 403
+ 424 396
* 766 959
+ 416 391
* 390 961
+ 960 962
+ 958 963
+ 964 22
+ 792 386
* 390 959
* 766 961
+ 967 968
+ 966 969
+ 970 38
= 965 971
+ 404 420
+ 776 423
+ 973 974
+ 975 12
+ 388 412
+ 771 415
+ 977 978
+ 979 14
= 976 980
imp 981 18
imp 155 982
imp 983 18
imp 984 18
imp 972 985
imp 986 18
imp 987 18
imp 124 988
imp 989 18
imp 990 18
imp 122 991
imp 992 18
imp 993 18
imp 111 994
imp 995 18
imp 996 18
all 997
imp 998 18
imp 999 18
all 1000
imp 1001 18
imp 1002 18
all 1003
imp 1004 18
imp 1005 18
all 1006
imp 1007 18
imp 1008 18
all 1009
imp 1010 18
imp 1011 18
all 1012
imp 1013 18
imp 1014 18
all 1015
imp 1016 18
imp 1017 18
all 1018
imp 1019 18
imp 99 1020
imp 81 1021
imp 957 1022
all 1023
all 1024
all 1025
imp 1026 18
imp 953 1027
imp 1028 18
imp 1029 18
imp 31 1030
imp 1031 18
imp 1032 18
all 1033
imp 1034 18
imp 1035 18
all 1036
imp 1037 18
s 865
* 1039 14
s 1040
= 46 1041
imp 1042 18
all 1043
imp 1044 18
* 12 1041
+ 1046 44
= 22 1047
imp 1048 18
all 1049
imp 1050 18
imp 1051 18
imp 1045 1052
imp 1053 18
= 60 127
imp 1055 18
all 1056
imp 1057 18
* 101 774
+ 1059 782
v n32
+ 803 775
* 1061 1062
+ 795 770
* 769 1064
+ 1063 1065
+ 1060 1066
+ 1067 22
* 32 774
+ 1069 765
* 769 1062
* 1061 1064
+ 1071 1072
+ 1070 1073
+ 1074 38
= 1068 1075
+ 783 799
* 33 774
+ 1078 802
+ 1077 1079
+ 1080 12
+ 767 791
* 37 774
+ 1083 794
+ 1082 1084
+ 1085 14
= 1081 1086
imp 1087 18
imp 155 1088
imp 1089 18
imp 1090 18
imp 1076 1091
imp 1092 18
imp 1093 18
imp 124 1094
imp 1095 18
imp 1096 18
imp 122 1097
imp 1098 18
imp 1099 18
imp 111 1100
imp 1101 18
imp 1102 18
all 1103
imp 1104 18
imp 1105 18
all 1106
imp 1107 18
imp 1108 18
all 1109
imp 1110 18
imp 1111 18
all 1112
imp 1113 18
imp 1114 18
all 1115
imp 1116 18
imp 1117 18
all 1118
imp 1119 18
imp 1120 18
all 1121
imp 1122 18
imp 1123 18
all 1124
imp 1125 18
imp 99 1126
imp 81 1127
imp 1058 1128
all 1129
all 1130
all 1131
imp 1132 18
imp 1054 1133
imp 1134 18
imp 1135 18
imp 31 1136
imp 1137 18
imp 1138 18
all 1139
imp 1140 18
imp 1141 18
all 1142
imp 1143 18
* 112 101
= 1145 0
* 38 133
+ 1147 880
+ 901 873
* 127 1149
+ 893 869
* 131 1151
+ 1150 1152
+ 1148 1153
+ 1154 101
* 22 133
+ 1156 866
* 131 1149
* 127 1151
+ 1158 1159
+ 1157 1160
+ 1161 112
= 1155 1162
* 32 37
= 1164 0
+ 881 897
* 14 133
+ 1167 900
+ 1166 1168
+ 1169 37
+ 867 889
* 12 133
+ 1172 892
+ 1171 1173
+ 1174 32
= 1170 1175
imp 1176 18
imp 1165 1177
imp 1178 18
imp 1179 18
imp 1163 1180
imp 1181 18
imp 1182 18
imp 1146 1183
imp 1184 18
imp 1185 18
imp 1144 1186
imp 1187 18
imp 1188 18
all 1189
imp 1190 18
imp 1191 18
all 1192
imp 1193 18
imp 1194 18
all 1195
imp 1196 18
imp 1197 18
all 1198
imp 1199 18
imp 1038 1200
+ 573 41
* 1202 1202
+ 1203 573
s 1204
+ 1205 12
s 496
s 1207
* 1208 14
s 1209
= 1206 1210
imp 1211 18
all 1212
imp 1213 18
* 12 1210
+ 1215 1204
= 22 1216
imp 1217 18
all 1218
imp 1219 18
imp 1220 18
imp 1214 1221
imp 1222 18
= 60 1039
imp 1224 18
all 1225
imp 1226 18
* 764 417
* 766 425
+ 1228 1229
+ 793 1230
+ 1231 22
* 766 417
* 764 425
+ 1233 1234
+ 801 1235
+ 1236 38
= 1232 1237
+ 389 772
+ 1239 12
+ 405 777
+ 1241 14
= 1240 1242
imp 1243 18
imp 155 1244
imp 1245 18
imp 1246 18
imp 1238 1247
imp 1248 18
imp 1249 18
imp 124 1250
imp 1251 18
imp 1252 18
imp 122 1253
imp 1254 18
imp 1255 18
imp 111 1256
imp 1257 18
imp 1258 18
all 1259
imp 1260 18
imp 1261 18
all 1262
imp 1263 18
imp 1264 18
all 1265
imp 1266 18
imp 1267 18
all 1268
imp 1269 18
imp 1270 18
all 1271
imp 1272 18
imp 1273 18
all 1274
imp 1275 18
imp 1276 18
all 1277
imp 1278 18
imp 1279 18
all 1280
imp 1281 18
imp 99 1282
imp 81 1283
imp 1227 1284
all 1285
all 1286
all 1287
imp 1288 18
imp 1223 1289
imp 1290 18
imp 1291 18
imp 31 1292
imp 1293 18
imp 1294 18
all 1295
imp 1296 18
imp 1297 18
all 1298
imp 1299 18
s 133
* 1301 14
s 1302
= 46 1303
imp 1304 18
all 1305
imp 1306 18
* 12 1303
+ 1308 44
= 22 1309
imp 1310 18
all 1311
imp 1312 18
imp 1313 18
imp 1307 1314
imp 1315 18
= 60 125
imp 1317 18
all 1318
imp 1319 18
* 101 769
+ 1321 1069
v n33
* 1323 796
* 1061 804
+ 1324 1325
+ 1322 1326
+ 1327 22
* 32 769
+ 1329 1059
* 1061 796
* 1323 804
+ 1331 1332
+ 1330 1333
+ 1334 38
= 1328 1335
* 33 769
+ 1337 1083
+ 768 1338
+ 1339 12
* 37 769
+ 1341 1078
+ 784 1342
+ 1343 14
= 1340 1344
imp 1345 18
imp 155 1346
imp 1347 18
imp 1348 18
imp 1336 1349
imp 1350 18
imp 1351 18
imp 124 1352
imp 1353 18
imp 1354 18
imp 122 1355
imp 1356 18
imp 1357 18
imp 111 1358
imp 1359 18
imp 1360 18
all 1361
imp 1362 18
imp 1363 18
all 1364
imp 1365 18
imp 1366 18
all 1367
imp 1368 18
imp 1369 18
all 1370
imp 1371 18
imp 1372 18
all 1373
imp 1374 18
imp 1375 18
all 1376
imp 1377 18
imp 1378 18
all 1379
imp 1380 18
imp 1381 18
all 1382
imp 1383 18
imp 99 1384
imp 81 1385
imp 1320 1386
all 1387
all 1388
all 1389
imp 1390 18
imp 1316 1391
imp 1392 18
imp 1393 18
imp 31 1394
imp 1395 18
imp 1396 18
all 1397
imp 1398 18
imp 1399 18
all 1400
imp 1401 18
* 100 112
= 1403 0
* 38 131
+ 1405 1156
* 125 894
* 127 902
+ 1407 1408
+ 1406 1409
+ 1410 112
* 22 131
+ 1412 1147
* 127 894
* 125 902
+ 1414 1415
+ 1413 1416
+ 1417 100
= 1411 1418
* 14 131
+ 1420 1172
+ 868 1421
+ 1422 37
* 12 131
+ 1424 1167
+ 882 1425
+ 1426 33
= 1423 1427
imp 1428 18
imp 514 1429
imp 1430 18
imp 1431 18
imp 1419 1432
imp 1433 18
imp 1434 18
imp 1404 1435
imp 1436 18
imp 1437 18
imp 1402 1438
imp 1439 18
imp 1440 18
all 1441
imp 1442 18
imp 1443 18
all 1444
imp 1445 18
imp 1446 18
all 1447
imp 1448 18
imp 1449 18
all 1450
imp 1451 18
imp 1300 1452
all 1453
+ 100 33
* 1455 1455
+ 1456 100
+ 1457 41
* 1458 1458
+ 1459 1457
s 1460
+ 1461 12
s 667
* 1463 14
s 1464
= 1462 1465
imp 1466 18
all 1467
imp 1468 18
* 12 1465
+ 1470 1460
= 22 1471
imp 1472 18
all 1473
imp 1474 18
imp 1475 18
imp 1469 1476
imp 1477 18
= 60 1301
imp 1479 18
all 1480
imp 1481 18
* 774 974
* 764 978
+ 1483 1484
+ 1077 1485
+ 1486 22
* 764 974
* 774 978
+ 1488 1489
+ 1082 1490
+ 1491 38
= 1487 1492
+ 958 1062
+ 1494 12
+ 966 1064
+ 1496 14
= 1495 1497
imp 1498 18
imp 155 1499
imp 1500 18
imp 1501 18
imp 1493 1502
imp 1503 18
imp 1504 18
imp 124 1505
imp 1506 18
imp 1507 18
imp 122 1508
imp 1509 18
imp 1510 18
imp 111 1511
imp 1512 18
imp 1513 18
all 1514
imp 1515 18
imp 1516 18
all 1517
imp 1518 18
imp 1519 18
all 1520
imp 1521 18
imp 1522 18
all 1523
imp 1524 18
imp 1525 18
all 1526
imp 1527 18
imp 1528 18
all 1529
imp 1530 18
imp 1531 18
all 1532
imp 1533 18
imp 1534 18
all 1535
imp 1536 18
imp 99 1537
imp 81 1538
imp 1482 1539
all 1540
all 1541
all 1542
imp 1543 18
imp 1478 1544
imp 1545 18
imp 1546 18
imp 31 1547
imp 1548 18
imp 1549 18
all 1550
imp 1551 18
imp 1552 18
all 1553
imp 1554 18
s 131
* 1556 14
s 1557
= 46 1558
imp 1559 18
all 1560
imp 1561 18
* 12 1558
+ 1563 44
= 22 1564
imp 1565 18
all 1566
imp 1567 18
imp 1568 18
imp 1562 1569
imp 1570 18
= 60 137
imp 1572 18
all 1573
imp 1574 18
* 101 1061
+ 1576 1329
v n34
* 1578 1079
* 1323 1084
+ 1579 1580
+ 1577 1581
+ 1582 22
* 32 1061
+ 1584 1321
* 1323 1079
* 1578 1084
+ 1586 1587
+ 1585 1588
+ 1589 38
= 1583 1590
* 33 1061
+ 1592 1341
+ 1060 1593
+ 1594 12
* 37 1061
+ 1596 1337
+ 1070 1597
+ 1598 14
= 1595 1599
imp 1600 18
imp 155 1601
imp 1602 18
imp 1603 18
imp 1591 1604
imp 1605 18
imp 1606 18
imp 124 1607
imp 1608 18
imp 1609 18
imp 122 1610
imp 1611 18
imp 1612 18
imp 111 1613
imp 1614 18
imp 1615 18
all 1616
imp 1617 18
imp 1618 18
all 1619
imp 1620 18
imp 1621 18
all 1622
imp 1623 18
imp 1624 18
all 1625
imp 1626 18
imp 1627 18
all 1628
imp 1629 18
imp 1630 18
all 1631
imp 1632 18
imp 1633 18
all 1634
imp 1635 18
imp 1636 18
all 1637
imp 1638 18
imp 99 1639
imp 81 1640
imp 1575 1641
all 1642
all 1643
all 1644
imp 1645 18
imp 1571 1646
imp 1647 18
imp 1648 18
imp 31 1649
imp 1650 18
imp 1651 18
all 1652
imp 1653 18
imp 1654 18
all 1655
imp 1656 18
* 271 32
= 1658 0
* 38 127
+ 1660 1412
* 137 1168
* 125 1173
+ 1662 1663
+ 1661 1664
+ 1665 32
* 22 127
+ 1667 1405
* 125 1168
* 137 1173
+ 1669 1670
+ 1668 1671
+ 1672 271
= 1666 1673
* 14 127
+ 1675 1424
+ 1148 1676
+ 1677 37
* 12 127
+ 1679 1420
+ 1157 1680
+ 1681 33
= 1678 1682
imp 1683 18
imp 514 1684
imp 1685 18
imp 1686 18
imp 1674 1687
imp 1688 18
imp 1689 18
imp 1659 1690
imp 1691 18
imp 1692 18
imp 1657 1693
imp 1694 18
imp 1695 18
all 1696
imp 1697 18
imp 1698 18
all 1699
imp 1700 18
imp 1701 18
all 1702
imp 1703 18
imp 1704 18
all 1705
imp 1706 18
imp 1555 1707
all 1708
all 1709
s 744
* 1711 14
s 1712
= 46 1713
imp 1714 18
all 1715
imp 1716 18
* 12 1713
+ 1718 44
= 22 1719
imp 1720 18
all 1721
imp 1722 18
imp 1723 18
imp 1717 1724
imp 1725 18
= 60 1556
imp 1727 18
all 1728
imp 1729 18
imp 1730 848
all 1731
all 1732
all 1733
imp 1734 18
imp 1726 1735
imp 1736 18
imp 1737 18
imp 31 1738
imp 1739 18
imp 1740 18
all 1741
imp 1742 18
imp 1743 18
all 1744
imp 1745 18
s 127
* 1747 14
s 1748
= 46 1749
imp 1750 18
all 1751
imp 1752 18
* 12 1749
+ 1754 44
= 22 1755
imp 1756 18
all 1757
imp 1758 18
imp 1759 18
imp 1753 1760
imp 1761 18
= 60 130
imp 1763 18
all 1764
imp 1765 18
* 101 1323
+ 1767 1584
v n35
* 1769 1338
* 1578 1342
+ 1770 1771
+ 1768 1772
+ 1773 22
* 32 1323
+ 1775 1576
* 1578 1338
* 1769 1342
+ 1777 1778
+ 1776 1779
+ 1780 38
= 1774 1781
* 33 1323
+ 1783 1596
+ 1322 1784
+ 1785 12
* 37 1323
+ 1787 1592
+ 1330 1788
+ 1789 14
= 1786 1790
imp 1791 18
imp 155 1792
imp 1793 18
imp 1794 18
imp 1782 1795
imp 1796 18
imp 1797 18
imp 124 1798
imp 1799 18
imp 1800 18
imp 122 1801
imp 1802 18
imp 1803 18
imp 111 1804
imp 1805 18
imp 1806 18
all 1807
imp 1808 18
imp 1809 18
all 1810
imp 1811 18
imp 1812 18
all 1813
imp 1814 18
imp 1815 18
all 1816
imp 1817 18
imp 1818 18
all 1819
imp 1820 18
imp 1821 18
all 1822
imp 1823 18
imp 1824 18
all 1825
imp 1826 18
imp 1827 18
all 1828
imp 1829 18
imp 99 1830
imp 81 1831
imp 1766 1832
all 1833
all 1834
all 1835
imp 1836 18
imp 1762 1837
imp 1838 18
imp 1839 18
imp 31 1840
imp 1841 18
imp 1842 18
all 1843
imp 1844 18
imp 1845 18
all 1846
imp 1847 18
* 38 125
+ 1849 1667
* 130 1421
* 137 1425
+ 1851 1852
+ 1850 1853
+ 1854 32
* 22 125
+ 1856 1660
* 137 1421
* 130 1425
+ 1858 1859
+ 1857 1860
+ 1861 101
= 1855 1862
* 14 125
+ 1864 1679
+ 1406 1865
+ 1866 37
* 12 125
+ 1868 1675
+ 1413 1869
+ 1870 33
= 1867 1871
imp 1872 18
imp 514 1873
imp 1874 18
imp 1875 18
imp 1863 1876
imp 1877 18
imp 1878 18
imp 487 1879
imp 1880 18
imp 1881 18
imp 1848 1882
imp 1883 18
imp 1884 18
all 1885
imp 1886 18
imp 1887 18
all 1888
imp 1889 18
imp 1890 18
all 1891
imp 1892 18
imp 1893 18
all 1894
imp 1895 18
imp 1746 1896
all 1897
all 1898
all 1899
imp 276 1128
all 1901
all 1902
all 1903
imp 1904 18
imp 270 1905
imp 1906 18
imp 1907 18
imp 31 1908
imp 1909 18
imp 1910 18
all 1911
imp 1912 18
imp 1913 18
all 1914
imp 1915 18
* 101 1578
+ 1917 1775
v n36
* 1919 1593
* 1769 1597
+ 1920 1921
+ 1918 1922
+ 1923 22
* 32 1578
+ 1925 1767
* 1769 1593
* 1919 1597
+ 1927 1928
+ 1926 1929
+ 1930 38
= 1924 1931
* 33 1578
+ 1933 1787
+ 1577 1934
+ 1935 12
* 37 1578
+ 1937 1783
+ 1585 1938
+ 1939 14
= 1936 1940
imp 1941 18
imp 155 1942
imp 1943 18
imp 1944 18
imp 1932 1945
imp 1946 18
imp 1947 18
imp 124 1948
imp 1949 18
imp 1950 18
imp 122 1951
imp 1952 18
imp 1953 18
imp 111 1954
imp 1955 18
imp 1956 18
all 1957
imp 1958 18
imp 1959 18
all 1960
imp 1961 18
imp 1962 18
all 1963
imp 1964 18
imp 1965 18
all 1966
imp 1967 18
imp 1968 18
all 1969
imp 1970 18
imp 1971 18
all 1972
imp 1973 18
imp 1974 18
all 1975
imp 1976 18
imp 1977 18
all 1978
imp 1979 18
imp 99 1980
imp 81 1981
imp 384 1982
all 1983
all 1984
all 1985
imp 1986 18
imp 379 1987
imp 1988 18
imp 1989 18
imp 31 1990
imp 1991 18
imp 1992 18
all 1993
imp 1994 18
imp 1995 18
all 1996
imp 1997 18
* 38 137
+ 1999 1856
* 279 1676
* 130 1680
+ 2001 2002
+ 2000 2003
+ 2004 32
* 22 137
+ 2006 1849
* 130 1676
* 279 1680
+ 2008 2009
+ 2007 2010
+ 2011 101
= 2005 2012
* 14 137
+ 2014 1868
+ 1661 2015
+ 2016 37
* 12 137
+ 2018 1864
+ 1668 2019
+ 2020 33
= 2017 2021
imp 2022 18
imp 514 2023
imp 2024 18
imp 2025 18
imp 2013 2026
imp 2027 18
imp 2028 18
imp 487 2029
imp 2030 18
imp 2031 18
imp 1998 2032
imp 2033 18
imp 2034 18
all 2035
imp 2036 18
imp 2037 18
all 2038
imp 2039 18
imp 2040 18
all 2041
imp 2042 18
imp 2043 18
all 2044
imp 2045 18
imp 1916 2046
all 2047
all 2048
all 2049
all 2050
+ 794 138
* 1323 2052
+ 802 132
* 1061 2054
+ 2053 2055
+ 1322 2056
+ 2057 22
* 1061 2052
* 1323 2054
+ 2059 2060
+ 1330 2061
+ 2062 38
= 2058 2063
+ 765 164
+ 2065 1338
+ 2066 12
+ 782 156
+ 2068 1342
+ 2069 14
= 2067 2070
imp 2071 18
imp 155 2072
imp 2073 18
imp 2074 18
imp 2064 2075
imp 2076 18
imp 2077 18
imp 124 2078
imp 2079 18
imp 2080 18
imp 122 2081
imp 2082 18
imp 2083 18
imp 111 2084
imp 2085 18
imp 2086 18
all 2087
imp 2088 18
imp 2089 18
all 2090
imp 2091 18
imp 2092 18
all 2093
imp 2094 18
imp 2095 18
all 2096
imp 2097 18
imp 2098 18
all 2099
imp 2100 18
imp 2101 18
all 2102
imp 2103 18
imp 2104 18
all 2105
imp 2106 18
imp 2107 18
all 2108
imp 2109 18
imp 99 2110
imp 81 2111
imp 276 2112
all 2113
all 2114
all 2115
imp 2116 18
imp 270 2117
imp 2118 18
imp 2119 18
imp 31 2120
imp 2121 18
imp 2122 18
all 2123
imp 2124 18
imp 2125 18
all 2126
imp 2127 18
* 101 1769
+ 2129 1925
v n37
+ 1783 392
* 2131 2132
+ 1787 397
* 1919 2134
+ 2133 2135
+ 2130 2136
+ 2137 22
* 32 1769
+ 2139 1917
* 1919 2132
* 2131 2134
+ 2141 2142
+ 2140 2143
+ 2144 38
= 2138 2145
+ 1767 413
* 33 1769
+ 2148 1937
+ 2147 2149
+ 2150 12
+ 1775 421
* 37 1769
+ 2153 1933
+ 2152 2154
+ 2155 14
= 2151 2156
imp 2157 18
imp 155 2158
imp 2159 18
imp 2160 18
imp 2146 2161
imp 2162 18
imp 2163 18
imp 124 2164
imp 2165 18
imp 2166 18
imp 122 2167
imp 2168 18
imp 2169 18
imp 111 2170
imp 2171 18
imp 2172 18
all 2173
imp 2174 18
imp 2175 18
all 2176
imp 2177 18
imp 2178 18
all 2179
imp 2180 18
imp 2181 18
all 2182
imp 2183 18
imp 2184 18
all 2185
imp 2186 18
imp 2187 18
all 2188
imp 2189 18
imp 2190 18
all 2191
imp 2192 18
imp 2193 18
all 2194
imp 2195 18
imp 99 2196
imp 81 2197
imp 384 2198
all 2199
all 2200
all 2201
imp 2202 18
imp 379 2203
imp 2204 18
imp 2205 18
imp 31 2206
imp 2207 18
imp 2208 18
all 2209
imp 2210 18
imp 2211 18
all 2212
imp 2213 18
* 38 130
+ 2215 2006
+ 1864 493
* 387 2217
+ 1868 498
* 279 2219
+ 2218 2220
+ 2216 2221
+ 2222 32
* 22 130
+ 2224 1999
* 279 2217
* 387 2219
+ 2226 2227
+ 2225 2228
+ 2229 101
= 2223 2230
+ 1849 516
* 14 130
+ 2233 2018
+ 2232 2234
+ 2235 37
+ 1856 524
* 12 130
+ 2238 2014
+ 2237 2239
+ 2240 33
= 2236 2241
imp 2242 18
imp 514 2243
imp 2244 18
imp 2245 18
imp 2231 2246
imp 2247 18
imp 2248 18
imp 487 2249
imp 2250 18
imp 2251 18
imp 2214 2252
imp 2253 18
imp 2254 18
all 2255
imp 2256 18
imp 2257 18
all 2258
imp 2259 18
imp 2260 18
all 2261
imp 2262 18
imp 2263 18
all 2264
imp 2265 18
imp 2128 2266
all 2267
all 2268
all 2269
all 2270
all 2271
* 1578 280
* 1323 282
+ 2273 2274
+ 1577 2275
+ 2276 22
* 1323 280
* 1578 282
+ 2278 2279
+ 1585 2280
+ 2281 38
= 2277 2282
+ 295 1593
+ 2284 12
+ 300 1597
+ 2286 14
= 2285 2287
imp 2288 18
imp 155 2289
imp 2290 18
imp 2291 18
imp 2283 2292
imp 2293 18
imp 2294 18
imp 124 2295
imp 2296 18
imp 2297 18
imp 122 2298
imp 2299 18
imp 2300 18
imp 111 2301
imp 2302 18
imp 2303 18
all 2304
imp 2305 18
imp 2306 18
all 2307
imp 2308 18
imp 2309 18
all 2310
imp 2311 18
imp 2312 18
all 2313
imp 2314 18
imp 2315 18
all 2316
imp 2317 18
imp 2318 18
all 2319
imp 2320 18
imp 2321 18
all 2322
imp 2323 18
imp 2324 18
all 2325
imp 2326 18
imp 99 2327
imp 81 2328
imp 276 2329
all 2330
all 2331
all 2332
imp 2333 18
imp 270 2334
imp 2335 18
imp 2336 18
imp 31 2337
imp 2338 18
imp 2339 18
all 2340
imp 2341 18
imp 2342 18
all 2343
imp 2344 18
* 101 1919
+ 2346 2139
v n38
* 2348 393
* 2131 398
+ 2349 2350
+ 2347 2351
+ 2352 22
* 32 1919
+ 2354 2129
* 2131 393
* 2348 398
+ 2356 2357
+ 2355 2358
+ 2359 38
= 2353 2360
* 33 1919
+ 2362 2153
+ 414 2363
+ 2364 12
* 37 1919
+ 2366 2148
+ 422 2367
+ 2368 14
= 2365 2369
imp 2370 18
imp 155 2371
imp 2372 18
imp 2373 18
imp 2361 2374
imp 2375 18
imp 2376 18
imp 124 2377
imp 2378 18
imp 2379 18
imp 122 2380
imp 2381 18
imp 2382 18
imp 111 2383
imp 2384 18
imp 2385 18
all 2386
imp 2387 18
imp 2388 18
all 2389
imp 2390 18
imp 2391 18
all 2392
imp 2393 18
imp 2394 18
all 2395
imp 2396 18
imp 2397 18
all 2398
imp 2399 18
imp 2400 18
all 2401
imp 2402 18
imp 2403 18
all 2404
imp 2405 18
imp 2406 18
all 2407
imp 2408 18
imp 99 2409
imp 81 2410
imp 384 2411
all 2412
all 2413
all 2414
imp 2415 18
imp 379 2416
imp 2417 18
imp 2418 18
imp 31 2419
imp 2420 18
imp 2421 18
all 2422
imp 2423 18
imp 2424 18
all 2425
imp 2426 18
* 38 279
+ 2428 2224
* 385 494
* 387 499
+ 2430 2431
+ 2429 2432
+ 2433 32
* 22 279
+ 2435 2215
* 387 494
* 385 499
+ 2437 2438
+ 2436 2439
+ 2440 101
= 2434 2441
* 14 279
+ 2443 2238
+ 517 2444
+ 2445 37
* 12 279
+ 2447 2233
+ 525 2448
+ 2449 33
= 2446 2450
imp 2451 18
imp 514 2452
imp 2453 18
imp 2454 18
imp 2442 2455
imp 2456 18
imp 2457 18
imp 487 2458
imp 2459 18
imp 2460 18
imp 2427 2461
imp 2462 18
imp 2463 18
all 2464
imp 2465 18
imp 2466 18
all 2467
imp 2468 18
imp 2469 18
all 2470
imp 2471 18
imp 2472 18
all 2473
imp 2474 18
imp 2345 2475
all 2476
all 2477
all 2478
all 2479
all 2480
all 2481
+ 1767 145
* 1769 280
+ 2484 2279
+ 2483 2485
+ 2486 22
+ 1775 126
* 1769 282
+ 2273 2489
+ 2488 2490
+ 2491 38
= 2487 2492
+ 1783 167
+ 295 2494
+ 2495 12
+ 1787 159
+ 300 2497
+ 2498 14
= 2496 2499
imp 2500 18
imp 155 2501
imp 2502 18
imp 2503 18
imp 2493 2504
imp 2505 18
imp 2506 18
imp 124 2507
imp 2508 18
imp 2509 18
imp 122 2510
imp 2511 18
imp 2512 18
imp 111 2513
imp 2514 18
imp 2515 18
all 2516
imp 2517 18
imp 2518 18
all 2519
imp 2520 18
imp 2521 18
all 2522
imp 2523 18
imp 2524 18
all 2525
imp 2526 18
imp 2527 18
all 2528
imp 2529 18
imp 2530 18
all 2531
imp 2532 18
imp 2533 18
all 2534
imp 2535 18
imp 2536 18
all 2537
imp 2538 18
imp 99 2539
imp 81 2540
imp 276 2541
all 2542
all 2543
all 2544
imp 2545 18
imp 270 2546
imp 2547 18
imp 2548 18
imp 31 2549
imp 2550 18
imp 2551 18
all 2552
imp 2553 18
imp 2554 18
all 2555
imp 2556 18
* 101 2131
+ 2558 388
v n39
* 2560 393
+ 2561 2357
+ 2559 2562
+ 2563 22
* 32 2131
+ 2565 404
* 2560 398
+ 2349 2567
+ 2566 2568
+ 2569 38
= 2564 2570
* 33 2131
+ 2572 416
+ 414 2573
+ 2574 12
* 37 2131
+ 2576 424
+ 422 2577
+ 2578 14
= 2575 2579
imp 2580 18
imp 155 2581
imp 2582 18
imp 2583 18
imp 2571 2584
imp 2585 18
imp 2586 18
imp 124 2587
imp 2588 18
imp 2589 18
imp 122 2590
imp 2591 18
imp 2592 18
imp 111 2593
imp 2594 18
imp 2595 18
all 2596
imp 2597 18
imp 2598 18
all 2599
imp 2600 18
imp 2601 18
all 2602
imp 2603 18
imp 2604 18
all 2605
imp 2606 18
imp 2607 18
all 2608
imp 2609 18
imp 2610 18
all 2611
imp 2612 18
imp 2613 18
all 2614
imp 2615 18
imp 2616 18
all 2617
imp 2618 18
imp 99 2619
imp 81 2620
imp 384 2621
all 2622
all 2623
all 2624
imp 2625 18
imp 379 2626
imp 2627 18
imp 2628 18
imp 31 2629
imp 2630 18
imp 2631 18
all 2632
imp 2633 18
imp 2634 18
all 2635
imp 2636 18
* 38 387
+ 2638 490
* 395 494
+ 2640 2438
+ 2639 2641
+ 2642 32
* 22 387
+ 2644 505
* 395 499
+ 2430 2646
+ 2645 2647
+ 2648 101
= 2643 2649
* 14 387
+ 2651 519
+ 517 2652
+ 2653 37
* 12 387
+ 2655 527
+ 525 2656
+ 2657 33
= 2654 2658
imp 2659 18
imp 514 2660
imp 2661 18
imp 2662 18
imp 2650 2663
imp 2664 18
imp 2665 18
imp 487 2666
imp 2667 18
imp 2668 18
imp 2637 2669
imp 2670 18
imp 2671 18
all 2672
imp 2673 18
imp 2674 18
all 2675
imp 2676 18
imp 2677 18
all 2678
imp 2679 18
imp 2680 18
all 2681
imp 2682 18
imp 2557 2683
all 2684
all 2685
all 2686
all 2687
all 2688
all 2689
all 2690
* 1919 280
+ 2692 2489
+ 278 2693
+ 2694 22
* 1919 282
+ 2484 2696
+ 288 2697
+ 2698 38
= 2695 2699
imp 2700 309
imp 2701 18
imp 2702 18
imp 124 2703
imp 2704 18
imp 2705 18
imp 122 2706
imp 2707 18
imp 2708 18
imp 111 2709
imp 2710 18
imp 2711 18
all 2712
imp 2713 18
imp 2714 18
all 2715
imp 2716 18
imp 2717 18
all 2718
imp 2719 18
imp 2720 18
all 2721
imp 2722 18
imp 2723 18
all 2724
imp 2725 18
imp 2726 18
all 2727
imp 2728 18
imp 2729 18
all 2730
imp 2731 18
imp 2732 18
all 2733
imp 2734 18
imp 99 2735
imp 81 2736
imp 276 2737
all 2738
all 2739
all 2740
imp 2741 18
imp 270 2742
imp 2743 18
imp 2744 18
imp 31 2745
imp 2746 18
imp 2747 18
all 2748
imp 2749 18
imp 2750 18
all 2751
imp 2752 18
v n40
* 2754 393
+ 2755 2567
+ 389 2756
+ 2757 22
* 2754 398
+ 2561 2759
+ 405 2760
+ 2761 38
= 2758 2762
imp 2763 432
imp 2764 18
imp 2765 18
imp 124 2766
imp 2767 18
imp 2768 18
imp 122 2769
imp 2770 18
imp 2771 18
imp 111 2772
imp 2773 18
imp 2774 18
all 2775
imp 2776 18
imp 2777 18
all 2778
imp 2779 18
imp 2780 18
all 2781
imp 2782 18
imp 2783 18
all 2784
imp 2785 18
imp 2786 18
all 2787
imp 2788 18
imp 2789 18
all 2790
imp 2791 18
imp 2792 18
all 2793
imp 2794 18
imp 2795 18
all 2796
imp 2797 18
imp 99 2798
imp 81 2799
imp 384 2800
all 2801
all 2802
all 2803
imp 2804 18
imp 379 2805
imp 2806 18
imp 2807 18
imp 31 2808
imp 2809 18
imp 2810 18
all 2811
imp 2812 18
imp 2813 18
all 2814
imp 2815 18
* 390 494
+ 2817 2646
+ 491 2818
+ 2819 32
* 390 499
+ 2640 2821
+ 506 2822
+ 2823 101
= 2820 2824
imp 2825 535
imp 2826 18
imp 2827 18
imp 487 2828
imp 2829 18
imp 2830 18
imp 2816 2831
imp 2832 18
imp 2833 18
all 2834
imp 2835 18
imp 2836 18
all 2837
imp 2838 18
imp 2839 18
all 2840
imp 2841 18
imp 2842 18
all 2843
imp 2844 18
imp 2753 2845
all 2846
all 2847
all 2848
all 2849
all 2850
all 2851
all 2852
all 2853
* 2131 280
+ 2855 283
+ 278 2856
+ 2857 22
* 2131 282
+ 289 2859
+ 288 2860
+ 2861 38
= 2858 2862
imp 2863 309
imp 2864 18
imp 2865 18
imp 124 2866
imp 2867 18
imp 2868 18
imp 122 2869
imp 2870 18
imp 2871 18
imp 111 2872
imp 2873 18
imp 2874 18
all 2875
imp 2876 18
imp 2877 18
all 2878
imp 2879 18
imp 2880 18
all 2881
imp 2882 18
imp 2883 18
all 2884
imp 2885 18
imp 2886 18
all 2887
imp 2888 18
imp 2889 18
all 2890
imp 2891 18
imp 2892 18
all 2893
imp 2894 18
imp 2895 18
all 2896
imp 2897 18
imp 99 2898
imp 81 2899
imp 276 2900
all 2901
all 2902
all 2903
imp 2904 18
imp 270 2905
imp 2906 18
imp 2907 18
imp 31 2908
imp 2909 18
imp 2910 18
all 2911
imp 2912 18
imp 2913 18
all 2914
imp 2915 18
v n41
* 2917 393
+ 2918 399
+ 389 2919
+ 2920 22
* 2917 398
+ 406 2922
+ 405 2923
+ 2924 38
= 2921 2925
imp 2926 432
imp 2927 18
imp 2928 18
imp 124 2929
imp 2930 18
imp 2931 18
imp 122 2932
imp 2933 18
imp 2934 18
imp 111 2935
imp 2936 18
imp 2937 18
all 2938
imp 2939 18
imp 2940 18
all 2941
imp 2942 18
imp 2943 18
all 2944
imp 2945 18
imp 2946 18
all 2947
imp 2948 18
imp 2949 18
all 2950
imp 2951 18
imp 2952 18
all 2953
imp 2954 18
imp 2955 18
all 2956
imp 2957 18
imp 2958 18
all 2959
imp 2960 18
imp 99 2961
imp 81 2962
imp 384 2963
all 2964
all 2965
all 2966
imp 2967 18
imp 379 2968
imp 2969 18
imp 2970 18
imp 31 2971
imp 2972 18
imp 2973 18
all 2974
imp 2975 18
imp 2976 18
all 2977
imp 2978 18
* 766 494
+ 2980 500
+ 491 2981
+ 2982 32
* 766 499
+ 507 2984
+ 506 2985
+ 2986 101
= 2983 2987
imp 2988 535
imp 2989 18
imp 2990 18
imp 487 2991
imp 2992 18
imp 2993 18
imp 2979 2994
imp 2995 18
imp 2996 18
all 2997
imp 2998 18
imp 2999 18
all 3000
imp 3001 18
imp 3002 18
all 3003
imp 3004 18
imp 3005 18
all 3006
imp 3007 18
imp 2916 3008
all 3009
all 3010
all 3011
all 3012
all 3013
all 3014
all 3015
all 3016
all 3017
hyp
mp 710 3019 3019
spec 566 380 3020
spec 3018 496 3021
spec 2854 488 3022
spec 2691 363 3023
spec 2482 271 3024
spec 2272 100 3025
spec 2051 112 3026
spec 1900 38 3027
spec 1710 22 3028
spec 1454 14 3029
spec 1201 12 3030
mp 687 3031 3019
* 37 38
= 3033 0
* 112 496
+ 3035 602
+ 603 605
* 743 3037
+ 637 633
* 380 3039
+ 3038 3040
+ 3036 3041
+ 3042 38
* 101 496
* 112 488
+ 3044 3045
* 380 3037
* 743 3039
+ 3047 3048
+ 3046 3049
+ 3050 37
= 3043 3051
* 22 14
= 3053 0
* 112 363
+ 3055 625
* 32 496
+ 3057 628
+ 3056 3058
+ 3059 14
* 112 271
+ 617 3061
* 33 496
+ 3063 616
+ 3062 3064
+ 3065 22
= 3060 3066
imp 3067 18
imp 3054 3068
imp 3069 18
imp 3070 18
imp 3052 3071
imp 3072 18
imp 3073 18
imp 3034 3074
imp 3075 18
* 100 380
+ 3077 3035
* 865 604
* 743 618
+ 3079 3080
+ 3078 3081
+ 3082 37
* 112 380
* 100 496
+ 3084 3085
* 743 604
* 865 618
+ 3087 3088
+ 3086 3089
+ 3090 33
= 3083 3091
* 100 488
+ 3093 3055
* 101 380
+ 3095 3057
+ 3094 3096
+ 3097 22
* 100 363
+ 3045 3099
* 32 380
+ 3101 3044
+ 3100 3102
+ 3103 38
= 3098 3104
imp 3105 18
imp 124 3106
imp 3107 18
imp 3108 18
imp 3092 3109
imp 3110 18
imp 3111 18
imp 514 3112
imp 3113 18
* 32 33
= 3115 0
* 271 743
+ 3117 3077
* 133 3036
* 865 3046
+ 3119 3120
+ 3118 3121
+ 3122 33
* 100 743
* 271 380
+ 3124 3125
* 865 3036
* 133 3046
+ 3127 3128
+ 3126 3129
+ 3130 32
= 3123 3131
* 271 496
+ 3133 3093
* 112 743
+ 3135 3095
+ 3134 3136
+ 3137 38
* 271 488
+ 3085 3139
* 101 743
+ 3141 3084
+ 3140 3142
+ 3143 37
= 3138 3144
imp 3145 18
imp 3034 3146
imp 3147 18
imp 3148 18
imp 3132 3149
imp 3150 18
imp 3151 18
imp 3116 3152
imp 3153 18
* 363 865
+ 3155 3117
* 131 3078
* 133 3086
+ 3157 3158
+ 3156 3159
+ 3160 32
* 271 865
* 363 743
+ 3162 3163
* 133 3078
* 131 3086
+ 3165 3166
+ 3164 3167
+ 3168 101
= 3161 3169
* 363 380
+ 3171 3133
* 100 865
+ 3173 3135
+ 3172 3174
+ 3175 37
* 363 496
+ 3125 3177
* 112 865
+ 3179 3124
+ 3178 3180
+ 3181 33
= 3176 3182
imp 3183 18
imp 514 3184
imp 3185 18
imp 3186 18
imp 3170 3187
imp 3188 18
imp 3189 18
imp 487 3190
imp 3191 18
= 363 38
= 271 22
= 100 14
= 112 12
imp 3196 18
imp 3195 3197
imp 3198 18
imp 3199 18
imp 3194 3200
imp 3201 18
imp 3202 18
imp 3193 3203
imp 3204 18
* 488 133
+ 3206 3155
+ 3117 873
* 127 3208
+ 893 3125
* 131 3210
+ 3209 3211
+ 3207 3212
+ 3213 101
* 363 133
* 488 865
+ 3215 3216
* 131 3208
* 127 3210
+ 3218 3219
+ 3217 3220
+ 3221 112
= 3214 3222
* 488 743
+ 3224 3171
* 271 133
+ 3226 900
+ 3225 3227
+ 3228 33
* 488 380
+ 3163 3230
+ 1172 3162
+ 3231 3232
+ 3233 32
= 3229 3234
imp 3235 18
imp 3116 3236
imp 3237 18
imp 3238 18
imp 3223 3239
imp 3240 18
imp 3241 18
imp 1146 3242
imp 3243 18
= 12 100
refl 112
law 3246
subst 3245 112 12 3019 3247
+ 1159 1158
+ 3207 3249
+ 3250 101
+ 1152 1150
+ 3217 3252
+ 3253 112
= 3251 3254
+ 3225 1173
+ 3256 33
+ 3231 1168
+ 3258 32
= 3257 3259
imp 3260 18
imp 3116 3261
imp 3262 18
imp 3263 18
imp 3255 3264
imp 3265 18
imp 3266 18
imp 1146 3267
imp 3268 18
= 12 271
refl 100
law 3271
subst 3270 100 14 3019 3272
+ 3206 900
+ 867 869
* 127 3275
+ 901 897
* 131 3277
+ 3276 3278
+ 3274 3279
+ 3280 101
+ 1172 3216
* 131 3275
* 127 3277
+ 3283 3284
+ 3282 3285
+ 3286 112
= 3281 3287
+ 3224 873
+ 1156 892
+ 3289 3290
+ 3291 33
+ 893 3230
+ 1167 880
+ 3293 3294
+ 3295 32
= 3292 3296
imp 3297 18
imp 3116 3298
imp 3299 18
imp 3300 18
imp 3288 3301
imp 3302 18
imp 3303 18
imp 1146 3304
imp 3305 18
= 12 363
refl 271
law 3308
subst 3307 271 22 3019 3309
+ 1172 866
+ 3311 3279
+ 3312 101
+ 1147 900
+ 3314 3285
+ 3315 112
= 3313 3316
+ 893 889
+ 3318 3290
+ 3319 33
+ 881 873
+ 3321 3294
+ 3322 32
= 3320 3323
imp 3324 18
imp 3116 3325
imp 3326 18
imp 3327 18
imp 3317 3328
imp 3329 18
imp 3330 18
imp 1146 3331
imp 3332 18
= 12 488
refl 363
law 3335
subst 3334 363 38 3019 3336
subst 3333 38 363 3337 3019
subst 3306 22 271 3310 3338
subst 3269 14 100 3273 3339
subst 3244 12 112 3248 3340
intro 3341
mp 3196 3019 3019
intro 3343
intro 3344
mp 3198 3019 3345
intro 3346
dne 3347
mp 3196 3342 3348
intro 3349
mp 3195 3019 3019
intro 3351
intro 3352
mp 3198 3019 3353
intro 3354
dne 3355
mp 3195 3350 3356
intro 3357
mp 3199 3019 3019
intro 3359
intro 3360
mp 3201 3019 3361
intro 3362
dne 3363
mp 3199 3358 3364
intro 3365
mp 3194 3019 3019
intro 3367
intro 3368
mp 3201 3019 3369
intro 3370
dne 3371
mp 3194 3366 3372
intro 3373
mp 3202 3019 3019
intro 3375
intro 3376
mp 3204 3019 3377
intro 3378
dne 3379
mp 3202 3374 3380
intro 3381
mp 3193 3019 3019
intro 3383
intro 3384
mp 3204 3019 3385
intro 3386
dne 3387
mp 3193 3382 3388
intro 3389
+ 380 496
* 3391 3391
+ 3392 380
+ 488 363
* 3394 3394
+ 3395 488
+ 3393 3396
* 3397 3397
+ 3398 3393
s 3399
+ 3400 12
= 3401 746
imp 3402 18
all 3403
imp 3404 18
+ 751 3399
= 22 3406
imp 3407 18
all 3408
imp 3409 18
imp 3410 18
imp 3405 3411
imp 3412 18
imp 3413 853
imp 3414 18
imp 3415 18
imp 31 3416
imp 3417 18
imp 3418 18
all 3419
imp 3420 18
imp 3421 18
all 3422
imp 3423 18
+ 743 380
* 3425 3425
+ 3426 743
+ 496 488
* 3428 3428
+ 3429 496
+ 3427 3430
* 3431 3431
+ 3432 3427
s 3433
+ 3434 12
= 3435 1041
imp 3436 18
all 3437
imp 3438 18
+ 1046 3433
= 22 3440
imp 3441 18
all 3442
imp 3443 18
imp 3444 18
imp 3439 3445
imp 3446 18
imp 3447 1133
imp 3448 18
imp 3449 18
imp 31 3450
imp 3451 18
imp 3452 18
all 3453
imp 3454 18
imp 3455 18
all 3456
imp 3457 18
= 936 1041
imp 3459 18
all 3460
imp 3461 18
+ 1046 934
= 22 3463
imp 3464 18
all 3465
imp 3466 18
imp 3467 18
imp 3462 3468
imp 3469 18
imp 3470 1133
imp 3471 18
imp 3472 18
imp 31 3473
imp 3474 18
imp 3475 18
all 3476
imp 3477 18
imp 3478 18
all 3479
imp 3480 18
= 488 37
= 100 12
imp 3483 18
imp 3194 3484
imp 3485 18
imp 3486 18
imp 3193 3487
imp 3488 18
imp 3489 18
imp 3482 3490
imp 3491 18
imp 3481 3492
imp 3458 3493
+ 865 743
* 3495 3495
+ 3496 865
+ 3497 3393
* 3498 3498
+ 3499 3497
s 3500
+ 3501 12
= 3502 1303
imp 3503 18
all 3504
imp 3505 18
+ 1308 3500
= 22 3507
imp 3508 18
all 3509
imp 3510 18
imp 3511 18
imp 3506 3512
imp 3513 18
imp 3514 1391
imp 3515 18
imp 3516 18
imp 31 3517
imp 3518 18
imp 3519 18
all 3520
imp 3521 18
imp 3522 18
all 3523
imp 3524 18
= 1206 1303
imp 3526 18
all 3527
imp 3528 18
+ 1308 1204
= 22 3530
imp 3531 18
all 3532
imp 3533 18
imp 3534 18
imp 3529 3535
imp 3536 18
imp 3537 1391
imp 3538 18
imp 3539 18
imp 31 3540
imp 3541 18
imp 3542 18
all 3543
imp 3544 18
imp 3545 18
all 3546
imp 3547 18
= 496 33
= 363 14
= 271 12
imp 3551 18
imp 3550 3552
imp 3553 18
imp 3554 18
imp 3482 3555
imp 3556 18
imp 3557 18
imp 3549 3558
imp 3559 18
imp 3548 3560
imp 3525 3561
all 3562
+ 133 865
* 3564 3564
+ 3565 133
+ 3566 3427
* 3567 3567
+ 3568 3566
s 3569
+ 3570 12
= 3571 1558
imp 3572 18
all 3573
imp 3574 18
+ 1563 3569
= 22 3576
imp 3577 18
all 3578
imp 3579 18
imp 3580 18
imp 3575 3581
imp 3582 18
imp 3583 1646
imp 3584 18
imp 3585 18
imp 31 3586
imp 3587 18
imp 3588 18
all 3589
imp 3590 18
imp 3591 18
all 3592
imp 3593 18
= 1462 1558
imp 3595 18
all 3596
imp 3597 18
+ 1563 1460
= 22 3599
imp 3600 18
all 3601
imp 3602 18
imp 3603 18
imp 3598 3604
imp 3605 18
imp 3606 1646
imp 3607 18
imp 3608 18
imp 31 3609
imp 3610 18
imp 3611 18
all 3612
imp 3613 18
imp 3614 18
all 3615
imp 3616 18
= 380 32
= 496 22
= 488 14
= 363 12
imp 3621 18
imp 3620 3622
imp 3623 18
imp 3624 18
imp 3619 3625
imp 3626 18
imp 3627 18
imp 3618 3628
imp 3629 18
imp 3617 3630
imp 3594 3631
all 3632
all 3633
+ 131 133
* 3635 3635
+ 3636 131
+ 3637 3497
* 3638 3638
+ 3639 3637
s 3640
+ 3641 12
= 3642 1749
imp 3643 18
all 3644
imp 3645 18
+ 1754 3640
= 22 3647
imp 3648 18
all 3649
imp 3650 18
imp 3651 18
imp 3646 3652
imp 3653 18
imp 3654 1837
imp 3655 18
imp 3656 18
imp 31 3657
imp 3658 18
imp 3659 18
all 3660
imp 3661 18
imp 3662 18
all 3663
imp 3664 18
= 743 38
= 380 22
= 496 14
= 488 12
imp 3669 18
imp 3668 3670
imp 3671 18
imp 3672 18
imp 3667 3673
imp 3674 18
imp 3675 18
imp 3666 3676
imp 3677 18
imp 1848 3678
imp 3665 3679
all 3680
all 3681
all 3682
+ 127 131
* 3684 3684
+ 3685 127
+ 133 101
* 3687 3687
+ 3688 133
+ 3686 3689
* 3690 3690
+ 3691 3686
s 3692
+ 3693 12
s 125
* 3695 14
s 3696
= 3694 3697
imp 3698 18
all 3699
imp 3700 18
* 12 3697
+ 3702 3692
= 22 3703
imp 3704 18
all 3705
imp 3706 18
imp 3707 18
imp 3701 3708
imp 3709 18
= 60 279
imp 3711 18
all 3712
imp 3713 18
imp 3714 1982
all 3715
all 3716
all 3717
imp 3718 18
imp 3710 3719
imp 3720 18
imp 3721 18
imp 31 3722
imp 3723 18
imp 3724 18
all 3725
imp 3726 18
imp 3727 18
all 3728
imp 3729 18
= 46 3697
imp 3731 18
all 3732
imp 3733 18
+ 3702 44
= 22 3735
imp 3736 18
all 3737
imp 3738 18
imp 3739 18
imp 3734 3740
imp 3741 18
imp 3742 3719
imp 3743 18
imp 3744 18
imp 31 3745
imp 3746 18
imp 3747 18
all 3748
imp 3749 18
imp 3750 18
all 3751
imp 3752 18
= 865 38
= 743 22
= 380 14
imp 3756 716
imp 3757 18
imp 3758 18
imp 3755 3759
imp 3760 18
imp 3761 18
imp 3754 3762
imp 3763 18
imp 3753 3764
imp 3730 3765
all 3766
all 3767
all 3768
all 3769
+ 125 127
* 3771 3771
+ 3772 125
+ 3773 573
* 3774 3774
+ 3775 3773
s 3776
+ 3777 12
s 137
* 3779 14
s 3780
= 3778 3781
imp 3782 18
all 3783
imp 3784 18
* 12 3781
+ 3786 3776
= 22 3787
imp 3788 18
all 3789
imp 3790 18
imp 3791 18
imp 3785 3792
imp 3793 18
= 60 387
imp 3795 18
all 3796
imp 3797 18
* 2131 1784
* 1919 1788
+ 3799 3800
+ 2130 3801
+ 3802 22
* 1919 1784
* 2131 1788
+ 3804 3805
+ 2140 3806
+ 3807 38
= 3803 3808
+ 1768 2149
+ 3810 12
+ 1776 2154
+ 3812 14
= 3811 3813
imp 3814 18
imp 155 3815
imp 3816 18
imp 3817 18
imp 3809 3818
imp 3819 18
imp 3820 18
imp 124 3821
imp 3822 18
imp 3823 18
imp 122 3824
imp 3825 18
imp 3826 18
imp 111 3827
imp 3828 18
imp 3829 18
all 3830
imp 3831 18
imp 3832 18
all 3833
imp 3834 18
imp 3835 18
all 3836
imp 3837 18
imp 3838 18
all 3839
imp 3840 18
imp 3841 18
all 3842
imp 3843 18
imp 3844 18
all 3845
imp 3846 18
imp 3847 18
all 3848
imp 3849 18
imp 3850 18
all 3851
imp 3852 18
imp 99 3853
imp 81 3854
imp 3798 3855
all 3856
all 3857
all 3858
imp 3859 18
imp 3794 3860
imp 3861 18
imp 3862 18
imp 31 3863
imp 3864 18
imp 3865 18
all 3866
imp 3867 18
imp 3868 18
all 3869
imp 3870 18
= 46 3781
imp 3872 18
all 3873
imp 3874 18
+ 3786 44
= 22 3876
imp 3877 18
all 3878
imp 3879 18
imp 3880 18
imp 3875 3881
imp 3882 18
imp 3883 3860
imp 3884 18
imp 3885 18
imp 31 3886
imp 3887 18
imp 3888 18
all 3889
imp 3890 18
imp 3891 18
all 3892
imp 3893 18
= 133 38
= 865 22
imp 3896 719
imp 3897 18
imp 3898 18
imp 3895 3899
imp 3900 18
imp 3894 3901
imp 3871 3902
all 3903
all 3904
all 3905
all 3906
all 3907
+ 137 100
* 3909 3909
+ 3910 137
+ 3911 573
* 3912 3912
+ 3913 3911
s 3914
+ 3915 12
s 130
* 3917 14
s 3918
= 3916 3919
imp 3920 18
all 3921
imp 3922 18
* 12 3919
+ 3924 3914
= 22 3925
imp 3926 18
all 3927
imp 3928 18
imp 3929 18
imp 3923 3930
imp 3931 18
= 60 385
imp 3933 18
all 3934
imp 3935 18
* 2348 1934
* 2131 1938
+ 3937 3938
+ 2347 3939
+ 3940 22
* 2131 1934
* 2348 1938
+ 3942 3943
+ 2355 3944
+ 3945 38
= 3941 3946
+ 1918 2363
+ 3948 12
+ 1926 2367
+ 3950 14
= 3949 3951
imp 3952 18
imp 155 3953
imp 3954 18
imp 3955 18
imp 3947 3956
imp 3957 18
imp 3958 18
imp 124 3959
imp 3960 18
imp 3961 18
imp 122 3962
imp 3963 18
imp 3964 18
imp 111 3965
imp 3966 18
imp 3967 18
all 3968
imp 3969 18
imp 3970 18
all 3971
imp 3972 18
imp 3973 18
all 3974
imp 3975 18
imp 3976 18
all 3977
imp 3978 18
imp 3979 18
all 3980
imp 3981 18
imp 3982 18
all 3983
imp 3984 18
imp 3985 18
all 3986
imp 3987 18
imp 3988 18
all 3989
imp 3990 18
imp 99 3991
imp 81 3992
imp 3936 3993
all 3994
all 3995
all 3996
imp 3997 18
imp 3932 3998
imp 3999 18
imp 4000 18
imp 31 4001
imp 4002 18
imp 4003 18
all 4004
imp 4005 18
imp 4006 18
all 4007
imp 4008 18
= 46 3919
imp 4010 18
all 4011
imp 4012 18
+ 3924 44
= 22 4014
imp 4015 18
all 4016
imp 4017 18
imp 4018 18
imp 4013 4019
imp 4020 18
imp 4021 3998
imp 4022 18
imp 4023 18
imp 31 4024
imp 4025 18
imp 4026 18
all 4027
imp 4028 18
imp 4029 18
all 4030
imp 4031 18
= 131 38
imp 4033 722
imp 4034 18
imp 4032 4035
imp 4009 4036
all 4037
all 4038
all 4039
all 4040
all 4041
all 4042
s 279
* 4044 14
s 4045
= 578 4046
imp 4047 18
all 4048
imp 4049 18
* 12 4046
+ 4051 576
= 22 4052
imp 4053 18
all 4054
imp 4055 18
imp 4056 18
imp 4050 4057
imp 4058 18
= 60 395
imp 4060 18
all 4061
imp 4062 18
+ 2558 2354
* 2560 2149
* 2348 2154
+ 4065 4066
+ 4064 4067
+ 4068 22
+ 2565 2346
* 2348 2149
* 2560 2154
+ 4071 4072
+ 4070 4073
+ 4074 38
= 4069 4075
+ 2572 2366
+ 2130 4077
+ 4078 12
+ 2576 2362
+ 2140 4080
+ 4081 14
= 4079 4082
imp 4083 18
imp 155 4084
imp 4085 18
imp 4086 18
imp 4076 4087
imp 4088 18
imp 4089 18
imp 124 4090
imp 4091 18
imp 4092 18
imp 122 4093
imp 4094 18
imp 4095 18
imp 111 4096
imp 4097 18
imp 4098 18
all 4099
imp 4100 18
imp 4101 18
all 4102
imp 4103 18
imp 4104 18
all 4105
imp 4106 18
imp 4107 18
all 4108
imp 4109 18
imp 4110 18
all 4111
imp 4112 18
imp 4113 18
all 4114
imp 4115 18
imp 4116 18
all 4117
imp 4118 18
imp 4119 18
all 4120
imp 4121 18
imp 99 4122
imp 81 4123
imp 4063 4124
all 4125
all 4126
all 4127
imp 4128 18
imp 4059 4129
imp 4130 18
imp 4131 18
imp 31 4132
imp 4133 18
imp 4134 18
all 4135
imp 4136 18
imp 4137 18
all 4138
imp 4139 18
= 46 4046
imp 4141 18
all 4142
imp 4143 18
+ 4051 44
= 22 4145
imp 4146 18
all 4147
imp 4148 18
imp 4149 18
imp 4144 4150
imp 4151 18
imp 4152 4129
imp 4153 18
imp 4154 18
imp 31 4155
imp 4156 18
imp 4157 18
all 4158
imp 4159 18
imp 4160 18
all 4161
imp 4162 18
imp 4163 724
imp 4140 4164
all 4165
all 4166
all 4167
all 4168
all 4169
all 4170
all 4171
* 101 2348
+ 4173 2565
* 2754 2363
* 2560 2367
+ 4175 4176
+ 4174 4177
+ 4178 22
* 32 2348
+ 4180 2558
* 2560 2363
* 2754 2367
+ 4182 4183
+ 4181 4184
+ 4185 38
= 4179 4186
* 33 2348
+ 4188 2576
+ 2347 4189
+ 4190 12
* 37 2348
+ 4192 2572
+ 2355 4193
+ 4194 14
= 4191 4195
imp 4196 18
imp 155 4197
imp 4198 18
imp 4199 18
imp 4187 4200
imp 4201 18
imp 4202 18
imp 124 4203
imp 4204 18
imp 4205 18
imp 122 4206
imp 4207 18
imp 4208 18
imp 111 4209
imp 4210 18
imp 4211 18
all 4212
imp 4213 18
imp 4214 18
all 4215
imp 4216 18
imp 4217 18
all 4218
imp 4219 18
imp 4220 18
all 4221
imp 4222 18
imp 4223 18
all 4224
imp 4225 18
imp 4226 18
all 4227
imp 4228 18
imp 4229 18
all 4230
imp 4231 18
imp 4232 18
all 4233
imp 4234 18
imp 99 4235
imp 81 4236
imp 384 4237
all 4238
all 4239
all 4240
imp 4241 18
imp 590 4242
imp 4243 18
imp 4244 18
imp 31 4245
imp 4246 18
imp 4247 18
all 4248
imp 4249 18
imp 4250 18
all 4251
imp 4252 18
imp 379 4242
imp 4254 18
imp 4255 18
imp 31 4256
imp 4257 18
imp 4258 18
all 4259
imp 4260 18
imp 4261 18
all 4262
imp 4263 18
imp 4264 724
imp 4253 4265
all 4266
all 4267
all 4268
all 4269
all 4270
all 4271
all 4272
all 4273
* 101 2560
+ 4275 4180
+ 2572 392
* 2917 4277
+ 2576 397
* 2754 4279
+ 4278 4280
+ 4276 4281
+ 4282 22
* 32 2560
+ 4284 4173
* 2754 4277
* 2917 4279
+ 4286 4287
+ 4285 4288
+ 4289 38
= 4283 4290
+ 2558 413
* 33 2560
+ 4293 4192
+ 4292 4294
+ 4295 12
+ 2565 421
* 37 2560
+ 4298 4188
+ 4297 4299
+ 4300 14
= 4296 4301
imp 4302 18
imp 155 4303
imp 4304 18
imp 4305 18
imp 4291 4306
imp 4307 18
imp 4308 18
imp 124 4309
imp 4310 18
imp 4311 18
imp 122 4312
imp 4313 18
imp 4314 18
imp 111 4315
imp 4316 18
imp 4317 18
all 4318
imp 4319 18
imp 4320 18
all 4321
imp 4322 18
imp 4323 18
all 4324
imp 4325 18
imp 4326 18
all 4327
imp 4328 18
imp 4329 18
all 4330
imp 4331 18
imp 4332 18
all 4333
imp 4334 18
imp 4335 18
all 4336
imp 4337 18
imp 4338 18
all 4339
imp 4340 18
imp 99 4341
imp 81 4342
imp 384 4343
all 4344
all 4345
all 4346
imp 4347 18
imp 590 4348
imp 4349 18
imp 4350 18
imp 31 4351
imp 4352 18
imp 4353 18
all 4354
imp 4355 18
imp 4356 18
all 4357
imp 4358 18
imp 379 4348
imp 4360 18
imp 4361 18
imp 31 4362
imp 4363 18
imp 4364 18
all 4365
imp 4366 18
imp 4367 18
all 4368
imp 4369 18
imp 4370 724
imp 4359 4371
all 4372
all 4373
all 4374
all 4375
all 4376
all 4377
all 4378
all 4379
all 4380
* 101 2754
+ 4382 4284
v n42
* 4384 393
+ 4385 2922
+ 4383 4386
+ 4387 22
* 32 2754
+ 4389 4275
* 4384 398
+ 2918 4391
+ 4390 4392
+ 4393 38
= 4388 4394
* 33 2754
+ 4396 4298
+ 414 4397
+ 4398 12
* 37 2754
+ 4400 4293
+ 422 4401
+ 4402 14
= 4399 4403
imp 4404 18
imp 155 4405
imp 4406 18
imp 4407 18
imp 4395 4408
imp 4409 18
imp 4410 18
imp 124 4411
imp 4412 18
imp 4413 18
imp 122 4414
imp 4415 18
imp 4416 18
imp 111 4417
imp 4418 18
imp 4419 18
all 4420
imp 4421 18
imp 4422 18
all 4423
imp 4424 18
imp 4425 18
all 4426
imp 4427 18
imp 4428 18
all 4429
imp 4430 18
imp 4431 18
all 4432
imp 4433 18
imp 4434 18
all 4435
imp 4436 18
imp 4437 18
all 4438
imp 4439 18
imp 4440 18
all 4441
imp 4442 18
imp 99 4443
imp 81 4444
imp 384 4445
all 4446
all 4447
all 4448
imp 4449 18
imp 590 4450
imp 4451 18
imp 4452 18
imp 31 4453
imp 4454 18
imp 4455 18
all 4456
imp 4457 18
imp 4458 18
all 4459
imp 4460 18
imp 379 4450
imp 4462 18
imp 4463 18
imp 31 4464
imp 4465 18
imp 4466 18
all 4467
imp 4468 18
imp 4469 18
all 4470
imp 4471 18
imp 4472 724
imp 4461 4473
all 4474
all 4475
all 4476
all 4477
all 4478
all 4479
all 4480
all 4481
all 4482
all 4483
* 101 2917
+ 4485 388
v n43
* 4487 393
+ 4488 4391
+ 4486 4489
+ 4490 22
* 32 2917
+ 4492 404
* 4487 398
+ 4385 4494
+ 4493 4495
+ 4496 38
= 4491 4497
* 33 2917
+ 4499 416
+ 414 4500
+ 4501 12
* 37 2917
+ 4503 424
+ 422 4504
+ 4505 14
= 4502 4506
imp 4507 18
imp 155 4508
imp 4509 18
imp 4510 18
imp 4498 4511
imp 4512 18
imp 4513 18
imp 124 4514
imp 4515 18
imp 4516 18
imp 122 4517
imp 4518 18
imp 4519 18
imp 111 4520
imp 4521 18
imp 4522 18
all 4523
imp 4524 18
imp 4525 18
all 4526
imp 4527 18
imp 4528 18
all 4529
imp 4530 18
imp 4531 18
all 4532
imp 4533 18
imp 4534 18
all 4535
imp 4536 18
imp 4537 18
all 4538
imp 4539 18
imp 4540 18
all 4541
imp 4542 18
imp 4543 18
all 4544
imp 4545 18
imp 99 4546
imp 81 4547
imp 384 4548
all 4549
all 4550
all 4551
imp 4552 18
imp 590 4553
imp 4554 18
imp 4555 18
imp 31 4556
imp 4557 18
imp 4558 18
all 4559
imp 4560 18
imp 4561 18
all 4562
imp 4563 18
imp 379 4553
imp 4565 18
imp 4566 18
imp 31 4567
imp 4568 18
imp 4569 18
all 4570
imp 4571 18
imp 4572 18
all 4573
imp 4574 18
imp 4575 724
imp 4564 4576
all 4577
all 4578
all 4579
all 4580
all 4581
all 4582
all 4583
all 4584
all 4585
all 4586
all 4587
v n44
* 4589 393
+ 4590 4494
+ 389 4591
+ 4592 22
* 4589 398
+ 4488 4594
+ 405 4595
+ 4596 38
= 4593 4597
imp 4598 432
imp 4599 18
imp 4600 18
imp 124 4601
imp 4602 18
imp 4603 18
imp 122 4604
imp 4605 18
imp 4606 18
imp 111 4607
imp 4608 18
imp 4609 18
all 4610
imp 4611 18
imp 4612 18
all 4613
imp 4614 18
imp 4615 18
all 4616
imp 4617 18
imp 4618 18
all 4619
imp 4620 18
imp 4621 18
all 4622
imp 4623 18
imp 4624 18
all 4625
imp 4626 18
imp 4627 18
all 4628
imp 4629 18
imp 4630 18
all 4631
imp 4632 18
imp 99 4633
imp 81 4634
imp 384 4635
all 4636
all 4637
all 4638
imp 4639 18
imp 590 4640
imp 4641 18
imp 4642 18
imp 31 4643
imp 4644 18
imp 4645 18
all 4646
imp 4647 18
imp 4648 18
all 4649
imp 4650 18
imp 379 4640
imp 4652 18
imp 4653 18
imp 31 4654
imp 4655 18
imp 4656 18
all 4657
imp 4658 18
imp 4659 18
all 4660
imp 4661 18
imp 4662 724
imp 4651 4663
all 4664
all 4665
all 4666
all 4667
all 4668
all 4669
all 4670
all 4671
all 4672
all 4673
all 4674
all 4675
v n45
* 4677 393
+ 4678 399
+ 389 4679
+ 4680 22
* 4677 398
+ 406 4682
+ 405 4683
+ 4684 38
= 4681 4685
imp 4686 432
imp 4687 18
imp 4688 18
imp 124 4689
imp 4690 18
imp 4691 18
imp 122 4692
imp 4693 18
imp 4694 18
imp 111 4695
imp 4696 18
imp 4697 18
all 4698
imp 4699 18
imp 4700 18
all 4701
imp 4702 18
imp 4703 18
all 4704
imp 4705 18
imp 4706 18
all 4707
imp 4708 18
imp 4709 18
all 4710
imp 4711 18
imp 4712 18
all 4713
imp 4714 18
imp 4715 18
all 4716
imp 4717 18
imp 4718 18
all 4719
imp 4720 18
imp 99 4721
imp 81 4722
imp 384 4723
all 4724
all 4725
all 4726
imp 4727 18
imp 590 4728
imp 4729 18
imp 4730 18
imp 31 4731
imp 4732 18
imp 4733 18
all 4734
imp 4735 18
imp 4736 18
all 4737
imp 4738 18
imp 379 4728
imp 4740 18
imp 4741 18
imp 31 4742
imp 4743 18
imp 4744 18
all 4745
imp 4746 18
imp 4747 18
all 4748
imp 4749 18
imp 4750 724
imp 4739 4751
all 4752
all 4753
all 4754
all 4755
all 4756
all 4757
all 4758
all 4759
all 4760
all 4761
all 4762
all 4763
all 4764
mp 741 3019 3019
spec 740 131 4766
spec 4765 133 4767
spec 4676 865 4768
spec 4588 743 4769
spec 4484 380 4770
spec 4381 496 4771
spec 4274 488 4772
spec 4172 363 4773
spec 4043 271 4774
spec 3908 100 4775
spec 3770 112 4776
spec 3683 38 4777
spec 3634 22 4778
spec 3563 14 4779
spec 3494 12 4780
mp 3424 4781 3019
mp 864 4782 3019
mp 3205 3390 4783
intro 4784
mp 914 3019 3019
intro 4786
intro 4787
mp 916 3019 4788
intro 4789
dne 4790
mp 914 4785 4791
intro 4792
mp 864 3019 3019
intro 4794
intro 4795
mp 916 3019 4796
intro 4797
dne 4798
mp 864 4793 4799
intro 4800
mp 917 4801 3019
mp 3192 3019 4802
intro 4803
gen 4804
mp 919 3019 4805
intro 4806
dne 4807
mp 3154 3019 4808
intro 4809
gen 4810
mp 922 3019 4811
intro 4812
dne 4813
mp 3114 3019 4814
intro 4815
gen 4816
mp 925 3019 4817
intro 4818
dne 4819
mp 3076 3019 4820
intro 4821
gen 4822
mp 928 3032 4823
intro 4824
dne 4825
intro 4826
intro 4827
gen 4828
gen 4829
gen 4830
gen 4831
gen 4832
gen 4833
gen 4834
gen 4835
gen 4836
gen 4837
gen 4838
gen 4839
gen 4840
gen 4841
gen 4842
intro 4843
intro 4844
intro 4845
intro 3019
mp 742 4846 4847
intro 4848
mp 707 3019 3019
intro 4850
intro 4851
mp 709 3019 4852
intro 4853
dne 4854
mp 567 3019 3019
intro 4856
intro 4857
mp 706 4855 4858
intro 4859
dne 4860
intro 4861
mp 711 4849 4862"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = 0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, ((((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) → ((((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) → (((((n19 * n20) = 0) → ((((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) → (((((n21 * n22) = 0) → ((((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((Nat.succ 0) = n6) → ((((0 = n7) → ((((0 = n8) → ((0 = n9) → False)) → False) → False)) → False) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ n6)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 * n8) = 0) → ((((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) → (((((n9 * n10) = 0) → ((((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 = n11) → ((((n8 = n12) → ((((n9 = n13) → ((n10 = n14) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n12 : Nat, (((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = 0)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) ∧ ((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) ∧ (((n19 * n20) = 0) ∧ ((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) ∧ (((n21 * n22) = 0) ∧ (((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21))))))))))))))))))))))))) → (((Nat.succ 0) = n6) ∧ ((0 = n7) ∧ ((0 = n8) ∧ (0 = n9))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ n6))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) ∧ (((n7 * n8) = 0) ∧ ((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) ∧ (((n9 * n10) = 0) ∧ (((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)))))))))))))))))))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((n7 = n11) ∧ ((n8 = n12) ∧ ((n9 = n13) ∧ (n10 = n14))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → (((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)))))))))))))))))))))))) :=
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
