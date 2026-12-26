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
imp 710 740"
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
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 0 54
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
= 76 77
all 78
all 79
all 80
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 28 8
imp 88 83
all 89
imp 90 83
s 20
+ 92 0
= 93 9
imp 94 83
all 95
imp 96 83
imp 91 97
all 98
all 99
= 0 1
imp 101 83
s 0
= 8 103
imp 104 83
all 105
imp 106 83
imp 102 107
all 108
imp 91 83
= 11 20
imp 111 83
all 112
imp 113 83
imp 110 114
all 115
all 116
= 11 1
imp 118 101
all 119
all 120
v n3
+ 122 0
= 123 20
imp 124 83
all 125
imp 126 83
* 20 103
* 8 103
= 128 129
imp 130 40
imp 127 131
all 132
all 133
all 134
all 131
all 136
all 137
+ 54 1
* 139 139
+ 140 54
+ 1 1
* 142 142
+ 143 1
+ 141 144
* 145 145
+ 146 141
s 147
+ 148 0
* 54 8
s 150
= 149 151
imp 152 83
all 153
imp 154 83
* 0 151
+ 156 147
= 20 157
imp 158 83
all 159
imp 160 83
imp 161 83
imp 155 162
imp 163 83
v n6
v n5
+ 165 166
* 167 167
+ 168 165
v n4
+ 170 122
* 171 171
+ 172 170
+ 169 173
* 174 174
+ 175 169
s 176
+ 177 0
= 178 151
imp 179 83
all 180
imp 181 83
+ 156 176
= 20 183
imp 184 83
all 185
imp 186 83
imp 187 83
imp 182 188
imp 189 83
s 122
+ 191 0
= 192 1
imp 193 83
all 194
imp 195 83
* 191 170
s 197
= 93 198
imp 199 83
all 200
imp 201 83
* 0 198
+ 203 20
= 166 204
imp 205 83
all 206
imp 207 83
imp 208 83
imp 202 209
imp 210 83
s 191
* 212 170
s 213
= 10 214
imp 215 83
all 216
imp 217 83
* 0 214
+ 219 8
= 166 220
imp 221 83
all 222
imp 223 83
imp 224 83
imp 218 225
imp 226 83
v n9
v n7
+ 229 165
* 230 230
+ 231 229
+ 166 170
* 233 233
+ 234 166
+ 232 235
* 236 236
+ 237 232
= 228 238
v n8
+ 122 20
* 241 241
+ 242 122
* 11 11
+ 244 8
+ 243 245
* 246 246
+ 247 243
= 240 248
* 122 20
= 250 1
v n20
* 229 252
v n19
* 165 254
+ 253 255
v n22
v n18
* 166 258
v n17
* 170 260
+ 259 261
* 257 262
v n21
* 170 258
* 166 260
+ 265 266
* 264 267
+ 263 268
+ 256 269
+ 270 20
* 165 252
* 229 254
+ 272 273
* 264 262
* 257 267
+ 275 276
+ 274 277
+ 278 122
= 271 279
= 59 1
* 229 258
* 165 260
+ 282 283
* 166 252
* 170 254
+ 285 286
+ 284 287
+ 288 0
* 165 258
* 229 260
+ 290 291
* 170 252
* 166 254
+ 293 294
+ 292 295
+ 296 8
= 289 297
imp 298 83
imp 281 299
imp 300 83
imp 301 83
imp 280 302
imp 303 83
imp 304 83
imp 251 305
imp 306 83
imp 307 83
imp 249 308
imp 309 83
imp 310 83
imp 239 311
imp 312 83
imp 313 83
all 314
imp 315 83
imp 316 83
all 317
imp 318 83
imp 319 83
all 320
imp 321 83
imp 322 83
all 323
imp 324 83
imp 325 83
all 326
imp 327 83
imp 328 83
all 329
imp 330 83
imp 331 83
all 332
imp 333 83
imp 334 83
all 335
imp 336 83
imp 227 337
imp 211 338
imp 196 339
all 340
all 341
all 342
imp 343 83
imp 190 344
imp 345 83
imp 346 83
imp 164 347
imp 348 83
imp 349 83
all 350
imp 351 83
imp 352 83
all 353
imp 354 83
= 54 122
= 1 20
= 1 8
= 1 0
imp 359 83
imp 358 360
imp 361 83
imp 362 83
imp 357 363
imp 364 83
imp 365 83
imp 356 366
imp 367 83
imp 355 368
all 369
all 370
all 371
all 372
all 373
all 374
all 375
all 376
all 377
all 378
s 229
s 380
* 381 8
s 382
= 178 383
imp 384 83
all 385
imp 386 83
* 0 383
+ 388 176
= 20 389
imp 390 83
all 391
imp 392 83
imp 393 83
imp 387 394
imp 395 83
v n10
s 397
= 192 398
imp 399 83
all 400
imp 401 83
* 229 264
+ 403 272
v n23
+ 294 265
* 405 406
+ 286 259
* 257 408
+ 407 409
+ 404 410
+ 411 20
* 165 264
+ 413 253
* 257 406
* 405 408
+ 415 416
+ 414 417
+ 418 122
= 412 419
+ 273 290
* 166 264
+ 422 293
+ 421 423
+ 424 0
+ 255 282
* 170 264
+ 427 285
+ 426 428
+ 429 8
= 425 430
imp 431 83
imp 281 432
imp 433 83
imp 434 83
imp 420 435
imp 436 83
imp 437 83
imp 251 438
imp 439 83
imp 440 83
imp 249 441
imp 442 83
imp 443 83
imp 239 444
imp 445 83
imp 446 83
all 447
imp 448 83
imp 449 83
all 450
imp 451 83
imp 452 83
all 453
imp 454 83
imp 455 83
all 456
imp 457 83
imp 458 83
all 459
imp 460 83
imp 461 83
all 462
imp 463 83
imp 464 83
all 465
imp 466 83
imp 467 83
all 468
imp 469 83
imp 227 470
imp 211 471
imp 402 472
all 473
all 474
all 475
imp 476 83
imp 396 477
imp 478 83
imp 479 83
imp 164 480
imp 481 83
imp 482 83
all 483
imp 484 83
imp 485 83
all 486
imp 487 83
v n11
s 489
* 490 8
s 491
= 178 492
imp 493 83
all 494
imp 495 83
* 0 492
+ 497 176
= 20 498
imp 499 83
all 500
imp 501 83
imp 502 83
imp 496 503
imp 504 83
v n14
= 192 506
imp 507 83
all 508
imp 509 83
v n25
* 229 511
v n24
* 165 513
+ 512 514
v n27
* 166 405
* 170 257
+ 517 518
* 516 519
v n26
* 170 405
* 166 257
+ 522 523
* 521 524
+ 520 525
+ 515 526
+ 527 20
* 165 511
* 229 513
+ 529 530
* 521 519
* 516 524
+ 532 533
+ 531 534
+ 535 122
= 528 536
* 229 405
* 165 257
+ 538 539
* 166 511
* 170 513
+ 541 542
+ 540 543
+ 544 0
* 165 405
* 229 257
+ 546 547
* 170 511
* 166 513
+ 549 550
+ 548 551
+ 552 8
= 545 553
imp 554 83
imp 281 555
imp 556 83
imp 557 83
imp 537 558
imp 559 83
imp 560 83
imp 251 561
imp 562 83
imp 563 83
imp 249 564
imp 565 83
imp 566 83
imp 239 567
imp 568 83
imp 569 83
all 570
imp 571 83
imp 572 83
all 573
imp 574 83
imp 575 83
all 576
imp 577 83
imp 578 83
all 579
imp 580 83
imp 581 83
all 582
imp 583 83
imp 584 83
all 585
imp 586 83
imp 587 83
all 588
imp 589 83
imp 590 83
all 591
imp 592 83
imp 227 593
imp 211 594
imp 510 595
all 596
all 597
all 598
imp 599 83
imp 505 600
imp 601 83
imp 602 83
imp 164 603
imp 604 83
imp 605 83
all 606
imp 607 83
imp 608 83
all 609
imp 610 83
* 229 165
= 612 1
v n12
* 122 614
* 20 489
+ 615 616
* 8 397
* 0 228
+ 618 619
* 506 620
v n13
* 0 397
* 8 228
+ 623 624
* 622 625
+ 621 626
+ 617 627
+ 628 165
* 20 614
* 122 489
+ 630 631
* 622 620
* 506 625
+ 633 634
+ 632 635
+ 636 229
= 629 637
* 166 170
= 639 1
* 122 397
* 20 228
+ 641 642
* 8 614
* 0 489
+ 644 645
+ 643 646
+ 647 170
* 20 397
* 122 228
+ 649 650
* 0 614
* 8 489
+ 652 653
+ 651 654
+ 655 166
= 648 656
imp 657 83
imp 640 658
imp 659 83
imp 660 83
imp 638 661
imp 662 83
imp 663 83
imp 613 664
imp 665 83
imp 666 83
imp 611 667
imp 668 83
imp 669 83
all 670
imp 671 83
imp 672 83
all 673
imp 674 83
imp 675 83
all 676
imp 677 83
imp 678 83
all 679
imp 680 83
imp 488 681
all 682
all 683
all 684
all 685
all 686
all 687
all 688
all 689
all 690
all 691
all 692
+ 397 228
* 694 694
+ 695 397
+ 240 229
* 697 697
+ 698 240
+ 696 699
* 700 700
+ 701 696
s 702
+ 703 0
= 704 492
imp 705 83
all 706
imp 707 83
+ 497 702
= 20 709
imp 710 83
all 711
imp 712 83
imp 713 83
imp 708 714
imp 715 83
imp 716 600
imp 717 83
imp 718 83
imp 164 719
imp 720 83
imp 721 83
all 722
imp 723 83
imp 724 83
all 725
imp 726 83
* 229 614
* 165 489
+ 728 729
* 166 397
* 170 228
+ 731 732
* 506 733
* 170 397
* 166 228
+ 735 736
* 622 737
+ 734 738
+ 730 739
+ 740 20
* 165 614
* 229 489
+ 742 743
* 622 733
* 506 737
+ 745 746
+ 744 747
+ 748 122
= 741 749
* 229 397
* 165 228
+ 751 752
* 166 614
* 170 489
+ 754 755
+ 753 756
+ 757 0
* 165 397
* 229 228
+ 759 760
* 170 614
* 166 489
+ 762 763
+ 761 764
+ 765 8
= 758 766
imp 767 83
imp 281 768
imp 769 83
imp 770 83
imp 750 771
imp 772 83
imp 773 83
imp 251 774
imp 775 83
s 490
* 777 8
s 778
= 178 779
imp 780 83
all 781
imp 782 83
* 0 779
+ 784 176
= 20 785
imp 786 83
all 787
imp 788 83
imp 789 83
imp 783 790
imp 791 83
s 506
= 192 793
imp 794 83
all 795
imp 796 83
imp 797 595
all 798
all 799
all 800
imp 801 83
imp 792 802
imp 803 83
imp 804 83
imp 164 805
imp 806 83
imp 807 83
all 808
imp 809 83
imp 810 83
all 811
imp 812 83
imp 776 813
imp 727 814
all 815
all 816
all 817
all 818
all 819
all 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
all 829
imp 830 83
imp 693 831
imp 832 83
imp 833 83
imp 379 834
imp 835 83
imp 836 379
imp 836 693
= 123 21
+ 8 20
+ 0 122
= 840 841
imp 839 842
all 843
all 844
all 845
all 846
+ 166 20
= 848 171
+ 166 0
+ 170 8
= 850 851
imp 839 852
imp 849 853
all 854
all 855
all 856
all 857
all 858
all 859
= 8 1
imp 102 861
imp 281 862
all 863
all 864
= 122 8
= 20 0
imp 867 83
imp 866 868
imp 869 83
imp 839 870
imp 281 871
imp 251 872
all 873
all 874
all 875
all 876
imp 852 870
imp 849 878
imp 281 879
imp 251 880
all 881
all 882
all 883
all 884
all 885
all 886
v n15
* 489 888
* 397 506
+ 889 890
* 228 622
* 240 614
+ 892 893
* 260 894
v n16
* 240 622
* 228 614
+ 897 898
* 896 899
+ 895 900
+ 891 901
+ 902 165
* 397 888
* 489 506
+ 904 905
* 896 894
* 260 899
+ 907 908
+ 906 909
+ 910 229
= 903 911
* 489 622
* 397 614
+ 913 914
* 228 888
* 240 506
+ 916 917
+ 915 918
+ 919 170
* 397 622
* 489 614
+ 921 922
* 240 888
* 228 506
+ 924 925
+ 923 926
+ 927 166
= 920 928
imp 929 83
imp 640 930
imp 931 83
imp 932 83
imp 912 933
imp 934 83
imp 935 83
imp 613 936
imp 937 83
+ 902 20
+ 910 122
= 939 940
+ 919 0
+ 927 8
= 942 943
imp 944 83
imp 281 945
imp 946 83
imp 947 83
imp 941 948
imp 949 83
imp 950 83
imp 251 951
imp 952 83
= 229 122
= 165 20
= 166 8
= 170 0
imp 957 83
imp 956 958
imp 959 83
imp 960 83
imp 955 961
imp 962 83
imp 963 83
imp 954 964
imp 965 83
imp 953 966
imp 938 967
all 968
all 969
all 970
all 971
all 972
all 973
all 974
all 975
all 976
all 977
all 978
all 979
all 980
all 981
all 982
all 983
all 984
all 985
imp 611 966
imp 727 987
all 988
all 989
all 990
all 991
all 992
all 993
all 994
all 995
= 704 779
imp 997 83
all 998
imp 999 83
+ 784 702
= 20 1001
imp 1002 83
all 1003
imp 1004 83
imp 1005 83
imp 1000 1006
imp 1007 83
imp 1008 802
imp 1009 83
imp 1010 83
imp 164 1011
imp 1012 83
imp 1013 83
all 1014
imp 1015 83
imp 1016 83
all 1017
imp 1018 83
imp 813 966
imp 1019 1020
all 1021
all 1022
all 1023
all 1024
all 1025
all 1026
all 1027
all 1028
imp 996 1029
all 1030
= 704 151
imp 1032 83
all 1033
imp 1034 83
+ 156 702
= 20 1036
imp 1037 83
all 1038
imp 1039 83
imp 1040 83
imp 1035 1041
imp 1042 83
+ 530 546
+ 523 427
* 521 1045
+ 518 422
* 511 1047
+ 1046 1048
+ 1044 1049
+ 1050 20
+ 514 538
* 511 1045
* 521 1047
+ 1053 1054
+ 1052 1055
+ 1056 122
= 1051 1057
+ 547 413
+ 550 522
+ 1059 1060
+ 1061 0
+ 539 403
+ 542 517
+ 1063 1064
+ 1065 8
= 1062 1066
imp 1067 83
imp 281 1068
imp 1069 83
imp 1070 83
imp 1058 1071
imp 1072 83
imp 1073 83
imp 251 1074
imp 1075 83
imp 1076 83
imp 249 1077
imp 1078 83
imp 1079 83
imp 239 1080
imp 1081 83
imp 1082 83
all 1083
imp 1084 83
imp 1085 83
all 1086
imp 1087 83
imp 1088 83
all 1089
imp 1090 83
imp 1091 83
all 1092
imp 1093 83
imp 1094 83
all 1095
imp 1096 83
imp 1097 83
all 1098
imp 1099 83
imp 1100 83
all 1101
imp 1102 83
imp 1103 83
all 1104
imp 1105 83
imp 227 1106
imp 211 1107
imp 196 1108
all 1109
all 1110
all 1111
imp 1112 83
imp 1043 1113
imp 1114 83
imp 1115 83
imp 164 1116
imp 1117 83
imp 1118 83
all 1119
imp 1120 83
imp 1121 83
all 1122
imp 1123 83
imp 190 1113
imp 1125 83
imp 1126 83
imp 164 1127
imp 1128 83
imp 1129 83
all 1130
imp 1131 83
imp 1132 83
all 1133
imp 1134 83
imp 1135 966
imp 1124 1136
all 1137
all 1138
all 1139
all 1140
all 1141
all 1142
all 1143
all 1144
ind 996
= 54 229
= 1 165
= 1 166
= 1 170
imp 1150 83
imp 1149 1151
imp 1152 83
imp 1153 83
imp 1148 1154
imp 1155 83
imp 1156 83
imp 1147 1157
imp 1158 83
hyp
= 240 0
= 0 54
refl 54
law 1163
subst 1162 54 229 1160 1164
subst 1161 54 122 1160 1165
mp 954 1160 1166
= 229 0
refl 1
law 1169
subst 101 1 165 1160 1170
subst 1168 1 20 1160 1171
mp 955 1160 1172
= 165 0
subst 101 1 166 1160 1170
subst 1174 1 8 1160 1175
mp 956 1160 1176
= 166 0
subst 101 1 170 1160 1170
subst 1178 1 0 1160 1179
mp 957 1177 1180
intro 1181
mp 960 1173 1182
intro 1183
mp 963 1167 1184
intro 1185
intro 1186
mp 359 1160 1160
intro 1188
intro 1189
mp 361 1160 1190
intro 1191
dne 1192
mp 359 1187 1193
intro 1194
mp 358 1160 1160
intro 1196
intro 1197
mp 361 1160 1198
intro 1199
dne 1200
mp 358 1195 1201
intro 1202
mp 362 1160 1160
intro 1204
intro 1205
mp 364 1160 1206
intro 1207
dne 1208
mp 362 1203 1209
intro 1210
mp 357 1160 1160
intro 1212
intro 1213
mp 364 1160 1214
intro 1215
dne 1216
mp 357 1211 1217
intro 1218
mp 365 1160 1160
intro 1220
intro 1221
mp 367 1160 1222
intro 1223
dne 1224
mp 365 1219 1225
intro 1226
mp 356 1160 1160
intro 1228
intro 1229
mp 367 1160 1230
intro 1231
dne 1232
mp 356 1227 1233
intro 1234
+ 166 122
* 1236 1236
+ 1237 166
+ 232 1238
* 1239 1239
+ 1240 232
s 1241
+ 1242 0
= 1243 151
imp 1244 83
all 1245
imp 1246 83
+ 156 1241
= 20 1248
imp 1249 83
all 1250
imp 1251 83
imp 1252 83
imp 1247 1253
imp 1254 83
imp 196 595
all 1256
all 1257
all 1258
imp 1259 83
imp 1255 1260
imp 1261 83
imp 1262 83
imp 164 1263
imp 1264 83
imp 1265 83
all 1266
imp 1267 83
imp 1268 83
all 1269
imp 1270 83
= 54 170
= 1 122
imp 357 360
imp 1274 83
imp 1275 83
imp 1273 1276
imp 1277 83
imp 1278 83
imp 1272 1279
imp 1280 83
imp 1271 1281
+ 699 173
* 1283 1283
+ 1284 699
s 1285
+ 1286 0
= 1287 151
imp 1288 83
all 1289
imp 1290 83
+ 156 1285
= 20 1292
imp 1293 83
all 1294
imp 1295 83
imp 1296 83
imp 1291 1297
imp 1298 83
* 229 521
+ 1300 529
v n28
* 1302 1060
* 516 1064
+ 1303 1304
+ 1301 1305
+ 1306 20
* 165 521
+ 1308 512
* 516 1060
* 1302 1064
+ 1310 1311
+ 1309 1312
+ 1313 122
= 1307 1314
* 166 521
+ 1316 549
+ 1044 1317
+ 1318 0
* 170 521
+ 1320 541
+ 1052 1321
+ 1322 8
= 1319 1323
imp 1324 83
imp 281 1325
imp 1326 83
imp 1327 83
imp 1315 1328
imp 1329 83
imp 1330 83
imp 251 1331
imp 1332 83
imp 1333 83
imp 249 1334
imp 1335 83
imp 1336 83
imp 239 1337
imp 1338 83
imp 1339 83
all 1340
imp 1341 83
imp 1342 83
all 1343
imp 1344 83
imp 1345 83
all 1346
imp 1347 83
imp 1348 83
all 1349
imp 1350 83
imp 1351 83
all 1352
imp 1353 83
imp 1354 83
all 1355
imp 1356 83
imp 1357 83
all 1358
imp 1359 83
imp 1360 83
all 1361
imp 1362 83
imp 227 1363
imp 211 1364
imp 196 1365
all 1366
all 1367
all 1368
imp 1369 83
imp 1299 1370
imp 1371 83
imp 1372 83
imp 164 1373
imp 1374 83
imp 1375 83
all 1376
imp 1377 83
imp 1378 83
all 1379
imp 1380 83
= 54 166
imp 1150 363
imp 1383 83
imp 1384 83
imp 1382 1385
imp 1386 83
imp 1381 1387
all 1388
+ 228 166
* 1390 1390
+ 1391 228
+ 1392 173
* 1393 1393
+ 1394 1392
s 1395
+ 1396 0
= 1397 151
imp 1398 83
all 1399
imp 1400 83
+ 156 1395
= 20 1402
imp 1403 83
all 1404
imp 1405 83
imp 1406 83
imp 1401 1407
imp 1408 83
* 229 516
+ 1410 1308
v n29
* 1412 543
* 1302 551
+ 1413 1414
+ 1411 1415
+ 1416 20
* 165 516
+ 1418 1300
* 1302 543
* 1412 551
+ 1420 1421
+ 1419 1422
+ 1423 122
= 1417 1424
* 166 516
+ 1426 1320
+ 515 1427
+ 1428 0
* 170 516
+ 1430 1316
+ 531 1431
+ 1432 8
= 1429 1433
imp 1434 83
imp 281 1435
imp 1436 83
imp 1437 83
imp 1425 1438
imp 1439 83
imp 1440 83
imp 251 1441
imp 1442 83
imp 1443 83
imp 249 1444
imp 1445 83
imp 1446 83
imp 239 1447
imp 1448 83
imp 1449 83
all 1450
imp 1451 83
imp 1452 83
all 1453
imp 1454 83
imp 1455 83
all 1456
imp 1457 83
imp 1458 83
all 1459
imp 1460 83
imp 1461 83
all 1462
imp 1463 83
imp 1464 83
all 1465
imp 1466 83
imp 1467 83
all 1468
imp 1469 83
imp 1470 83
all 1471
imp 1472 83
imp 227 1473
imp 211 1474
imp 196 1475
all 1476
all 1477
all 1478
imp 1479 83
imp 1409 1480
imp 1481 83
imp 1482 83
imp 164 1483
imp 1484 83
imp 1485 83
all 1486
imp 1487 83
imp 1488 83
all 1489
imp 1490 83
= 54 165
imp 1492 366
imp 1493 83
imp 1491 1494
all 1495
all 1496
* 229 1302
+ 1498 1418
v n30
* 1500 1317
* 1412 1321
+ 1501 1502
+ 1499 1503
+ 1504 20
* 165 1302
+ 1506 1410
* 1412 1317
* 1500 1321
+ 1508 1509
+ 1507 1510
+ 1511 122
= 1505 1512
* 166 1302
+ 1514 1430
+ 1301 1515
+ 1516 0
* 170 1302
+ 1518 1426
+ 1309 1519
+ 1520 8
= 1517 1521
imp 1522 83
imp 281 1523
imp 1524 83
imp 1525 83
imp 1513 1526
imp 1527 83
imp 1528 83
imp 251 1529
imp 1530 83
imp 1531 83
imp 249 1532
imp 1533 83
imp 1534 83
imp 239 1535
imp 1536 83
imp 1537 83
all 1538
imp 1539 83
imp 1540 83
all 1541
imp 1542 83
imp 1543 83
all 1544
imp 1545 83
imp 1546 83
all 1547
imp 1548 83
imp 1549 83
all 1550
imp 1551 83
imp 1552 83
all 1553
imp 1554 83
imp 1555 83
all 1556
imp 1557 83
imp 1558 83
all 1559
imp 1560 83
imp 227 1561
imp 211 1562
imp 196 1563
all 1564
all 1565
all 1566
imp 1567 83
imp 190 1568
imp 1569 83
imp 1570 83
imp 164 1571
imp 1572 83
imp 1573 83
all 1574
imp 1575 83
imp 1576 83
all 1577
imp 1578 83
imp 1579 368
all 1580
all 1581
all 1582
* 229 1412
+ 1584 1506
v n31
+ 1426 261
* 1586 1587
+ 1430 266
* 1500 1589
+ 1588 1590
+ 1585 1591
+ 1592 20
* 165 1412
+ 1594 1498
* 1500 1587
* 1586 1589
+ 1596 1597
+ 1595 1598
+ 1599 122
= 1593 1600
+ 1410 283
* 166 1412
+ 1603 1518
+ 1602 1604
+ 1605 0
+ 1418 291
* 170 1412
+ 1608 1514
+ 1607 1609
+ 1610 8
= 1606 1611
imp 1612 83
imp 281 1613
imp 1614 83
imp 1615 83
imp 1601 1616
imp 1617 83
imp 1618 83
imp 251 1619
imp 1620 83
imp 1621 83
imp 249 1622
imp 1623 83
imp 1624 83
imp 239 1625
imp 1626 83
imp 1627 83
all 1628
imp 1629 83
imp 1630 83
all 1631
imp 1632 83
imp 1633 83
all 1634
imp 1635 83
imp 1636 83
all 1637
imp 1638 83
imp 1639 83
all 1640
imp 1641 83
imp 1642 83
all 1643
imp 1644 83
imp 1645 83
all 1646
imp 1647 83
imp 1648 83
all 1649
imp 1650 83
imp 227 1651
imp 211 1652
imp 196 1653
all 1654
all 1655
all 1656
imp 1657 83
imp 190 1658
imp 1659 83
imp 1660 83
imp 164 1661
imp 1662 83
imp 1663 83
all 1664
imp 1665 83
imp 1666 83
all 1667
imp 1668 83
imp 1669 368
all 1670
all 1671
all 1672
all 1673
* 229 1500
+ 1675 1594
v n32
* 1677 262
* 1586 267
+ 1678 1679
+ 1676 1680
+ 1681 20
* 165 1500
+ 1683 1584
* 1586 262
* 1677 267
+ 1685 1686
+ 1684 1687
+ 1688 122
= 1682 1689
* 166 1500
+ 1691 1608
+ 284 1692
+ 1693 0
* 170 1500
+ 1695 1603
+ 292 1696
+ 1697 8
= 1694 1698
imp 1699 83
imp 281 1700
imp 1701 83
imp 1702 83
imp 1690 1703
imp 1704 83
imp 1705 83
imp 251 1706
imp 1707 83
imp 1708 83
imp 249 1709
imp 1710 83
imp 1711 83
imp 239 1712
imp 1713 83
imp 1714 83
all 1715
imp 1716 83
imp 1717 83
all 1718
imp 1719 83
imp 1720 83
all 1721
imp 1722 83
imp 1723 83
all 1724
imp 1725 83
imp 1726 83
all 1727
imp 1728 83
imp 1729 83
all 1730
imp 1731 83
imp 1732 83
all 1733
imp 1734 83
imp 1735 83
all 1736
imp 1737 83
imp 227 1738
imp 211 1739
imp 196 1740
all 1741
all 1742
all 1743
imp 1744 83
imp 190 1745
imp 1746 83
imp 1747 83
imp 164 1748
imp 1749 83
imp 1750 83
all 1751
imp 1752 83
imp 1753 83
all 1754
imp 1755 83
imp 1756 368
all 1757
all 1758
all 1759
all 1760
all 1761
* 229 1586
+ 1763 255
v n33
* 1765 262
+ 1766 1686
+ 1764 1767
+ 1768 20
* 165 1586
+ 1770 273
* 1765 267
+ 1678 1772
+ 1771 1773
+ 1774 122
= 1769 1775
* 166 1586
+ 1777 286
+ 284 1778
+ 1779 0
* 170 1586
+ 1781 294
+ 292 1782
+ 1783 8
= 1780 1784
imp 1785 83
imp 281 1786
imp 1787 83
imp 1788 83
imp 1776 1789
imp 1790 83
imp 1791 83
imp 251 1792
imp 1793 83
imp 1794 83
imp 249 1795
imp 1796 83
imp 1797 83
imp 239 1798
imp 1799 83
imp 1800 83
all 1801
imp 1802 83
imp 1803 83
all 1804
imp 1805 83
imp 1806 83
all 1807
imp 1808 83
imp 1809 83
all 1810
imp 1811 83
imp 1812 83
all 1813
imp 1814 83
imp 1815 83
all 1816
imp 1817 83
imp 1818 83
all 1819
imp 1820 83
imp 1821 83
all 1822
imp 1823 83
imp 227 1824
imp 211 1825
imp 196 1826
all 1827
all 1828
all 1829
imp 1830 83
imp 190 1831
imp 1832 83
imp 1833 83
imp 164 1834
imp 1835 83
imp 1836 83
all 1837
imp 1838 83
imp 1839 83
all 1840
imp 1841 83
imp 1842 368
all 1843
all 1844
all 1845
all 1846
all 1847
all 1848
v n34
* 1850 262
+ 1851 1772
+ 256 1852
+ 1853 20
* 1850 267
+ 1766 1855
+ 274 1856
+ 1857 122
= 1854 1858
imp 1859 302
imp 1860 83
imp 1861 83
imp 251 1862
imp 1863 83
imp 1864 83
imp 249 1865
imp 1866 83
imp 1867 83
imp 239 1868
imp 1869 83
imp 1870 83
all 1871
imp 1872 83
imp 1873 83
all 1874
imp 1875 83
imp 1876 83
all 1877
imp 1878 83
imp 1879 83
all 1880
imp 1881 83
imp 1882 83
all 1883
imp 1884 83
imp 1885 83
all 1886
imp 1887 83
imp 1888 83
all 1889
imp 1890 83
imp 1891 83
all 1892
imp 1893 83
imp 227 1894
imp 211 1895
imp 196 1896
all 1897
all 1898
all 1899
imp 1900 83
imp 190 1901
imp 1902 83
imp 1903 83
imp 164 1904
imp 1905 83
imp 1906 83
all 1907
imp 1908 83
imp 1909 83
all 1910
imp 1911 83
imp 1912 368
all 1913
all 1914
all 1915
all 1916
all 1917
all 1918
all 1919
v n35
* 1921 262
+ 1922 268
+ 256 1923
+ 1924 20
* 1921 267
+ 275 1926
+ 274 1927
+ 1928 122
= 1925 1929
imp 1930 302
imp 1931 83
imp 1932 83
imp 251 1933
imp 1934 83
imp 1935 83
imp 249 1936
imp 1937 83
imp 1938 83
imp 239 1939
imp 1940 83
imp 1941 83
all 1942
imp 1943 83
imp 1944 83
all 1945
imp 1946 83
imp 1947 83
all 1948
imp 1949 83
imp 1950 83
all 1951
imp 1952 83
imp 1953 83
all 1954
imp 1955 83
imp 1956 83
all 1957
imp 1958 83
imp 1959 83
all 1960
imp 1961 83
imp 1962 83
all 1963
imp 1964 83
imp 227 1965
imp 211 1966
imp 196 1967
all 1968
all 1969
all 1970
imp 1971 83
imp 190 1972
imp 1973 83
imp 1974 83
imp 164 1975
imp 1976 83
imp 1977 83
all 1978
imp 1979 83
imp 1980 83
all 1981
imp 1982 83
imp 1983 368
all 1984
all 1985
all 1986
all 1987
all 1988
all 1989
all 1990
all 1991
mp 836 1160 1160
spec 378 622 1993
spec 1992 614 1994
spec 1920 489 1995
spec 1849 397 1996
spec 1762 228 1997
spec 1674 240 1998
spec 1583 122 1999
spec 1497 20 2000
spec 1389 8 2001
spec 1282 0 2002
mp 1135 2003 1160
mp 368 1235 2004
intro 2005
mp 1150 1160 1160
intro 2007
intro 2008
mp 1152 1160 2009
intro 2010
dne 2011
mp 1150 2006 2012
intro 2013
mp 1149 1160 1160
intro 2015
intro 2016
mp 1152 1160 2017
intro 2018
dne 2019
mp 1149 2014 2020
intro 2021
mp 1153 1160 1160
intro 2023
intro 2024
mp 1155 1160 2025
intro 2026
dne 2027
mp 1153 2022 2028
intro 2029
mp 1148 1160 1160
intro 2031
intro 2032
mp 1155 1160 2033
intro 2034
dne 2035
mp 1148 2030 2036
intro 2037
mp 1156 1160 1160
intro 2039
intro 2040
mp 1158 1160 2041
intro 2042
dne 2043
mp 1156 2038 2044
intro 2045
mp 1147 1160 1160
intro 2047
intro 2048
mp 1158 1160 2049
intro 2050
dne 2051
mp 1147 2046 2052
intro 2053
+ 489 397
* 2055 2055
+ 2056 489
+ 228 122
* 2058 2058
+ 2059 228
+ 2057 2060
* 2061 2061
+ 2062 2057
s 2063
+ 2064 0
= 2065 151
imp 2066 83
all 2067
imp 2068 83
+ 156 2063
= 20 2070
imp 2071 83
all 2072
imp 2073 83
imp 2074 83
imp 2069 2075
imp 2076 83
imp 2077 1260
imp 2078 83
imp 2079 83
imp 164 2080
imp 2081 83
imp 2082 83
all 2083
imp 2084 83
imp 2085 83
all 2086
imp 2087 83
= 54 240
= 1 229
imp 1148 360
imp 2091 83
imp 2092 83
imp 2090 2093
imp 2094 83
imp 2095 83
imp 2089 2096
imp 2097 83
imp 2088 2098
+ 614 489
* 2100 2100
+ 2101 614
+ 2102 173
* 2103 2103
+ 2104 2102
s 2105
+ 2106 0
= 2107 151
imp 2108 83
all 2109
imp 2110 83
+ 156 2105
= 20 2112
imp 2113 83
all 2114
imp 2115 83
imp 2116 83
imp 2111 2117
imp 2118 83
imp 2119 1370
imp 2120 83
imp 2121 83
imp 164 2122
imp 2123 83
imp 2124 83
all 2125
imp 2126 83
imp 2127 83
all 2128
imp 2129 83
= 54 228
= 1 240
imp 2132 363
imp 2133 83
imp 2134 83
imp 2131 2135
imp 2136 83
imp 2130 2137
all 2138
+ 622 166
* 2140 2140
+ 2141 622
+ 2142 173
* 2143 2143
+ 2144 2142
s 2145
+ 2146 0
= 2147 151
imp 2148 83
all 2149
imp 2150 83
+ 156 2145
= 20 2152
imp 2153 83
all 2154
imp 2155 83
imp 2156 83
imp 2151 2157
imp 2158 83
imp 2159 1480
imp 2160 83
imp 2161 83
imp 164 2162
imp 2163 83
imp 2164 83
all 2165
imp 2166 83
imp 2167 83
all 2168
imp 2169 83
= 54 397
imp 2171 366
imp 2172 83
imp 2170 2173
all 2174
all 2175
spec 1583 229 1999
spec 2176 165 2177
spec 2139 166 2178
spec 2099 170 2179
mp 1124 2180 1160
mp 1159 2054 2181
intro 2182
intro 2183
gen 2184
gen 2185
gen 2186
gen 2187
gen 2188
gen 2189
gen 2190
gen 2191
mp 1145 1146 2192
s 888
* 2194 8
s 2195
= 178 2196
imp 2197 83
all 2198
imp 2199 83
* 0 2196
+ 2201 176
= 20 2202
imp 2203 83
all 2204
imp 2205 83
imp 2206 83
imp 2200 2207
imp 2208 83
= 192 258
imp 2210 83
all 2211
imp 2212 83
* 1586 1427
* 1500 1431
+ 2214 2215
+ 1585 2216
+ 2217 20
* 1500 1427
* 1586 1431
+ 2219 2220
+ 1595 2221
+ 2222 122
= 2218 2223
+ 1411 1604
+ 2225 0
+ 1419 1609
+ 2227 8
= 2226 2228
imp 2229 83
imp 281 2230
imp 2231 83
imp 2232 83
imp 2224 2233
imp 2234 83
imp 2235 83
imp 251 2236
imp 2237 83
imp 2238 83
imp 249 2239
imp 2240 83
imp 2241 83
imp 239 2242
imp 2243 83
imp 2244 83
all 2245
imp 2246 83
imp 2247 83
all 2248
imp 2249 83
imp 2250 83
all 2251
imp 2252 83
imp 2253 83
all 2254
imp 2255 83
imp 2256 83
all 2257
imp 2258 83
imp 2259 83
all 2260
imp 2261 83
imp 2262 83
all 2263
imp 2264 83
imp 2265 83
all 2266
imp 2267 83
imp 227 2268
imp 211 2269
imp 2213 2270
all 2271
all 2272
all 2273
imp 2274 83
imp 2209 2275
imp 2276 83
imp 2277 83
imp 164 2278
imp 2279 83
imp 2280 83
all 2281
imp 2282 83
imp 2283 83
all 2284
imp 2285 83
* 489 397
= 2287 1
* 122 896
* 20 888
+ 2289 2290
* 8 506
* 0 622
+ 2292 2293
* 258 2294
* 0 506
* 8 622
+ 2296 2297
* 260 2298
+ 2295 2299
+ 2291 2300
+ 2301 397
* 20 896
* 122 888
+ 2303 2304
* 260 2294
* 258 2298
+ 2306 2307
+ 2305 2308
+ 2309 489
= 2302 2310
* 228 240
= 2312 1
* 122 506
* 20 622
+ 2314 2315
* 8 896
* 0 888
+ 2317 2318
+ 2316 2319
+ 2320 240
* 20 506
* 122 622
+ 2322 2323
* 0 896
* 8 888
+ 2325 2326
+ 2324 2327
+ 2328 228
= 2321 2329
imp 2330 83
imp 2313 2331
imp 2332 83
imp 2333 83
imp 2311 2334
imp 2335 83
imp 2336 83
imp 2288 2337
imp 2338 83
imp 2339 83
imp 2286 2340
imp 2341 83
imp 2342 83
all 2343
imp 2344 83
imp 2345 83
all 2346
imp 2347 83
imp 2348 83
all 2349
imp 2350 83
imp 2351 83
all 2352
s 614
s 2354
* 2355 8
s 2356
= 2065 2357
imp 2358 83
all 2359
imp 2360 83
* 0 2357
+ 2362 2063
= 20 2363
imp 2364 83
all 2365
imp 2366 83
imp 2367 83
imp 2361 2368
imp 2369 83
= 192 2194
imp 2371 83
all 2372
imp 2373 83
imp 2374 1365
all 2375
all 2376
all 2377
imp 2378 83
imp 2370 2379
imp 2380 83
imp 2381 83
imp 164 2382
imp 2383 83
imp 2384 83
all 2385
imp 2386 83
imp 2387 83
all 2388
imp 2389 83
s 896
* 2391 8
s 2392
= 178 2393
imp 2394 83
all 2395
imp 2396 83
* 0 2393
+ 2398 176
= 20 2399
imp 2400 83
all 2401
imp 2402 83
imp 2403 83
imp 2397 2404
imp 2405 83
= 192 254
imp 2407 83
all 2408
imp 2409 83
* 1677 1515
* 1586 1519
+ 2411 2412
+ 1676 2413
+ 2414 20
* 1586 1515
* 1677 1519
+ 2416 2417
+ 1684 2418
+ 2419 122
= 2415 2420
+ 1499 1692
+ 2422 0
+ 1507 1696
+ 2424 8
= 2423 2425
imp 2426 83
imp 281 2427
imp 2428 83
imp 2429 83
imp 2421 2430
imp 2431 83
imp 2432 83
imp 251 2433
imp 2434 83
imp 2435 83
imp 249 2436
imp 2437 83
imp 2438 83
imp 239 2439
imp 2440 83
imp 2441 83
all 2442
imp 2443 83
imp 2444 83
all 2445
imp 2446 83
imp 2447 83
all 2448
imp 2449 83
imp 2450 83
all 2451
imp 2452 83
imp 2453 83
all 2454
imp 2455 83
imp 2456 83
all 2457
imp 2458 83
imp 2459 83
all 2460
imp 2461 83
imp 2462 83
all 2463
imp 2464 83
imp 227 2465
imp 211 2466
imp 2410 2467
all 2468
all 2469
all 2470
imp 2471 83
imp 2406 2472
imp 2473 83
imp 2474 83
imp 164 2475
imp 2476 83
imp 2477 83
all 2478
imp 2479 83
imp 2480 83
all 2481
imp 2482 83
* 614 489
= 2484 1
* 122 260
+ 2486 2303
+ 2326 2296
* 254 2488
+ 2318 2292
* 258 2490
+ 2489 2491
+ 2487 2492
+ 2493 489
* 20 260
+ 2495 2289
* 258 2488
* 254 2490
+ 2497 2498
+ 2496 2499
+ 2500 614
= 2494 2501
* 397 170
= 2503 1
+ 2304 2322
* 8 260
+ 2506 2325
+ 2505 2507
+ 2508 170
+ 2290 2314
* 0 260
+ 2511 2317
+ 2510 2512
+ 2513 397
= 2509 2514
imp 2515 83
imp 2504 2516
imp 2517 83
imp 2518 83
imp 2502 2519
imp 2520 83
imp 2521 83
imp 2485 2522
imp 2523 83
imp 2524 83
imp 2483 2525
imp 2526 83
imp 2527 83
all 2528
imp 2529 83
imp 2530 83
all 2531
imp 2532 83
imp 2533 83
all 2534
imp 2535 83
imp 2536 83
all 2537
imp 2538 83
imp 2390 2539
s 622
s 2541
* 2542 8
s 2543
= 2107 2544
imp 2545 83
all 2546
imp 2547 83
* 0 2544
+ 2549 2105
= 20 2550
imp 2551 83
all 2552
imp 2553 83
imp 2554 83
imp 2548 2555
imp 2556 83
= 192 2391
imp 2558 83
all 2559
imp 2560 83
imp 2561 1475
all 2562
all 2563
all 2564
imp 2565 83
imp 2557 2566
imp 2567 83
imp 2568 83
imp 164 2569
imp 2570 83
imp 2571 83
all 2572
imp 2573 83
imp 2574 83
all 2575
imp 2576 83
s 260
* 2578 8
s 2579
= 178 2580
imp 2581 83
all 2582
imp 2583 83
* 0 2580
+ 2585 176
= 20 2586
imp 2587 83
all 2588
imp 2589 83
imp 2590 83
imp 2584 2591
imp 2592 83
= 192 252
imp 2594 83
all 2595
imp 2596 83
+ 1763 1683
* 1765 1604
* 1677 1609
+ 2599 2600
+ 2598 2601
+ 2602 20
+ 1770 1675
* 1677 1604
* 1765 1609
+ 2605 2606
+ 2604 2607
+ 2608 122
= 2603 2609
+ 1777 1695
+ 1585 2611
+ 2612 0
+ 1781 1691
+ 1595 2614
+ 2615 8
= 2613 2616
imp 2617 83
imp 281 2618
imp 2619 83
imp 2620 83
imp 2610 2621
imp 2622 83
imp 2623 83
imp 251 2624
imp 2625 83
imp 2626 83
imp 249 2627
imp 2628 83
imp 2629 83
imp 239 2630
imp 2631 83
imp 2632 83
all 2633
imp 2634 83
imp 2635 83
all 2636
imp 2637 83
imp 2638 83
all 2639
imp 2640 83
imp 2641 83
all 2642
imp 2643 83
imp 2644 83
all 2645
imp 2646 83
imp 2647 83
all 2648
imp 2649 83
imp 2650 83
all 2651
imp 2652 83
imp 2653 83
all 2654
imp 2655 83
imp 227 2656
imp 211 2657
imp 2597 2658
all 2659
all 2660
all 2661
imp 2662 83
imp 2593 2663
imp 2664 83
imp 2665 83
imp 164 2666
imp 2667 83
imp 2668 83
all 2669
imp 2670 83
imp 2671 83
all 2672
imp 2673 83
* 622 614
= 2675 1
* 122 258
+ 2677 2495
* 252 2319
* 254 2327
+ 2679 2680
+ 2678 2681
+ 2682 614
* 20 258
+ 2684 2486
* 254 2319
* 252 2327
+ 2686 2687
+ 2685 2688
+ 2689 622
= 2683 2690
* 8 258
+ 2692 2511
+ 2291 2693
+ 2694 170
* 0 258
+ 2696 2506
+ 2305 2697
+ 2698 166
= 2695 2699
imp 2700 83
imp 640 2701
imp 2702 83
imp 2703 83
imp 2691 2704
imp 2705 83
imp 2706 83
imp 2676 2707
imp 2708 83
imp 2709 83
imp 2674 2710
imp 2711 83
imp 2712 83
all 2713
imp 2714 83
imp 2715 83
all 2716
imp 2717 83
imp 2718 83
all 2719
imp 2720 83
imp 2721 83
all 2722
imp 2723 83
imp 2577 2724
all 2725
s 793
* 2727 8
s 2728
= 2147 2729
imp 2730 83
all 2731
imp 2732 83
* 0 2729
+ 2734 2145
= 20 2735
imp 2736 83
all 2737
imp 2738 83
imp 2739 83
imp 2733 2740
imp 2741 83
= 192 2578
imp 2743 83
all 2744
imp 2745 83
imp 2746 1563
all 2747
all 2748
all 2749
imp 2750 83
imp 2742 2751
imp 2752 83
imp 2753 83
imp 164 2754
imp 2755 83
imp 2756 83
all 2757
imp 2758 83
imp 2759 83
all 2760
imp 2761 83
s 258
* 2763 8
s 2764
= 178 2765
imp 2766 83
all 2767
imp 2768 83
* 0 2765
+ 2770 176
= 20 2771
imp 2772 83
all 2773
imp 2774 83
imp 2775 83
imp 2769 2776
imp 2777 83
= 192 264
imp 2779 83
all 2780
imp 2781 83
* 229 1677
+ 2783 1770
* 1850 1692
* 1765 1696
+ 2785 2786
+ 2784 2787
+ 2788 20
* 165 1677
+ 2790 1763
* 1765 1692
* 1850 1696
+ 2792 2793
+ 2791 2794
+ 2795 122
= 2789 2796
* 166 1677
+ 2798 1781
+ 1676 2799
+ 2800 0
* 170 1677
+ 2802 1777
+ 1684 2803
+ 2804 8
= 2801 2805
imp 2806 83
imp 281 2807
imp 2808 83
imp 2809 83
imp 2797 2810
imp 2811 83
imp 2812 83
imp 251 2813
imp 2814 83
imp 2815 83
imp 249 2816
imp 2817 83
imp 2818 83
imp 239 2819
imp 2820 83
imp 2821 83
all 2822
imp 2823 83
imp 2824 83
all 2825
imp 2826 83
imp 2827 83
all 2828
imp 2829 83
imp 2830 83
all 2831
imp 2832 83
imp 2833 83
all 2834
imp 2835 83
imp 2836 83
all 2837
imp 2838 83
imp 2839 83
all 2840
imp 2841 83
imp 2842 83
all 2843
imp 2844 83
imp 227 2845
imp 211 2846
imp 2782 2847
all 2848
all 2849
all 2850
imp 2851 83
imp 2778 2852
imp 2853 83
imp 2854 83
imp 164 2855
imp 2856 83
imp 2857 83
all 2858
imp 2859 83
imp 2860 83
all 2861
imp 2862 83
* 506 165
= 2864 1
* 122 254
+ 2866 2684
* 264 2507
* 252 2512
+ 2868 2869
+ 2867 2870
+ 2871 165
* 20 254
+ 2873 2677
* 252 2507
* 264 2512
+ 2875 2876
+ 2874 2877
+ 2878 506
= 2872 2879
* 8 254
+ 2881 2696
+ 2487 2882
+ 2883 170
* 0 254
+ 2885 2692
+ 2496 2886
+ 2887 166
= 2884 2888
imp 2889 83
imp 640 2890
imp 2891 83
imp 2892 83
imp 2880 2893
imp 2894 83
imp 2895 83
imp 2865 2896
imp 2897 83
imp 2898 83
imp 2863 2899
imp 2900 83
imp 2901 83
all 2902
imp 2903 83
imp 2904 83
all 2905
imp 2906 83
imp 2907 83
all 2908
imp 2909 83
imp 2910 83
all 2911
imp 2912 83
imp 2762 2913
all 2914
all 2915
s 2194
* 2917 8
s 2918
= 178 2919
imp 2920 83
all 2921
imp 2922 83
* 0 2919
+ 2924 176
= 20 2925
imp 2926 83
all 2927
imp 2928 83
imp 2929 83
imp 2923 2930
imp 2931 83
= 192 2763
imp 2933 83
all 2934
imp 2935 83
imp 2936 2270
all 2937
all 2938
all 2939
imp 2940 83
imp 2932 2941
imp 2942 83
imp 2943 83
imp 164 2944
imp 2945 83
imp 2946 83
all 2947
imp 2948 83
imp 2949 83
all 2950
imp 2951 83
s 254
* 2953 8
s 2954
= 178 2955
imp 2956 83
all 2957
imp 2958 83
* 0 2955
+ 2960 176
= 20 2961
imp 2962 83
all 2963
imp 2964 83
imp 2965 83
imp 2959 2966
imp 2967 83
= 192 257
imp 2969 83
all 2970
imp 2971 83
* 229 1765
+ 2973 2790
* 1921 2611
* 1850 2614
+ 2975 2976
+ 2974 2977
+ 2978 20
* 165 1765
+ 2980 2783
* 1850 2611
* 1921 2614
+ 2982 2983
+ 2981 2984
+ 2985 122
= 2979 2986
* 166 1765
+ 2988 2802
+ 2598 2989
+ 2990 0
* 170 1765
+ 2992 2798
+ 2604 2993
+ 2994 8
= 2991 2995
imp 2996 83
imp 281 2997
imp 2998 83
imp 2999 83
imp 2987 3000
imp 3001 83
imp 3002 83
imp 251 3003
imp 3004 83
imp 3005 83
imp 249 3006
imp 3007 83
imp 3008 83
imp 239 3009
imp 3010 83
imp 3011 83
all 3012
imp 3013 83
imp 3014 83
all 3015
imp 3016 83
imp 3017 83
all 3018
imp 3019 83
imp 3020 83
all 3021
imp 3022 83
imp 3023 83
all 3024
imp 3025 83
imp 3026 83
all 3027
imp 3028 83
imp 3029 83
all 3030
imp 3031 83
imp 3032 83
all 3033
imp 3034 83
imp 227 3035
imp 211 3036
imp 2972 3037
all 3038
all 3039
all 3040
imp 3041 83
imp 2968 3042
imp 3043 83
imp 3044 83
imp 164 3045
imp 3046 83
imp 3047 83
all 3048
imp 3049 83
imp 3050 83
all 3051
imp 3052 83
* 122 252
+ 3054 2873
* 257 2693
* 264 2697
+ 3056 3057
+ 3055 3058
+ 3059 165
* 20 252
+ 3061 2866
* 264 2693
* 257 2697
+ 3063 3064
+ 3062 3065
+ 3066 229
= 3060 3067
* 8 252
+ 3069 2885
+ 2678 3070
+ 3071 170
* 0 252
+ 3073 2881
+ 2685 3074
+ 3075 166
= 3072 3076
imp 3077 83
imp 640 3078
imp 3079 83
imp 3080 83
imp 3068 3081
imp 3082 83
imp 3083 83
imp 613 3084
imp 3085 83
imp 3086 83
imp 3053 3087
imp 3088 83
imp 3089 83
all 3090
imp 3091 83
imp 3092 83
all 3093
imp 3094 83
imp 3095 83
all 3096
imp 3097 83
imp 3098 83
all 3099
imp 3100 83
imp 2952 3101
all 3102
all 3103
all 3104
imp 402 2467
all 3106
all 3107
all 3108
imp 3109 83
imp 396 3110
imp 3111 83
imp 3112 83
imp 164 3113
imp 3114 83
imp 3115 83
all 3116
imp 3117 83
imp 3118 83
all 3119
imp 3120 83
* 229 1850
+ 3122 2980
v n36
* 3124 2799
* 1921 2803
+ 3125 3126
+ 3123 3127
+ 3128 20
* 165 1850
+ 3130 2973
* 1921 2799
* 3124 2803
+ 3132 3133
+ 3131 3134
+ 3135 122
= 3129 3136
* 166 1850
+ 3138 2992
+ 2784 3139
+ 3140 0
* 170 1850
+ 3142 2988
+ 2791 3143
+ 3144 8
= 3141 3145
imp 3146 83
imp 281 3147
imp 3148 83
imp 3149 83
imp 3137 3150
imp 3151 83
imp 3152 83
imp 251 3153
imp 3154 83
imp 3155 83
imp 249 3156
imp 3157 83
imp 3158 83
imp 239 3159
imp 3160 83
imp 3161 83
all 3162
imp 3163 83
imp 3164 83
all 3165
imp 3166 83
imp 3167 83
all 3168
imp 3169 83
imp 3170 83
all 3171
imp 3172 83
imp 3173 83
all 3174
imp 3175 83
imp 3176 83
all 3177
imp 3178 83
imp 3179 83
all 3180
imp 3181 83
imp 3182 83
all 3183
imp 3184 83
imp 227 3185
imp 211 3186
imp 510 3187
all 3188
all 3189
all 3190
imp 3191 83
imp 505 3192
imp 3193 83
imp 3194 83
imp 164 3195
imp 3196 83
imp 3197 83
all 3198
imp 3199 83
imp 3200 83
all 3201
imp 3202 83
* 122 264
+ 3204 3061
* 405 2882
* 257 2886
+ 3206 3207
+ 3205 3208
+ 3209 165
* 20 264
+ 3211 3054
* 257 2882
* 405 2886
+ 3213 3214
+ 3212 3215
+ 3216 229
= 3210 3217
* 8 264
+ 3219 3073
+ 2867 3220
+ 3221 170
* 0 264
+ 3223 3069
+ 2874 3224
+ 3225 166
= 3222 3226
imp 3227 83
imp 640 3228
imp 3229 83
imp 3230 83
imp 3218 3231
imp 3232 83
imp 3233 83
imp 613 3234
imp 3235 83
imp 3236 83
imp 3203 3237
imp 3238 83
imp 3239 83
all 3240
imp 3241 83
imp 3242 83
all 3243
imp 3244 83
imp 3245 83
all 3246
imp 3247 83
imp 3248 83
all 3249
imp 3250 83
imp 3121 3251
all 3252
all 3253
all 3254
all 3255
+ 1603 265
* 1765 3257
+ 1608 259
* 1677 3259
+ 3258 3260
+ 2598 3261
+ 3262 20
* 1677 3257
* 1765 3259
+ 3264 3265
+ 2604 3266
+ 3267 122
= 3263 3268
+ 1584 290
+ 3270 2611
+ 3271 0
+ 1594 282
+ 3273 2614
+ 3274 8
= 3272 3275
imp 3276 83
imp 281 3277
imp 3278 83
imp 3279 83
imp 3269 3280
imp 3281 83
imp 3282 83
imp 251 3283
imp 3284 83
imp 3285 83
imp 249 3286
imp 3287 83
imp 3288 83
imp 239 3289
imp 3290 83
imp 3291 83
all 3292
imp 3293 83
imp 3294 83
all 3295
imp 3296 83
imp 3297 83
all 3298
imp 3299 83
imp 3300 83
all 3301
imp 3302 83
imp 3303 83
all 3304
imp 3305 83
imp 3306 83
all 3307
imp 3308 83
imp 3309 83
all 3310
imp 3311 83
imp 3312 83
all 3313
imp 3314 83
imp 227 3315
imp 211 3316
imp 402 3317
all 3318
all 3319
all 3320
imp 3321 83
imp 396 3322
imp 3323 83
imp 3324 83
imp 164 3325
imp 3326 83
imp 3327 83
all 3328
imp 3329 83
imp 3330 83
all 3331
imp 3332 83
* 229 1921
+ 3334 3130
v n37
+ 2988 518
* 3336 3337
+ 2992 523
* 3124 3339
+ 3338 3340
+ 3335 3341
+ 3342 20
* 165 1921
+ 3344 3122
* 3124 3337
* 3336 3339
+ 3346 3347
+ 3345 3348
+ 3349 122
= 3343 3350
+ 2973 539
* 166 1921
+ 3353 3142
+ 3352 3354
+ 3355 0
+ 2980 547
* 170 1921
+ 3358 3138
+ 3357 3359
+ 3360 8
= 3356 3361
imp 3362 83
imp 281 3363
imp 3364 83
imp 3365 83
imp 3351 3366
imp 3367 83
imp 3368 83
imp 251 3369
imp 3370 83
imp 3371 83
imp 249 3372
imp 3373 83
imp 3374 83
imp 239 3375
imp 3376 83
imp 3377 83
all 3378
imp 3379 83
imp 3380 83
all 3381
imp 3382 83
imp 3383 83
all 3384
imp 3385 83
imp 3386 83
all 3387
imp 3388 83
imp 3389 83
all 3390
imp 3391 83
imp 3392 83
all 3393
imp 3394 83
imp 3395 83
all 3396
imp 3397 83
imp 3398 83
all 3399
imp 3400 83
imp 227 3401
imp 211 3402
imp 510 3403
all 3404
all 3405
all 3406
imp 3407 83
imp 505 3408
imp 3409 83
imp 3410 83
imp 164 3411
imp 3412 83
imp 3413 83
all 3414
imp 3415 83
imp 3416 83
all 3417
imp 3418 83
* 122 257
+ 3420 3211
+ 3069 619
* 513 3422
+ 3073 624
* 405 3424
+ 3423 3425
+ 3421 3426
+ 3427 165
* 20 257
+ 3429 3204
* 405 3422
* 513 3424
+ 3431 3432
+ 3430 3433
+ 3434 229
= 3428 3435
+ 3054 642
* 8 257
+ 3438 3223
+ 3437 3439
+ 3440 170
+ 3061 650
* 0 257
+ 3443 3219
+ 3442 3444
+ 3445 166
= 3441 3446
imp 3447 83
imp 640 3448
imp 3449 83
imp 3450 83
imp 3436 3451
imp 3452 83
imp 3453 83
imp 613 3454
imp 3455 83
imp 3456 83
imp 3419 3457
imp 3458 83
imp 3459 83
all 3460
imp 3461 83
imp 3462 83
all 3463
imp 3464 83
imp 3465 83
all 3466
imp 3467 83
imp 3468 83
all 3469
imp 3470 83
imp 3333 3471
all 3472
all 3473
all 3474
all 3475
all 3476
* 1850 406
* 1765 408
+ 3478 3479
+ 2784 3480
+ 3481 20
* 1765 406
* 1850 408
+ 3483 3484
+ 2791 3485
+ 3486 122
= 3482 3487
+ 421 2799
+ 3489 0
+ 426 2803
+ 3491 8
= 3490 3492
imp 3493 83
imp 281 3494
imp 3495 83
imp 3496 83
imp 3488 3497
imp 3498 83
imp 3499 83
imp 251 3500
imp 3501 83
imp 3502 83
imp 249 3503
imp 3504 83
imp 3505 83
imp 239 3506
imp 3507 83
imp 3508 83
all 3509
imp 3510 83
imp 3511 83
all 3512
imp 3513 83
imp 3514 83
all 3515
imp 3516 83
imp 3517 83
all 3518
imp 3519 83
imp 3520 83
all 3521
imp 3522 83
imp 3523 83
all 3524
imp 3525 83
imp 3526 83
all 3527
imp 3528 83
imp 3529 83
all 3530
imp 3531 83
imp 227 3532
imp 211 3533
imp 402 3534
all 3535
all 3536
all 3537
imp 3538 83
imp 396 3539
imp 3540 83
imp 3541 83
imp 164 3542
imp 3543 83
imp 3544 83
all 3545
imp 3546 83
imp 3547 83
all 3548
imp 3549 83
* 229 3124
+ 3551 3344
v n38
* 3553 519
* 3336 524
+ 3554 3555
+ 3552 3556
+ 3557 20
* 165 3124
+ 3559 3334
* 3336 519
* 3553 524
+ 3561 3562
+ 3560 3563
+ 3564 122
= 3558 3565
* 166 3124
+ 3567 3358
+ 540 3568
+ 3569 0
* 170 3124
+ 3571 3353
+ 548 3572
+ 3573 8
= 3570 3574
imp 3575 83
imp 281 3576
imp 3577 83
imp 3578 83
imp 3566 3579
imp 3580 83
imp 3581 83
imp 251 3582
imp 3583 83
imp 3584 83
imp 249 3585
imp 3586 83
imp 3587 83
imp 239 3588
imp 3589 83
imp 3590 83
all 3591
imp 3592 83
imp 3593 83
all 3594
imp 3595 83
imp 3596 83
all 3597
imp 3598 83
imp 3599 83
all 3600
imp 3601 83
imp 3602 83
all 3603
imp 3604 83
imp 3605 83
all 3606
imp 3607 83
imp 3608 83
all 3609
imp 3610 83
imp 3611 83
all 3612
imp 3613 83
imp 227 3614
imp 211 3615
imp 510 3616
all 3617
all 3618
all 3619
imp 3620 83
imp 505 3621
imp 3622 83
imp 3623 83
imp 164 3624
imp 3625 83
imp 3626 83
all 3627
imp 3628 83
imp 3629 83
all 3630
imp 3631 83
* 122 405
+ 3633 3429
* 511 620
* 513 625
+ 3635 3636
+ 3634 3637
+ 3638 165
* 20 405
+ 3640 3420
* 513 620
* 511 625
+ 3642 3643
+ 3641 3644
+ 3645 229
= 3639 3646
* 8 405
+ 3648 3443
+ 643 3649
+ 3650 170
* 0 405
+ 3652 3438
+ 651 3653
+ 3654 166
= 3651 3655
imp 3656 83
imp 640 3657
imp 3658 83
imp 3659 83
imp 3647 3660
imp 3661 83
imp 3662 83
imp 613 3663
imp 3664 83
imp 3665 83
imp 3632 3666
imp 3667 83
imp 3668 83
all 3669
imp 3670 83
imp 3671 83
all 3672
imp 3673 83
imp 3674 83
all 3675
imp 3676 83
imp 3677 83
all 3678
imp 3679 83
imp 3550 3680
all 3681
all 3682
all 3683
all 3684
all 3685
all 3686
+ 2973 272
* 1921 406
+ 3689 3484
+ 3688 3690
+ 3691 20
+ 2980 253
* 1921 408
+ 3478 3694
+ 3693 3695
+ 3696 122
= 3692 3697
+ 2988 293
+ 421 3699
+ 3700 0
+ 2992 285
+ 426 3702
+ 3703 8
= 3701 3704
imp 3705 83
imp 281 3706
imp 3707 83
imp 3708 83
imp 3698 3709
imp 3710 83
imp 3711 83
imp 251 3712
imp 3713 83
imp 3714 83
imp 249 3715
imp 3716 83
imp 3717 83
imp 239 3718
imp 3719 83
imp 3720 83
all 3721
imp 3722 83
imp 3723 83
all 3724
imp 3725 83
imp 3726 83
all 3727
imp 3728 83
imp 3729 83
all 3730
imp 3731 83
imp 3732 83
all 3733
imp 3734 83
imp 3735 83
all 3736
imp 3737 83
imp 3738 83
all 3739
imp 3740 83
imp 3741 83
all 3742
imp 3743 83
imp 227 3744
imp 211 3745
imp 402 3746
all 3747
all 3748
all 3749
imp 3750 83
imp 396 3751
imp 3752 83
imp 3753 83
imp 164 3754
imp 3755 83
imp 3756 83
all 3757
imp 3758 83
imp 3759 83
all 3760
imp 3761 83
* 229 3336
+ 3763 514
v n39
* 3765 519
+ 3766 3562
+ 3764 3767
+ 3768 20
* 165 3336
+ 3770 530
* 3765 524
+ 3554 3772
+ 3771 3773
+ 3774 122
= 3769 3775
* 166 3336
+ 3777 542
+ 540 3778
+ 3779 0
* 170 3336
+ 3781 550
+ 548 3782
+ 3783 8
= 3780 3784
imp 3785 83
imp 281 3786
imp 3787 83
imp 3788 83
imp 3776 3789
imp 3790 83
imp 3791 83
imp 251 3792
imp 3793 83
imp 3794 83
imp 249 3795
imp 3796 83
imp 3797 83
imp 239 3798
imp 3799 83
imp 3800 83
all 3801
imp 3802 83
imp 3803 83
all 3804
imp 3805 83
imp 3806 83
all 3807
imp 3808 83
imp 3809 83
all 3810
imp 3811 83
imp 3812 83
all 3813
imp 3814 83
imp 3815 83
all 3816
imp 3817 83
imp 3818 83
all 3819
imp 3820 83
imp 3821 83
all 3822
imp 3823 83
imp 227 3824
imp 211 3825
imp 510 3826
all 3827
all 3828
all 3829
imp 3830 83
imp 505 3831
imp 3832 83
imp 3833 83
imp 164 3834
imp 3835 83
imp 3836 83
all 3837
imp 3838 83
imp 3839 83
all 3840
imp 3841 83
* 122 513
+ 3843 616
* 521 620
+ 3845 3643
+ 3844 3846
+ 3847 165
* 20 513
+ 3849 631
* 521 625
+ 3635 3851
+ 3850 3852
+ 3853 229
= 3848 3854
* 8 513
+ 3856 645
+ 643 3857
+ 3858 170
* 0 513
+ 3860 653
+ 651 3861
+ 3862 166
= 3859 3863
imp 3864 83
imp 640 3865
imp 3866 83
imp 3867 83
imp 3855 3868
imp 3869 83
imp 3870 83
imp 613 3871
imp 3872 83
imp 3873 83
imp 3842 3874
imp 3875 83
imp 3876 83
all 3877
imp 3878 83
imp 3879 83
all 3880
imp 3881 83
imp 3882 83
all 3883
imp 3884 83
imp 3885 83
all 3886
imp 3887 83
imp 3762 3888
all 3889
all 3890
all 3891
all 3892
all 3893
all 3894
all 3895
* 3124 406
+ 3897 3694
+ 404 3898
+ 3899 20
* 3124 408
+ 3689 3901
+ 414 3902
+ 3903 122
= 3900 3904
imp 3905 435
imp 3906 83
imp 3907 83
imp 251 3908
imp 3909 83
imp 3910 83
imp 249 3911
imp 3912 83
imp 3913 83
imp 239 3914
imp 3915 83
imp 3916 83
all 3917
imp 3918 83
imp 3919 83
all 3920
imp 3921 83
imp 3922 83
all 3923
imp 3924 83
imp 3925 83
all 3926
imp 3927 83
imp 3928 83
all 3929
imp 3930 83
imp 3931 83
all 3932
imp 3933 83
imp 3934 83
all 3935
imp 3936 83
imp 3937 83
all 3938
imp 3939 83
imp 227 3940
imp 211 3941
imp 402 3942
all 3943
all 3944
all 3945
imp 3946 83
imp 396 3947
imp 3948 83
imp 3949 83
imp 164 3950
imp 3951 83
imp 3952 83
all 3953
imp 3954 83
imp 3955 83
all 3956
imp 3957 83
v n40
* 3959 519
+ 3960 3772
+ 515 3961
+ 3962 20
* 3959 524
+ 3766 3964
+ 531 3965
+ 3966 122
= 3963 3967
imp 3968 558
imp 3969 83
imp 3970 83
imp 251 3971
imp 3972 83
imp 3973 83
imp 249 3974
imp 3975 83
imp 3976 83
imp 239 3977
imp 3978 83
imp 3979 83
all 3980
imp 3981 83
imp 3982 83
all 3983
imp 3984 83
imp 3985 83
all 3986
imp 3987 83
imp 3988 83
all 3989
imp 3990 83
imp 3991 83
all 3992
imp 3993 83
imp 3994 83
all 3995
imp 3996 83
imp 3997 83
all 3998
imp 3999 83
imp 4000 83
all 4001
imp 4002 83
imp 227 4003
imp 211 4004
imp 510 4005
all 4006
all 4007
all 4008
imp 4009 83
imp 505 4010
imp 4011 83
imp 4012 83
imp 164 4013
imp 4014 83
imp 4015 83
all 4016
imp 4017 83
imp 4018 83
all 4019
imp 4020 83
* 516 620
+ 4022 3851
+ 617 4023
+ 4024 165
* 516 625
+ 3845 4026
+ 632 4027
+ 4028 229
= 4025 4029
imp 4030 661
imp 4031 83
imp 4032 83
imp 613 4033
imp 4034 83
imp 4035 83
imp 4021 4036
imp 4037 83
imp 4038 83
all 4039
imp 4040 83
imp 4041 83
all 4042
imp 4043 83
imp 4044 83
all 4045
imp 4046 83
imp 4047 83
all 4048
imp 4049 83
imp 3958 4050
all 4051
all 4052
all 4053
all 4054
all 4055
all 4056
all 4057
all 4058
* 3336 406
+ 4060 409
+ 404 4061
+ 4062 20
* 3336 408
+ 415 4064
+ 414 4065
+ 4066 122
= 4063 4067
imp 4068 435
imp 4069 83
imp 4070 83
imp 251 4071
imp 4072 83
imp 4073 83
imp 249 4074
imp 4075 83
imp 4076 83
imp 239 4077
imp 4078 83
imp 4079 83
all 4080
imp 4081 83
imp 4082 83
all 4083
imp 4084 83
imp 4085 83
all 4086
imp 4087 83
imp 4088 83
all 4089
imp 4090 83
imp 4091 83
all 4092
imp 4093 83
imp 4094 83
all 4095
imp 4096 83
imp 4097 83
all 4098
imp 4099 83
imp 4100 83
all 4101
imp 4102 83
imp 227 4103
imp 211 4104
imp 402 4105
all 4106
all 4107
all 4108
imp 4109 83
imp 396 4110
imp 4111 83
imp 4112 83
imp 164 4113
imp 4114 83
imp 4115 83
all 4116
imp 4117 83
imp 4118 83
all 4119
imp 4120 83
v n41
* 4122 519
+ 4123 525
+ 515 4124
+ 4125 20
* 4122 524
+ 532 4127
+ 531 4128
+ 4129 122
= 4126 4130
imp 4131 558
imp 4132 83
imp 4133 83
imp 251 4134
imp 4135 83
imp 4136 83
imp 249 4137
imp 4138 83
imp 4139 83
imp 239 4140
imp 4141 83
imp 4142 83
all 4143
imp 4144 83
imp 4145 83
all 4146
imp 4147 83
imp 4148 83
all 4149
imp 4150 83
imp 4151 83
all 4152
imp 4153 83
imp 4154 83
all 4155
imp 4156 83
imp 4157 83
all 4158
imp 4159 83
imp 4160 83
all 4161
imp 4162 83
imp 4163 83
all 4164
imp 4165 83
imp 227 4166
imp 211 4167
imp 510 4168
all 4169
all 4170
all 4171
imp 4172 83
imp 505 4173
imp 4174 83
imp 4175 83
imp 164 4176
imp 4177 83
imp 4178 83
all 4179
imp 4180 83
imp 4181 83
all 4182
imp 4183 83
* 1302 620
+ 4185 626
+ 617 4186
+ 4187 165
* 1302 625
+ 633 4189
+ 632 4190
+ 4191 229
= 4188 4192
imp 4193 661
imp 4194 83
imp 4195 83
imp 613 4196
imp 4197 83
imp 4198 83
imp 4184 4199
imp 4200 83
imp 4201 83
all 4202
imp 4203 83
imp 4204 83
all 4205
imp 4206 83
imp 4207 83
all 4208
imp 4209 83
imp 4210 83
all 4211
imp 4212 83
imp 4121 4213
all 4214
all 4215
all 4216
all 4217
all 4218
all 4219
all 4220
all 4221
all 4222
spec 692 506 1993
spec 4223 622 4224
spec 4059 614 4225
spec 3896 489 4226
spec 3687 397 4227
spec 3477 228 4228
spec 3256 240 4229
spec 3105 229 4230
spec 2916 165 4231
spec 2726 166 4232
spec 2540 170 4233
mp 1019 4234 1160
= 240 170
imp 956 83
imp 955 4237
imp 4238 83
imp 4239 83
imp 954 4240
imp 4241 83
imp 4242 83
imp 4236 4243
imp 4244 83
= 228 166
imp 955 83
imp 954 4247
imp 4248 83
imp 4249 83
imp 4236 4250
imp 4251 83
imp 4252 83
imp 4246 4253
imp 4254 83
= 397 165
imp 954 83
imp 4236 4257
imp 4258 83
imp 4259 83
imp 4246 4260
imp 4261 83
imp 4262 83
imp 4256 4263
imp 4264 83
= 489 229
imp 4236 83
imp 4246 4267
imp 4268 83
imp 4269 83
imp 4256 4270
imp 4271 83
imp 4272 83
imp 4266 4273
imp 4274 83
+ 3059 397
+ 3066 489
= 4276 4277
+ 3071 240
+ 3075 228
= 4279 4280
imp 4281 83
imp 2313 4282
imp 4283 83
imp 4284 83
imp 4278 4285
imp 4286 83
imp 4287 83
imp 2288 4288
imp 4289 83
imp 4290 83
imp 3053 4291
imp 4292 83
imp 4293 83
all 4294
imp 4295 83
imp 4296 83
all 4297
imp 4298 83
imp 4299 83
all 4300
imp 4301 83
imp 4302 83
all 4303
= 704 2919
imp 4305 83
all 4306
imp 4307 83
+ 2924 702
= 20 4309
imp 4310 83
all 4311
imp 4312 83
imp 4313 83
imp 4308 4314
imp 4315 83
imp 4316 2941
imp 4317 83
imp 4318 83
imp 164 4319
imp 4320 83
imp 4321 83
all 4322
imp 4323 83
imp 4324 83
all 4325
imp 4326 83
s 2391
* 4328 8
s 4329
= 2065 4330
imp 4331 83
all 4332
imp 4333 83
* 0 4330
+ 4335 2063
= 20 4336
imp 4337 83
all 4338
imp 4339 83
imp 4340 83
imp 4334 4341
imp 4342 83
= 192 2953
imp 4344 83
all 4345
imp 4346 83
imp 4347 2467
all 4348
all 4349
all 4350
imp 4351 83
imp 4343 4352
imp 4353 83
imp 4354 83
imp 164 4355
imp 4356 83
imp 4357 83
all 4358
imp 4359 83
imp 4360 83
all 4361
imp 4362 83
s 252
* 4364 8
s 4365
= 178 4366
imp 4367 83
all 4368
imp 4369 83
* 0 4366
+ 4371 176
= 20 4372
imp 4373 83
all 4374
imp 4375 83
imp 4376 83
imp 4370 4377
imp 4378 83
= 192 405
imp 4380 83
all 4381
imp 4382 83
imp 4383 3187
all 4384
all 4385
all 4386
imp 4387 83
imp 4379 4388
imp 4389 83
imp 4390 83
imp 164 4391
imp 4392 83
imp 4393 83
all 4394
imp 4395 83
imp 4396 83
all 4397
imp 4398 83
+ 3209 489
+ 3216 614
= 4400 4401
+ 3225 397
= 3222 4403
imp 4404 83
imp 2504 4405
imp 4406 83
imp 4407 83
imp 4402 4408
imp 4409 83
imp 4410 83
imp 2485 4411
imp 4412 83
imp 4413 83
imp 4399 4414
imp 4415 83
imp 4416 83
all 4417
imp 4418 83
imp 4419 83
all 4420
imp 4421 83
imp 4422 83
all 4423
imp 4424 83
imp 4425 83
all 4426
imp 4427 83
imp 4363 4428
s 2578
* 4430 8
s 4431
= 2107 4432
imp 4433 83
all 4434
imp 4435 83
* 0 4432
+ 4437 2105
= 20 4438
imp 4439 83
all 4440
imp 4441 83
imp 4442 83
imp 4436 4443
imp 4444 83
= 192 4364
imp 4446 83
all 4447
imp 4448 83
imp 4449 2658
all 4450
all 4451
all 4452
imp 4453 83
imp 4445 4454
imp 4455 83
imp 4456 83
imp 164 4457
imp 4458 83
imp 4459 83
all 4460
imp 4461 83
imp 4462 83
all 4463
imp 4464 83
s 264
* 4466 8
s 4467
= 178 4468
imp 4469 83
all 4470
imp 4471 83
* 0 4468
+ 4473 176
= 20 4474
imp 4475 83
all 4476
imp 4477 83
imp 4478 83
imp 4472 4479
imp 4480 83
= 192 513
imp 4482 83
all 4483
imp 4484 83
* 3336 2989
* 3124 2993
+ 4486 4487
+ 3335 4488
+ 4489 20
* 3124 2989
* 3336 2993
+ 4491 4492
+ 3345 4493
+ 4494 122
= 4490 4495
+ 2974 3354
+ 4497 0
+ 2981 3359
+ 4499 8
= 4498 4500
imp 4501 83
imp 281 4502
imp 4503 83
imp 4504 83
imp 4496 4505
imp 4506 83
imp 4507 83
imp 251 4508
imp 4509 83
imp 4510 83
imp 249 4511
imp 4512 83
imp 4513 83
imp 239 4514
imp 4515 83
imp 4516 83
all 4517
imp 4518 83
imp 4519 83
all 4520
imp 4521 83
imp 4522 83
all 4523
imp 4524 83
imp 4525 83
all 4526
imp 4527 83
imp 4528 83
all 4529
imp 4530 83
imp 4531 83
all 4532
imp 4533 83
imp 4534 83
all 4535
imp 4536 83
imp 4537 83
all 4538
imp 4539 83
imp 227 4540
imp 211 4541
imp 4485 4542
all 4543
all 4544
all 4545
imp 4546 83
imp 4481 4547
imp 4548 83
imp 4549 83
imp 164 4550
imp 4551 83
imp 4552 83
all 4553
imp 4554 83
imp 4555 83
all 4556
imp 4557 83
* 513 3070
* 405 3074
+ 4559 4560
+ 3421 4561
+ 4562 614
* 405 3070
* 513 3074
+ 4564 4565
+ 3430 4566
+ 4567 622
= 4563 4568
+ 3055 3439
+ 4570 170
+ 3062 3444
+ 4572 166
= 4571 4573
imp 4574 83
imp 640 4575
imp 4576 83
imp 4577 83
imp 4569 4578
imp 4579 83
imp 4580 83
imp 2676 4581
imp 4582 83
imp 4583 83
imp 4558 4584
imp 4585 83
imp 4586 83
all 4587
imp 4588 83
imp 4589 83
all 4590
imp 4591 83
imp 4592 83
all 4593
imp 4594 83
imp 4595 83
all 4596
imp 4597 83
imp 4465 4598
all 4599
s 2763
* 4601 8
s 4602
= 2147 4603
imp 4604 83
all 4605
imp 4606 83
* 0 4603
+ 4608 2145
= 20 4609
imp 4610 83
all 4611
imp 4612 83
imp 4613 83
imp 4607 4614
imp 4615 83
= 192 4466
imp 4617 83
all 4618
imp 4619 83
imp 4620 2847
all 4621
all 4622
all 4623
imp 4624 83
imp 4616 4625
imp 4626 83
imp 4627 83
imp 164 4628
imp 4629 83
imp 4630 83
all 4631
imp 4632 83
imp 4633 83
all 4634
imp 4635 83
s 257
* 4637 8
s 4638
= 178 4639
imp 4640 83
all 4641
imp 4642 83
* 0 4639
+ 4644 176
= 20 4645
imp 4646 83
all 4647
imp 4648 83
imp 4649 83
imp 4643 4650
imp 4651 83
= 192 511
imp 4653 83
all 4654
imp 4655 83
* 3553 3139
* 3336 3143
+ 4657 4658
+ 3552 4659
+ 4660 20
* 3336 3139
* 3553 3143
+ 4662 4663
+ 3560 4664
+ 4665 122
= 4661 4666
+ 3123 3568
+ 4668 0
+ 3131 3572
+ 4670 8
= 4669 4671
imp 4672 83
imp 281 4673
imp 4674 83
imp 4675 83
imp 4667 4676
imp 4677 83
imp 4678 83
imp 251 4679
imp 4680 83
imp 4681 83
imp 249 4682
imp 4683 83
imp 4684 83
imp 239 4685
imp 4686 83
imp 4687 83
all 4688
imp 4689 83
imp 4690 83
all 4691
imp 4692 83
imp 4693 83
all 4694
imp 4695 83
imp 4696 83
all 4697
imp 4698 83
imp 4699 83
all 4700
imp 4701 83
imp 4702 83
all 4703
imp 4704 83
imp 4705 83
all 4706
imp 4707 83
imp 4708 83
all 4709
imp 4710 83
imp 227 4711
imp 211 4712
imp 4656 4713
all 4714
all 4715
all 4716
imp 4717 83
imp 4652 4718
imp 4719 83
imp 4720 83
imp 164 4721
imp 4722 83
imp 4723 83
all 4724
imp 4725 83
imp 4726 83
all 4727
imp 4728 83
* 511 3220
* 513 3224
+ 4730 4731
+ 3634 4732
+ 4733 165
* 513 3220
* 511 3224
+ 4735 4736
+ 3641 4737
+ 4738 506
= 4734 4739
+ 3205 3649
+ 4741 170
+ 3212 3653
+ 4743 166
= 4742 4744
imp 4745 83
imp 640 4746
imp 4747 83
imp 4748 83
imp 4740 4749
imp 4750 83
imp 4751 83
imp 2865 4752
imp 4753 83
imp 4754 83
imp 4729 4755
imp 4756 83
imp 4757 83
all 4758
imp 4759 83
imp 4760 83
all 4761
imp 4762 83
imp 4763 83
all 4764
imp 4765 83
imp 4766 83
all 4767
imp 4768 83
imp 4636 4769
all 4770
all 4771
s 2953
* 4773 8
s 4774
= 178 4775
imp 4776 83
all 4777
imp 4778 83
* 0 4775
+ 4780 176
= 20 4781
imp 4782 83
all 4783
imp 4784 83
imp 4785 83
imp 4779 4786
imp 4787 83
= 192 4637
imp 4789 83
all 4790
imp 4791 83
imp 4792 3037
all 4793
all 4794
all 4795
imp 4796 83
imp 4788 4797
imp 4798 83
imp 4799 83
imp 164 4800
imp 4801 83
imp 4802 83
all 4803
imp 4804 83
imp 4805 83
all 4806
imp 4807 83
s 405
* 4809 8
s 4810
= 178 4811
imp 4812 83
all 4813
imp 4814 83
* 0 4811
+ 4816 176
= 20 4817
imp 4818 83
all 4819
imp 4820 83
imp 4821 83
imp 4815 4822
imp 4823 83
= 192 521
imp 4825 83
all 4826
imp 4827 83
+ 3763 3559
* 3765 3354
* 3553 3359
+ 4830 4831
+ 4829 4832
+ 4833 20
+ 3770 3551
* 3553 3354
* 3765 3359
+ 4836 4837
+ 4835 4838
+ 4839 122
= 4834 4840
+ 3777 3571
+ 3335 4842
+ 4843 0
+ 3781 3567
+ 3345 4845
+ 4846 8
= 4844 4847
imp 4848 83
imp 281 4849
imp 4850 83
imp 4851 83
imp 4841 4852
imp 4853 83
imp 4854 83
imp 251 4855
imp 4856 83
imp 4857 83
imp 249 4858
imp 4859 83
imp 4860 83
imp 239 4861
imp 4862 83
imp 4863 83
all 4864
imp 4865 83
imp 4866 83
all 4867
imp 4868 83
imp 4869 83
all 4870
imp 4871 83
imp 4872 83
all 4873
imp 4874 83
imp 4875 83
all 4876
imp 4877 83
imp 4878 83
all 4879
imp 4880 83
imp 4881 83
all 4882
imp 4883 83
imp 4884 83
all 4885
imp 4886 83
imp 227 4887
imp 211 4888
imp 4828 4889
all 4890
all 4891
all 4892
imp 4893 83
imp 4824 4894
imp 4895 83
imp 4896 83
imp 164 4897
imp 4898 83
imp 4899 83
all 4900
imp 4901 83
imp 4902 83
all 4903
imp 4904 83
+ 3843 3640
* 521 3439
* 511 3444
+ 4907 4908
+ 4906 4909
+ 4910 165
+ 3849 3633
* 511 3439
* 521 3444
+ 4913 4914
+ 4912 4915
+ 4916 229
= 4911 4917
+ 3856 3652
+ 3421 4919
+ 4920 170
+ 3860 3648
+ 3430 4922
+ 4923 166
= 4921 4924
imp 4925 83
imp 640 4926
imp 4927 83
imp 4928 83
imp 4918 4929
imp 4930 83
imp 4931 83
imp 613 4932
imp 4933 83
imp 4934 83
imp 4905 4935
imp 4936 83
imp 4937 83
all 4938
imp 4939 83
imp 4940 83
all 4941
imp 4942 83
imp 4943 83
all 4944
imp 4945 83
imp 4946 83
all 4947
imp 4948 83
imp 4808 4949
all 4950
all 4951
all 4952
imp 402 3187
all 4954
all 4955
all 4956
imp 4957 83
imp 396 4958
imp 4959 83
imp 4960 83
imp 164 4961
imp 4962 83
imp 4963 83
all 4964
imp 4965 83
imp 4966 83
all 4967
imp 4968 83
* 229 3553
+ 4970 3770
* 3959 3568
* 3765 3572
+ 4972 4973
+ 4971 4974
+ 4975 20
* 165 3553
+ 4977 3763
* 3765 3568
* 3959 3572
+ 4979 4980
+ 4978 4981
+ 4982 122
= 4976 4983
* 166 3553
+ 4985 3781
+ 3552 4986
+ 4987 0
* 170 3553
+ 4989 3777
+ 3560 4990
+ 4991 8
= 4988 4992
imp 4993 83
imp 281 4994
imp 4995 83
imp 4996 83
imp 4984 4997
imp 4998 83
imp 4999 83
imp 251 5000
imp 5001 83
imp 5002 83
imp 249 5003
imp 5004 83
imp 5005 83
imp 239 5006
imp 5007 83
imp 5008 83
all 5009
imp 5010 83
imp 5011 83
all 5012
imp 5013 83
imp 5014 83
all 5015
imp 5016 83
imp 5017 83
all 5018
imp 5019 83
imp 5020 83
all 5021
imp 5022 83
imp 5023 83
all 5024
imp 5025 83
imp 5026 83
all 5027
imp 5028 83
imp 5029 83
all 5030
imp 5031 83
imp 227 5032
imp 211 5033
imp 510 5034
all 5035
all 5036
all 5037
imp 5038 83
imp 505 5039
imp 5040 83
imp 5041 83
imp 164 5042
imp 5043 83
imp 5044 83
all 5045
imp 5046 83
imp 5047 83
all 5048
imp 5049 83
* 122 511
+ 5051 3849
* 516 3649
* 521 3653
+ 5053 5054
+ 5052 5055
+ 5056 165
* 20 511
+ 5058 3843
* 521 3649
* 516 3653
+ 5060 5061
+ 5059 5062
+ 5063 229
= 5057 5064
* 8 511
+ 5066 3860
+ 3634 5067
+ 5068 170
* 0 511
+ 5070 3856
+ 3641 5071
+ 5072 166
= 5069 5073
imp 5074 83
imp 640 5075
imp 5076 83
imp 5077 83
imp 5065 5078
imp 5079 83
imp 5080 83
imp 613 5081
imp 5082 83
imp 5083 83
imp 5050 5084
imp 5085 83
imp 5086 83
all 5087
imp 5088 83
imp 5089 83
all 5090
imp 5091 83
imp 5092 83
all 5093
imp 5094 83
imp 5095 83
all 5096
imp 5097 83
imp 4969 5098
all 5099
all 5100
all 5101
all 5102
+ 2988 265
* 3336 5104
+ 2992 259
* 3124 5106
+ 5105 5107
+ 3335 5108
+ 5109 20
* 3124 5104
* 3336 5106
+ 5111 5112
+ 3345 5113
+ 5114 122
= 5110 5115
+ 2973 290
+ 5117 3354
+ 5118 0
+ 2980 282
+ 5120 3359
+ 5121 8
= 5119 5122
imp 5123 83
imp 281 5124
imp 5125 83
imp 5126 83
imp 5116 5127
imp 5128 83
imp 5129 83
imp 251 5130
imp 5131 83
imp 5132 83
imp 249 5133
imp 5134 83
imp 5135 83
imp 239 5136
imp 5137 83
imp 5138 83
all 5139
imp 5140 83
imp 5141 83
all 5142
imp 5143 83
imp 5144 83
all 5145
imp 5146 83
imp 5147 83
all 5148
imp 5149 83
imp 5150 83
all 5151
imp 5152 83
imp 5153 83
all 5154
imp 5155 83
imp 5156 83
all 5157
imp 5158 83
imp 5159 83
all 5160
imp 5161 83
imp 227 5162
imp 211 5163
imp 402 5164
all 5165
all 5166
all 5167
imp 5168 83
imp 396 5169
imp 5170 83
imp 5171 83
imp 164 5172
imp 5173 83
imp 5174 83
all 5175
imp 5176 83
imp 5177 83
all 5178
imp 5179 83
* 229 3765
+ 5181 4977
+ 3777 518
* 4122 5183
+ 3781 523
* 3959 5185
+ 5184 5186
+ 5182 5187
+ 5188 20
* 165 3765
+ 5190 4970
* 3959 5183
* 4122 5185
+ 5192 5193
+ 5191 5194
+ 5195 122
= 5189 5196
+ 3763 539
* 166 3765
+ 5199 4989
+ 5198 5200
+ 5201 0
+ 3770 547
* 170 3765
+ 5204 4985
+ 5203 5205
+ 5206 8
= 5202 5207
imp 5208 83
imp 281 5209
imp 5210 83
imp 5211 83
imp 5197 5212
imp 5213 83
imp 5214 83
imp 251 5215
imp 5216 83
imp 5217 83
imp 249 5218
imp 5219 83
imp 5220 83
imp 239 5221
imp 5222 83
imp 5223 83
all 5224
imp 5225 83
imp 5226 83
all 5227
imp 5228 83
imp 5229 83
all 5230
imp 5231 83
imp 5232 83
all 5233
imp 5234 83
imp 5235 83
all 5236
imp 5237 83
imp 5238 83
all 5239
imp 5240 83
imp 5241 83
all 5242
imp 5243 83
imp 5244 83
all 5245
imp 5246 83
imp 227 5247
imp 211 5248
imp 510 5249
all 5250
all 5251
all 5252
imp 5253 83
imp 505 5254
imp 5255 83
imp 5256 83
imp 164 5257
imp 5258 83
imp 5259 83
all 5260
imp 5261 83
imp 5262 83
all 5263
imp 5264 83
* 122 521
+ 5266 5058
+ 3856 619
* 1302 5268
+ 3860 624
* 516 5270
+ 5269 5271
+ 5267 5272
+ 5273 165
* 20 521
+ 5275 5051
* 516 5268
* 1302 5270
+ 5277 5278
+ 5276 5279
+ 5280 229
= 5274 5281
+ 3843 642
* 8 521
+ 5284 5070
+ 5283 5285
+ 5286 170
+ 3849 650
* 0 521
+ 5289 5066
+ 5288 5290
+ 5291 166
= 5287 5292
imp 5293 83
imp 640 5294
imp 5295 83
imp 5296 83
imp 5282 5297
imp 5298 83
imp 5299 83
imp 613 5300
imp 5301 83
imp 5302 83
imp 5265 5303
imp 5304 83
imp 5305 83
all 5306
imp 5307 83
imp 5308 83
all 5309
imp 5310 83
imp 5311 83
all 5312
imp 5313 83
imp 5314 83
all 5315
imp 5316 83
imp 5180 5317
all 5318
all 5319
all 5320
all 5321
all 5322
* 3553 406
+ 5324 4064
+ 3552 5325
+ 5326 20
* 3553 408
+ 4060 5328
+ 3560 5329
+ 5330 122
= 5327 5331
+ 421 3568
+ 5333 0
+ 426 3572
+ 5335 8
= 5334 5336
imp 5337 83
imp 281 5338
imp 5339 83
imp 5340 83
imp 5332 5341
imp 5342 83
imp 5343 83
imp 251 5344
imp 5345 83
imp 5346 83
imp 249 5347
imp 5348 83
imp 5349 83
imp 239 5350
imp 5351 83
imp 5352 83
all 5353
imp 5354 83
imp 5355 83
all 5356
imp 5357 83
imp 5358 83
all 5359
imp 5360 83
imp 5361 83
all 5362
imp 5363 83
imp 5364 83
all 5365
imp 5366 83
imp 5367 83
all 5368
imp 5369 83
imp 5370 83
all 5371
imp 5372 83
imp 5373 83
all 5374
imp 5375 83
imp 227 5376
imp 211 5377
imp 402 5378
all 5379
all 5380
all 5381
imp 5382 83
imp 396 5383
imp 5384 83
imp 5385 83
imp 164 5386
imp 5387 83
imp 5388 83
all 5389
imp 5390 83
imp 5391 83
all 5392
imp 5393 83
* 229 3959
+ 5395 5190
v n42
* 5397 519
+ 5398 4127
+ 5396 5399
+ 5400 20
* 165 3959
+ 5402 5181
* 5397 524
+ 4123 5404
+ 5403 5405
+ 5406 122
= 5401 5407
* 166 3959
+ 5409 5204
+ 540 5410
+ 5411 0
* 170 3959
+ 5413 5199
+ 548 5414
+ 5415 8
= 5412 5416
imp 5417 83
imp 281 5418
imp 5419 83
imp 5420 83
imp 5408 5421
imp 5422 83
imp 5423 83
imp 251 5424
imp 5425 83
imp 5426 83
imp 249 5427
imp 5428 83
imp 5429 83
imp 239 5430
imp 5431 83
imp 5432 83
all 5433
imp 5434 83
imp 5435 83
all 5436
imp 5437 83
imp 5438 83
all 5439
imp 5440 83
imp 5441 83
all 5442
imp 5443 83
imp 5444 83
all 5445
imp 5446 83
imp 5447 83
all 5448
imp 5449 83
imp 5450 83
all 5451
imp 5452 83
imp 5453 83
all 5454
imp 5455 83
imp 227 5456
imp 211 5457
imp 510 5458
all 5459
all 5460
all 5461
imp 5462 83
imp 505 5463
imp 5464 83
imp 5465 83
imp 164 5466
imp 5467 83
imp 5468 83
all 5469
imp 5470 83
imp 5471 83
all 5472
imp 5473 83
* 122 516
+ 5475 5275
* 1412 620
+ 5477 4189
+ 5476 5478
+ 5479 165
* 20 516
+ 5481 5266
* 1412 625
+ 4185 5483
+ 5482 5484
+ 5485 229
= 5480 5486
* 8 516
+ 5488 5289
+ 643 5489
+ 5490 170
* 0 516
+ 5492 5284
+ 651 5493
+ 5494 166
= 5491 5495
imp 5496 83
imp 640 5497
imp 5498 83
imp 5499 83
imp 5487 5500
imp 5501 83
imp 5502 83
imp 613 5503
imp 5504 83
imp 5505 83
imp 5474 5506
imp 5507 83
imp 5508 83
all 5509
imp 5510 83
imp 5511 83
all 5512
imp 5513 83
imp 5514 83
all 5515
imp 5516 83
imp 5517 83
all 5518
imp 5519 83
imp 5394 5520
all 5521
all 5522
all 5523
all 5524
all 5525
all 5526
+ 3763 272
* 3765 406
+ 5529 5328
+ 5528 5530
+ 5531 20
+ 3770 253
* 3765 408
+ 5324 5534
+ 5533 5535
+ 5536 122
= 5532 5537
+ 3777 293
+ 421 5539
+ 5540 0
+ 3781 285
+ 426 5542
+ 5543 8
= 5541 5544
imp 5545 83
imp 281 5546
imp 5547 83
imp 5548 83
imp 5538 5549
imp 5550 83
imp 5551 83
imp 251 5552
imp 5553 83
imp 5554 83
imp 249 5555
imp 5556 83
imp 5557 83
imp 239 5558
imp 5559 83
imp 5560 83
all 5561
imp 5562 83
imp 5563 83
all 5564
imp 5565 83
imp 5566 83
all 5567
imp 5568 83
imp 5569 83
all 5570
imp 5571 83
imp 5572 83
all 5573
imp 5574 83
imp 5575 83
all 5576
imp 5577 83
imp 5578 83
all 5579
imp 5580 83
imp 5581 83
all 5582
imp 5583 83
imp 227 5584
imp 211 5585
imp 402 5586
all 5587
all 5588
all 5589
imp 5590 83
imp 396 5591
imp 5592 83
imp 5593 83
imp 164 5594
imp 5595 83
imp 5596 83
all 5597
imp 5598 83
imp 5599 83
all 5600
imp 5601 83
* 229 4122
+ 5603 514
v n43
* 5605 519
+ 5606 5404
+ 5604 5607
+ 5608 20
* 165 4122
+ 5610 530
* 5605 524
+ 5398 5612
+ 5611 5613
+ 5614 122
= 5609 5615
* 166 4122
+ 5617 542
+ 540 5618
+ 5619 0
* 170 4122
+ 5621 550
+ 548 5622
+ 5623 8
= 5620 5624
imp 5625 83
imp 281 5626
imp 5627 83
imp 5628 83
imp 5616 5629
imp 5630 83
imp 5631 83
imp 251 5632
imp 5633 83
imp 5634 83
imp 249 5635
imp 5636 83
imp 5637 83
imp 239 5638
imp 5639 83
imp 5640 83
all 5641
imp 5642 83
imp 5643 83
all 5644
imp 5645 83
imp 5646 83
all 5647
imp 5648 83
imp 5649 83
all 5650
imp 5651 83
imp 5652 83
all 5653
imp 5654 83
imp 5655 83
all 5656
imp 5657 83
imp 5658 83
all 5659
imp 5660 83
imp 5661 83
all 5662
imp 5663 83
imp 227 5664
imp 211 5665
imp 510 5666
all 5667
all 5668
all 5669
imp 5670 83
imp 505 5671
imp 5672 83
imp 5673 83
imp 164 5674
imp 5675 83
imp 5676 83
all 5677
imp 5678 83
imp 5679 83
all 5680
imp 5681 83
* 122 1302
+ 5683 616
* 1500 620
+ 5685 5483
+ 5684 5686
+ 5687 165
* 20 1302
+ 5689 631
* 1500 625
+ 5477 5691
+ 5690 5692
+ 5693 229
= 5688 5694
* 8 1302
+ 5696 645
+ 643 5697
+ 5698 170
* 0 1302
+ 5700 653
+ 651 5701
+ 5702 166
= 5699 5703
imp 5704 83
imp 640 5705
imp 5706 83
imp 5707 83
imp 5695 5708
imp 5709 83
imp 5710 83
imp 613 5711
imp 5712 83
imp 5713 83
imp 5682 5714
imp 5715 83
imp 5716 83
all 5717
imp 5718 83
imp 5719 83
all 5720
imp 5721 83
imp 5722 83
all 5723
imp 5724 83
imp 5725 83
all 5726
imp 5727 83
imp 5602 5728
all 5729
all 5730
all 5731
all 5732
all 5733
all 5734
all 5735
* 3959 406
+ 5737 5534
+ 404 5738
+ 5739 20
* 3959 408
+ 5529 5741
+ 414 5742
+ 5743 122
= 5740 5744
imp 5745 435
imp 5746 83
imp 5747 83
imp 251 5748
imp 5749 83
imp 5750 83
imp 249 5751
imp 5752 83
imp 5753 83
imp 239 5754
imp 5755 83
imp 5756 83
all 5757
imp 5758 83
imp 5759 83
all 5760
imp 5761 83
imp 5762 83
all 5763
imp 5764 83
imp 5765 83
all 5766
imp 5767 83
imp 5768 83
all 5769
imp 5770 83
imp 5771 83
all 5772
imp 5773 83
imp 5774 83
all 5775
imp 5776 83
imp 5777 83
all 5778
imp 5779 83
imp 227 5780
imp 211 5781
imp 402 5782
all 5783
all 5784
all 5785
imp 5786 83
imp 396 5787
imp 5788 83
imp 5789 83
imp 164 5790
imp 5791 83
imp 5792 83
all 5793
imp 5794 83
imp 5795 83
all 5796
imp 5797 83
v n44
* 5799 519
+ 5800 5612
+ 515 5801
+ 5802 20
* 5799 524
+ 5606 5804
+ 531 5805
+ 5806 122
= 5803 5807
imp 5808 558
imp 5809 83
imp 5810 83
imp 251 5811
imp 5812 83
imp 5813 83
imp 249 5814
imp 5815 83
imp 5816 83
imp 239 5817
imp 5818 83
imp 5819 83
all 5820
imp 5821 83
imp 5822 83
all 5823
imp 5824 83
imp 5825 83
all 5826
imp 5827 83
imp 5828 83
all 5829
imp 5830 83
imp 5831 83
all 5832
imp 5833 83
imp 5834 83
all 5835
imp 5836 83
imp 5837 83
all 5838
imp 5839 83
imp 5840 83
all 5841
imp 5842 83
imp 227 5843
imp 211 5844
imp 510 5845
all 5846
all 5847
all 5848
imp 5849 83
imp 505 5850
imp 5851 83
imp 5852 83
imp 164 5853
imp 5854 83
imp 5855 83
all 5856
imp 5857 83
imp 5858 83
all 5859
imp 5860 83
* 1586 620
+ 5862 5691
+ 617 5863
+ 5864 165
* 1586 625
+ 5685 5866
+ 632 5867
+ 5868 229
= 5865 5869
imp 5870 661
imp 5871 83
imp 5872 83
imp 613 5873
imp 5874 83
imp 5875 83
imp 5861 5876
imp 5877 83
imp 5878 83
all 5879
imp 5880 83
imp 5881 83
all 5882
imp 5883 83
imp 5884 83
all 5885
imp 5886 83
imp 5887 83
all 5888
imp 5889 83
imp 5798 5890
all 5891
all 5892
all 5893
all 5894
all 5895
all 5896
all 5897
all 5898
* 4122 406
+ 5900 409
+ 404 5901
+ 5902 20
* 4122 408
+ 415 5904
+ 414 5905
+ 5906 122
= 5903 5907
imp 5908 435
imp 5909 83
imp 5910 83
imp 251 5911
imp 5912 83
imp 5913 83
imp 249 5914
imp 5915 83
imp 5916 83
imp 239 5917
imp 5918 83
imp 5919 83
all 5920
imp 5921 83
imp 5922 83
all 5923
imp 5924 83
imp 5925 83
all 5926
imp 5927 83
imp 5928 83
all 5929
imp 5930 83
imp 5931 83
all 5932
imp 5933 83
imp 5934 83
all 5935
imp 5936 83
imp 5937 83
all 5938
imp 5939 83
imp 5940 83
all 5941
imp 5942 83
imp 227 5943
imp 211 5944
imp 402 5945
all 5946
all 5947
all 5948
imp 5949 83
imp 396 5950
imp 5951 83
imp 5952 83
imp 164 5953
imp 5954 83
imp 5955 83
all 5956
imp 5957 83
imp 5958 83
all 5959
imp 5960 83
v n45
* 5962 519
+ 5963 525
+ 515 5964
+ 5965 20
* 5962 524
+ 532 5967
+ 531 5968
+ 5969 122
= 5966 5970
imp 5971 558
imp 5972 83
imp 5973 83
imp 251 5974
imp 5975 83
imp 5976 83
imp 249 5977
imp 5978 83
imp 5979 83
imp 239 5980
imp 5981 83
imp 5982 83
all 5983
imp 5984 83
imp 5985 83
all 5986
imp 5987 83
imp 5988 83
all 5989
imp 5990 83
imp 5991 83
all 5992
imp 5993 83
imp 5994 83
all 5995
imp 5996 83
imp 5997 83
all 5998
imp 5999 83
imp 6000 83
all 6001
imp 6002 83
imp 6003 83
all 6004
imp 6005 83
imp 227 6006
imp 211 6007
imp 510 6008
all 6009
all 6010
all 6011
imp 6012 83
imp 505 6013
imp 6014 83
imp 6015 83
imp 164 6016
imp 6017 83
imp 6018 83
all 6019
imp 6020 83
imp 6021 83
all 6022
imp 6023 83
* 1677 620
+ 6025 626
+ 617 6026
+ 6027 165
* 1677 625
+ 633 6029
+ 632 6030
+ 6031 229
= 6028 6032
imp 6033 661
imp 6034 83
imp 6035 83
imp 613 6036
imp 6037 83
imp 6038 83
imp 6024 6039
imp 6040 83
imp 6041 83
all 6042
imp 6043 83
imp 6044 83
all 6045
imp 6046 83
imp 6047 83
all 6048
imp 6049 83
imp 6050 83
all 6051
imp 6052 83
imp 5961 6053
all 6054
all 6055
all 6056
all 6057
all 6058
all 6059
all 6060
all 6061
all 6062
spec 692 258 1993
spec 6063 260 6064
spec 5899 896 6065
spec 5736 888 6066
spec 5527 506 6067
spec 5323 622 6068
spec 5103 614 6069
spec 4953 229 6070
spec 4772 165 6071
spec 4600 166 6072
spec 4429 170 6073
mp 4327 6074 1160
= 614 240
imp 4246 83
imp 4256 6077
imp 6078 83
imp 6079 83
imp 4266 6080
imp 6081 83
imp 6082 83
imp 6076 6083
imp 6084 83
= 622 228
imp 4256 83
imp 4266 6087
imp 6088 83
imp 6089 83
imp 6076 6090
imp 6091 83
imp 6092 83
imp 6086 6093
imp 6094 83
= 506 397
imp 4266 83
imp 6076 6097
imp 6098 83
imp 6099 83
imp 6086 6100
imp 6101 83
imp 6102 83
imp 6096 6103
imp 6104 83
= 888 489
imp 6076 83
imp 6086 6107
imp 6108 83
imp 6109 83
imp 6096 6110
imp 6111 83
imp 6112 83
imp 6106 6113
imp 6114 83
+ 270 397
+ 278 489
= 6116 6117
+ 288 240
+ 296 228
= 6119 6120
imp 6121 83
imp 2313 6122
imp 6123 83
imp 6124 83
imp 6118 6125
imp 6126 83
imp 6127 83
imp 2288 6128
imp 6129 83
* 888 506
= 6131 1
+ 270 506
+ 278 888
= 6133 6134
+ 288 614
+ 296 622
= 6136 6137
imp 6138 83
imp 2676 6139
imp 6140 83
imp 6141 83
imp 6135 6142
imp 6143 83
imp 6144 83
imp 6132 6145
imp 6146 83
* 896 888
= 6148 1
* 240 264
+ 6150 253
+ 255 259
* 405 6152
+ 294 290
* 257 6154
+ 6153 6155
+ 6151 6156
+ 6157 888
* 240 252
+ 403 6159
* 257 6152
* 405 6154
+ 6161 6162
+ 6160 6163
+ 6164 896
= 6158 6165
* 506 622
= 6167 1
* 240 254
+ 6169 282
+ 413 285
+ 6170 6171
+ 6172 622
* 240 258
+ 273 6174
+ 422 272
+ 6175 6176
+ 6177 506
= 6173 6178
imp 6179 83
imp 6168 6180
imp 6181 83
imp 6182 83
imp 6166 6183
imp 6184 83
imp 6185 83
imp 6149 6186
imp 6187 83
+ 6157 489
+ 6164 614
= 6189 6190
* 397 0
= 6192 1
+ 6172 0
+ 6177 397
= 6194 6195
imp 6196 83
imp 6193 6197
imp 6198 83
imp 6199 83
imp 6191 6200
imp 6201 83
imp 6202 83
imp 2485 6203
imp 6204 83
= 896 614
= 622 0
imp 6207 83
imp 6096 6208
imp 6209 83
imp 6210 83
imp 6106 6211
imp 6212 83
imp 6213 83
imp 6206 6214
imp 6215 83
imp 6205 6216
imp 6188 6217
* 260 896
= 6219 1
* 228 257
+ 6221 6150
* 513 256
* 405 274
+ 6223 6224
+ 6222 6225
+ 6226 896
* 240 257
* 228 264
+ 6228 6229
* 405 256
* 513 274
+ 6231 6232
+ 6230 6233
+ 6234 260
= 6227 6235
* 228 252
+ 6237 6169
+ 6238 1059
+ 6239 506
* 228 254
+ 6159 6241
+ 6242 1063
+ 6243 888
= 6240 6244
imp 6245 83
imp 6132 6246
imp 6247 83
imp 6248 83
imp 6236 6249
imp 6250 83
imp 6251 83
imp 6220 6252
imp 6253 83
+ 6226 614
+ 6234 622
= 6255 6256
+ 6239 0
+ 6243 8
= 6258 6259
imp 6260 83
imp 281 6261
imp 6262 83
imp 6263 83
imp 6257 6264
imp 6265 83
imp 6266 83
imp 2676 6267
imp 6268 83
= 260 622
= 888 8
= 506 0
imp 6272 83
imp 6271 6273
imp 6274 83
imp 6275 83
imp 6206 6276
imp 6277 83
imp 6278 83
imp 6270 6279
imp 6280 83
imp 6269 6281
imp 6254 6282
all 6283
* 258 260
= 6285 1
* 397 405
+ 6287 6221
* 511 6151
* 513 6160
+ 6289 6290
+ 6288 6291
+ 6292 260
* 228 405
* 397 257
+ 6294 6295
* 513 6151
* 511 6160
+ 6297 6298
+ 6296 6299
+ 6300 258
= 6293 6301
* 397 264
+ 6303 6237
* 240 405
+ 6305 547
+ 6304 6306
+ 6307 888
* 397 252
+ 6229 6309
+ 538 6228
+ 6310 6311
+ 6312 896
= 6308 6313
imp 6314 83
imp 6149 6315
imp 6316 83
imp 6317 83
imp 6302 6318
imp 6319 83
imp 6320 83
imp 6286 6321
imp 6322 83
* 506 20
= 6324 1
+ 6292 20
+ 6300 506
= 6326 6327
+ 6307 0
+ 6312 8
= 6329 6330
imp 6331 83
imp 281 6332
imp 6333 83
imp 6334 83
imp 6328 6335
imp 6336 83
imp 6337 83
imp 6325 6338
imp 6339 83
= 258 506
= 260 20
= 896 8
= 888 0
imp 6344 83
imp 6343 6345
imp 6346 83
imp 6347 83
imp 6342 6348
imp 6349 83
imp 6350 83
imp 6341 6351
imp 6352 83
imp 6340 6353
imp 6323 6354
all 6355
all 6356
* 254 258
= 6358 1
* 489 513
+ 6360 6287
* 521 6222
* 511 6230
+ 6362 6363
+ 6361 6364
+ 6365 258
* 397 513
* 489 405
+ 6367 6368
* 511 6222
* 521 6230
+ 6370 6371
+ 6369 6372
+ 6373 254
= 6366 6374
* 489 257
+ 6376 6303
* 228 513
+ 6378 6305
+ 6377 6379
+ 6380 896
* 489 264
+ 6295 6382
* 240 513
+ 6384 6294
+ 6383 6385
+ 6386 260
= 6381 6387
imp 6388 83
imp 6220 6389
imp 6390 83
imp 6391 83
imp 6375 6392
imp 6393 83
imp 6394 83
imp 6359 6395
imp 6396 83
+ 6365 20
+ 6373 122
= 6398 6399
+ 6380 0
+ 6386 8
= 6401 6402
imp 6403 83
imp 281 6404
imp 6405 83
imp 6406 83
imp 6400 6407
imp 6408 83
imp 6409 83
imp 251 6410
imp 6411 83
= 254 122
= 258 20
= 260 8
= 896 0
imp 6416 83
imp 6415 6417
imp 6418 83
imp 6419 83
imp 6414 6420
imp 6421 83
imp 6422 83
imp 6413 6423
imp 6424 83
imp 6412 6425
imp 6397 6426
all 6427
all 6428
all 6429
* 252 254
= 6431 1
* 614 511
+ 6433 6360
* 516 6288
* 521 6296
+ 6435 6436
+ 6434 6437
+ 6438 254
* 489 511
* 614 513
+ 6440 6441
* 521 6288
* 516 6296
+ 6443 6444
+ 6442 6445
+ 6446 252
= 6439 6447
* 258 170
= 6449 1
* 614 405
+ 6451 6376
* 397 511
+ 6453 6378
+ 6452 6454
+ 6455 170
* 614 257
+ 6368 6457
* 228 511
+ 6459 6367
+ 6458 6460
+ 6461 258
= 6456 6462
imp 6463 83
imp 6450 6464
imp 6465 83
imp 6466 83
imp 6448 6467
imp 6468 83
imp 6469 83
imp 6432 6470
imp 6471 83
+ 6438 20
+ 6446 122
= 6473 6474
+ 6455 0
+ 6461 8
= 6476 6477
imp 6478 83
imp 281 6479
imp 6480 83
imp 6481 83
imp 6475 6482
imp 6483 83
imp 6484 83
imp 251 6485
imp 6486 83
= 252 122
= 254 20
= 258 8
imp 6490 958
imp 6491 83
imp 6492 83
imp 6489 6493
imp 6494 83
imp 6495 83
imp 6488 6496
imp 6497 83
imp 6487 6498
imp 6472 6499
all 6500
all 6501
all 6502
all 6503
* 264 252
= 6505 1
* 622 521
+ 6507 6433
* 1302 6361
* 516 6369
+ 6509 6510
+ 6508 6511
+ 6512 252
* 614 521
* 622 511
+ 6514 6515
* 516 6361
* 1302 6369
+ 6517 6518
+ 6516 6519
+ 6520 264
= 6513 6521
* 622 513
+ 6523 6451
* 489 521
+ 6525 6453
+ 6524 6526
+ 6527 170
* 622 405
+ 6441 6529
* 397 521
+ 6531 6440
+ 6530 6532
+ 6533 166
= 6528 6534
imp 6535 83
imp 640 6536
imp 6537 83
imp 6538 83
imp 6522 6539
imp 6540 83
imp 6541 83
imp 6506 6542
imp 6543 83
+ 6512 20
+ 6520 122
= 6545 6546
+ 6527 0
+ 6533 8
= 6548 6549
imp 6550 83
imp 281 6551
imp 6552 83
imp 6553 83
imp 6547 6554
imp 6555 83
imp 6556 83
imp 251 6557
imp 6558 83
= 264 122
= 252 20
imp 6561 961
imp 6562 83
imp 6563 83
imp 6560 6564
imp 6565 83
imp 6559 6566
imp 6544 6567
all 6568
all 6569
all 6570
all 6571
all 6572
* 257 165
= 6574 1
* 506 516
+ 6576 6507
* 1412 6434
* 1302 6442
+ 6578 6579
+ 6577 6580
+ 6581 165
* 622 516
* 506 521
+ 6583 6584
* 1302 6434
* 1412 6442
+ 6586 6587
+ 6585 6588
+ 6589 257
= 6582 6590
* 506 511
+ 6592 6523
* 614 516
+ 6594 6525
+ 6593 6595
+ 6596 170
* 506 513
+ 6515 6598
* 489 516
+ 6600 6514
+ 6599 6601
+ 6602 166
= 6597 6603
imp 6604 83
imp 640 6605
imp 6606 83
imp 6607 83
imp 6591 6608
imp 6609 83
imp 6610 83
imp 6575 6611
imp 6612 83
+ 6581 20
+ 6589 122
= 6614 6615
+ 6596 0
+ 6602 8
= 6617 6618
imp 6619 83
imp 281 6620
imp 6621 83
imp 6622 83
imp 6616 6623
imp 6624 83
imp 6625 83
imp 251 6626
imp 6627 83
= 257 122
imp 6629 964
imp 6630 83
imp 6628 6631
imp 6613 6632
all 6633
all 6634
all 6635
all 6636
all 6637
all 6638
* 888 1302
+ 6640 6576
* 1500 6508
* 1412 6516
+ 6642 6643
+ 6641 6644
+ 6645 165
* 506 1302
* 888 516
+ 6647 6648
* 1412 6508
* 1500 6516
+ 6650 6651
+ 6649 6652
+ 6653 229
= 6646 6654
* 888 521
+ 6656 6592
* 622 1302
+ 6658 6594
+ 6657 6659
+ 6660 170
* 888 511
+ 6584 6662
* 614 1302
+ 6664 6583
+ 6663 6665
+ 6666 166
= 6661 6667
imp 6668 83
imp 640 6669
imp 6670 83
imp 6671 83
imp 6655 6672
imp 6673 83
imp 6674 83
imp 613 6675
imp 6676 83
+ 6645 20
+ 6653 122
= 6678 6679
+ 6660 0
+ 6666 8
= 6681 6682
imp 6683 83
imp 281 6684
imp 6685 83
imp 6686 83
imp 6680 6687
imp 6688 83
imp 6689 83
imp 251 6690
imp 6691 83
imp 6692 966
imp 6677 6693
all 6694
all 6695
all 6696
all 6697
all 6698
all 6699
all 6700
* 896 1412
+ 6702 6640
* 240 521
+ 6576 6704
* 1586 6705
* 240 516
+ 6707 6584
* 1500 6708
+ 6706 6709
+ 6703 6710
+ 6711 165
* 888 1412
* 896 1302
+ 6713 6714
* 1500 6705
* 1586 6708
+ 6716 6717
+ 6715 6718
+ 6719 229
= 6712 6720
* 896 516
+ 6722 6656
* 506 1412
* 240 1302
+ 6724 6725
+ 6723 6726
+ 6727 170
* 896 521
+ 6648 6729
* 240 1412
+ 6731 6647
+ 6730 6732
+ 6733 166
= 6728 6734
imp 6735 83
imp 640 6736
imp 6737 83
imp 6738 83
imp 6721 6739
imp 6740 83
imp 6741 83
imp 613 6742
imp 6743 83
+ 6711 20
+ 6719 122
= 6745 6746
+ 6727 0
+ 6733 8
= 6748 6749
imp 6750 83
imp 281 6751
imp 6752 83
imp 6753 83
imp 6747 6754
imp 6755 83
imp 6756 83
imp 251 6757
imp 6758 83
imp 6759 966
imp 6744 6760
all 6761
all 6762
all 6763
all 6764
all 6765
all 6766
all 6767
all 6768
* 260 1500
+ 6770 6702
* 228 1302
+ 6772 6707
* 1677 6773
* 228 516
+ 6725 6775
* 1586 6776
+ 6774 6777
+ 6771 6778
+ 6779 165
* 896 1500
* 260 1412
+ 6781 6782
* 1586 6773
* 1677 6776
+ 6784 6785
+ 6783 6786
+ 6787 229
= 6780 6788
* 260 1302
+ 6790 6722
* 228 1500
+ 6792 6731
+ 6791 6793
+ 6794 170
* 260 516
+ 6714 6796
* 240 1500
* 228 1412
+ 6798 6799
+ 6797 6800
+ 6801 166
= 6795 6802
imp 6803 83
imp 640 6804
imp 6805 83
imp 6806 83
imp 6789 6807
imp 6808 83
imp 6809 83
imp 613 6810
imp 6811 83
+ 6779 20
+ 6787 122
= 6813 6814
+ 6794 0
+ 6801 8
= 6816 6817
imp 6818 83
imp 281 6819
imp 6820 83
imp 6821 83
imp 6815 6822
imp 6823 83
imp 6824 83
imp 251 6825
imp 6826 83
imp 6827 966
imp 6812 6828
all 6829
all 6830
all 6831
all 6832
all 6833
all 6834
all 6835
all 6836
all 6837
* 258 1586
* 397 1500
+ 6839 6840
+ 6799 6725
* 1765 6842
+ 6731 6772
* 1677 6844
+ 6843 6845
+ 6841 6846
+ 6847 165
* 397 1586
* 258 1500
+ 6849 6850
* 1677 6842
* 1765 6844
+ 6852 6853
+ 6851 6854
+ 6855 229
= 6848 6856
* 258 1412
* 397 1302
+ 6858 6859
* 228 1586
+ 6861 6798
+ 6860 6862
+ 6863 170
* 397 1412
* 258 1302
+ 6865 6866
* 240 1586
+ 6868 6792
+ 6867 6869
+ 6870 166
= 6864 6871
imp 6872 83
imp 640 6873
imp 6874 83
imp 6875 83
imp 6857 6876
imp 6877 83
imp 6878 83
imp 613 6879
imp 6880 83
+ 6847 20
+ 6855 122
= 6882 6883
+ 6863 0
+ 6870 8
= 6885 6886
imp 6887 83
imp 281 6888
imp 6889 83
imp 6890 83
imp 6884 6891
imp 6892 83
imp 6893 83
imp 251 6894
imp 6895 83
imp 6896 966
imp 6881 6897
all 6898
all 6899
all 6900
all 6901
all 6902
all 6903
all 6904
all 6905
all 6906
all 6907
* 489 1677
+ 6909 6849
* 1850 6793
* 1765 6800
+ 6911 6912
+ 6910 6913
+ 6914 165
* 397 1677
* 489 1586
+ 6916 6917
* 1765 6793
* 1850 6800
+ 6919 6920
+ 6918 6921
+ 6922 229
= 6915 6923
* 489 1500
+ 6925 6865
* 228 1677
+ 6927 6868
+ 6926 6928
+ 6929 170
* 489 1412
+ 6840 6931
* 240 1677
+ 6933 6861
+ 6932 6934
+ 6935 166
= 6930 6936
imp 6937 83
imp 640 6938
imp 6939 83
imp 6940 83
imp 6924 6941
imp 6942 83
imp 6943 83
imp 613 6944
imp 6945 83
+ 6914 20
+ 6922 122
= 6947 6948
+ 6929 0
+ 6935 8
= 6950 6951
imp 6952 83
imp 281 6953
imp 6954 83
imp 6955 83
imp 6949 6956
imp 6957 83
imp 6958 83
imp 251 6959
imp 6960 83
imp 6961 966
imp 6946 6962
all 6963
all 6964
all 6965
all 6966
all 6967
all 6968
all 6969
all 6970
all 6971
all 6972
all 6973
* 489 1765
+ 6975 6916
+ 6861 893
* 1921 6977
+ 6868 898
* 1850 6979
+ 6978 6980
+ 6976 6981
+ 6982 165
* 397 1765
+ 6984 6909
* 1850 6977
* 1921 6979
+ 6986 6987
+ 6985 6988
+ 6989 229
= 6983 6990
+ 6917 914
* 228 1765
+ 6993 6933
+ 6992 6994
+ 6995 170
+ 6849 922
* 240 1765
+ 6998 6927
+ 6997 6999
+ 7000 166
= 6996 7001
imp 7002 83
imp 640 7003
imp 7004 83
imp 7005 83
imp 6991 7006
imp 7007 83
imp 7008 83
imp 613 7009
imp 7010 83
+ 6982 20
+ 6989 122
= 7012 7013
+ 6995 0
+ 7000 8
= 7015 7016
imp 7017 83
imp 281 7018
imp 7019 83
imp 7020 83
imp 7014 7021
imp 7022 83
imp 7023 83
imp 251 7024
imp 7025 83
imp 7026 966
imp 7011 7027
all 7028
all 7029
all 7030
all 7031
all 7032
all 7033
all 7034
all 7035
all 7036
all 7037
all 7038
all 7039
* 489 1850
+ 7041 6984
* 3124 894
* 1921 899
+ 7043 7044
+ 7042 7045
+ 7046 165
* 397 1850
+ 7048 6975
* 1921 894
* 3124 899
+ 7050 7051
+ 7049 7052
+ 7053 229
= 7047 7054
* 228 1850
+ 7056 6998
+ 915 7057
+ 7058 170
* 240 1850
+ 7060 6993
+ 923 7061
+ 7062 166
= 7059 7063
imp 7064 83
imp 640 7065
imp 7066 83
imp 7067 83
imp 7055 7068
imp 7069 83
imp 7070 83
imp 613 7071
imp 7072 83
+ 7046 20
+ 7053 122
= 7074 7075
+ 7058 0
+ 7062 8
= 7077 7078
imp 7079 83
imp 281 7080
imp 7081 83
imp 7082 83
imp 7076 7083
imp 7084 83
imp 7085 83
imp 251 7086
imp 7087 83
imp 7088 966
imp 7073 7089
all 7090
all 7091
all 7092
all 7093
all 7094
all 7095
all 7096
all 7097
all 7098
all 7099
all 7100
all 7101
all 7102
* 489 1921
+ 7104 890
* 3336 894
+ 7106 7051
+ 7105 7107
+ 7108 165
* 397 1921
+ 7110 905
* 3336 899
+ 7043 7112
+ 7111 7113
+ 7114 229
= 7109 7115
* 228 1921
+ 7117 917
+ 915 7118
+ 7119 170
* 240 1921
+ 7121 925
+ 923 7122
+ 7123 166
= 7120 7124
imp 7125 83
imp 640 7126
imp 7127 83
imp 7128 83
imp 7116 7129
imp 7130 83
imp 7131 83
imp 613 7132
imp 7133 83
+ 7108 20
+ 7114 122
= 7135 7136
+ 7119 0
+ 7123 8
= 7138 7139
imp 7140 83
imp 281 7141
imp 7142 83
imp 7143 83
imp 7137 7144
imp 7145 83
imp 7146 83
imp 251 7147
imp 7148 83
imp 7149 966
imp 7134 7150
all 7151
all 7152
all 7153
all 7154
all 7155
all 7156
all 7157
all 7158
all 7159
all 7160
all 7161
all 7162
all 7163
all 7164
* 3553 894
+ 7166 7112
+ 891 7167
+ 7168 165
* 3553 899
+ 7106 7170
+ 906 7171
+ 7172 229
= 7169 7173
imp 7174 933
imp 7175 83
imp 7176 83
imp 613 7177
imp 7178 83
+ 7168 20
+ 7172 122
= 7180 7181
imp 7182 948
imp 7183 83
imp 7184 83
imp 251 7185
imp 7186 83
imp 7187 966
imp 7179 7188
all 7189
all 7190
all 7191
all 7192
all 7193
all 7194
all 7195
all 7196
all 7197
all 7198
all 7199
all 7200
all 7201
all 7202
all 7203
* 3765 894
+ 7205 900
+ 891 7206
+ 7207 165
* 3765 899
+ 907 7209
+ 906 7210
+ 7211 229
= 7208 7212
imp 7213 933
imp 7214 83
imp 7215 83
imp 613 7216
imp 7217 83
+ 7207 20
+ 7211 122
= 7219 7220
imp 7221 948
imp 7222 83
imp 7223 83
imp 251 7224
imp 7225 83
imp 7226 966
imp 7218 7227
all 7228
all 7229
all 7230
all 7231
all 7232
all 7233
all 7234
all 7235
all 7236
all 7237
all 7238
all 7239
all 7240
all 7241
all 7242
all 7243
spec 985 257 1160
spec 7244 264 7245
spec 7204 252 7246
spec 7165 254 7247
spec 7103 258 7248
spec 7040 260 7249
spec 6974 229 7250
spec 6908 165 7251
spec 6838 166 7252
spec 6769 170 7253
spec 6701 888 7254
spec 6639 506 7255
spec 6573 622 7256
spec 6504 614 7257
spec 6430 489 7258
spec 6357 397 7259
spec 6284 228 7260
spec 6218 240 7261
mp 6147 7262 1160
mp 6130 7263 1160
intro 7264
+ 255 2696
* 405 7266
+ 2885 290
* 257 7268
+ 7267 7269
+ 6151 7270
+ 7271 489
* 257 7266
* 405 7268
+ 7273 7274
+ 6160 7275
+ 7276 614
= 7272 7277
* 397 228
= 7279 1
+ 413 3073
+ 6170 7281
+ 7282 228
+ 3223 272
+ 6175 7284
+ 7285 397
= 7283 7286
imp 7287 83
imp 7280 7288
imp 7289 83
imp 7290 83
imp 7278 7291
imp 7292 83
imp 7293 83
imp 2485 7294
imp 7295 83
= 0 166
refl 170
law 7298
subst 7297 170 0 1160 7299
+ 3214 3213
+ 6151 7301
+ 7302 489
+ 3207 3206
+ 6160 7304
+ 7305 614
= 7303 7306
+ 6170 3224
+ 7308 228
+ 6175 3220
+ 7310 397
= 7309 7311
imp 7312 83
imp 7280 7313
imp 7314 83
imp 7315 83
imp 7307 7316
imp 7317 83
imp 7318 83
imp 2485 7319
imp 7320 83
= 0 165
refl 166
law 7323
subst 7322 166 8 1160 7324
+ 6150 3073
+ 2873 2692
* 405 7327
+ 2881 2684
* 257 7329
+ 7328 7330
+ 7326 7331
+ 7332 489
+ 3223 6159
* 257 7327
* 405 7329
+ 7335 7336
+ 7334 7337
+ 7338 614
= 7333 7339
+ 6169 2696
+ 3211 3069
+ 7341 7342
+ 7343 228
+ 2885 6174
+ 3219 3061
+ 7345 7346
+ 7347 397
= 7344 7348
imp 7349 83
imp 7280 7350
imp 7351 83
imp 7352 83
imp 7340 7353
imp 7354 83
imp 7355 83
imp 2485 7356
imp 7357 83
= 0 229
refl 165
law 7360
subst 7359 165 20 1160 7361
+ 3223 3054
+ 7363 7331
+ 7364 489
+ 3204 3073
+ 7366 7337
+ 7367 614
= 7365 7368
+ 2885 2677
+ 7370 7342
+ 7371 228
+ 2866 2696
+ 7373 7346
+ 7374 397
= 7372 7375
imp 7376 83
imp 7280 7377
imp 7378 83
imp 7379 83
imp 7369 7380
imp 7381 83
imp 7382 83
imp 2485 7383
imp 7384 83
= 0 240
refl 229
law 7387
subst 7386 229 122 1160 7388
subst 7385 122 229 7389 1160
subst 7358 20 165 7362 7390
subst 7321 8 166 7325 7391
subst 7296 0 170 7300 7392
mp 6130 7265 7393
intro 7394
mp 957 1160 1160
intro 7396
intro 7397
mp 959 1160 7398
intro 7399
dne 7400
mp 957 7395 7401
intro 7402
mp 956 1160 1160
intro 7404
intro 7405
mp 959 1160 7406
intro 7407
dne 7408
mp 956 7403 7409
intro 7410
mp 960 1160 1160
intro 7412
intro 7413
mp 962 1160 7414
intro 7415
dne 7416
mp 960 7411 7417
intro 7418
mp 955 1160 1160
intro 7420
intro 7421
mp 962 1160 7422
intro 7423
dne 7424
mp 955 7419 7425
intro 7426
mp 963 1160 1160
intro 7428
intro 7429
mp 965 1160 7430
intro 7431
dne 7432
mp 963 7427 7433
intro 7434
mp 954 1160 1160
intro 7436
intro 7437
mp 965 1160 7438
intro 7439
dne 7440
mp 954 7435 7441
intro 7442
= 704 2955
imp 7444 83
all 7445
imp 7446 83
+ 2960 702
= 20 7448
imp 7449 83
all 7450
imp 7451 83
imp 7452 83
imp 7447 7453
imp 7454 83
imp 7455 3042
imp 7456 83
imp 7457 83
imp 164 7458
imp 7459 83
imp 7460 83
all 7461
imp 7462 83
imp 7463 83
all 7464
imp 7465 83
+ 228 240
* 7467 7467
+ 7468 228
+ 2057 7469
* 7470 7470
+ 7471 2057
s 7472
+ 7473 0
= 7474 4366
imp 7475 83
all 7476
imp 7477 83
+ 4371 7472
= 20 7479
imp 7480 83
all 7481
imp 7482 83
imp 7483 83
imp 7478 7484
imp 7485 83
imp 7486 4388
imp 7487 83
imp 7488 83
imp 164 7489
imp 7490 83
imp 7491 83
all 7492
imp 7493 83
imp 7494 83
all 7495
imp 7496 83
= 1243 4366
imp 7498 83
all 7499
imp 7500 83
+ 4371 1241
= 20 7502
imp 7503 83
all 7504
imp 7505 83
imp 7506 83
imp 7501 7507
imp 7508 83
imp 7509 4388
imp 7510 83
imp 7511 83
imp 164 7512
imp 7513 83
imp 7514 83
all 7515
imp 7516 83
imp 7517 83
all 7518
imp 7519 83
imp 1178 83
imp 955 7521
imp 7522 83
imp 7523 83
imp 954 7524
imp 7525 83
imp 7526 83
imp 4236 7527
imp 7528 83
imp 7520 7529
imp 7497 7530
+ 2102 696
* 7532 7532
+ 7533 2102
s 7534
+ 7535 0
= 7536 4468
imp 7537 83
all 7538
imp 7539 83
+ 4473 7534
= 20 7541
imp 7542 83
all 7543
imp 7544 83
imp 7545 83
imp 7540 7546
imp 7547 83
imp 7548 4547
imp 7549 83
imp 7550 83
imp 164 7551
imp 7552 83
imp 7553 83
all 7554
imp 7555 83
imp 7556 83
all 7557
imp 7558 83
= 1287 4468
imp 7560 83
all 7561
imp 7562 83
+ 4473 1285
= 20 7564
imp 7565 83
all 7566
imp 7567 83
imp 7568 83
imp 7563 7569
imp 7570 83
imp 7571 4547
imp 7572 83
imp 7573 83
imp 164 7574
imp 7575 83
imp 7576 83
all 7577
imp 7578 83
imp 7579 83
all 7580
imp 7581 83
= 229 8
imp 1174 83
imp 7583 7584
imp 7585 83
imp 7586 83
imp 4236 7587
imp 7588 83
imp 7589 83
imp 4246 7590
imp 7591 83
imp 7582 7592
imp 7559 7593
all 7594
+ 622 614
* 7596 7596
+ 7597 622
+ 7598 2057
* 7599 7599
+ 7600 7598
s 7601
+ 7602 0
= 7603 4639
imp 7604 83
all 7605
imp 7606 83
+ 4644 7601
= 20 7608
imp 7609 83
all 7610
imp 7611 83
imp 7612 83
imp 7607 7613
imp 7614 83
imp 7615 4718
imp 7616 83
imp 7617 83
imp 164 7618
imp 7619 83
imp 7620 83
all 7621
imp 7622 83
imp 7623 83
all 7624
imp 7625 83
= 1397 4639
imp 7627 83
all 7628
imp 7629 83
+ 4644 1395
= 20 7631
imp 7632 83
all 7633
imp 7634 83
imp 7635 83
imp 7630 7636
imp 7637 83
imp 7638 4718
imp 7639 83
imp 7640 83
imp 164 7641
imp 7642 83
imp 7643 83
all 7644
imp 7645 83
imp 7646 83
all 7647
imp 7648 83
= 228 20
= 240 8
imp 1168 83
imp 7651 7652
imp 7653 83
imp 7654 83
imp 7650 7655
imp 7656 83
imp 7657 83
imp 4256 7658
imp 7659 83
imp 7649 7660
imp 7626 7661
all 7662
all 7663
+ 506 622
* 7665 7665
+ 7666 506
+ 7667 2102
* 7668 7668
+ 7669 7667
s 7670
+ 7671 0
= 7672 4811
imp 7673 83
all 7674
imp 7675 83
+ 4816 7670
= 20 7677
imp 7678 83
all 7679
imp 7680 83
imp 7681 83
imp 7676 7682
imp 7683 83
imp 7684 4894
imp 7685 83
imp 7686 83
imp 164 7687
imp 7688 83
imp 7689 83
all 7690
imp 7691 83
imp 7692 83
all 7693
imp 7694 83
= 489 122
= 397 20
= 228 8
imp 1161 83
imp 7698 7699
imp 7700 83
imp 7701 83
imp 7697 7702
imp 7703 83
imp 7704 83
imp 7696 7705
imp 7706 83
imp 4905 7707
imp 7695 7708
all 7709
all 7710
all 7711
+ 888 506
* 7713 7713
+ 7714 888
+ 622 229
* 7716 7716
+ 7717 622
+ 7715 7718
* 7719 7719
+ 7720 7715
s 7721
+ 7722 0
s 513
* 7724 8
s 7725
= 7723 7726
imp 7727 83
all 7728
imp 7729 83
* 0 7726
+ 7731 7721
= 20 7732
imp 7733 83
all 7734
imp 7735 83
imp 7736 83
imp 7730 7737
imp 7738 83
= 192 516
imp 7740 83
all 7741
imp 7742 83
imp 7743 5034
all 7744
all 7745
all 7746
imp 7747 83
imp 7739 7748
imp 7749 83
imp 7750 83
imp 164 7751
imp 7752 83
imp 7753 83
all 7754
imp 7755 83
imp 7756 83
all 7757
imp 7758 83
= 178 7726
imp 7760 83
all 7761
imp 7762 83
+ 7731 176
= 20 7764
imp 7765 83
all 7766
imp 7767 83
imp 7768 83
imp 7763 7769
imp 7770 83
imp 7771 7748
imp 7772 83
imp 7773 83
imp 164 7774
imp 7775 83
imp 7776 83
all 7777
imp 7778 83
imp 7779 83
all 7780
imp 7781 83
= 614 122
= 489 20
= 397 8
imp 7785 958
imp 7786 83
imp 7787 83
imp 7784 7788
imp 7789 83
imp 7790 83
imp 7783 7791
imp 7792 83
imp 7782 7793
imp 7759 7794
all 7795
all 7796
all 7797
all 7798
+ 896 888
* 7800 7800
+ 7801 896
+ 7802 699
* 7803 7803
+ 7804 7802
s 7805
+ 7806 0
s 511
* 7808 8
s 7809
= 7807 7810
imp 7811 83
all 7812
imp 7813 83
* 0 7810
+ 7815 7805
= 20 7816
imp 7817 83
all 7818
imp 7819 83
imp 7820 83
imp 7814 7821
imp 7822 83
= 192 1302
imp 7824 83
all 7825
imp 7826 83
* 4122 4842
* 3959 4845
+ 7828 7829
+ 5182 7830
+ 7831 20
* 3959 4842
* 4122 4845
+ 7833 7834
+ 5191 7835
+ 7836 122
= 7832 7837
+ 4829 5200
+ 7839 0
+ 4835 5205
+ 7841 8
= 7840 7842
imp 7843 83
imp 281 7844
imp 7845 83
imp 7846 83
imp 7838 7847
imp 7848 83
imp 7849 83
imp 251 7850
imp 7851 83
imp 7852 83
imp 249 7853
imp 7854 83
imp 7855 83
imp 239 7856
imp 7857 83
imp 7858 83
all 7859
imp 7860 83
imp 7861 83
all 7862
imp 7863 83
imp 7864 83
all 7865
imp 7866 83
imp 7867 83
all 7868
imp 7869 83
imp 7870 83
all 7871
imp 7872 83
imp 7873 83
all 7874
imp 7875 83
imp 7876 83
all 7877
imp 7878 83
imp 7879 83
all 7880
imp 7881 83
imp 227 7882
imp 211 7883
imp 7827 7884
all 7885
all 7886
all 7887
imp 7888 83
imp 7823 7889
imp 7890 83
imp 7891 83
imp 164 7892
imp 7893 83
imp 7894 83
all 7895
imp 7896 83
imp 7897 83
all 7898
imp 7899 83
= 178 7810
imp 7901 83
all 7902
imp 7903 83
+ 7815 176
= 20 7905
imp 7906 83
all 7907
imp 7908 83
imp 7909 83
imp 7904 7910
imp 7911 83
imp 7912 7889
imp 7913 83
imp 7914 83
imp 164 7915
imp 7916 83
imp 7917 83
all 7918
imp 7919 83
imp 7920 83
all 7921
imp 7922 83
= 622 122
= 614 20
imp 7925 961
imp 7926 83
imp 7927 83
imp 7924 7928
imp 7929 83
imp 7923 7930
imp 7900 7931
all 7932
all 7933
all 7934
all 7935
all 7936
+ 260 228
* 7938 7938
+ 7939 260
+ 7940 699
* 7941 7941
+ 7942 7940
s 7943
+ 7944 0
s 521
* 7946 8
s 7947
= 7945 7948
imp 7949 83
all 7950
imp 7951 83
* 0 7948
+ 7953 7943
= 20 7954
imp 7955 83
all 7956
imp 7957 83
imp 7958 83
imp 7952 7959
imp 7960 83
= 192 1412
imp 7962 83
all 7963
imp 7964 83
* 5397 4986
* 4122 4990
+ 7966 7967
+ 5396 7968
+ 7969 20
* 4122 4986
* 5397 4990
+ 7971 7972
+ 5403 7973
+ 7974 122
= 7970 7975
+ 4971 5410
+ 7977 0
+ 4978 5414
+ 7979 8
= 7978 7980
imp 7981 83
imp 281 7982
imp 7983 83
imp 7984 83
imp 7976 7985
imp 7986 83
imp 7987 83
imp 251 7988
imp 7989 83
imp 7990 83
imp 249 7991
imp 7992 83
imp 7993 83
imp 239 7994
imp 7995 83
imp 7996 83
all 7997
imp 7998 83
imp 7999 83
all 8000
imp 8001 83
imp 8002 83
all 8003
imp 8004 83
imp 8005 83
all 8006
imp 8007 83
imp 8008 83
all 8009
imp 8010 83
imp 8011 83
all 8012
imp 8013 83
imp 8014 83
all 8015
imp 8016 83
imp 8017 83
all 8018
imp 8019 83
imp 227 8020
imp 211 8021
imp 7965 8022
all 8023
all 8024
all 8025
imp 8026 83
imp 7961 8027
imp 8028 83
imp 8029 83
imp 164 8030
imp 8031 83
imp 8032 83
all 8033
imp 8034 83
imp 8035 83
all 8036
imp 8037 83
= 178 7948
imp 8039 83
all 8040
imp 8041 83
+ 7953 176
= 20 8043
imp 8044 83
all 8045
imp 8046 83
imp 8047 83
imp 8042 8048
imp 8049 83
imp 8050 8027
imp 8051 83
imp 8052 83
imp 164 8053
imp 8054 83
imp 8055 83
all 8056
imp 8057 83
imp 8058 83
all 8059
imp 8060 83
= 506 122
imp 8062 964
imp 8063 83
imp 8061 8064
imp 8038 8065
all 8066
all 8067
all 8068
all 8069
all 8070
all 8071
s 516
* 8073 8
s 8074
= 704 8075
imp 8076 83
all 8077
imp 8078 83
* 0 8075
+ 8080 702
= 20 8081
imp 8082 83
all 8083
imp 8084 83
imp 8085 83
imp 8079 8086
imp 8087 83
= 192 1500
imp 8089 83
all 8090
imp 8091 83
+ 5603 5402
* 5605 5200
* 5397 5205
+ 8094 8095
+ 8093 8096
+ 8097 20
+ 5610 5395
* 5397 5200
* 5605 5205
+ 8100 8101
+ 8099 8102
+ 8103 122
= 8098 8104
+ 5617 5413
+ 5182 8106
+ 8107 0
+ 5621 5409
+ 5191 8109
+ 8110 8
= 8108 8111
imp 8112 83
imp 281 8113
imp 8114 83
imp 8115 83
imp 8105 8116
imp 8117 83
imp 8118 83
imp 251 8119
imp 8120 83
imp 8121 83
imp 249 8122
imp 8123 83
imp 8124 83
imp 239 8125
imp 8126 83
imp 8127 83
all 8128
imp 8129 83
imp 8130 83
all 8131
imp 8132 83
imp 8133 83
all 8134
imp 8135 83
imp 8136 83
all 8137
imp 8138 83
imp 8139 83
all 8140
imp 8141 83
imp 8142 83
all 8143
imp 8144 83
imp 8145 83
all 8146
imp 8147 83
imp 8148 83
all 8149
imp 8150 83
imp 227 8151
imp 211 8152
imp 8092 8153
all 8154
all 8155
all 8156
imp 8157 83
imp 8088 8158
imp 8159 83
imp 8160 83
imp 164 8161
imp 8162 83
imp 8163 83
all 8164
imp 8165 83
imp 8166 83
all 8167
imp 8168 83
= 178 8075
imp 8170 83
all 8171
imp 8172 83
+ 8080 176
= 20 8174
imp 8175 83
all 8176
imp 8177 83
imp 8178 83
imp 8173 8179
imp 8180 83
imp 8181 8158
imp 8182 83
imp 8183 83
imp 164 8184
imp 8185 83
imp 8186 83
all 8187
imp 8188 83
imp 8189 83
all 8190
imp 8191 83
imp 8192 966
imp 8169 8193
all 8194
all 8195
all 8196
all 8197
all 8198
all 8199
all 8200
spec 8201 229 1160
spec 8072 165 8202
spec 7937 166 8203
spec 7799 170 8204
spec 7712 122 8205
spec 7664 20 8206
spec 7595 8 8207
spec 7531 0 8208
mp 7466 8209 1160
mp 3053 8210 1160
mp 966 7443 8211
intro 8212
mp 4290 1160 1160
intro 8214
intro 8215
mp 4292 1160 8216
intro 8217
dne 8218
mp 4290 8213 8219
intro 8220
mp 3053 1160 1160
intro 8222
intro 8223
mp 4292 1160 8224
intro 8225
dne 8226
mp 3053 8221 8227
intro 8228
mp 4293 8229 1160
mp 6115 1160 8230
intro 8231
gen 8232
mp 4295 1160 8233
intro 8234
dne 8235
mp 6105 1160 8236
intro 8237
gen 8238
mp 4298 1160 8239
intro 8240
dne 8241
mp 6095 1160 8242
intro 8243
gen 8244
mp 4301 1160 8245
intro 8246
dne 8247
mp 6085 1160 8248
intro 8249
gen 8250
mp 4304 6075 8251
intro 8252
dne 8253
intro 8254
mp 2339 1160 1160
intro 8256
intro 8257
mp 2341 1160 8258
intro 8259
dne 8260
mp 2339 8255 8261
intro 8262
mp 2286 1160 1160
intro 8264
intro 8265
mp 2341 1160 8266
intro 8267
dne 8268
mp 2286 8263 8269
intro 8270
mp 2342 8271 1160
mp 4275 1160 8272
intro 8273
gen 8274
mp 2344 1160 8275
intro 8276
dne 8277
mp 4265 1160 8278
intro 8279
gen 8280
mp 2347 1160 8281
intro 8282
dne 8283
mp 4255 1160 8284
intro 8285
gen 8286
mp 2350 1160 8287
intro 8288
dne 8289
mp 4245 1160 8290
intro 8291
gen 8292
mp 2353 4235 8293
intro 8294
dne 8295
intro 8296
intro 8297
gen 8298
gen 8299
gen 8300
gen 8301
gen 8302
gen 8303
gen 8304
gen 8305
intro 8306
gen 8307
mp 1031 2193 8308
gen 8309
gen 8310
gen 8311
gen 8312
gen 8313
gen 8314
intro 8315
intro 8316
mp 957 7404 1160
intro 8318
mp 960 7420 8319
intro 8320
mp 963 7436 8321
intro 8322
intro 8323
mp 957 8324 7401
intro 8325
mp 956 8326 7409
intro 8327
* 165 166
= 8329 1
= 70 1
* 614 506
+ 8332 913
* 397 896
+ 8334 916
+ 8333 8335
+ 8336 166
* 614 622
+ 905 8338
* 228 896
+ 8340 904
+ 8339 8341
+ 8342 165
= 8337 8343
+ 8336 0
+ 8342 20
= 8345 8346
imp 8347 7523
imp 8344 8348
imp 8331 8349
imp 8330 8350
* 622 888
+ 8352 8332
* 489 260
+ 8354 8334
+ 8353 8355
+ 8356 165
* 614 888
* 622 506
+ 8358 8359
* 397 260
* 489 896
+ 8361 8362
+ 8360 8363
+ 8364 229
= 8357 8365
+ 8356 0
+ 8364 8
= 8367 8368
imp 8369 7586
imp 8366 8370
imp 281 8371
imp 613 8372
all 8373
* 240 20
= 8375 1
* 506 896
+ 8377 8352
* 614 258
+ 8379 8354
+ 8378 8380
+ 8381 20
* 622 896
* 506 888
+ 8383 8384
* 489 258
* 614 260
+ 8386 8387
+ 8385 8388
+ 8389 240
= 8382 8390
+ 8381 0
+ 8389 8
= 8392 8393
imp 7651 868
imp 8395 83
imp 8394 8396
imp 8391 8397
imp 281 8398
imp 8376 8399
all 8400
all 8401
* 888 260
+ 8403 8377
* 622 254
+ 8405 8379
+ 8404 8406
+ 8407 20
* 506 260
* 888 896
+ 8409 8410
* 614 254
* 622 258
+ 8412 8413
+ 8411 8414
+ 8415 122
= 8408 8416
+ 8407 0
+ 8415 8
= 8418 8419
imp 8420 870
imp 8417 8421
imp 281 8422
imp 251 8423
all 8424
all 8425
all 8426
* 896 258
+ 8428 8403
* 506 252
+ 8430 8405
+ 8429 8431
+ 8432 20
= 8433 171
+ 8432 0
= 8435 851
imp 8436 870
imp 8434 8437
imp 281 8438
imp 251 8439
all 8440
all 8441
all 8442
all 8443
spec 886 919 1160
spec 8444 927 8445
spec 8427 166 8446
spec 8402 170 8447
spec 8374 8 8448
spec 8351 0 8449
mp 640 8450 1160
mp 281 8451 1160
mp 929 8452 1160
mp 944 8453 1160
mp 960 8328 8454
intro 8455
mp 4248 1160 7422
intro 8457
dne 8458
mp 955 8456 8459
intro 8460
mp 4248 1160 7438
intro 8462
dne 8463
mp 954 8461 8464
intro 8465
* 240 229
= 8467 1
* 170 0
= 8469 1
* 614 896
+ 8471 889
+ 890 892
* 258 8473
+ 925 921
* 260 8475
+ 8474 8476
+ 8472 8477
+ 8478 229
+ 8362 8358
* 260 8473
* 258 8475
+ 8481 8482
+ 8480 8483
+ 8484 240
= 8479 8485
+ 8478 0
+ 8484 170
= 8487 8488
imp 4236 7652
imp 8490 83
imp 8489 8491
imp 8486 8492
imp 8470 8493
imp 8468 8494
* 622 260
+ 8496 8471
* 254 891
* 258 906
+ 8498 8499
+ 8497 8500
+ 8501 240
+ 8387 8383
* 258 891
* 254 906
+ 8504 8505
+ 8503 8506
+ 8507 228
= 8502 8508
+ 8501 0
+ 8507 8
= 8510 8511
imp 8512 7701
imp 8509 8513
imp 281 8514
imp 2313 8515
all 8516
* 397 20
= 8518 1
* 506 258
+ 8520 8496
* 252 8472
* 254 8480
+ 8522 8523
+ 8521 8524
+ 8525 20
+ 8413 8409
* 254 8472
* 252 8480
+ 8528 8529
+ 8527 8530
+ 8531 397
= 8526 8532
+ 8525 0
+ 8531 8
= 8534 8535
imp 7785 868
imp 8537 83
imp 8536 8538
imp 8533 8539
imp 281 8540
imp 8519 8541
all 8542
all 8543
* 888 254
+ 8545 8520
* 264 8497
* 252 8503
+ 8547 8548
+ 8546 8549
+ 8550 20
* 506 254
* 888 258
+ 8552 8553
* 252 8497
* 264 8503
+ 8555 8556
+ 8554 8557
+ 8558 122
= 8551 8559
+ 8550 0
+ 8558 8
= 8561 8562
imp 8563 870
imp 8560 8564
imp 281 8565
imp 251 8566
all 8567
all 8568
all 8569
* 896 252
+ 8571 8545
* 257 8521
* 264 8527
+ 8573 8574
+ 8572 8575
+ 8576 20
= 8577 171
+ 8576 0
= 8579 851
imp 8580 870
imp 8578 8581
imp 281 8582
imp 251 8583
all 8584
all 8585
all 8586
all 8587
spec 886 902 1160
spec 8588 910 8589
spec 8570 229 8590
spec 8544 165 8591
spec 8517 122 8592
spec 8495 20 8593
mp 613 8594 1160
mp 251 8595 1160
mp 912 8596 1160
mp 941 8597 1160
mp 4249 8466 8598
intro 8599
mp 944 1160 1160
intro 8601
intro 8602
mp 946 1160 8603
intro 8604
dne 8605
mp 944 8600 8606
intro 8607
mp 281 1160 1160
intro 8609
intro 8610
mp 946 1160 8611
intro 8612
dne 8613
mp 281 8608 8614
intro 8615
mp 947 1160 1160
intro 8617
intro 8618
mp 949 1160 8619
intro 8620
dne 8621
mp 947 8616 8622
intro 8623
mp 941 1160 1160
intro 8625
intro 8626
mp 949 1160 8627
intro 8628
dne 8629
mp 941 8624 8630
intro 8631
mp 950 1160 1160
intro 8633
intro 8634
mp 952 1160 8635
intro 8636
dne 8637
mp 950 8632 8638
intro 8639
mp 251 1160 1160
intro 8641
intro 8642
mp 952 1160 8643
intro 8644
dne 8645
mp 251 8640 8646
intro 8647
mp 953 8648 1160
intro 8649
mp 929 1160 1160
intro 8651
intro 8652
mp 931 1160 8653
intro 8654
dne 8655
mp 929 8650 8656
intro 8657
mp 640 1160 1160
intro 8659
intro 8660
mp 931 1160 8661
intro 8662
dne 8663
mp 640 8658 8664
intro 8665
mp 932 1160 1160
intro 8667
intro 8668
mp 934 1160 8669
intro 8670
dne 8671
mp 932 8666 8672
intro 8673
mp 912 1160 1160
intro 8675
intro 8676
mp 934 1160 8677
intro 8678
dne 8679
mp 912 8674 8680
intro 8681
mp 935 1160 1160
intro 8683
intro 8684
mp 937 1160 8685
intro 8686
dne 8687
mp 935 8682 8688
intro 8689
mp 613 1160 1160
intro 8691
intro 8692
mp 937 1160 8693
intro 8694
dne 8695
mp 613 8690 8696
intro 8697
mp 938 8698 1160
intro 8699
intro 8700
gen 8701
gen 8702
gen 8703
gen 8704
gen 8705
gen 8706
gen 8707
gen 8708
gen 8709
gen 8710
gen 8711
gen 8712
gen 8713
gen 8714
gen 8715
gen 8716
gen 8717
gen 8718
mp 986 8317 8719
intro 8720
+ 122 170
+ 20 166
= 8722 8723
* 170 122
= 8725 1
+ 170 0
= 8727 241
= 170 20
= 122 0
imp 8730 83
imp 8729 8731
imp 8732 83
imp 8728 8733
imp 8331 8734
imp 8726 8735
imp 852 960
imp 281 8737
imp 640 8738
all 8739
* 165 20
= 8741 1
+ 165 0
= 8743 21
= 165 8
imp 8745 868
imp 8746 83
imp 8744 8747
imp 281 8748
imp 8742 8749
all 8750
all 8751
spec 876 122 1160
spec 8752 20 8753
spec 8740 8 8754
spec 8736 0 8755
mp 251 8756 1160
mp 281 8757 1160
mp 839 8758 1160
intro 8759
+ 170 166
+ 122 165
= 8761 8762
= 8743 848
imp 8764 8728
imp 8763 8765
+ 166 165
+ 170 229
= 8767 8768
+ 229 0
+ 165 8
= 8770 8771
imp 8772 852
imp 8769 8773
all 8774
+ 165 20
+ 166 240
= 8776 8777
+ 240 0
= 8779 21
+ 166 8
= 8743 8781
imp 8780 8782
imp 8778 8783
all 8784
all 8785
+ 229 20
+ 165 122
= 8787 8788
imp 839 8772
imp 8789 8790
all 8791
all 8792
all 8793
+ 240 20
= 8795 171
= 8779 851
imp 839 8797
imp 8796 8798
all 8799
all 8800
all 8801
all 8802
spec 859 122 1160
spec 8803 20 8804
spec 8794 166 8805
spec 8786 170 8806
spec 8775 8 8807
spec 8766 0 8808
mp 8724 8809 1160
mp 852 8810 1160
mp 839 8760 8811
intro 8812
= 8743 233
+ 0 165
= 8761 8815
imp 8814 8816
+ 8 165
+ 0 229
= 8818 8819
imp 8772 8820
all 8821
+ 0 240
= 840 8823
imp 8780 8824
all 8825
all 8826
spec 846 166 1160
spec 8827 170 8828
spec 8822 122 8829
spec 8817 20 8830
mp 849 8831 1160
mp 8724 8813 8832
intro 8833
intro 8834
intro 8835
intro 8836
gen 8837
gen 8838
gen 8839
gen 8840
gen 8841
gen 8842
mp 887 8721 8843
intro 8844
= 122 1
imp 8846 83
imp 861 83
= 20 1
= 851 0
= 45 20
= 0 122
refl 20
law 8853
subst 8852 20 1 1160 8854
spec 6 8 1160
subst 8851 1 20 8855 8856
subst 8850 21 8 8857 1160
= 170 8727
= 0 8
refl 0
law 8861
subst 8860 0 1 1160 8862
+ 170 1
= 0 8864
+ 122 1
spec 3 122 1160
refl 8866
law 8868
subst 8865 8866 122 8867 8869
subst 8859 1 0 8863 8870
subst 957 123 8 8858 8871
mp 866 1160 8872
subst 8730 1 0 8863 1160
mp 867 8873 8874
intro 8875
intro 8876
= 64 1
spec 864 0 1160
spec 863 8 8879
mp 8878 8880 1160
mp 8848 8881 1160
intro 8882
* 8 20
= 8884 0
spec 66 0 1160
spec 65 8 8886
subst 8885 59 1 1160 8887
mp 8878 8883 8888
mp 101 8877 8889
intro 8890
* 20 122
= 8892 1
* 122 0
= 8894 1
imp 102 8846
imp 8895 8896
spec 864 20 1160
spec 8897 122 8898
mp 8893 8899 1160
mp 8847 8900 1160
intro 8901
* 122 170
= 8903 0
* 0 122
= 8894 8905
spec 66 20 1160
spec 8906 122 8907
subst 8904 250 1 1160 8908
mp 8893 8902 8909
mp 8849 8891 8910
mp 870 1160 8911
intro 8912
= 841 1
spec 120 0 1160
spec 119 122 8915
mp 8914 8916 1160
mp 8846 1160 8917
intro 8918
dne 8919
intro 8920
+ 8 170
= 8922 0
= 45 1
= 5 1
= 0 20
refl 8
law 8927
subst 8926 8 1 1160 8928
spec 3 1 1160
subst 8925 1 8 8929 8930
subst 8924 1 20 8855 8931
subst 8850 21 1 8932 1160
spec 18 0 1160
spec 17 122 8934
subst 8923 123 1 8933 8935
mp 8914 8921 8936
intro 8937
mp 8849 8938 8910
mp 870 1160 8939
intro 8940
mp 8848 8913 8941
intro 8942
dne 8943
mp 870 1160 8944
intro 8945
= 21 1
= 123 1
imp 8948 101
spec 120 20 1160
spec 8949 8 8950
mp 8947 8951 1160
mp 861 1160 8952
intro 8953
dne 8954
intro 8955
= 241 0
= 16 1
= 0 170
refl 122
law 8960
subst 8959 122 1 1160 8961
subst 8925 1 0 8863 8930
subst 8958 1 122 8962 8963
= 0 851
refl 123
law 8966
subst 8965 123 21 1160 8967
subst 8957 123 1 8964 8968
mp 8947 8956 8969
intro 8970
mp 101 8971 8889
mp 870 1160 8972
intro 8973
subst 957 1 8 8929 1160
mp 866 1160 8975
= 16 8
spec 6 0 1160
subst 8977 1 122 8962 8978
subst 8957 123 0 8979 8968
= 122 123
= 0 8866
+ 20 1
spec 3 20 1160
refl 8983
law 8985
subst 8982 8983 20 8984 8986
subst 8981 1 8 8929 8987
subst 8730 21 0 8980 8988
mp 867 8976 8989
intro 8990
mp 870 1160 8991
intro 8992
mp 8848 8974 8993
intro 8994
dne 8995
mp 870 1160 8996
intro 8997
mp 8847 8946 8998
intro 8999
dne 9000
intro 9001
intro 9002
intro 9003
gen 9004
gen 9005
gen 9006
gen 9007
mp 877 8845 9008
intro 9009
spec 108 0 1160
mp 102 9011 1160
* 1 103
= 128 9013
* 122 103
= 9015 9013
imp 9016 8846
* 170 103
= 9018 129
= 170 8
imp 9019 9020
all 9021
spec 137 20 1160
spec 9022 1 9023
spec 9017 0 9024
mp 9014 9025 1160
intro 9026
* 122 9
= 9028 0
= 250 0
* 1 9
= 0 9031
spec 52 103 1160
refl 9013
law 9034
subst 9032 9013 1 9033 9035
subst 9030 1 9013 9036 1160
= 9028 8894
subst 8926 8 103 1160 8928
refl 128
law 9040
subst 9038 103 8 9039 9041
subst 9029 69 9013 9037 9042
mp 9014 9027 9043
mp 8849 1160 9044
intro 9045
gen 9046
mp 106 9012 9047
intro 9048
dne 9049
intro 9050
intro 9051
gen 9052
gen 9053
mp 865 9010 9054
intro 9055
+ 850 241
+ 851 241
= 9057 9058
+ 8771 0
+ 848 0
= 9060 9061
= 8771 848
imp 9062 9063
+ 8787 0
= 9065 11
= 8787 8
imp 9066 9067
all 9068
spec 43 850 1160
spec 9069 851 9070
spec 9064 241 9071
mp 9059 9072 1160
intro 9073
+ 8771 171
= 9075 0
+ 848 123
+ 8788 851
= 9078 0
+ 171 21
+ 233 241
= 9081 0
+ 20 8722
+ 8 9083
+ 848 171
= 0 9085
= 9085 0
+ 20 122
+ 8922 9088
+ 8723 8722
= 9090 0
+ 170 9088
+ 8 9092
+ 166 8722
+ 20 9094
= 9095 28
= 9094 0
+ 20 171
+ 122 233
= 9099 123
+ 0 166
= 850 9101
spec 18 170 1160
spec 9102 122 9103
refl 9098
law 9105
subst 9100 171 8722 9104 9106
+ 166 123
+ 122 850
= 9108 9109
+ 165 11
+ 8 8743
= 9111 9112
all 9113
spec 37 170 1160
spec 9114 20 9115
spec 9110 122 9116
subst 9097 9098 9083 9107 9117
refl 9093
law 9119
subst 9096 9092 9083 9118 9120
+ 8723 0
+ 20 850
= 9122 9123
+ 122 8
+ 9125 0
+ 122 11
= 9126 9127
all 9128
spec 26 8 1160
spec 9129 170 9130
spec 9124 9088 9131
subst 9091 9093 9084 9121 9132
+ 8922 241
+ 8723 171
= 9135 9122
+ 0 170
= 8727 9137
spec 18 122 1160
spec 9138 20 9139
refl 9134
law 9141
subst 9136 241 9088 9140 9142
+ 0 171
= 9085 9144
spec 9102 8 9103
refl 9058
law 9147
subst 9145 851 8922 9146 9148
subst 9087 9134 9089 9143 9149
subst 9087 9089 9084 9133 9150
subst 9086 9058 9084 9151 9148
+ 8722 840
+ 8761 9088
= 9154 0
+ 20 170
+ 8 9156
+ 122 9157
+ 122 166
+ 20 9159
+ 170 9160
= 9161 0
+ 122 9156
+ 8 9163
+ 170 9159
+ 20 9165
= 9166 28
+ 170 123
+ 122 8727
= 9168 9169
+ 166 11
+ 8 850
= 9171 9172
all 9173
spec 37 122 1160
spec 9174 20 9175
spec 9170 170 9176
refl 9164
law 9178
subst 9167 9163 9083 9177 9179
+ 170 28
+ 20 8727
= 9181 9182
spec 9174 8 9175
spec 9183 9156 9184
subst 9162 9164 9084 9180 9185
+ 170 840
+ 122 9187
+ 166 9088
+ 170 9189
= 9190 8727
= 9189 0
+ 170 20
+ 8 9193
+ 20 1236
= 9195 28
spec 9102 20 9103
refl 9194
law 9198
subst 9196 9193 9156 9197 9199
+ 166 28
= 9201 9123
spec 9114 8 9115
spec 9202 20 9203
subst 9192 9194 9157 9200 9204
refl 9188
law 9206
subst 9191 9187 9157 9205 9207
+ 8761 0
+ 170 850
= 9209 9210
+ 8781 0
= 9212 9171
all 9213
spec 26 122 1160
spec 9214 170 9215
spec 9211 840 9216
subst 9155 9188 9158 9208 9217
subst 9155 9158 9084 9186 9218
+ 8722 21
+ 8761 241
= 9221 9209
= 123 841
spec 18 20 1160
spec 9223 8 9224
refl 9220
law 9226
subst 9222 21 840 9225 9227
+ 0 241
= 9081 9229
refl 9080
law 9231
subst 9230 171 8722 9104 9232
subst 9082 9220 9153 9228 9233
subst 9082 9153 9084 9219 9234
subst 9082 9084 9058 9152 9235
+ 0 851
= 9237 9081
= 0 8788
refl 848
law 9240
subst 9239 848 171 1160 9241
+ 233 0
= 9243 9081
subst 9244 21 123 8968 9232
subst 9238 171 848 9242 9245
subst 9079 9080 9058 9236 9246
+ 0 9160
= 0 9078
+ 8723 841
+ 8762 8922
= 9251 0
+ 0 9159
+ 20 9253
+ 8 123
= 9127 9255
+ 170 11
+ 8 8727
= 9257 9258
all 9259
spec 37 20 1160
spec 9260 0 9261
spec 9256 9159 9262
+ 166 841
+ 20 9264
+ 165 8922
+ 122 9266
= 9267 123
= 9266 0
+ 0 1236
+ 165 170
+ 8 9271
= 9272 11
= 8743 8815
spec 18 166 1160
spec 9274 122 9275
refl 9270
law 9277
subst 9273 1236 9159 9276 9278
+ 229 11
+ 8 8770
= 9280 9281
all 9282
spec 37 166 1160
spec 9283 0 9284
spec 9113 122 9285
subst 9269 9270 9253 9279 9286
refl 9265
law 9288
subst 9268 9264 9253 9287 9289
+ 8762 0
+ 122 8743
= 9291 9292
+ 851 0
= 9294 9257
all 9295
spec 26 20 1160
spec 9296 166 9297
spec 9293 841 9298
subst 9252 9265 9254 9290 9299
subst 9252 9254 9248 9263 9300
+ 8723 123
+ 8762 851
= 9303 9291
spec 9138 0 9139
refl 9302
law 9306
subst 9304 123 841 9305 9307
= 9078 9237
spec 9274 20 9275
refl 9077
law 9311
subst 9309 848 8723 9310 9312
subst 9079 9302 9250 9308 9313
subst 9079 9250 9248 9301 9314
subst 9249 9077 9248 9315 9312
+ 9101 9088
+ 8818 8722
= 9318 0
+ 0 9189
+ 165 8722
+ 8 9321
= 9322 11
= 9321 0
+ 122 9271
= 9325 123
refl 9195
law 9327
subst 9326 1236 9159 9276 9328
+ 165 123
= 9330 9292
spec 9283 20 9284
spec 9331 122 9332
subst 9324 9195 9160 9329 9333
refl 9320
law 9335
subst 9323 9189 9160 9334 9336
+ 8818 0
= 9338 9112
spec 26 0 1160
spec 25 166 9340
spec 9339 9088 9341
subst 9319 9320 9248 9337 9342
+ 9101 241
+ 8818 171
= 9345 9338
refl 9344
law 9347
subst 9346 241 9088 9140 9348
= 9075 9144
spec 9274 0 9275
refl 9057
law 9352
subst 9350 850 9101 9351 9353
subst 9076 9344 9317 9349 9354
subst 9076 9317 9248 9343 9355
subst 9076 9248 9077 9316 9356
subst 9076 9077 9058 9247 9357
mp 9059 9074 9358
intro 9359
intro 9360
gen 9361
gen 9362
gen 9363
gen 9364
gen 9365
gen 9366
mp 860 9056 9367
intro 9368
= 9088 0
subst 8957 123 841 9305 8968
= 0 241
refl 21
law 9373
subst 9372 21 840 9225 9374
subst 9370 21 841 9371 9375
intro 9376
gen 9377
gen 9378
gen 9379
gen 9380
mp 847 9369 9381
intro 9382
mp 833 1160 1160
intro 9384
intro 9385
mp 835 1160 9386
intro 9387
dne 9388
mp 693 1160 1160
intro 9390
intro 9391
mp 832 9389 9392
intro 9393
dne 9394
intro 9395
mp 838 9383 9396
intro 9397
mp 379 1160 1160
intro 9399
intro 9400
mp 835 1160 9401
intro 9402
dne 9403
intro 9404
mp 837 9398 9405
intro 9406
imp 127 83
= 129 128
= 28 122
imp 9410 83
all 9411
imp 9412 83
= 123 170
imp 9414 83
all 9415
imp 9416 83
= 128 9015
= 20 122
imp 9418 9419
imp 9417 9420
= 8727 20
imp 9422 83
all 9423
imp 9424 83
= 9015 129
imp 9426 866
imp 9425 9427
all 9428
spec 134 8 1160
spec 9429 20 9430
spec 9421 0 9431
= 8727 8
imp 9433 83
all 9434
imp 9435 83
imp 9436 83
= 11 170
imp 9438 83
all 9439
imp 9440 83
imp 9437 9441
spec 116 20 1160
spec 9442 8 9443
mp 9408 9444 1160
mp 9413 9432 9445
= 0 9028
subst 9447 128 129 1160 9041
mp 9409 9446 9448
subst 8926 8 20 9449 8928
mp 40 1160 9450
intro 9451
= 8727 122
imp 9453 83
all 9454
imp 9455 83
= 9015 128
= 122 20
imp 9457 9458
imp 9456 9459
= 850 20
imp 9461 83
all 9462
imp 9463 83
imp 9464 9021
all 9465
spec 134 20 1160
spec 9466 8 9467
spec 9460 0 9468
mp 127 9469 1160
mp 130 9470 1160
mp 40 1160 9471
intro 9472
mp 9408 9452 9473
intro 9474
dne 9475
intro 9476
gen 9477
gen 9478
gen 9479
mp 138 9407 9480
intro 9481
* 0 9
= 9483 1
add0 122
law 9485
subst 8865 8866 122 9486 8869
subst 8859 1 0 8863 9487
subst 957 123 20 1160 9488
intro 9489
+ 64 0
= 9491 1
+ 8884 0
= 9493 1
imp 9494 101
spec 120 64 1160
spec 9495 0 9496
+ 8884 8
= 9498 0
* 8 92
= 0 9500
mulS 0 8
law 9502
refl 9483
law 9504
subst 9501 9483 9491 9503 9505
subst 9499 9483 1 1160 9506
mp 9492 9497 9507
mp 101 9490 9508
intro 9509
+ 9028 9483
+ 9028 1
= 9511 9512
+ 0 9500
= 9514 2
= 9500 1
imp 9515 9516
* 20 191
+ 0 9518
= 9519 16
= 9518 8
imp 9520 9521
all 9522
spec 49 9483 1160
spec 9523 1 9524
spec 9517 9028 9525
* 170 92
+ 9527 9500
= 9528 0
* 123 9
* 851 92
= 9531 0
* 20 9
* 122 92
= 9534 0
+ 9527 1
= 0 9536
add0 9028
law 9538
refl 9512
law 9540
subst 9537 9512 9028 9539 9541
= 0 9527
refl 9028
law 9544
subst 9543 9028 9533 1160 9545
subst 9535 9028 9512 9542 9546
* 0 92
= 9531 9548
refl 9530
law 9550
subst 9549 123 20 1160 9551
subst 9532 9533 9512 9547 9552
* 8 122
+ 9554 122
+ 64 9555
+ 0 9556
= 0 9531
+ 54 8
* 841 9559
+ 54 20
* 8922 9561
= 9562 0
+ 0 64
+ 9564 9555
+ 8 8884
+ 9566 0
+ 8 9493
= 9567 9568
spec 25 64 9340
spec 9569 9555 9570
* 0 9559
* 122 9559
+ 9572 9573
* 8 9561
* 170 9561
+ 9575 9576
= 9577 0
+ 9564 9573
+ 9566 9576
= 9580 9567
= 9576 0
+ 122 9554
spec 9138 9554 9139
* 122 54
* 122 8
+ 9585 9586
* 170 54
* 170 20
+ 9588 9589
= 9590 0
+ 122 9586
+ 170 9589
= 9593 8727
* 0 170
= 8469 9595
spec 66 122 1160
spec 9596 8 9597
refl 9592
law 9599
subst 9594 9586 9554 9598 9600
+ 0 9589
= 9590 9602
spec 56 122 1160
refl 9587
law 9605
subst 9603 9585 122 9604 9606
subst 9591 9592 9583 9601 9607
+ 54 0
* 170 9609
+ 9588 8469
= 9610 9611
* 166 11
* 166 8
* 166 0
+ 9614 9615
= 9613 9616
all 9617
spec 74 122 1160
spec 9618 54 9619
spec 9612 8 9620
subst 9582 9587 9583 9608 9621
subst 9582 9583 9555 9584 9622
refl 9579
law 9624
subst 9581 9573 9555 9623 9625
+ 0 9576
= 9577 9627
= 9575 0
+ 55 64
* 8 54
+ 9631 8884
+ 0 8884
= 9632 9633
spec 56 0 1160
refl 9630
law 9636
subst 9634 55 0 9635 9637
* 8 9609
+ 9631 59
= 9639 9640
spec 74 0 1160
spec 73 54 9642
spec 9641 8 9643
subst 9629 9630 9564 9638 9644
refl 9574
law 9646
subst 9628 9572 9564 9645 9647
subst 9578 9579 9565 9626 9648
* 8922 0
+ 59 8469
= 9650 9651
spec 80 0 1160
spec 79 122 9653
spec 9652 9559 9654
subst 9563 9574 9565 9649 9655
subst 9563 9565 9557 9571 9656
* 841 9
* 8922 92
= 9659 9650
= 92 0
+ 8 54
= 28 45
spec 18 8 1160
spec 9663 54 9664
+ 20 54
= 0 9666
= 9666 0
+ 8 1
s 9669
s 8983
= 9671 103
add0 8
law 9673
refl 9670
law 9675
subst 9672 9669 8 9674 9676
addS 8 1
law 9678
subst 9668 9670 9 9677 9679
refl 9662
law 9681
subst 9667 9662 9 9680 9682
subst 9661 9662 9559 9665 9683
refl 9658
law 9685
subst 9660 9 9559 9684 9686
subst 9549 123 841 9305 9551
subst 9532 9658 9560 9687 9688
subst 9532 9560 9557 9657 9689
subst 9558 9530 9557 9690 9551
+ 9555 9564
* 20 170
+ 9693 170
+ 9694 9566
= 9695 0
+ 64 122
+ 0 9697
+ 9554 9698
+ 8884 170
+ 8 9700
+ 9693 9701
= 9702 0
+ 9554 9697
+ 0 9704
+ 9693 9700
+ 8 9706
= 9707 11
+ 9693 9493
+ 9693 0
+ 8884 9710
= 9709 9711
* 122 166
+ 9713 11
+ 9713 0
+ 8 9715
= 9714 9716
all 9717
spec 37 9554 1160
spec 9718 64 9719
spec 9712 122 9720
refl 9705
law 9722
subst 9708 9704 9556 9721 9723
+ 9693 11
+ 8 9710
= 9725 9726
spec 9718 0 9719
spec 9727 9697 9728
subst 9703 9705 9557 9724 9729
+ 122 9564
+ 9554 9731
+ 170 9566
+ 9693 9733
= 9734 9710
= 9733 0
+ 122 64
+ 0 9737
+ 170 8884
+ 8 9739
= 9740 11
spec 9138 64 9139
refl 9738
law 9743
subst 9741 9737 9697 9742 9744
spec 9174 0 9175
spec 9259 64 9746
subst 9736 9738 9698 9745 9747
refl 9732
law 9749
subst 9735 9731 9698 9748 9750
+ 9694 0
+ 9693 8727
= 9752 9753
+ 9713 8
+ 9755 0
= 9756 9714
all 9757
spec 26 9554 1160
spec 9758 122 9759
spec 9754 9564 9760
subst 9696 9732 9699 9751 9761
subst 9696 9699 9557 9730 9762
+ 9555 9483
+ 9694 9500
= 9765 9752
= 9500 0
= 9500 59
subst 9768 9 9559 9684 9505
subst 9767 9572 9564 9645 9769
refl 9764
law 9771
subst 9766 9483 9564 9770 9772
= 9528 9514
= 9527 0
= 9527 8469
subst 9776 9 9559 9684 9545
subst 9775 9573 9555 9623 9777
refl 9511
law 9779
subst 9774 9028 9555 9778 9780
subst 9529 9764 9692 9773 9781
subst 9529 9692 9557 9763 9782
subst 9529 9557 9530 9691 9783
subst 9529 9530 9512 9553 9784
mp 9513 9526 9785
mp 9484 9510 9786
mp 9458 1160 9787
intro 9788
gen 9789
mp 126 1160 9790
intro 9791
dne 9792
intro 9793
intro 9794
gen 9795
gen 9796
gen 9797
mp 135 9482 9798
intro 9799
+ 8 103
= 9801 1
= 103 1
imp 9802 9803
imp 119 9804
all 9805
= 2 1
= 1 1
imp 9807 9808
ind 119
intro 1170
mp 9809 9810 9811
= 12 1
nz 11
law 9814
s 21
= 9816 0
+ 20 9
= 0 9818
addS 8 0
law 9820
refl 9801
law 9822
subst 9819 9801 12 9821 9823
subst 9817 9801 1 1160 9824
mp 9813 9815 9825
intro 9826
dne 9827
intro 9828
intro 9829
gen 9830
mp 9806 9812 9831
gen 9832
mp 121 9800 9833
intro 9834
= 93 8
imp 9836 83
all 9837
imp 9838 83
imp 9839 83
= 11 92
imp 9841 83
all 9842
imp 9843 83
imp 9840 9844
all 9845
imp 116 9846
all 9847
imp 86 83
imp 118 83
all 9850
imp 9851 83
imp 9849 9852
all 9853
ind 116
spec 86 0 1160
mp 86 1160 9856
intro 9857
dne 9858
intro 9859
gen 9860
mp 9854 9855 9861
= 28 191
imp 9863 83
all 9864
imp 9865 83
s 170
= 11 9867
imp 9868 83
all 9869
imp 9870 83
= 11 122
imp 9872 83
all 9873
imp 9874 83
spec 99 0 1160
spec 98 20 9876
= 123 8
imp 9878 83
all 9879
imp 9880 83
imp 9881 83
spec 9442 0 1160
= 192 20
imp 9884 83
all 9885
imp 9886 83
+ 9867 0
= 9888 8
imp 9889 83
all 9890
imp 9891 83
= 9888 9
imp 9893 83
all 9894
imp 9895 83
imp 9436 9896
spec 99 20 1160
spec 9897 0 9898
mp 9881 9899 1160
subst 9892 103 8 9039 9900
mp 9887 1160 9901
intro 9902
mp 9882 9883 9903
mp 9875 9877 9904
subst 9871 103 8 9039 9905
mp 9866 1160 9906
intro 9907
gen 9908
mp 106 9012 9909
intro 9910
dne 9911
mp 9844 1160 9912
intro 9913
= 11 191
imp 9915 83
all 9916
imp 9917 83
spec 86 9 1160
subst 9918 1 0 8863 9919
mp 9844 1160 9920
intro 9921
mp 102 9914 9922
intro 9923
dne 9924
intro 9925
gen 9926
intro 9927
gen 9928
mp 9848 9862 9929
mp 117 9835 9930
intro 9931
imp 9803 83
= 9 103
imp 9934 83
all 9935
imp 9936 83
imp 9933 9937
imp 108 9938
all 9939
imp 9808 83
= 1 103
imp 9942 83
all 9943
imp 9944 83
imp 9941 9945
ind 108
mp 9808 1160 1170
intro 9948
dne 9949
intro 9950
mp 9946 9947 9951
= 103 103
spec 9935 0 1160
refl 103
law 9955
mp 9953 9954 9956
intro 9957
intro 9958
intro 9959
gen 9960
mp 9940 9952 9961
mp 109 9932 9962
intro 9963
= 192 92
imp 9965 83
all 9966
imp 9967 83
spec 9966 0 1160
+ 191 8
= 9970 103
= 0 9125
refl 28
law 9973
subst 9972 28 8 1160 9974
subst 8926 8 28 9975 8928
= 9970 0
+ 54 45
s 28
s 9125
= 0 9980
= 9980 0
+ 45 54
+ 8 122
+ 9984 54
= 9985 0
+ 0 9561
+ 8 9609
+ 54 11
= 9988 9989
spec 37 0 1160
spec 36 54 9991
spec 9990 20 9992
+ 0 9666
+ 122 54
+ 8 9995
= 9996 11
spec 9223 54 9224
refl 9994
law 9999
subst 9997 9666 9561 9998 10000
+ 9984 0
= 10002 9255
spec 25 20 9340
spec 10003 54 10004
subst 9986 9994 9987 10001 10005
subst 9986 9987 9978 9993 10006
s 45
= 0 9985
+ 45 1
s 10010
+ 9984 1
s 10012
= 10013 103
add0 45
law 10015
refl 10011
law 10017
subst 10014 10010 45 10016 10018
addS 45 1
law 10020
subst 9986 10011 10008 10019 10021
refl 9983
law 10023
subst 10009 9983 10008 10022 10024
= 9980 103
spec 9223 0 9224
refl 9979
law 10028
subst 10026 28 45 10027 10029
subst 9982 10008 9983 10025 10030
subst 9982 9983 9978 10007 10031
subst 9981 9979 9978 10032 10029
+ 9561 0
+ 54 122
+ 10035 8
= 10036 0
+ 54 28
+ 54 9125
= 10039 9609
refl 10038
law 10041
subst 10040 28 45 10027 10042
+ 10035 0
+ 54 123
= 10044 10045
+ 9559 0
= 10047 9989
all 10048
spec 26 54 1160
spec 10049 20 10050
spec 10046 0 10051
subst 10037 10038 9978 10043 10052
= 9970 16
= 191 0
= 0 9995
= 9995 0
s 8866
= 10058 103
add0 20
law 10060
refl 9671
law 10062
subst 10059 8983 20 10061 10063
addS 20 1
law 10065
subst 10057 9671 92 10064 10066
refl 9666
law 10068
subst 10056 9666 92 10067 10069
subst 10055 9666 9561 9998 10070
refl 93
law 10072
subst 10054 92 9561 10071 10073
subst 9977 10034 9978 10053 10074
subst 9977 9978 9979 10033 10075
subst 9971 28 8 9976 10076
mp 94 9969 10077
intro 10078
mp 9968 1160 10079
intro 10080
gen 10081
mp 90 1160 10082
intro 10083
dne 10084
intro 10085
gen 10086
gen 10087
mp 100 9964 10088
intro 10089
spec 84 0 1160
mp 6 10091 8978
intro 10092
gen 10093
mp 87 10090 10094
intro 10095
* 241 8
= 10097 0
* 0 21
* 8 241
= 10100 0
* 0 20
+ 10102 64
+ 9554 8884
= 10104 0
+ 70 64
+ 9586 8884
+ 9586 0
= 10107 10108
refl 10106
law 10110
subst 10109 64 59 8887 10111
= 10104 9633
spec 65 20 8886
refl 10103
law 10115
subst 10113 10102 70 10114 10116
subst 10105 10106 77 10112 10117
* 8 123
+ 9554 59
= 10119 10120
spec 73 20 9642
spec 10121 8 10122
subst 10101 10103 77 10118 10123
* 241 0
* 0 241
= 10125 10126
spec 66 21 1160
spec 10127 0 10128
subst 10098 10099 77 10124 10129
gen 10130
gen 10131
gen 10132
mp 81 10096 10133
intro 10134
* 20 9801
+ 69 128
= 10136 10137
imp 72 10138
all 10139
* 8 2
* 8 1
+ 59 10142
= 10141 10143
ind 72
* 20 9669
= 10146 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 10150 10151
* 20 1
= 0 10153
mul0 8
law 10155
refl 10142
law 10157
subst 10154 10142 1 10156 10158
refl 10149
law 10160
subst 10152 1 10142 10159 10161
= 0 10150
add0 59
law 10164
subst 10163 10149 59 10165 10161
subst 10148 10149 10143 10162 10166
= 10146 70
add0 0
law 10169
refl 10141
law 10171
subst 10168 2 0 10170 10172
subst 10147 59 10143 10167 10173
mp 10144 10145 10174
* 122 9818
= 10176 0
* 20 12
* 122 9816
= 10179 0
+ 68 20
* 122 21
+ 10182 122
= 10183 0
+ 71 20
+ 250 9586
+ 10186 122
= 10187 0
+ 70 20
+ 69 10189
+ 9586 122
+ 250 10191
+ 250 0
= 10192 10193
mulS 20 0
law 10195
subst 9447 128 10189 10196 9041
refl 10190
law 10198
subst 10194 10189 128 10197 10199
+ 10186 0
+ 250 10108
= 10201 10202
+ 8725 8
+ 10204 0
+ 8725 11
= 10205 10206
all 10207
spec 26 69 1160
spec 10208 70 10209
spec 10203 20 10210
subst 10188 10190 10137 10200 10211
= 10183 841
refl 10181
law 10214
subst 10213 68 71 1160 10215
subst 10184 10185 10137 10212 10216
mulS 20 11
law 10218
subst 10180 10181 10137 10217 10219
= 10176 8894
refl 10136
law 10222
subst 10221 9801 12 9821 10223
subst 10177 10178 10137 10220 10224
intro 10225
gen 10226
mp 10140 10175 10227
gen 10228
gen 10229
mp 75 10135 10230
intro 10231
* 103 8
= 129 10233
imp 65 10234
all 10235
* 0 1
= 10237 51
ind 65
= 10142 0
* 1 8
= 0 10241
spec 52 0 1160
refl 51
law 10244
subst 10242 51 1 10243 10245
mul0 0
law 10247
subst 10240 1 51 10246 10248
mp 10238 10239 10249
= 9533 0
+ 59 8
+ 69 20
= 10253 0
+ 64 8
* 9 20
= 0 10256
spec 62 0 1160
spec 61 8 10258
refl 10233
law 10260
subst 10257 10233 10255 10259 10261
= 10253 45
refl 10252
law 10264
subst 10263 59 64 1160 10265
subst 10254 10255 10233 10262 10266
mulS 8 0
law 10268
subst 10251 10252 10233 10267 10269
intro 10270
gen 10271
mp 10236 10250 10272
gen 10273
mp 67 10232 10274
intro 10275
* 9 103
+ 129 103
= 10277 10278
imp 61 10279
all 10280
* 103 1
+ 10237 1
= 10282 10283
ind 61
* 9 1
= 10286 0
+ 10142 1
= 0 10288
add0 10237
law 10290
refl 10283
law 10292
subst 10289 10283 10237 10291 10293
= 0 10142
refl 10237
law 10296
subst 10295 10237 1 10248 10297
subst 359 10237 10283 10294 10298
mul0 103
law 10300
subst 10287 1 10283 10299 10301
mp 10284 10285 10302
* 92 9
= 10304 0
+ 58 9
* 92 8
+ 10307 92
= 10308 0
+ 60 9
+ 69 8
+ 10311 92
= 10312 0
+ 60 8
s 10314
+ 10311 20
s 10316
= 10317 0
+ 10252 0
s 10319
+ 10253 8
s 10321
= 10322 0
+ 10252 103
+ 10253 9
+ 0 9
= 10325 10326
= 0 9533
refl 129
law 10329
subst 10328 129 10252 10269 10330
refl 10324
law 10332
subst 10327 10252 129 10331 10333
= 0 10325
addS 10252 0
law 10336
subst 10335 10324 10320 10337 10333
subst 10323 10324 10278 10334 10338
= 10317 103
+ 10311 0
+ 10151 8
= 10341 10342
+ 250 8
+ 10344 0
+ 10193 8
= 10345 10346
all 10347
spec 32 59 1160
spec 10348 0 10349
spec 10343 8 10350
refl 10315
law 10352
subst 10340 10314 10319 10351 10353
subst 10318 10320 10278 10339 10354
addS 60 8
law 10356
subst 10313 10315 10278 10355 10357
+ 0 92
= 10308 10359
refl 10306
law 10361
subst 10360 58 60 1160 10362
subst 10309 10310 10278 10358 10363
mulS 9 0
law 10365
subst 10305 10306 10278 10364 10366
intro 10367
gen 10368
mp 10281 10303 10369
gen 10370
mp 63 10276 10371
intro 10372
= 9631 0
+ 10237 0
+ 10142 8
= 10376 0
= 10376 16
refl 10375
law 10379
subst 10378 10237 1 10248 10380
subst 10377 5 0 8978 10381
mulS 0 1
law 10383
subst 10374 10375 0 10382 10384
gen 10385
mp 57 10373 10386
intro 10387
= 9013 1
imp 52 10389
all 10390
* 1 1
= 10392 1
ind 52
mul0 1
law 10395
mp 10393 10394 10396
= 9031 0
+ 51 1
+ 10241 1
= 10400 0
add0 51
law 10402
subst 10401 51 1 1160 10403
mulS 1 0
law 10405
subst 10398 10399 1 10404 10406
intro 10407
gen 10408
mp 10391 10397 10409
mp 53 10388 10410
intro 10411
= 123 28
imp 10413 9458
= 8727 11
imp 10415 9020
all 10416
spec 43 20 1160
spec 10417 8 10418
spec 10414 0 10419
= 9125 0
= 9984 0
spec 17 8 8934
subst 10422 16 11 10423 1160
subst 10421 45 11 10424 10027
mp 39 10420 10425
intro 10426
gen 10427
gen 10428
gen 10429
mp 50 10412 10430
intro 10431
+ 20 103
= 10433 9801
imp 10434 40
imp 41 10435
all 10436
= 9669 2
= 8 0
imp 10438 10439
ind 41
= 8983 0
subst 10442 2 0 10170 1160
= 0 8983
refl 9669
law 10445
subst 10444 9669 8 9674 10446
subst 867 9669 0 10443 10447
intro 10448
mp 10440 10441 10449
= 9979 12
inj 28 11
law 10452
+ 122 9
= 10454 0
subst 10455 9801 12 9821 1160
= 0 10454
addS 20 0
law 10458
refl 10433
law 10460
subst 10457 10433 9979 10459 10461
subst 9982 10433 12 10456 10462
mp 10451 10453 10463
mp 39 1160 10464
intro 10465
intro 10466
gen 10467
mp 10437 10450 10468
gen 10469
gen 10470
mp 44 10432 10471
intro 10472
+ 122 21
= 10474 0
+ 241 8
= 10476 0
+ 840 0
+ 9088 0
+ 20 123
= 10479 10480
spec 9129 20 9130
spec 10481 0 10482
= 10476 16
refl 22
law 10485
subst 10484 21 840 9225 10486
subst 10477 10478 34 10483 10487
= 0 10476
+ 241 0
+ 122 28
= 10490 10491
spec 9296 8 9297
spec 10492 0 10493
subst 10489 22 23 10494 10486
subst 10475 22 34 10488 10495
gen 10496
gen 10497
gen 10498
mp 38 10473 10499
intro 10500
+ 20 16
+ 9125 20
= 0 10503
spec 9296 0 9297
spec 9128 8 10505
refl 29
law 10507
subst 10504 29 10502 10506 10508
= 10474 123
spec 9663 0 9664
refl 23
law 10512
subst 10510 11 16 10511 10513
subst 10475 10502 29 10509 10514
subst 10477 23 29 10515 10494
gen 10516
gen 10517
gen 10518
mp 33 10501 10519
intro 10520
+ 21 103
+ 20 9801
= 10522 10523
imp 24 10524
all 10525
+ 11 1
+ 8 2
= 10527 10528
ind 24
+ 21 1
= 10531 0
= 21 28
= 0 9669
refl 2
law 10535
subst 10534 2 0 10170 10536
refl 11
law 10538
subst 10533 0 2 10537 10539
add0 11
law 10541
subst 10532 11 10528 10540 10542
mp 10529 10530 10543
+ 241 9
= 10545 0
s 22
s 10476
= 10548 0
s 23
s 10474
= 10551 0
+ 20 12
+ 122 9816
= 10554 123
refl 10553
law 10556
subst 10555 12 9801 9824 10557
= 0 10554
addS 20 11
law 10560
subst 10559 10553 10550 10561 10557
subst 10552 10553 10523 10558 10562
= 10548 103
refl 10547
law 10565
subst 10564 22 23 1160 10566
subst 10549 10550 10523 10563 10567
addS 21 0
law 10569
subst 10546 10547 10523 10568 10570
intro 10571
gen 10572
mp 10526 10544 10573
gen 10574
gen 10575
mp 27 10521 10576
intro 10577
+ 103 8
= 9801 10579
imp 17 10580
all 10581
= 2 5
ind 17
= 9669 0
+ 1 8
= 0 10586
refl 5
law 10588
subst 10587 5 0 8978 10589
subst 10585 0 5 10590 10170
mp 10583 10584 10591
= 9818 0
s 16
+ 9 20
= 0 10595
spec 14 0 1160
spec 13 8 10597
refl 10579
law 10599
subst 10596 10579 10594 10598 10600
= 9816 103
refl 12
law 10603
subst 10602 11 16 1160 10604
subst 9817 10594 10579 10601 10605
subst 10593 12 10579 10606 9821
intro 10607
gen 10608
mp 10582 10592 10609
gen 10610
mp 19 10578 10611
intro 10612
+ 9 103
s 9801
= 10614 10615
imp 13 10616
all 10617
+ 103 1
s 2
= 10619 10620
ind 13
+ 9 1
= 10623 0
subst 9934 0 2 10537 9956
add0 103
law 10626
subst 10624 103 10620 10625 10627
mp 10621 10622 10628
+ 92 9
= 10630 0
s 10
+ 92 8
s 10633
= 10634 0
s 12
s 9816
= 10637 103
refl 10636
law 10639
subst 10638 12 9801 9824 10640
= 10634 103
refl 10632
law 10643
subst 10642 10 12 1160 10644
subst 10635 10636 10615 10641 10645
addS 9 0
law 10647
subst 10631 10632 10615 10646 10648
intro 10649
gen 10650
mp 10618 10629 10651
gen 10652
mp 15 10613 10653
intro 10654
+ 1 103
= 10656 103
imp 6 10657
all 10658
= 142 1
ind 6
add0 1
law 10662
mp 10660 10661 10663
+ 1 9
= 10665 0
s 5
s 10586
= 10668 103
refl 10667
law 10670
subst 10669 5 0 1160 10671
addS 1 0
law 10673
subst 10666 10667 103 10672 10674
intro 10675
gen 10676
mp 10659 10664 10677
mp 7 10655 10678
intro 10679
gen 10170
mp 4 10680 10681"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = 0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, ((((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) → ((((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) → (((((n19 * n20) = 0) → ((((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) → (((((n21 * n22) = 0) → ((((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((Nat.succ 0) = n6) → ((((0 = n7) → ((((0 = n8) → ((0 = n9) → False)) → False) → False)) → False) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ n6)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 * n8) = 0) → ((((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) → (((((n9 * n10) = 0) → ((((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → False)) → False) → False)) → False) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 = n11) → ((((n8 = n12) → ((((n9 = n13) → ((n10 = n14) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n12 : Nat, (((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = 0)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) ∧ ((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) ∧ (((n19 * n20) = 0) ∧ ((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) ∧ (((n21 * n22) = 0) ∧ (((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21))))))))))))))))))))))))) → (((Nat.succ 0) = n6) ∧ ((0 = n7) ∧ ((0 = n8) ∧ (0 = n9))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ n6))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) ∧ (((n7 * n8) = 0) ∧ ((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) ∧ (((n9 * n10) = 0) ∧ (((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)))))))))))))))))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((n7 = n11) ∧ ((n8 = n12) ∧ ((n9 = n13) ∧ (n10 = n14)))))))))))))))))))))) :=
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
