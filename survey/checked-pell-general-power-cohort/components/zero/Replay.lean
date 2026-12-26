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
all 252"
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
= 5 1
= 25 5
imp 106 89
all 107
imp 108 89
imp 105 109
all 110
all 111
v n3
+ 113 1
= 114 17
imp 115 89
all 116
imp 117 89
= 114 5
imp 119 89
all 120
imp 121 89
imp 109 122
imp 118 123
all 124
all 125
all 126
v n4
+ 128 1
= 129 113
imp 130 89
all 131
imp 132 89
+ 128 17
+ 134 1
+ 113 5
= 135 136
imp 137 89
all 138
imp 139 89
imp 109 140
imp 133 141
all 142
all 143
all 144
all 145
* 128 17
+ 147 1
* 113 5
= 148 149
imp 150 89
all 151
imp 152 89
imp 109 153
imp 133 154
all 155
all 156
all 157
all 158
s 17
+ 160 1
= 161 6
imp 162 89
all 163
imp 164 89
imp 109 165
all 166
all 167
= 7 5
imp 169 89
all 170
imp 171 89
imp 172 89
all 173
= 161 5
imp 175 89
all 176
imp 177 89
imp 105 89
imp 178 179
all 180
all 181
= 1 0
imp 183 89
s 1
= 5 185
imp 186 89
all 187
imp 188 89
imp 184 189
all 190
imp 109 89
= 8 17
imp 193 89
all 194
imp 195 89
imp 192 196
all 197
all 198
imp 179 178
imp 109 200
all 201
all 202
imp 196 105
imp 109 204
all 205
all 206
+ 128 113
s 208
+ 209 1
= 210 18
imp 211 89
all 212
imp 213 89
* 208 208
+ 215 128
s 216
+ 217 1
* 18 18
+ 219 17
= 218 220
imp 221 89
all 222
imp 223 89
imp 214 224
all 225
all 226
all 227
all 228
+ 113 17
* 230 230
+ 231 113
* 8 8
+ 233 5
= 232 234
= 230 8
imp 235 236
all 237
all 238
all 239
all 240
= 113 5
= 17 1
imp 243 89
imp 242 244
imp 245 89
imp 235 246
all 247
all 248
all 249
all 250
= 7 17
imp 252 89
all 253
imp 254 89
imp 192 255
all 256
all 257
s 128
+ 259 1
v n5
s 261
= 260 262
imp 263 89
all 264
imp 265 89
* 259 5
+ 267 113
= 268 261
* 259 1
+ 270 17
= 271 261
imp 272 196
imp 269 273
imp 266 274
all 275
all 276
all 277
all 278
all 279
all 280
s 113
= 161 282
imp 283 89
all 284
imp 285 89
* 282 1
+ 287 17
= 288 128
imp 289 89
all 290
imp 291 89
imp 292 89
imp 286 293
imp 294 89
= 7 282
imp 296 89
all 297
imp 298 89
+ 287 5
= 300 128
imp 301 89
all 302
imp 303 89
imp 304 89
imp 299 305
imp 306 89
imp 307 105
imp 295 308
all 309
all 310
all 311
all 312
* 160 113
s 314
= 7 315
imp 316 89
all 317
imp 318 89
* 1 315
+ 320 5
= 128 321
imp 322 89
all 323
imp 324 89
imp 325 89
imp 319 326
imp 327 89
* 315 1
+ 329 5
= 330 128
imp 331 89
all 332
imp 333 89
imp 334 89
imp 319 335
imp 336 89
imp 328 337
all 338
all 339
all 340
all 341
* 282 128
s 343
= 161 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 17
= 261 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 7 344
imp 358 89
all 359
imp 360 89
+ 349 5
= 261 362
imp 363 89
all 364
imp 365 89
imp 366 89
imp 361 367
imp 368 89
imp 369 105
imp 357 370
all 371
all 372
all 373
all 374
all 375
* 51 5
s 377
= 260 378
imp 379 89
all 380
imp 381 89
* 1 378
+ 383 128
= 17 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 382 389
imp 390 89
+ 282 1
= 392 378
imp 393 89
all 394
imp 395 89
+ 383 113
= 17 397
imp 398 89
all 399
imp 400 89
imp 401 89
imp 396 402
imp 403 89
= 392 0
imp 405 89
all 406
imp 407 89
s 282
* 409 128
s 410
= 7 411
imp 412 89
all 413
imp 414 89
* 1 411
+ 416 5
= 261 417
imp 418 89
all 419
imp 420 89
imp 421 89
imp 415 422
imp 423 89
v n9
v n7
v n6
+ 426 427
* 428 428
+ 429 426
+ 261 128
* 431 431
+ 432 261
+ 430 433
* 434 434
+ 435 430
= 425 436
v n8
+ 232 234
* 439 439
+ 440 232
= 438 441
* 113 17
= 443 0
v n18
* 426 445
v n17
* 427 447
+ 446 448
v n20
v n16
* 261 451
v n15
* 128 453
+ 452 454
* 450 455
v n19
* 128 451
* 261 453
+ 458 459
* 457 460
+ 456 461
+ 449 462
+ 463 17
* 427 445
* 426 447
+ 465 466
* 457 455
* 450 460
+ 468 469
+ 467 470
+ 471 113
= 464 472
= 59 0
* 426 451
* 427 453
+ 475 476
* 261 445
* 128 447
+ 478 479
+ 477 480
+ 481 1
* 427 451
* 426 453
+ 483 484
* 128 445
* 261 447
+ 486 487
+ 485 488
+ 489 5
= 482 490
imp 491 89
imp 474 492
imp 493 89
imp 494 89
imp 473 495
imp 496 89
imp 497 89
imp 444 498
imp 499 89
imp 500 89
imp 442 501
imp 502 89
imp 503 89
imp 437 504
imp 505 89
imp 506 89
all 507
imp 508 89
imp 509 89
all 510
imp 511 89
imp 512 89
all 513
imp 514 89
imp 515 89
all 516
imp 517 89
imp 518 89
all 519
imp 520 89
imp 521 89
all 522
imp 523 89
imp 524 89
all 525
imp 526 89
imp 527 89
all 528
imp 529 89
imp 424 530
imp 357 531
imp 408 532
all 533
all 534
all 535
imp 536 89
imp 404 537
imp 538 89
imp 539 89
imp 391 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 545 89
all 546
imp 547 89
imp 548 105
all 549
all 550
all 551
all 552
all 553
all 554
all 555
all 556
= 0 17
= 0 5
= 0 1
imp 560 89
imp 559 561
imp 562 89
imp 563 89
imp 558 564
imp 565 89
= 51 113
hyp
imp 558 89
imp 567 569
+ 51 0
* 571 571
+ 572 51
= 573 232
* 129 129
+ 575 128
= 573 576
= 51 128
imp 578 561
imp 579 89
imp 577 580
= 573 234
= 51 5
imp 583 561
imp 584 89
imp 582 585
all 586
+ 51 17
* 588 588
+ 589 51
= 590 234
imp 583 244
imp 592 89
imp 591 593
all 594
all 595
spec 250 51 568
spec 596 0 597
spec 587 113 598
spec 581 17 599
+ 0 0
* 601 601
+ 602 0
= 603 234
imp 604 89
imp 574 605
+ 573 603
* 607 607
+ 608 573
= 609 441
+ 216 1
* 611 611
+ 612 216
= 609 613
= 573 216
= 603 1
imp 616 89
imp 615 617
imp 618 89
imp 614 619
= 609 234
= 573 5
imp 622 617
imp 623 89
imp 621 624
all 625
+ 573 17
* 627 627
+ 628 573
= 629 234
imp 622 244
imp 631 89
imp 630 632
all 633
all 634
spec 250 573 568
spec 635 603 636
spec 626 232 637
spec 620 234 638
s 609
+ 640 1
= 641 378
imp 642 89
all 643
imp 644 89
+ 383 609
= 17 646
imp 647 89
all 648
imp 649 89
imp 650 89
imp 645 651
imp 652 89
+ 427 261
* 654 654
+ 655 427
+ 656 216
* 657 657
+ 658 656
s 659
+ 660 1
= 661 378
imp 662 89
all 663
imp 664 89
+ 383 659
= 17 666
imp 667 89
all 668
imp 669 89
imp 670 89
imp 665 671
imp 672 89
* 426 450
* 427 457
+ 674 675
v n22
* 677 480
v n21
* 679 488
+ 678 680
+ 676 681
+ 682 17
* 427 450
* 426 457
+ 684 685
* 679 480
* 677 488
+ 687 688
+ 686 689
+ 690 113
= 683 691
* 261 450
* 128 457
+ 693 694
+ 449 695
+ 696 1
* 128 450
* 261 457
+ 698 699
+ 467 700
+ 701 5
= 697 702
imp 703 89
imp 474 704
imp 705 89
imp 706 89
imp 692 707
imp 708 89
imp 709 89
imp 444 710
imp 711 89
imp 712 89
imp 442 713
imp 714 89
imp 715 89
imp 437 716
imp 717 89
imp 718 89
all 719
imp 720 89
imp 721 89
all 722
imp 723 89
imp 724 89
all 725
imp 726 89
imp 727 89
all 728
imp 729 89
imp 730 89
all 731
imp 732 89
imp 733 89
all 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
imp 424 742
imp 357 743
imp 408 744
all 745
all 746
all 747
imp 748 89
imp 673 749
imp 750 89
imp 751 89
imp 653 752
imp 753 89
imp 754 89
all 755
imp 756 89
imp 757 89
all 758
imp 759 89
* 426 679
+ 761 684
v n23
+ 699 486
* 763 764
+ 694 478
* 677 766
+ 765 767
+ 762 768
+ 769 17
* 427 679
+ 771 674
* 677 764
* 763 766
+ 773 774
+ 772 775
+ 776 113
= 770 777
+ 685 465
* 261 679
+ 780 698
+ 779 781
+ 782 1
+ 675 446
* 128 679
+ 785 693
+ 784 786
+ 787 5
= 783 788
imp 789 89
imp 474 790
imp 791 89
imp 792 89
imp 778 793
imp 794 89
imp 795 89
imp 444 796
imp 797 89
imp 798 89
imp 442 799
imp 800 89
imp 801 89
imp 437 802
imp 803 89
imp 804 89
all 805
imp 806 89
imp 807 89
all 808
imp 809 89
imp 810 89
all 811
imp 812 89
imp 813 89
all 814
imp 815 89
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
imp 821 89
imp 822 89
all 823
imp 824 89
imp 825 89
all 826
imp 827 89
imp 424 828
imp 357 829
imp 408 830
all 831
all 832
all 833
imp 834 89
imp 404 835
imp 836 89
imp 837 89
imp 653 838
imp 839 89
imp 840 89
all 841
imp 842 89
imp 843 89
all 844
imp 845 89
= 609 1
imp 846 847
* 426 677
+ 849 771
v n24
* 851 695
* 763 700
+ 852 853
+ 850 854
+ 855 17
* 427 677
+ 857 761
* 763 695
* 851 700
+ 859 860
+ 858 861
+ 862 113
= 856 863
* 261 677
+ 865 785
+ 676 866
+ 867 1
* 128 677
+ 869 780
+ 686 870
+ 871 5
= 868 872
imp 873 89
imp 474 874
imp 875 89
imp 876 89
imp 864 877
imp 878 89
imp 879 89
imp 444 880
imp 881 89
imp 882 89
imp 442 883
imp 884 89
imp 885 89
imp 437 886
imp 887 89
imp 888 89
all 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 897 89
all 898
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
imp 424 912
imp 357 913
imp 408 914
all 915
all 916
all 917
imp 918 89
imp 404 919
imp 920 89
imp 921 89
imp 391 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
imp 930 105
all 931
* 426 763
+ 933 857
v n25
+ 780 454
* 935 936
+ 785 459
* 851 938
+ 937 939
+ 934 940
+ 941 17
* 427 763
+ 943 849
* 851 936
* 935 938
+ 945 946
+ 944 947
+ 948 113
= 942 949
+ 761 476
* 261 763
+ 952 869
+ 951 953
+ 954 1
+ 771 484
* 128 763
+ 957 865
+ 956 958
+ 959 5
= 955 960
imp 961 89
imp 474 962
imp 963 89
imp 964 89
imp 950 965
imp 966 89
imp 967 89
imp 444 968
imp 969 89
imp 970 89
imp 442 971
imp 972 89
imp 973 89
imp 437 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
imp 988 89
all 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 997 89
all 998
imp 999 89
imp 424 1000
imp 357 1001
imp 408 1002
all 1003
all 1004
all 1005
imp 1006 89
imp 404 1007
imp 1008 89
imp 1009 89
imp 391 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
imp 1018 105
all 1019
all 1020
* 426 851
+ 1022 943
v n26
* 1024 455
* 935 460
+ 1025 1026
+ 1023 1027
+ 1028 17
* 427 851
+ 1030 933
* 935 455
* 1024 460
+ 1032 1033
+ 1031 1034
+ 1035 113
= 1029 1036
* 261 851
+ 1038 957
+ 477 1039
+ 1040 1
* 128 851
+ 1042 952
+ 485 1043
+ 1044 5
= 1041 1045
imp 1046 89
imp 474 1047
imp 1048 89
imp 1049 89
imp 1037 1050
imp 1051 89
imp 1052 89
imp 444 1053
imp 1054 89
imp 1055 89
imp 442 1056
imp 1057 89
imp 1058 89
imp 437 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
imp 424 1085
imp 357 1086
imp 408 1087
all 1088
all 1089
all 1090
imp 1091 89
imp 404 1092
imp 1093 89
imp 1094 89
imp 391 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1103 105
all 1104
all 1105
all 1106
* 426 935
+ 1108 448
v n27
* 1110 455
+ 1111 1033
+ 1109 1112
+ 1113 17
* 427 935
+ 1115 466
* 1110 460
+ 1025 1117
+ 1116 1118
+ 1119 113
= 1114 1120
* 261 935
+ 1122 479
+ 477 1123
+ 1124 1
* 128 935
+ 1126 487
+ 485 1127
+ 1128 5
= 1125 1129
imp 1130 89
imp 474 1131
imp 1132 89
imp 1133 89
imp 1121 1134
imp 1135 89
imp 1136 89
imp 444 1137
imp 1138 89
imp 1139 89
imp 442 1140
imp 1141 89
imp 1142 89
imp 437 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 424 1169
imp 357 1170
imp 408 1171
all 1172
all 1173
all 1174
imp 1175 89
imp 404 1176
imp 1177 89
imp 1178 89
imp 391 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1187 105
all 1188
all 1189
all 1190
all 1191
v n28
* 1193 455
+ 1194 1117
+ 449 1195
+ 1196 17
* 1193 460
+ 1111 1198
+ 467 1199
+ 1200 113
= 1197 1201
imp 1202 495
imp 1203 89
imp 1204 89
imp 444 1205
imp 1206 89
imp 1207 89
imp 442 1208
imp 1209 89
imp 1210 89
imp 437 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 424 1237
imp 357 1238
imp 408 1239
all 1240
all 1241
all 1242
imp 1243 89
imp 404 1244
imp 1245 89
imp 1246 89
imp 391 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 105
all 1256
all 1257
all 1258
all 1259
all 1260
v n29
* 1262 455
+ 1263 461
+ 449 1264
+ 1265 17
* 1262 460
+ 468 1267
+ 467 1268
+ 1269 113
= 1266 1270
imp 1271 495
imp 1272 89
imp 1273 89
imp 444 1274
imp 1275 89
imp 1276 89
imp 442 1277
imp 1278 89
imp 1279 89
imp 437 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 424 1306
imp 357 1307
imp 408 1308
all 1309
all 1310
all 1311
imp 1312 89
imp 404 1313
imp 1314 89
imp 1315 89
imp 391 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
imp 1324 105
all 1325
all 1326
all 1327
all 1328
all 1329
all 1330
spec 556 425 568
spec 1331 438 1332
spec 1261 426 1333
spec 1192 427 1334
spec 1107 261 1335
spec 1021 128 1336
spec 932 609 1337
spec 848 441 1338
mp 760 1339 568
mp 610 639 1340
mp 574 568 568
intro 1342
intro 1343
mp 606 1341 1344
intro 1345
dne 1346
mp 574 600 1347
mp 567 568 568
intro 1349
intro 1350
mp 570 1348 1351
intro 1352
dne 1353
mp 567 568 1354
mp 558 568 568
intro 1356
intro 1357
mp 570 1348 1358
intro 1359
dne 1360
mp 558 568 1361
* 25 25
+ 1363 17
= 603 1364
imp 558 561
imp 1366 89
imp 1365 1367
imp 604 563
all 1369
+ 0 17
* 1371 1371
+ 1372 0
= 1373 234
imp 559 244
imp 1375 89
imp 1374 1376
all 1377
all 1378
spec 250 0 568
spec 1379 0 1380
spec 1370 5 1381
spec 1368 1 1382
mp 604 568 568
intro 1384
intro 1385
mp 606 1341 1386
intro 1387
dne 1388
mp 604 1383 1389
mp 559 568 568
intro 1391
intro 1392
mp 562 1390 1393
intro 1394
dne 1395
mp 559 568 1396
mp 560 568 568
intro 1398
intro 1399
mp 562 1390 1400
intro 1401
dne 1402
mp 560 1397 1403
intro 1404
mp 563 1362 1405
intro 1406
mp 566 1355 1407
intro 1408
intro 1409
gen 1410
gen 1411
gen 1412
gen 1413
gen 1414
gen 1415
gen 1416
gen 1417
gen 1418
gen 1419
intro 1420
= 113 17
+ 262 1
* 51 17
s 1424
= 1423 1425
imp 1426 89
all 1427
imp 1428 89
* 1 1425
+ 1430 261
= 113 1431
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
imp 1429 1436
imp 1437 89
= 7 1425
imp 1439 89
all 1440
imp 1441 89
+ 1430 5
= 113 1443
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
imp 1442 1448
imp 1449 89
= 128 1
imp 1450 1451
imp 1438 1452
* 51 113
s 1454
= 161 1455
imp 1456 89
all 1457
imp 1458 89
* 1 1455
+ 1460 17
= 128 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 1459 1466
imp 1467 89
= 7 1455
imp 1469 89
all 1470
imp 1471 89
+ 1460 5
= 128 1473
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
imp 1472 1478
imp 1479 89
imp 1480 105
imp 1468 1481
all 1482
= 427 350
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 348 1488
imp 1489 89
= 427 362
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 361 1495
imp 1496 89
imp 1497 105
imp 1490 1498
all 1499
all 1500
all 1501
spec 375 5 568
spec 1502 1 1503
spec 373 0 1504
spec 1483 113 1505
spec 1453 17 1506
mp 391 1507 568
mp 404 1508 568
intro 1509
mp 536 568 568
intro 1511
intro 1512
mp 538 568 1513
intro 1514
dne 1515
mp 536 1510 1516
intro 1517
mp 404 568 568
intro 1519
intro 1520
mp 538 568 1521
intro 1522
dne 1523
mp 404 1518 1524
intro 1525
mp 539 568 568
intro 1527
intro 1528
mp 541 568 1529
intro 1530
dne 1531
mp 539 1526 1532
intro 1533
mp 391 568 568
intro 1535
intro 1536
mp 541 568 1537
intro 1538
dne 1539
mp 391 1534 1540
intro 1541
mp 542 1542 568
mp 1422 568 1543
intro 1544
gen 1545
mp 544 568 1546
intro 1547
dne 1548
mp 37 568 1549
intro 1550
gen 1551
mp 547 568 1552
intro 1553
dne 1554
intro 1555
gen 1556
gen 1557
gen 1558
gen 1559
gen 1560
gen 1561
gen 1562
gen 1563
mp 557 1421 1564
intro 1565
* 344 1
+ 1567 5
= 1568 261
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 361 1573
imp 1574 89
+ 1567 17
= 1576 261
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
imp 348 1581
imp 1582 89
* 259 261
s 1584
= 392 1585
imp 1586 89
all 1587
imp 1588 89
* 1585 1
+ 1590 113
= 1591 427
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 1589 1596
imp 1597 89
= 7 1585
imp 1599 89
all 1600
imp 1601 89
+ 1590 5
= 1603 427
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
imp 1602 1608
imp 1609 89
imp 1610 243
imp 1598 1611
* 262 427
s 1613
= 161 1614
imp 1615 89
all 1616
imp 1617 89
* 1614 1
+ 1619 17
= 1620 426
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
imp 1618 1625
imp 1626 89
= 7 1614
imp 1628 89
all 1629
imp 1630 89
+ 1619 5
= 1632 426
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
imp 1631 1637
imp 1638 89
imp 1639 105
imp 1627 1640
all 1641
= 288 438
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 286 1647
imp 1648 89
= 300 438
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
imp 299 1654
imp 1655 89
imp 1656 105
imp 1649 1657
all 1658
all 1659
spec 312 128 568
spec 1660 314 1661
spec 1642 5 1662
spec 1612 1 1663
* 1 1585
+ 1665 5
= 427 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1602 1671
imp 1672 89
imp 1673 1610
* 160 427
s 1675
= 7 1676
imp 1677 89
all 1678
imp 1679 89
* 1 1676
+ 1681 5
= 426 1682
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
imp 1680 1687
imp 1688 89
* 1676 1
+ 1690 5
= 1691 426
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
imp 1680 1696
imp 1697 89
imp 1689 1698
all 1699
= 438 321
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 319 1705
imp 1706 89
= 330 438
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
imp 319 1712
imp 1713 89
imp 1707 1714
all 1715
all 1716
spec 341 128 568
spec 1717 113 1718
spec 1700 17 1719
spec 1674 5 1720
mp 357 1721 568
mp 1583 1664 1722
spec 1674 1 1720
mp 369 1724 568
mp 1575 1723 1725
intro 1726
intro 1727
gen 1728
gen 1729
gen 1730
gen 1731
gen 1732
mp 376 1566 1733
intro 1734
mp 319 568 568
intro 1736
intro 1737
mp 327 568 1738
intro 1739
dne 1740
mp 319 568 1741
mp 325 568 568
intro 1743
intro 1744
mp 327 568 1745
intro 1746
dne 1747
spec 1578 1 568
* 344 5
+ 1750 17
= 1751 1
= 1 261
refl 128
law 1754
subst 1753 128 321 568 1755
= 1751 42
= 1567 349
spec 66 315 568
spec 1758 1 1759
refl 330
law 1761
subst 1757 329 320 1760 1762
subst 1752 321 128 1756 1763
mp 331 1749 1764
intro 1765
mp 1580 568 1766
intro 1767
gen 1768
mp 324 1748 1769
intro 1770
dne 1771
mp 334 1742 1772
intro 1773
intro 1774
gen 1775
gen 1776
gen 1777
gen 1778
mp 342 1735 1779
intro 1780
imp 272 89
all 1782
+ 267 17
= 268 1784
+ 1 128
+ 1 113
= 1786 1787
= 128 113
imp 1788 1789
+ 1 261
= 1791 13
= 261 5
imp 1792 1793
all 1794
spec 46 113 568
spec 1795 17 1796
spec 1790 267 1797
* 262 17
+ 1799 128
= 1800 1
= 427 1
* 262 1
+ 1803 113
+ 1799 113
= 1804 1805
= 1 5
= 1 17
= 8 113
imp 1809 89
all 1810
imp 1811 89
imp 1812 243
imp 122 1813
spec 206 5 568
spec 1814 1 1815
= 392 262
imp 1817 89
all 1818
imp 1819 89
s 427
= 260 1821
imp 1822 89
all 1823
imp 1824 89
* 262 5
+ 1826 113
= 1827 427
+ 1803 128
= 1829 427
imp 1830 196
imp 1828 1831
imp 1825 1832
s 426
= 1423 1834
imp 1835 89
all 1836
imp 1837 89
* 1821 5
+ 1839 128
= 1840 426
* 1821 1
+ 1842 261
= 1843 426
imp 1844 196
imp 1841 1845
imp 1838 1846
all 1847
+ 1821 1
s 438
= 1849 1850
imp 1851 89
all 1852
imp 1853 89
* 1834 5
+ 1855 261
= 1856 438
* 1834 1
+ 1858 17
= 1859 438
imp 1860 196
imp 1857 1861
imp 1854 1862
all 1863
all 1864
s 425
= 260 1866
imp 1867 89
all 1868
imp 1869 89
* 1850 5
+ 1871 113
= 1872 425
* 1850 1
+ 1874 17
= 1875 425
imp 1876 196
imp 1873 1877
imp 1870 1878
all 1879
all 1880
all 1881
v n10
= 268 1883
= 271 1883
imp 1885 196
imp 1884 1886
imp 266 1887
all 1888
all 1889
all 1890
all 1891
spec 280 261 568
spec 1892 128 1893
spec 1882 17 1894
spec 1865 113 1895
spec 1848 1 1896
spec 1833 5 1897
mp 1820 1898 568
mp 272 1899 568
mp 269 1900 568
mp 109 1816 1901
= 1423 1821
imp 1903 89
all 1904
imp 1905 89
= 1800 427
= 1804 427
imp 1908 1812
imp 1907 1909
imp 1906 1910
= 1849 1834
imp 1912 89
all 1913
imp 1914 89
+ 1839 261
= 1916 426
+ 1842 128
= 1918 426
imp 1919 196
imp 1917 1920
imp 1915 1921
all 1922
+ 1834 1
= 1924 1850
imp 1925 89
all 1926
imp 1927 89
+ 1855 427
= 1929 438
imp 1930 1861
imp 1928 1931
all 1932
all 1933
spec 1882 113 1894
spec 1934 17 1935
spec 1923 5 1936
spec 1911 1 1937
mp 266 1938 568
mp 269 1939 568
mp 272 1940 568
mp 196 1902 1941
refl 5
law 1943
subst 1808 5 1 1942 1944
refl 1
law 1946
subst 1807 1 5 1945 1947
refl 1784
law 1949
subst 1806 5 1 1948 1950
= 1 1827
refl 271
law 1953
subst 1952 271 261 568 1954
subst 1802 271 1784 1951 1955
subst 1801 261 1784 1956 568
mp 1785 1798 1957
mp 1422 568 1958
intro 1959
gen 1960
mp 1783 568 1961
intro 1962
dne 1963
mp 37 568 1964
intro 1965
gen 1966
mp 291 568 1967
intro 1968
dne 1969
intro 1970
mp 304 568 568
intro 1972
intro 1973
mp 306 568 1974
intro 1975
dne 1976
mp 304 1971 1977
intro 1978
mp 299 568 568
intro 1980
intro 1981
mp 306 568 1982
intro 1983
dne 1984
mp 299 1979 1985
intro 1986
mp 307 1987 568
intro 1988
mp 292 568 568
intro 1990
intro 1991
mp 294 568 1992
intro 1993
dne 1994
mp 292 1989 1995
intro 1996
mp 286 568 568
intro 1998
intro 1999
mp 294 568 2000
intro 2001
dne 2002
mp 286 1997 2003
intro 2004
mp 295 2005 568
intro 2006
intro 2007
gen 2008
gen 2009
gen 2010
gen 2011
mp 313 1781 2012
intro 2013
s 1800
+ 2015 1
= 2016 1800
imp 2017 89
all 2018
imp 2019 89
spec 173 268 568
+ 1827 1
= 2022 1800
imp 2023 89
all 2024
imp 2025 89
= 2016 1827
imp 2027 89
all 2028
imp 2029 89
* 1821 113
+ 2031 261
s 2032
+ 2033 1
* 1821 17
+ 2035 128
= 2034 2036
imp 2037 89
all 2038
imp 2039 89
+ 2036 1
= 2041 5
imp 2042 89
all 2043
imp 2044 89
= 2034 5
imp 2046 89
all 2047
imp 2048 89
imp 2045 2049
imp 2040 2050
* 1834 128
+ 2052 427
s 2053
+ 2054 1
= 2055 17
imp 2056 89
all 2057
imp 2058 89
= 2055 5
imp 2060 89
all 2061
imp 2062 89
imp 109 2063
imp 2059 2064
all 2065
s 268
spec 126 2067 568
spec 2066 271 2068
spec 2051 268 2069
+ 1799 262
+ 2071 1
= 2072 1827
imp 2073 89
all 2074
imp 2075 89
= 2016 2071
imp 2077 89
all 2078
imp 2079 89
+ 2031 1821
= 2034 2081
imp 2082 89
all 2083
imp 2084 89
+ 2081 1
= 2086 5
imp 2087 89
all 2088
imp 2089 89
imp 2090 2049
imp 2085 2091
+ 267 259
spec 2066 2093 2068
spec 2092 271 2094
+ 1799 259
+ 2096 1
= 2097 2071
imp 2098 89
all 2099
imp 2100 89
= 2016 2096
imp 2102 89
all 2103
imp 2104 89
+ 2031 262
= 2034 2106
imp 2107 89
all 2108
imp 2109 89
+ 2106 1
= 2111 5
imp 2112 89
all 2113
imp 2114 89
imp 2115 2049
imp 2110 2116
+ 267 282
spec 2066 2118 2068
spec 2117 2093 2119
= 2067 2118
= 2015 1
imp 2122 2049
spec 111 2067 568
spec 2123 2118 2124
= 1 2096
addS 267 113
law 2127
refl 2118
law 2129
subst 2126 2118 2067 2128 2130
mp 2121 2125 2131
mp 2105 2120 2132
+ 1799 1
= 2134 1799
imp 2135 89
all 2136
imp 2137 89
+ 2031 1
= 2139 2031
imp 2140 89
all 2141
imp 2142 89
= 1423 5
imp 2144 89
all 2145
imp 2146 89
+ 2031 5
= 2111 2148
imp 2149 89
all 2150
imp 2151 89
imp 2147 2152
imp 2143 2153
+ 2052 1
= 2155 2052
imp 2156 89
all 2157
imp 2158 89
+ 2052 17
+ 2160 1
+ 2052 5
= 2161 2162
imp 2163 89
all 2164
imp 2165 89
imp 109 2166
imp 2159 2167
all 2168
* 1850 261
+ 2170 1
= 2171 113
imp 2172 89
all 2173
imp 2174 89
+ 2170 17
+ 2176 1
= 2177 136
imp 2178 89
all 2179
imp 2180 89
imp 109 2181
imp 2175 2182
all 2183
all 2184
spec 145 267 568
spec 2185 267 2186
spec 2169 282 2187
spec 2154 259 2188
spec 92 267 568
mp 2138 2189 2190
mp 266 2191 568
mp 2101 2133 2192
mp 2080 2095 2193
+ 1826 1
= 2195 1827
imp 2196 89
all 2197
imp 2198 89
= 2072 1826
imp 2200 89
all 2201
imp 2202 89
= 2086 2035
imp 2204 89
all 2205
imp 2206 89
+ 2035 1
= 2208 5
imp 2209 89
all 2210
imp 2211 89
imp 2212 2090
imp 2207 2213
+ 2052 1834
+ 2215 1
= 2216 17
imp 2217 89
all 2218
imp 2219 89
= 2216 5
imp 2221 89
all 2222
imp 2223 89
imp 109 2224
imp 2220 2225
all 2226
spec 126 2093 568
spec 2227 270 2228
spec 2214 271 2229
* 262 160
+ 2231 1
= 2232 1826
imp 2233 89
all 2234
imp 2235 89
= 2072 2231
imp 2237 89
all 2238
imp 2239 89
* 1821 282
= 2086 2241
imp 2242 89
all 2243
imp 2244 89
+ 2241 1
= 2246 5
imp 2247 89
all 2248
imp 2249 89
imp 2250 2090
imp 2245 2251
* 259 6
spec 2227 2253 2228
spec 2252 270 2254
= 2093 2253
= 2071 1
imp 2257 2090
spec 111 2093 568
spec 2258 2253 2259
= 1 2231
mulS 259 5
law 2262
refl 2253
law 2264
subst 2261 2253 2093 2263 2265
mp 2256 2260 2266
mp 2240 2255 2267
= 1423 262
imp 2269 89
all 2270
imp 2271 89
= 1849 1821
imp 2273 89
all 2274
imp 2275 89
= 392 5
imp 2277 89
all 2278
imp 2279 89
= 2246 1839
imp 2281 89
all 2282
imp 2283 89
imp 2280 2284
imp 2276 2285
= 1924 1834
imp 2287 89
all 2288
imp 2289 89
* 1834 17
+ 2291 1
= 2292 1855
imp 2293 89
all 2294
imp 2295 89
imp 109 2296
imp 2290 2297
all 2298
+ 1850 1
= 2300 113
imp 2301 89
all 2302
imp 2303 89
* 1850 17
+ 2305 1
= 2306 149
imp 2307 89
all 2308
imp 2309 89
imp 109 2310
imp 2304 2311
all 2312
all 2313
spec 158 259 568
spec 2314 259 2315
spec 2299 6 2316
spec 2286 1 2317
spec 92 259 568
mp 2272 2318 2319
mp 178 2320 568
mp 2236 2268 2321
mp 2203 2230 2322
= 271 271
spec 2197 17 568
mp 2324 2325 1954
intro 2326
mp 2199 2323 2327
mp 2076 2194 2328
mp 2030 2070 2329
= 271 268
= 1827 1
imp 2332 2045
spec 111 271 568
spec 2333 268 2334
= 1 1800
refl 268
law 2337
subst 2336 268 261 568 2338
subst 2332 261 268 2339 568
mp 2331 2335 2340
mp 2026 2330 2341
mp 2020 2021 2342
intro 2343
imp 196 89
spec 257 1 568
spec 256 5 2346
mp 2345 2347 568
mp 178 2344 2348
intro 2349
dne 2350
intro 2351
intro 2352
intro 2353
gen 2354
gen 2355
gen 2356
gen 2357
gen 2358
gen 2359
mp 281 2014 2360
intro 2361
imp 1807 89
spec 202 1 568
spec 201 5 2364
imp 122 89
imp 2366 1812
spec 198 5 568
spec 2367 1 2368
mp 192 2369 568
mp 196 2365 2370
imp 243 122
spec 111 5 568
spec 2372 1 2373
subst 1807 1 5 568 1947
mp 105 2374 2375
mp 109 568 2376
intro 2377
mp 2363 2371 2378
intro 2379
gen 2380
gen 2381
mp 258 2362 2382
intro 2383
mp 242 568 568
= 230 114
= 1787 13
imp 2387 242
= 1786 13
= 128 5
imp 2389 2390
all 2391
spec 46 17 568
spec 2392 1 2393
spec 2388 113 2394
= 208 1
+ 128 5
= 13 2397
= 1 128
refl 113
law 2400
subst 2399 113 5 568 2401
subst 1808 5 113 2402 1944
refl 114
law 2404
subst 2398 113 5 2403 2405
subst 2396 8 114 2406 568
mp 2386 2395 2407
mp 243 2385 2408
intro 2409
intro 2410
+ 231 5
= 232 2412
= 1786 42
= 128 17
imp 2414 2415
spec 1795 5 1796
spec 2416 231 2417
= 216 1
* 1 1
+ 2420 17
+ 215 17
= 2421 2422
= 1 18
= 1 208
refl 230
law 2426
subst 2425 230 8 568 2427
refl 8
law 2429
subst 2424 8 230 2428 2430
refl 2412
law 2432
subst 2423 230 8 2431 2433
subst 2419 234 2412 2434 568
mp 2413 2418 2435
mp 242 2411 2436
intro 2437
= 216 1364
= 208 25
imp 2439 2440
= 433 234
= 431 8
imp 2442 2443
all 2444
+ 427 17
* 2446 2446
+ 2447 427
= 2448 234
= 2446 8
imp 2449 2450
all 2451
all 2452
spec 240 113 568
spec 2453 17 2454
spec 2445 5 2455
spec 2441 1 2456
mp 235 2457 568
mp 236 2438 2458
intro 2459
gen 2460
gen 2461
gen 2462
gen 2463
mp 251 2384 2464
intro 2465
+ 208 1
= 2467 18
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
= 234 232
s 220
+ 2474 1
= 2475 216
imp 2476 89
all 2477
imp 2478 89
s 232
+ 2480 1
= 2481 5
imp 2482 89
all 2483
imp 2484 89
= 220 1
imp 2486 89
imp 2485 2487
spec 181 234 568
spec 2488 232 2489
s 18
+ 2491 1
= 2492 208
imp 2493 89
all 2494
imp 2495 89
s 230
+ 2497 1
+ 261 5
= 2498 2499
imp 2500 89
all 2501
imp 2502 89
* 2499 2499
+ 2504 261
= 2481 2505
imp 2506 89
all 2507
imp 2508 89
imp 2503 2509
+ 261 113
s 2511
+ 2512 1
= 2513 18
imp 2514 89
all 2515
imp 2516 89
* 2511 2511
+ 2518 261
s 2519
+ 2520 1
= 2521 220
imp 2522 89
all 2523
imp 2524 89
imp 2517 2525
all 2526
all 2527
spec 228 5 568
spec 2528 1 2529
spec 226 113 2530
spec 2510 17 2531
= 8 230
imp 2533 89
= 19 208
imp 2535 89
all 2536
imp 2537 89
+ 230 1
= 2539 5
imp 2540 89
all 2541
imp 2542 89
= 18 1
imp 2544 89
= 2498 5
imp 2546 89
all 2547
imp 2548 89
imp 2545 2549
imp 2543 2550
spec 202 8 568
spec 2551 230 2552
+ 431 1
= 2554 5
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
= 8 431
imp 2560 89
all 2561
imp 2562 89
imp 2559 2563
spec 198 230 568
spec 2564 8 2565
mp 2472 2566 568
mp 2538 2553 2567
subst 2424 8 230 568 2430
mp 236 568 2569
intro 2570
mp 2534 2568 2571
mp 2496 2532 2572
mp 2479 2490 2573
= 1 216
refl 232
law 2576
subst 2575 232 234 568 2577
mp 2473 2574 2578
mp 89 568 2579
intro 2580
s 433
+ 2582 1
= 2583 5
imp 2584 89
all 2585
imp 2586 89
imp 2419 89
imp 2587 2588
spec 181 232 568
spec 2589 234 2590
s 431
+ 2592 1
= 2593 136
imp 2594 89
all 2595
imp 2596 89
* 136 136
+ 2598 113
= 2583 2599
imp 2600 89
all 2601
imp 2602 89
imp 2597 2603
s 654
+ 2605 1
= 2606 18
imp 2607 89
all 2608
imp 2609 89
s 656
+ 2611 1
= 2612 220
imp 2613 89
all 2614
imp 2615 89
imp 2610 2616
all 2617
+ 426 113
s 2619
+ 2620 1
= 2621 18
imp 2622 89
all 2623
imp 2624 89
* 2619 2619
+ 2626 426
s 2627
+ 2628 1
= 2629 220
imp 2630 89
all 2631
imp 2632 89
imp 2625 2633
all 2634
all 2635
spec 228 113 568
spec 2636 17 2637
spec 2618 5 2638
spec 2604 1 2639
imp 236 89
imp 2396 89
= 2593 5
imp 2643 89
all 2644
imp 2645 89
imp 2642 2646
imp 2558 2647
spec 202 230 568
spec 2648 8 2649
mp 2471 2650 568
mp 2641 2651 568
mp 214 2640 2652
mp 224 2591 2653
mp 235 2654 568
mp 89 568 2655
intro 2656
mp 2472 2581 2657
intro 2658
dne 2659
intro 2660
dne 2661
intro 2662
gen 2663
gen 2664
gen 2665
gen 2666
mp 241 2466 2667
intro 2668
+ 215 208
s 2670
+ 2671 1
= 2672 220
imp 2673 89
all 2674
imp 2675 89
= 218 2671
imp 2677 89
all 2678
imp 2679 89
+ 432 431
s 2681
= 2583 2682
imp 2683 89
all 2684
imp 2685 89
+ 2682 1
= 2687 5
imp 2688 89
all 2689
imp 2690 89
imp 2691 2587
imp 2686 2692
= 2612 17
imp 2694 89
all 2695
imp 2696 89
= 2612 5
imp 2698 89
all 2699
imp 2700 89
imp 109 2701
imp 2697 2702
all 2703
+ 231 230
s 2705
spec 126 2480 568
spec 2704 2706 2707
spec 2693 234 2708
= 611 2670
imp 2710 89
all 2711
imp 2712 89
+ 433 1
= 2714 5
imp 2715 89
all 2716
imp 2717 89
= 2583 6
imp 2719 89
all 2720
imp 2721 89
imp 2718 2722
spec 167 232 568
spec 2723 2705 2724
= 129 208
imp 2726 89
all 2727
imp 2728 89
+ 215 1
= 2730 215
imp 2731 89
all 2732
imp 2733 89
+ 432 1
= 2735 432
imp 2736 89
all 2737
imp 2738 89
+ 261 1
= 2740 5
imp 2741 89
all 2742
imp 2743 89
+ 432 5
= 2714 2745
imp 2746 89
all 2747
imp 2748 89
imp 2744 2749
imp 2739 2750
+ 655 1
= 2752 655
imp 2753 89
all 2754
imp 2755 89
+ 655 17
+ 2757 1
+ 655 5
= 2758 2759
imp 2760 89
all 2761
imp 2762 89
imp 109 2763
imp 2756 2764
all 2765
+ 429 1
= 2767 113
imp 2768 89
all 2769
imp 2770 89
+ 429 17
+ 2772 1
= 2773 136
imp 2774 89
all 2775
imp 2776 89
imp 109 2777
imp 2771 2778
all 2779
all 2780
spec 145 231 568
spec 2781 231 2782
spec 2766 113 2783
spec 2751 230 2784
spec 92 231 568
mp 2734 2785 2786
= 2740 2499
imp 2788 89
all 2789
imp 2790 89
spec 103 113 568
spec 2791 17 2792
mp 2729 2787 2793
mp 2713 2725 2794
mp 2680 2709 2795
* 209 209
+ 2797 1
= 2798 220
imp 2799 89
all 2800
imp 2801 89
= 2672 2797
imp 2803 89
all 2804
imp 2805 89
* 2592 2592
= 2687 2807
imp 2808 89
all 2809
imp 2810 89
+ 2807 1
= 2812 5
imp 2813 89
all 2814
imp 2815 89
imp 2816 2691
imp 2811 2817
+ 655 654
s 2819
+ 2820 1
= 2821 17
imp 2822 89
all 2823
imp 2824 89
= 2821 5
imp 2826 89
all 2827
imp 2828 89
imp 109 2829
imp 2825 2830
all 2831
* 2497 2497
spec 126 2706 568
spec 2832 2833 2834
spec 2818 234 2835
+ 2706 230
= 2837 2833
spec 2804 230 568
+ 2671 208
= 2840 1
* 17 17
* 17 113
* 113 113
+ 113 2844
+ 113 2845
+ 2843 2846
+ 2843 2847
+ 2842 2848
+ 17 2849
+ 17 2850
+ 51 2851
= 1 2797
= 2797 1
+ 17 113
+ 51 2855
* 2856 2856
+ 113 128
+ 51 2858
* 2859 2859
= 2860 1
+ 2843 2845
+ 2843 2862
+ 2842 2863
+ 17 2864
+ 2856 2865
* 113 128
* 128 128
+ 128 2868
+ 2867 2869
+ 2867 2870
+ 2844 2871
+ 113 2872
+ 2859 2873
= 2874 1
+ 2855 2865
+ 51 2876
+ 2858 2873
+ 51 2878
+ 51 1
= 2879 2880
= 2878 1
+ 113 2865
+ 17 2883
+ 128 2873
+ 113 2885
= 2886 114
= 2885 1
+ 113 2864
+ 17 2889
+ 128 2872
+ 113 2891
= 2892 114
= 2891 1
+ 113 2863
+ 2842 2895
+ 128 2871
+ 2844 2897
+ 2844 1
= 2898 2899
= 2897 1
+ 113 2862
+ 2843 2902
+ 128 2870
+ 2867 2904
+ 2867 1
= 2905 2906
+ 128 2906
+ 2867 129
= 2908 2909
+ 261 8
+ 5 2740
= 2911 2912
all 2913
spec 34 113 568
spec 2914 2843 2915
spec 2910 2845 2916
refl 2903
law 2918
subst 2907 2902 2847 2917 2919
spec 2910 2862 2916
subst 2901 2903 2848 2920 2921
refl 2896
law 2923
subst 2900 2895 2848 2922 2924
+ 128 2899
+ 2844 129
= 2926 2927
spec 2914 2842 2915
spec 2928 2863 2929
subst 2894 2896 2849 2925 2930
refl 2890
law 2932
subst 2893 2889 2849 2931 2933
+ 128 114
+ 113 129
= 2935 2936
spec 2914 17 2915
spec 2937 2864 2938
subst 2888 2890 2850 2934 2939
refl 2884
law 2941
subst 2887 2883 2850 2940 2942
+ 2858 1
= 2944 2936
+ 2397 1
+ 128 8
= 2946 2947
all 2948
spec 23 17 568
spec 2949 113 2950
spec 2945 2865 2951
subst 2882 2884 2851 2943 2952
refl 2877
law 2954
subst 2881 2876 2851 2953 2955
+ 2859 1
+ 51 2944
= 2957 2958
+ 51 5
+ 2960 1
+ 51 8
= 2961 2962
all 2963
spec 23 51 568
spec 2964 2855 2965
spec 2959 2865 2966
subst 2875 2877 2852 2956 2967
* 51 2856
* 2855 2856
+ 2969 2970
* 51 2859
* 2858 2859
+ 2972 2973
= 2974 1
+ 2856 2970
+ 2859 2973
= 2977 2957
= 2973 1
+ 2842 2843
+ 17 2980
+ 2981 2862
+ 2844 2867
+ 113 2983
+ 2984 2870
= 2985 1
+ 2980 2862
+ 17 2987
+ 2983 2870
+ 113 2989
= 2990 114
+ 2983 1
+ 2844 2906
= 2992 2993
+ 2868 5
+ 2995 1
+ 2868 8
= 2996 2997
all 2998
spec 23 2842 568
spec 2999 2843 3000
spec 2994 2862 3001
refl 2988
law 3003
subst 2991 2987 2864 3002 3004
+ 2984 1
+ 113 2992
= 3006 3007
spec 2949 2980 2950
spec 3008 2862 3009
subst 2986 2988 2865 3005 3010
* 17 2856
* 113 2856
+ 3012 3013
* 113 2859
* 128 2859
+ 3015 3016
= 3017 1
+ 2981 3013
+ 2984 3016
= 3020 3006
= 3016 1
+ 2843 2844
+ 113 3023
spec 2910 2844 2916
* 113 51
* 113 2855
+ 3026 3027
* 128 51
* 128 2858
+ 3029 3030
= 3031 1
+ 113 3027
+ 128 3030
= 3034 129
= 3030 1
+ 443 2844
* 128 113
+ 3038 2868
+ 1 2868
= 3039 3040
* 128 1
* 1 128
= 3042 3043
spec 66 113 568
spec 3044 17 3045
refl 3037
law 3047
subst 3041 443 2843 3046 3048
* 128 114
+ 3038 3042
= 3050 3051
* 261 8
* 261 5
* 261 1
+ 3054 3055
= 3053 3056
all 3057
spec 74 113 568
spec 3058 17 3059
spec 3052 113 3060
subst 3036 3037 3023 3049 3061
refl 3033
law 3063
subst 3035 3027 3023 3062 3064
+ 1 3030
= 3031 3066
spec 53 113 568
refl 3028
law 3069
subst 3067 3026 113 3068 3070
subst 3032 3033 3024 3065 3071
* 128 2880
+ 3029 3042
= 3073 3074
spec 3058 51 3059
spec 3075 2855 3076
subst 3022 3028 3024 3072 3077
subst 3022 3024 2862 3025 3078
refl 3019
law 3080
subst 3021 3013 2862 3079 3081
+ 1 3016
= 3017 3083
= 3015 1
* 17 51
* 17 2855
+ 3086 3087
* 113 2858
+ 3026 3089
= 3090 1
+ 17 3087
+ 113 3089
= 3093 114
* 113 114
* 113 1
+ 2844 3096
= 3095 3097
* 128 8
* 128 5
+ 3100 3042
= 3099 3101
all 3102
spec 74 17 568
spec 3103 17 3104
spec 3098 113 3105
refl 3092
law 3107
subst 3094 3087 2980 3106 3108
+ 1 3089
= 3090 3110
spec 53 17 568
refl 3088
law 3113
subst 3111 3086 17 3112 3114
subst 3091 3092 2981 3109 3115
* 113 2880
+ 3026 3096
= 3117 3118
spec 3103 51 3104
spec 3119 2855 3120
subst 3085 3088 2981 3116 3121
refl 3014
law 3123
subst 3084 3012 2981 3122 3124
subst 3018 3019 2982 3082 3125
* 2858 1
+ 3096 3042
= 3127 3128
* 2397 1
+ 3042 59
= 3130 3131
all 3132
spec 80 17 568
spec 3133 113 3134
spec 3129 2856 3135
subst 2979 3014 2982 3126 3136
subst 2979 2982 2865 3011 3137
refl 2976
law 3139
subst 2978 2970 2865 3138 3140
+ 1 2973
= 2974 3142
= 2972 1
* 51 51
* 51 2855
+ 3145 3146
* 51 2858
+ 3145 3148
= 3149 1
+ 51 3146
+ 51 3148
= 3152 2880
= 3148 1
+ 1424 1454
* 51 128
+ 1454 3156
= 3157 1
+ 17 1454
+ 113 3156
= 3160 114
spec 56 113 568
refl 3159
law 3163
subst 3161 1454 113 3162 3164
+ 1 3156
= 3157 3166
spec 56 17 568
refl 3155
law 3169
subst 3167 1424 17 3168 3170
subst 3158 3159 2855 3165 3171
* 51 114
+ 1454 55
= 3173 3174
* 51 8
+ 377 55
= 3176 3177
all 3178
spec 74 51 568
spec 3179 17 3180
spec 3175 113 3181
subst 3154 3155 2855 3172 3182
refl 3151
law 3184
subst 3153 3146 2855 3183 3185
+ 1 3148
= 3149 3187
spec 56 51 568
refl 3147
law 3190
subst 3188 3145 51 3189 3191
subst 3150 3151 2856 3186 3192
* 51 2880
+ 3145 55
= 3194 3195
spec 3179 51 3180
spec 3196 2855 3197
subst 3144 3147 2856 3193 3198
refl 2971
law 3200
subst 3143 2969 2856 3199 3201
subst 2975 2976 2866 3141 3202
* 2859 1
+ 55 3127
= 3204 3205
* 2960 1
+ 55 59
= 3207 3208
all 3209
spec 80 51 568
spec 3210 2855 3211
spec 3206 2856 3212
subst 2861 2971 2866 3203 3213
subst 2861 2866 2852 2968 3214
* 2856 2497
* 2859 209
= 3217 3204
= 209 1
+ 2855 51
+ 2858 51
= 3221 1
+ 51 113
+ 17 3223
+ 113 2880
+ 51 114
= 3225 3226
+ 5 129
= 2947 3228
all 3229
spec 34 17 568
spec 3230 51 3231
spec 3227 113 3232
+ 113 51
+ 17 3234
+ 128 51
+ 113 3236
= 3237 114
= 129 1786
spec 15 113 568
spec 3239 51 3240
refl 3235
law 3242
subst 3238 3234 3223 3241 3243
spec 2945 51 2951
subst 3222 3235 3224 3244 3245
subst 3222 3224 2856 3233 3246
s 2855
= 1 3221
+ 2855 0
s 3250
+ 2858 0
s 3252
= 3253 185
add0 2855
law 3255
refl 3251
law 3257
subst 3254 3250 2855 3256 3258
addS 2855 0
law 3260
subst 3222 3251 3248 3259 3261
refl 3220
law 3263
subst 3249 3220 3248 3262 3264
= 209 185
spec 3239 17 3240
refl 2497
law 3268
subst 3266 230 2855 3267 3269
subst 3219 3248 3220 3265 3270
subst 3219 3220 2856 3247 3271
refl 3216
law 3273
subst 3218 2497 2856 3272 3274
* 1 209
= 2797 3276
refl 2833
law 3278
subst 3277 2497 2856 3272 3279
subst 2854 3216 2857 3275 3280
subst 2854 2857 2852 3215 3281
subst 2853 2833 2852 3282 3279
+ 51 2865
+ 3284 2855
+ 51 2873
+ 3286 2858
= 3287 1
+ 2865 2855
+ 51 3289
+ 2873 2858
+ 51 3291
= 3292 2880
= 3291 1
+ 2864 2855
+ 17 3295
+ 2872 2858
+ 113 3297
= 3298 114
= 3297 1
+ 17 2848
+ 2842 3301
+ 2844 114
+ 113 2899
= 3303 3304
+ 2868 1
+ 5 3306
= 2997 3307
all 3308
spec 34 2842 568
spec 3309 17 3310
spec 3305 2848 3311
+ 2863 2855
+ 2842 3313
+ 2871 2858
+ 2844 3315
= 3316 2899
= 3315 1
+ 17 2847
+ 2843 3319
+ 2867 114
+ 113 2906
= 3321 3322
* 128 261
+ 3324 8
+ 3324 1
+ 5 3326
= 3325 3327
all 3328
spec 34 2843 568
spec 3329 17 3330
spec 3323 2847 3331
+ 2862 2855
+ 2843 3333
+ 2870 2858
+ 2867 3335
= 3336 2906
= 3335 1
+ 17 2846
+ 2843 3339
spec 3323 2846 3331
+ 2845 2855
+ 2843 3342
+ 2869 2858
+ 2867 3344
= 3345 2906
= 3344 1
+ 17 2845
+ 113 3348
spec 2937 2845 2938
+ 2844 2855
+ 113 3351
+ 2868 2858
+ 128 3353
= 3354 129
= 3353 1
+ 2844 113
+ 17 3357
+ 2868 128
+ 113 3359
= 3360 114
= 3306 3040
spec 15 2844 568
spec 3362 113 3363
refl 3358
law 3365
subst 3361 3357 2845 3364 3366
+ 2868 114
+ 113 3306
= 3368 3369
* 261 261
+ 3371 8
+ 3371 1
+ 5 3373
= 3372 3374
all 3375
spec 34 2844 568
spec 3376 17 3377
spec 3370 113 3378
subst 3356 3358 3348 3367 3379
refl 3352
law 3381
subst 3355 3351 3348 3380 3382
+ 2869 1
+ 128 3306
= 3384 3385
+ 2499 1
= 3387 2911
all 3388
spec 23 113 568
spec 3389 2844 3390
spec 3386 2855 3391
subst 3347 3352 3349 3383 3392
subst 3347 3349 3339 3350 3393
refl 3343
law 3395
subst 3346 3342 3339 3394 3396
+ 2870 1
+ 2867 3384
= 3398 3399
+ 3324 5
+ 3401 1
= 3402 3325
all 3403
spec 23 2843 568
spec 3404 2845 3405
spec 3400 2855 3406
subst 3338 3343 3340 3397 3407
subst 3338 3340 3319 3341 3408
refl 3334
law 3410
subst 3337 3333 3319 3409 3411
+ 2871 1
+ 2867 3398
= 3413 3414
spec 3404 2862 3405
spec 3415 2855 3416
subst 3318 3334 3320 3412 3417
subst 3318 3320 3301 3332 3418
refl 3314
law 3420
subst 3317 3313 3301 3419 3421
+ 2872 1
+ 2844 3413
= 3423 3424
spec 2999 2863 3000
spec 3425 2855 3426
subst 3300 3314 3302 3422 3427
subst 3300 3302 2850 3312 3428
refl 3296
law 3430
subst 3299 3295 2850 3429 3431
+ 2873 1
+ 113 3423
= 3433 3434
spec 2949 2864 2950
spec 3435 2855 3436
subst 3294 3296 2851 3432 3437
refl 3290
law 3439
subst 3293 3289 2851 3438 3440
+ 3286 1
+ 51 3433
= 3442 3443
spec 2964 2865 2965
spec 3444 2855 3445
subst 3288 3290 2852 3441 3446
+ 3284 230
+ 3286 208
= 3449 3442
refl 3448
law 3451
subst 3450 230 2855 3267 3452
+ 1 208
= 2840 3454
= 2671 1
+ 2865 51
+ 2873 51
= 3458 1
+ 51 2864
+ 17 3460
spec 3227 2864 3232
+ 2864 51
+ 17 3463
+ 2872 51
+ 113 3465
= 3466 114
= 3465 1
+ 51 2863
+ 2842 3469
+ 2844 2880
+ 51 2899
= 3471 3472
spec 3309 51 3310
spec 3473 2863 3474
+ 2863 51
+ 2842 3476
+ 2871 51
+ 2844 3478
= 3479 2899
= 3478 1
+ 51 2862
+ 2843 3482
+ 2867 2880
+ 51 2906
= 3484 3485
spec 3329 51 3330
spec 3486 2862 3487
+ 2862 51
+ 2843 3489
+ 2870 51
+ 2867 3491
= 3492 2906
= 3491 1
+ 51 2845
+ 2843 3495
spec 3486 2845 3487
+ 2845 51
+ 2843 3498
+ 2869 51
+ 2867 3500
= 3501 2906
= 3500 1
+ 51 2844
+ 113 3504
+ 128 2880
+ 51 129
= 3506 3507
spec 2914 51 2915
spec 3508 2844 3509
+ 2844 51
+ 113 3511
+ 2868 51
+ 128 3513
= 3514 129
spec 3362 51 3363
refl 3512
law 3517
subst 3515 3511 3504 3516 3518
spec 3386 51 3391
subst 3503 3512 3505 3519 3520
subst 3503 3505 3495 3510 3521
refl 3499
law 3523
subst 3502 3498 3495 3522 3524
spec 3400 51 3406
subst 3494 3499 3496 3525 3526
subst 3494 3496 3482 3497 3527
refl 3490
law 3529
subst 3493 3489 3482 3528 3530
spec 3415 51 3416
subst 3481 3490 3483 3531 3532
subst 3481 3483 3469 3488 3533
refl 3477
law 3535
subst 3480 3476 3469 3534 3536
spec 3425 51 3426
subst 3468 3477 3470 3537 3538
subst 3468 3470 3460 3475 3539
refl 3464
law 3541
subst 3467 3463 3460 3540 3542
spec 3435 51 3436
subst 3459 3464 3461 3543 3544
subst 3459 3461 3284 3462 3545
s 2865
= 1 3458
+ 2865 0
s 3549
+ 2873 0
s 3551
= 3552 185
add0 2865
law 3554
refl 3550
law 3556
subst 3553 3549 2865 3555 3557
addS 2865 0
law 3559
subst 3459 3550 3547 3558 3560
refl 3457
law 3562
subst 3548 3457 3547 3561 3563
= 2671 185
= 2670 1
+ 2843 3023
+ 2842 3567
+ 3568 2855
+ 2867 2868
+ 2867 3570
+ 2844 3571
+ 3572 2858
= 3573 1
+ 17 2863
+ 2842 3575
spec 3305 2863 3311
+ 3567 2855
+ 2842 3578
+ 3571 2858
+ 2844 3580
= 3581 2899
= 3580 1
+ 17 2862
+ 2843 3584
spec 3323 2862 3331
+ 3023 2855
+ 2843 3587
+ 3570 2858
+ 2867 3589
= 3590 2906
= 3589 1
+ 2843 3348
spec 3323 2845 3331
+ 2843 3351
+ 2867 3353
= 3596 2906
refl 3595
law 3598
subst 3597 3351 3348 3380 3599
+ 3570 1
+ 2867 3306
= 3601 3602
spec 3404 2844 3405
spec 3603 2855 3604
subst 3592 3595 3593 3600 3605
subst 3592 3593 3584 3594 3606
refl 3588
law 3608
subst 3591 3587 3584 3607 3609
+ 3571 1
+ 2867 3601
= 3611 3612
spec 3404 3023 3405
spec 3613 2855 3614
subst 3583 3588 3585 3610 3615
subst 3583 3585 3575 3586 3616
refl 3579
law 3618
subst 3582 3578 3575 3617 3619
+ 3572 1
+ 2844 3611
= 3621 3622
spec 2999 3567 3000
spec 3623 2855 3624
subst 3574 3579 3576 3620 3625
subst 3574 3576 2865 3577 3626
+ 3568 230
+ 3572 208
= 3629 3621
refl 3628
law 3631
subst 3630 230 2855 3267 3632
= 2670 3454
= 215 1
* 2855 2855
* 2858 2858
= 3637 1
+ 2980 3023
spec 2994 3023 3001
+ 3087 3027
+ 3089 3030
= 3642 1
+ 2980 3027
+ 2983 3030
= 3645 2992
refl 3644
law 3647
subst 3646 3027 3023 3062 3648
= 3642 3066
refl 3641
law 3651
subst 3650 3087 2980 3106 3652
subst 3643 3644 3639 3649 3653
spec 3129 2855 3135
subst 3638 3641 3639 3654 3655
subst 3638 3639 3568 3640 3656
* 2855 230
* 2858 208
= 3659 3127
refl 3658
law 3661
subst 3660 230 2855 3267 3662
* 1 208
= 215 3664
refl 231
law 3666
subst 3665 230 2855 3267 3667
subst 3635 3658 3636 3663 3668
subst 3635 3636 3568 3657 3669
refl 2705
law 3671
subst 3634 231 3568 3670 3672
subst 3566 3628 3569 3633 3673
subst 3566 3569 2865 3627 3674
refl 2706
law 3676
subst 3565 2705 2865 3675 3677
subst 3456 3547 3457 3564 3678
subst 3456 3457 3284 3546 3679
refl 2837
law 3681
subst 3455 2706 3284 3680 3682
subst 2841 3448 3285 3453 3683
subst 2841 3285 2852 3447 3684
subst 2841 2852 2833 3283 3685
mp 2838 2839 3686
intro 3687
mp 2806 2836 3688
+ 219 1
= 3690 220
imp 3691 89
all 3692
imp 3693 89
= 2798 219
imp 3695 89
all 3696
imp 3697 89
= 2812 231
imp 3699 89
all 3700
imp 3701 89
+ 231 1
= 3703 5
imp 3704 89
all 3705
imp 3706 89
imp 3707 2816
imp 3702 3708
* 2605 2605
+ 3710 1
= 3711 17
imp 3712 89
all 3713
imp 3714 89
= 3711 5
imp 3716 89
all 3717
imp 3718 89
imp 109 3719
imp 3715 3720
all 3721
spec 126 2833 568
spec 3722 233 3723
spec 3709 234 3724
= 2593 230
imp 3726 89
all 3727
imp 3728 89
* 230 5
= 2812 3730
imp 3731 89
all 3732
imp 3733 89
imp 2646 3734
imp 3729 3735
= 2606 208
imp 3737 89
all 3738
imp 3739 89
* 2605 17
+ 3741 1
* 208 5
= 3742 3743
imp 3744 89
all 3745
imp 3746 89
imp 109 3747
imp 3740 3748
all 3749
s 428
+ 3751 1
= 3752 113
imp 3753 89
all 3754
imp 3755 89
* 3751 17
+ 3757 1
= 3758 149
imp 3759 89
all 3760
imp 3761 89
imp 109 3762
imp 3756 3763
all 3764
all 3765
spec 158 2497 568
spec 3766 8 3767
spec 3750 2497 3768
spec 3736 8 3769
mp 214 3770 568
mp 214 3771 568
mp 3698 3725 3772
= 3703 2412
imp 3774 89
all 3775
imp 3776 89
spec 103 233 568
spec 3777 5 3778
mp 3694 3773 3779
mp 2802 3689 3780
mp 2676 2796 3781
intro 3782
gen 3783
gen 3784
gen 3785
gen 3786
mp 229 2669 3787
intro 3788
= 161 17
imp 3790 89
all 3791
imp 3792 89
spec 173 5 568
= 392 17
imp 3795 89
all 3796
imp 3797 89
imp 109 2280
imp 3798 3799
= 260 17
imp 3801 89
all 3802
imp 3803 89
= 260 5
imp 3805 89
all 3806
imp 3807 89
imp 109 3808
imp 3804 3809
all 3810
spec 126 6 568
spec 3811 1 3812
spec 3800 5 3813
imp 244 2280
imp 122 3815
spec 202 5 568
spec 3816 1 3817
mp 109 3818 568
mp 179 3819 568
mp 178 3814 3820
mp 196 3821 568
mp 3793 3794 3822
intro 3823
dne 3824
intro 3825
intro 3826
gen 3827
gen 3828
mp 207 3789 3829
intro 3830
spec 190 1 568
mp 184 3832 568
= 260 113
imp 3834 89
all 3835
imp 3836 89
spec 3835 1 568
+ 259 5
= 3839 1
= 1 113
= 1 134
refl 136
law 3843
subst 3842 136 17 568 3844
refl 17
law 3846
subst 3841 17 136 3845 3847
= 3839 129
subst 1808 5 185 568 1944
+ 51 1787
+ 113 185
+ 128 6
= 1 3853
= 3853 1
+ 128 2960
= 3856 1
+ 51 2397
= 3858 2880
spec 3239 1 3240
refl 3226
law 3861
subst 3859 114 1787 3860 3862
spec 3508 1 3509
subst 3857 3226 3851 3863 3864
= 3853 129
= 6 1
+ 1 51
spec 15 1 568
spec 14 51 3869
+ 5 51
= 1 3871
= 3871 1
+ 1 0
s 3874
+ 5 0
s 3876
= 3877 185
add0 1
law 3879
refl 3875
law 3881
subst 3878 3874 1 3880 3882
addS 1 0
law 3884
subst 3873 3875 185 3883 3885
refl 3868
law 3887
subst 3872 3868 185 3886 3888
subst 3867 3868 2880 3870 3889
refl 3852
law 3891
subst 3866 185 2880 3890 3892
subst 3855 3225 3851 3865 3893
subst 3854 3852 3851 3894 3892
+ 3223 1
+ 51 128
+ 3897 5
= 3898 1
+ 3897 1
= 3900 3507
spec 2964 113 2965
spec 3901 1 3902
subst 3899 3226 3851 3863 3903
= 3839 13
= 259 1
= 1 3236
= 3236 1
+ 113 0
s 3909
+ 128 0
s 3911
= 3912 185
add0 113
law 3914
refl 3910
law 3916
subst 3913 3909 113 3915 3917
addS 113 0
law 3919
subst 3908 3910 282 3918 3920
refl 3234
law 3922
subst 3907 3234 282 3921 3923
subst 3906 3234 3223 3241 3924
refl 392
law 3926
subst 3905 282 3223 3925 3927
subst 3840 3896 3851 3904 3928
subst 3840 3851 3852 3895 3929
subst 3849 185 5 3850 3930
subst 3840 136 17 3848 3931
mp 3795 3838 3932
intro 3933
mp 3837 568 3934
intro 3935
gen 3936
mp 188 3833 3937
intro 3938
dne 3939
mp 3798 568 3940
intro 3941
= 113 1
= 113 114
subst 1807 1 0 568 1947
= 1 3909
+ 17 0
add0 17
law 3948
refl 3947
law 3950
subst 3946 3947 17 3949 3951
subst 3944 0 1 3945 3952
subst 3943 25 5 568 3953
mp 37 568 3954
intro 3955
dne 3956
mp 3798 568 3957
intro 3958
mp 184 3942 3959
intro 3960
dne 3961
mp 3798 568 3962
intro 3963
gen 3964
mp 108 568 3965
intro 3966
dne 3967
intro 3968
intro 3969
gen 3970
gen 3971
mp 203 3831 3972
intro 3973
imp 178 89
= 8 160
imp 3976 89
all 3977
imp 3978 89
imp 3975 3979
all 3980
imp 198 3981
all 3982
imp 97 89
= 8 0
imp 3985 89
all 3986
imp 3987 89
imp 3984 3988
all 3989
ind 198
spec 97 1 568
mp 97 568 3992
intro 3993
dne 3994
intro 3995
gen 3996
mp 3990 3991 3997
= 25 282
imp 3999 89
all 4000
imp 4001 89
= 8 259
imp 4003 89
all 4004
imp 4005 89
spec 167 1 568
spec 166 17 4007
= 129 5
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
= 8 128
imp 4014 89
all 4015
imp 4016 89
imp 4013 4017
spec 4018 1 568
= 260 6
imp 4020 89
all 4021
imp 4022 89
imp 4012 4023
spec 167 17 568
spec 4024 1 4025
mp 122 4026 568
subst 3808 185 5 3850 4027
mp 3798 568 4028
intro 4029
mp 2366 4019 4030
mp 1812 4008 4031
subst 4006 185 5 3850 4032
mp 4002 568 4033
intro 4034
gen 4035
mp 188 3833 4036
intro 4037
dne 4038
mp 3979 568 4039
intro 4040
= 8 282
imp 4042 89
all 4043
imp 4044 89
spec 97 6 568
subst 4045 0 1 3945 4046
mp 3979 568 4047
intro 4048
mp 184 4041 4049
intro 4050
dne 4051
intro 4052
gen 4053
intro 4054
gen 4055
mp 3983 3998 4056
mp 199 3974 4057
intro 4058
= 185 0
imp 4060 89
= 6 185
imp 4062 89
all 4063
imp 4064 89
imp 4061 4065
imp 190 4066
all 4067
= 0 0
imp 4069 89
= 0 185
imp 4071 89
all 4072
imp 4073 89
imp 4070 4074
ind 190
refl 0
law 4077
mp 4069 568 4078
intro 4079
dne 4080
intro 4081
mp 4075 4076 4082
= 185 185
spec 4063 1 568
refl 185
law 4086
mp 4084 4085 4087
intro 4088
intro 4089
intro 4090
gen 4091
mp 4068 4083 4092
mp 191 4059 4093
intro 4094
mp 178 3814 568
spec 111 1 568
spec 110 5 4097
subst 1808 5 1 568 1944
mp 1807 4098 4099
mp 196 4096 4100
mp 3793 3794 4101
intro 4102
intro 4103
gen 4104
gen 4105
mp 182 4095 4106
intro 4107
nz 1
law 4109
+ 5 185
= 4111 3876
+ 1 6
= 4113 3874
= 6 0
imp 4114 4115
+ 1 160
= 4117 13
= 160 5
imp 4118 4119
all 4120
spec 46 185 568
spec 4121 0 4122
spec 4116 5 4123
+ 17 6
= 4125 1
+ 160 5
= 4127 1
= 1 3947
add0 5
law 4130
refl 3876
law 4132
subst 4129 3876 5 4131 4133
subst 4128 5 3876 4134 568
+ 51 13
= 1 4127
+ 588 5
= 4138 1
+ 51 18
= 4140 2880
= 25 42
spec 15 5 568
spec 4142 1 4143
refl 2962
law 4145
subst 4141 8 13 4144 4146
+ 588 1
+ 51 25
= 4148 4149
spec 2964 5 2965
spec 4150 1 4151
subst 4139 2962 4136 4147 4152
= 4127 13
= 160 1
spec 4142 51 4143
+ 17 51
= 1 4157
= 4157 1
s 3947
= 4160 185
refl 3877
law 4162
subst 4161 3876 5 4131 4163
addS 5 0
law 4165
subst 4159 3877 6 4164 4166
refl 3871
law 4168
subst 4158 3871 6 4167 4169
subst 4155 3871 2960 4156 4170
refl 7
law 4172
subst 4154 6 2960 4171 4173
subst 4128 2961 4136 4153 4174
subst 4137 7 4136 4175 4173
+ 5 2880
+ 17 2960
= 4178 1
+ 17 2880
= 4180 4149
+ 113 8
+ 5 114
= 4182 4183
all 4184
spec 34 5 568
spec 4185 51 4186
spec 4181 1 4187
subst 4179 2962 4136 4147 4188
= 4125 25
refl 4111
law 4191
subst 4190 185 2880 3890 4192
subst 4126 4177 4136 4189 4193
subst 4126 4136 7 4176 4194
subst 4126 7 3876 4135 4195
mp 4112 4124 4196
mp 4060 4110 4197
mp 89 568 4198
intro 4199
gen 4200
mp 171 568 4201
intro 4202
dne 4203
intro 4204
gen 4205
mp 174 4108 4206
intro 4207
= 392 160
imp 4209 89
all 4210
imp 4211 89
spec 4210 1 568
+ 282 5
= 4214 185
= 1 136
refl 25
law 4217
subst 4216 25 5 568 4218
subst 1808 5 25 4219 1944
= 4214 1
+ 51 42
s 25
s 136
= 1 4224
= 4224 1
+ 42 51
+ 5 113
+ 4228 51
= 4229 1
+ 1 588
= 4177 2962
spec 34 1 568
spec 33 51 4233
spec 4232 17 4234
+ 1 4157
+ 5 3234
= 4237 8
= 114 1787
spec 15 17 568
spec 4239 51 4240
refl 4236
law 4242
subst 4238 4157 588 4241 4243
+ 4228 1
= 4245 4183
spec 23 1 568
spec 22 17 4247
spec 4246 51 4248
subst 4230 4236 4231 4244 4249
subst 4230 4231 4222 4235 4250
s 42
= 1 4229
+ 42 0
s 4254
+ 4228 0
s 4256
= 4257 185
add0 42
law 4259
refl 4255
law 4261
subst 4258 4254 42 4260 4262
addS 42 0
law 4264
subst 4230 4255 4252 4263 4265
refl 4227
law 4267
subst 4253 4227 4252 4266 4268
= 4224 185
spec 4239 1 4240
refl 4223
law 4272
subst 4270 25 42 4271 4273
subst 4226 4252 4227 4269 4274
subst 4226 4227 4222 4251 4275
subst 4225 4223 4222 4276 4273
+ 3223 5
= 4278 1
+ 51 136
= 4280 2880
refl 4149
law 4282
subst 4281 25 42 4271 4283
= 3896 3226
spec 2964 17 2965
spec 4285 1 4286
subst 4279 4149 4222 4284 4287
= 4214 13
= 282 1
= 1 3234
= 3234 1
= 3910 185
refl 4160
law 4294
subst 4293 3947 17 3949 4295
addS 17 0
law 4297
subst 4292 4160 160 4296 4298
refl 4157
law 4300
subst 4291 4157 160 4299 4301
subst 4290 4157 588 4241 4302
refl 161
law 4304
subst 4289 160 588 4303 4305
subst 4221 4148 4222 4288 4306
subst 4221 4222 4223 4277 4307
subst 4215 25 5 4220 4308
mp 162 4213 4309
intro 4310
mp 4212 568 4311
intro 4312
gen 4313
mp 108 568 4314
intro 4315
dne 4316
intro 4317
gen 4318
gen 4319
mp 168 4208 4320
intro 4321
* 261 113
+ 4323 1
= 4324 147
imp 4325 89
all 4326
imp 4327 89
* 427 128
+ 4329 1
= 4330 4323
imp 4331 89
all 4332
imp 4333 89
* 5 113
+ 4335 3042
+ 4323 4336
= 4337 147
spec 4332 4336 568
* 17 128
+ 4340 64
+ 4329 4341
* 1 113
= 4342 4343
= 1 2446
refl 2499
law 4346
subst 4345 2499 128 568 4347
subst 1753 128 2499 4348 1755
* 2446 5
+ 4340 4350
+ 4329 4351
* 2446 1
= 4352 4353
= 1 2397
subst 4355 114 17 568 2405
subst 3841 17 114 4356 3847
= 4352 1
* 1 261
* 113 261
+ 4335 4360
+ 4359 4361
+ 64 4362
* 2499 114
* 2446 2397
= 1 4365
= 4365 1
+ 5 261
* 4368 1787
+ 17 427
+ 5 128
* 4370 4371
= 4372 1
+ 64 4335
+ 4359 4360
+ 4374 4375
* 5 17
+ 4377 4340
* 5 427
* 128 427
+ 4379 4380
+ 4378 4381
= 4382 1
+ 4335 4375
+ 64 4384
+ 4340 4381
+ 4377 4386
+ 4377 1
= 4387 4388
+ 4379 1
+ 4340 4390
+ 4340 1
+ 4379 4392
= 4391 4393
+ 4360 8
+ 4360 1
+ 5 4396
= 4395 4397
all 4398
spec 34 4335 568
spec 4399 4359 4400
spec 4394 4360 4401
refl 4385
law 4403
subst 4389 4384 4362 4402 4404
+ 4378 1
+ 4377 4392
= 4406 4407
+ 2843 5
+ 4409 1
+ 2843 8
= 4410 4411
all 4412
spec 23 64 568
spec 4413 4335 4414
spec 4408 4375 4415
subst 4383 4385 4363 4405 4416
* 5 1787
* 261 1787
+ 4418 4419
* 17 4371
* 427 4371
+ 4421 4422
= 4423 1
+ 4374 4419
+ 4378 4422
= 4426 4406
= 4422 1
+ 3055 4323
* 427 5
+ 4430 4329
= 4431 1
+ 4359 4323
+ 4379 4329
= 4434 4390
* 427 1
* 1 427
= 4436 4437
spec 66 261 568
spec 4438 113 4439
refl 4433
law 4441
subst 4435 4323 4360 4440 4442
+ 1 4329
= 4431 4444
spec 4438 1 4439
refl 4429
law 4447
subst 4445 3055 4359 4446 4448
subst 4432 4433 4375 4443 4449
* 427 8
+ 4430 4436
= 4451 4452
* 426 8
* 426 5
* 426 1
+ 4455 4456
= 4454 4457
all 4458
spec 74 261 568
spec 4459 1 4460
spec 4453 113 4461
subst 4428 4429 4375 4450 4462
refl 4425
law 4464
subst 4427 4419 4375 4463 4465
+ 1 4422
= 4423 4467
= 4421 1
+ 59 4335
+ 69 4340
+ 1 4340
= 4471 4472
* 1 17
= 70 4474
spec 66 5 568
spec 4475 1 4476
refl 4470
law 4478
subst 4473 59 64 4477 4479
* 113 8
+ 149 3096
= 4481 4482
all 4483
spec 74 5 568
spec 4484 1 4485
spec 72 113 4486
subst 4469 4470 4374 4480 4487
refl 4420
law 4489
subst 4468 4418 4374 4488 4490
subst 4424 4425 4376 4466 4491
* 4370 1
+ 70 4436
= 4493 4494
* 136 1
+ 3096 59
= 4496 4497
all 4498
spec 80 5 568
spec 4499 261 4500
spec 4495 1787 4501
subst 4373 4420 4376 4492 4502
subst 4373 4376 4363 4417 4503
* 4368 114
* 4370 2397
= 4506 4493
refl 4505
law 4508
subst 4507 114 1787 3860 4509
* 1 2397
= 4365 4511
+ 427 1
+ 1 427
= 4513 4514
spec 15 261 568
spec 4515 5 4516
refl 4364
law 4518
subst 4512 2499 4368 4517 4519
subst 4367 4505 4369 4510 4520
subst 4367 4369 4363 4504 4521
subst 4366 4364 4363 4522 4519
+ 4359 4335
+ 64 4524
+ 4360 4525
+ 4379 4340
+ 4377 4527
+ 4380 4528
= 4529 1
+ 4360 4524
+ 64 4531
+ 4380 4527
+ 4377 4533
= 4534 4388
= 4533 1
+ 4360 4335
+ 4359 4537
+ 4380 4340
+ 4379 4539
= 4540 4390
+ 4380 1
+ 1 4380
= 4542 4543
spec 15 4360 568
spec 4544 4335 4545
refl 4538
law 4547
subst 4541 4537 4361 4546 4548
+ 4380 4390
+ 4379 4542
= 4550 4551
* 261 426
+ 4553 8
+ 4553 1
+ 5 4555
= 4554 4556
all 4557
spec 34 4360 568
spec 4558 4359 4559
spec 4552 4335 4560
subst 4536 4538 4362 4549 4561
refl 4532
law 4563
subst 4535 4531 4362 4562 4564
+ 4380 4388
+ 4377 4542
= 4566 4567
spec 4558 64 4559
spec 4568 4524 4569
subst 4530 4532 4363 4565 4570
* 2499 1
+ 4335 4572
+ 4360 4573
+ 4380 4351
= 4575 4542
= 4351 1
+ 64 4359
+ 4335 4578
+ 4377 4379
+ 4340 4580
= 4581 1
+ 4335 4359
+ 64 4583
+ 4340 4379
+ 4377 4585
= 4586 4388
= 4392 4472
spec 15 4335 568
spec 4588 4359 4589
refl 4584
law 4591
subst 4587 4583 4524 4590 4592
+ 4340 4388
= 4594 4407
spec 4399 64 4400
spec 4595 4359 4596
subst 4582 4584 4525 4593 4597
= 4351 4392
= 4350 1
* 4368 1
* 4370 5
= 4602 1
+ 59 3055
+ 69 4430
= 4605 1
+ 64 3055
+ 4377 4430
= 4608 4388
refl 4607
law 4610
subst 4609 3055 4359 4446 4611
+ 1 4430
= 4605 4613
refl 4604
law 4615
subst 4614 59 64 4477 4616
subst 4606 4607 4578 4612 4617
spec 4495 1 4501
subst 4603 4604 4578 4618 4619
= 4350 64
refl 4572
law 4622
subst 4621 2499 4368 4517 4623
subst 4600 4601 4578 4620 4624
refl 4573
law 4626
subst 4599 4572 4578 4625 4627
subst 4577 4579 4525 4598 4628
refl 4574
law 4630
subst 4576 4573 4525 4629 4631
+ 1 4351
= 4352 4633
+ 4323 4573
refl 4635
law 4636
subst 4634 4323 4360 4440 4637
subst 4358 4574 4526 4632 4638
subst 4358 4526 4363 4571 4639
subst 4358 4363 4364 4523 4640
subst 4354 114 17 4357 4641
subst 4344 2499 128 4349 4642
mp 4338 4339 4643
intro 4644
mp 4334 568 4645
intro 4646
gen 4647
mp 117 568 4648
intro 4649
dne 4650
mp 4328 568 4651
intro 4652
gen 4653
mp 132 568 4654
intro 4655
dne 4656
intro 4657
intro 4658
gen 4659
gen 4660
gen 4661
gen 4662
mp 159 4322 4663
intro 4664
+ 2511 1
= 4666 134
imp 4667 89
all 4668
imp 4669 89
+ 427 128
+ 4671 1
= 4672 2511
imp 4673 89
all 4674
imp 4675 89
+ 2511 8
= 4677 134
spec 4674 8 568
+ 4671 18
= 4680 1787
+ 2446 1
= 4680 4682
= 4680 1
+ 113 261
+ 5 4685
+ 1 4686
+ 2499 114
+ 2446 2397
= 1 4689
= 4689 1
+ 4368 1787
+ 4370 4371
= 4693 1
+ 1 4685
+ 5 4695
spec 4185 1 4186
spec 32 4685 4697
+ 261 1787
+ 5 4699
+ 427 4371
+ 17 4701
= 4702 25
= 4701 1
+ 1 2511
+ 5 4671
= 4706 8
spec 4515 113 4516
refl 4705
law 4709
subst 4707 2511 4685 4708 4710
+ 427 8
+ 5 4513
= 4712 4713
+ 426 8
+ 426 1
+ 5 4716
= 4715 4717
all 4718
spec 34 261 568
spec 4719 1 4720
spec 4714 113 4721
subst 4704 4705 4695 4711 4722
refl 4700
law 4724
subst 4703 4699 4695 4723 4725
+ 4370 1
+ 17 4513
= 4727 4728
+ 136 1
= 4730 4182
all 4731
spec 23 5 568
spec 4732 261 4733
spec 4729 1787 4734
subst 4694 4700 4696 4726 4735
subst 4694 4696 4687 4698 4736
+ 4368 114
+ 4370 2397
= 4739 4727
refl 4738
law 4741
subst 4740 114 1787 3860 4742
+ 1 2397
= 4689 4744
refl 4688
law 4746
subst 4745 2499 4368 4517 4747
subst 4691 4738 4692 4743 4748
subst 4691 4692 4687 4737 4749
subst 4690 4688 4687 4750 4747
+ 4685 13
+ 128 427
+ 5 17
+ 4753 4754
= 4755 1
+ 1 4368
+ 113 4757
+ 5 4370
+ 128 4759
= 4760 1
+ 113 4368
+ 1 4762
+ 128 4370
+ 5 4764
= 4765 8
+ 128 25
+ 17 129
= 4767 4768
spec 2914 5 2915
spec 4769 261 4770
refl 4763
law 4772
subst 4766 4762 4686 4771 4773
spec 2914 1 2915
spec 3229 4368 4775
subst 4761 4763 4687 4774 4776
+ 261 13
+ 113 4778
+ 427 4754
+ 128 4780
= 4781 129
= 4780 1
+ 1 2499
+ 5 2446
= 4785 8
refl 4784
law 4787
subst 4786 2499 4368 4517 4788
spec 4714 5 4721
subst 4783 4784 4757 4789 4790
refl 4779
law 4792
subst 4782 4778 4757 4791 4793
+ 4753 1
+ 128 4513
= 4795 4796
spec 3389 261 3390
spec 4797 13 4798
subst 4756 4779 4758 4794 4799
subst 4756 4758 4687 4777 4800
+ 4685 8
+ 4753 18
= 4803 4795
refl 4802
law 4805
subst 4804 8 13 4144 4806
+ 1 18
= 4680 4808
refl 4677
law 4810
subst 4809 2511 4685 4708 4811
subst 4684 4802 4752 4807 4812
subst 4684 4752 4687 4801 4813
subst 4684 4687 4688 4751 4814
subst 4683 114 17 4357 4815
subst 4681 2499 128 4349 4816
mp 4678 4679 4817
intro 4818
mp 4676 568 4819
intro 4820
gen 4821
mp 117 568 4822
intro 4823
dne 4824
mp 4670 568 4825
intro 4826
gen 4827
mp 132 568 4828
intro 4829
dne 4830
intro 4831
intro 4832
gen 4833
gen 4834
gen 4835
gen 4836
mp 146 4665 4837
intro 4838
= 129 17
imp 4840 89
all 4841
imp 4842 89
= 2740 113
imp 4844 89
all 4845
imp 4846 89
= 2947 17
spec 4845 8 568
+ 261 18
= 4850 1
= 4850 13
+ 261 17
= 1 4853
refl 2397
law 4855
subst 4854 2397 113 568 4856
subst 2399 113 2397 4857 2401
+ 1 4371
+ 4853 5
= 1 4860
= 4860 1
+ 4371 1
+ 17 261
+ 4864 5
= 4865 1
+ 5 1786
spec 32 128 4697
+ 17 2499
= 4869 25
= 2740 1791
spec 15 128 568
spec 4871 1 4872
refl 3228
law 4874
subst 4870 129 1786 4873 4875
+ 4864 1
+ 17 2740
= 4877 4878
spec 4732 128 4733
spec 4879 1 4880
subst 4866 3228 4867 4876 4881
subst 4866 4867 4859 4868 4882
= 4860 13
spec 4871 5 4872
refl 2946
law 4886
subst 4884 2397 4371 4885 4887
subst 4862 4863 4859 4883 4888
subst 4861 2946 4859 4889 4887
+ 128 13
+ 261 4754
= 4892 1
+ 5 4853
= 4894 8
refl 4744
law 4896
subst 4895 2397 4371 4885 4897
all 4714
spec 34 128 568
spec 4899 1 4900
spec 2913 5 4901
subst 4893 4744 4859 4898 4902
= 4850 2740
refl 2947
law 4905
subst 4904 8 13 4144 4906
subst 4851 4891 4859 4903 4907
subst 4851 4859 2946 4890 4908
subst 4852 2397 113 4858 4909
subst 4851 114 17 4357 4910
mp 4848 4849 4911
intro 4912
mp 4847 568 4913
intro 4914
gen 4915
mp 117 568 4916
intro 4917
dne 4918
mp 4843 568 4919
intro 4920
gen 4921
mp 117 568 4922
intro 4923
dne 4924
intro 4925
intro 4926
gen 4927
gen 4928
gen 4929
mp 127 4839 4930
intro 4931
= 3876 1
spec 107 0 568
= 3947 1
subst 4935 5 1 568 4131
mp 4933 4934 4936
intro 4937
intro 4938
gen 4939
gen 4940
mp 112 4932 4941
intro 4942
= 8 8
spec 100 1 568
mp 4944 4945 2430
intro 4946
gen 4947
gen 4948
mp 104 4943 4949
intro 4950
spec 95 1 568
spec 3 1 568
mp 3 4952 4953
intro 4954
gen 4955
mp 98 4951 4956
intro 4957
= 3874 1
spec 90 0 568
mp 4959 4960 3880
intro 4961
gen 4962
mp 93 4958 4963
intro 4964
* 69 185
* 5 185
* 17 4967
= 4966 4968
imp 84 4969
all 4970
* 59 0
* 1 0
* 5 4973
= 4972 4974
ind 84
* 69 0
= 4977 1
* 5 0
* 17 0
= 4980 70
= 1 4979
mul0 1
law 4983
refl 4973
law 4985
subst 4982 4973 0 4984 4986
refl 4979
law 4988
subst 4981 0 4973 4987 4989
= 1 4980
mul0 5
law 4992
subst 4991 4979 0 4993 4989
subst 560 4979 4974 4990 4994
mul0 59
law 4996
subst 4978 0 4974 4995 4997
mp 4975 4976 4998
* 443 6
= 5000 1
+ 82 69
* 443 5
+ 5003 443
= 5004 1
+ 83 69
* 113 69
+ 5007 443
= 5008 1
+ 59 5
* 17 5010
+ 69 17
* 113 5012
= 5013 3096
* 17 6
= 1 5015
mulS 5 1
law 5017
refl 4967
law 5019
subst 5016 4967 5010 5018 5020
refl 5011
law 5022
subst 5014 5010 4967 5021 5023
= 1 5013
+ 69 1
* 113 5026
+ 5007 3096
= 5027 5028
spec 3103 59 3104
spec 5029 5 5030
subst 5025 5011 5006 5031 5023
subst 5009 5011 4968 5024 5032
+ 1 443
= 5004 5034
refl 5002
law 5036
subst 5035 82 83 568 5037
subst 5005 5006 4968 5033 5038
mulS 69 1
law 5040
subst 5001 5002 4968 5039 5041
intro 5042
gen 5043
mp 4971 4999 5044
gen 5045
gen 5046
mp 87 4965 5047
intro 5048
= 3730 1
* 1 18
* 5 230
= 5052 1
+ 4474 64
+ 4335 4377
= 5055 1
+ 70 64
+ 149 4377
+ 149 1
= 5058 5059
spec 66 1 568
spec 65 5 5061
refl 5057
law 5063
subst 5060 64 59 5062 5064
+ 1 4377
= 5055 5066
spec 65 17 5061
refl 5054
law 5069
subst 5067 4474 70 5068 5070
subst 5056 5057 77 5065 5071
* 5 114
+ 4335 59
= 5073 5074
spec 74 1 568
spec 73 17 5076
spec 5075 5 5077
subst 5053 5054 77 5072 5078
* 230 1
* 1 230
= 5080 5081
spec 66 18 568
spec 5082 1 5083
subst 5050 5051 77 5079 5084
gen 5085
gen 5086
gen 5087
mp 81 5049 5088
intro 5089
* 17 4111
* 17 185
+ 69 5092
= 5091 5093
imp 72 5094
all 5095
* 5 3874
+ 59 4979
= 5097 5098
ind 72
* 17 3876
= 5101 1
= 69 1
+ 59 0
+ 69 0
= 5105 5026
refl 5104
law 5107
subst 5106 0 4979 4994 5108
= 1 5105
add0 59
law 5111
subst 5110 5104 59 5112 5108
subst 5103 5104 5098 5109 5113
= 5101 70
refl 5097
law 5116
subst 5115 3874 1 3880 5117
subst 5102 59 5098 5114 5118
mp 5099 5100 5119
* 113 4125
= 5121 1
* 17 9
* 113 2491
= 5124 1
+ 68 17
* 113 18
+ 5127 113
= 5128 1
+ 71 17
+ 443 149
+ 5131 113
= 5132 1
+ 70 17
+ 69 5134
+ 149 113
+ 443 5136
+ 443 1
= 5137 5138
* 113 6
= 1 5140
mulS 17 1
law 5142
refl 5092
law 5144
subst 5141 5092 5134 5143 5145
refl 5135
law 5147
subst 5139 5134 5092 5146 5148
+ 5131 1
+ 443 5059
= 5150 5151
+ 3038 5
+ 5153 1
+ 3038 8
= 5154 5155
all 5156
spec 23 69 568
spec 5157 70 5158
spec 5152 17 5159
subst 5133 5135 5093 5149 5160
= 5128 1787
refl 5126
law 5163
subst 5162 68 71 568 5164
subst 5129 5130 5093 5161 5165
mulS 17 8
law 5167
subst 5125 5126 5093 5166 5168
= 5121 3096
addS 5 1
law 5171
refl 5091
law 5173
subst 5170 4111 9 5172 5174
subst 5122 5123 5093 5169 5175
intro 5176
gen 5177
mp 5096 5120 5178
gen 5179
gen 5180
mp 75 5090 5181
intro 5182
* 185 5
= 4967 5184
imp 65 5185
all 5186
= 4973 48
ind 65
= 4979 1
* 0 5
= 1 5191
spec 49 1 568
refl 48
law 5194
subst 5192 48 0 5193 5195
subst 5190 0 48 5196 4984
mp 5188 5189 5197
= 5015 1
= 5012 1
+ 64 5
* 6 17
= 1 5202
spec 62 1 568
spec 61 5 5204
refl 5184
law 5206
subst 5203 5184 5201 5205 5207
= 5012 42
refl 5010
law 5210
subst 5209 59 64 568 5211
subst 5200 5201 5184 5208 5212
subst 5199 5010 5184 5213 5018
intro 5214
gen 5215
mp 5187 5198 5216
gen 5217
mp 67 5183 5218
intro 5219
* 6 185
+ 4967 185
= 5221 5222
imp 61 5223
all 5224
* 185 0
+ 4973 0
= 5226 5227
ind 61
* 6 0
= 5230 1
+ 4979 0
= 1 5232
add0 4973
law 5234
refl 5227
law 5236
subst 5233 5227 4973 5235 5237
subst 560 4973 5227 5238 4987
mul0 185
law 5240
subst 5231 0 5227 5239 5241
mp 5228 5229 5242
* 160 6
= 5244 1
+ 58 6
* 160 5
+ 5247 160
= 5248 1
+ 60 6
+ 69 5
+ 5251 160
= 5252 1
+ 60 5
s 5254
+ 5251 17
s 5256
= 5257 1
+ 5010 1
s 5259
+ 5012 5
s 5261
= 5262 1
+ 5010 185
+ 5012 6
= 5265 4113
refl 5264
law 5267
subst 5266 5010 4967 5021 5268
= 1 5265
addS 5010 1
law 5271
subst 5270 5264 5260 5272 5268
subst 5263 5264 5222 5269 5273
= 5257 185
+ 5251 1
+ 5026 5
= 5276 5277
+ 443 5
+ 5279 1
+ 5138 5
= 5280 5281
all 5282
spec 29 59 568
spec 5283 1 5284
spec 5278 5 5285
refl 5255
law 5287
subst 5275 5254 5259 5286 5288
subst 5258 5260 5222 5274 5289
addS 60 5
law 5291
subst 5253 5255 5222 5290 5292
= 5248 4117
refl 5246
law 5295
subst 5294 58 60 568 5296
subst 5249 5250 5222 5293 5297
mulS 6 1
law 5299
subst 5245 5246 5222 5298 5300
intro 5301
gen 5302
mp 5225 5243 5303
gen 5304
mp 63 5220 5305
intro 5306
* 51 185
= 5308 185
imp 56 5309
all 5310
* 51 0
= 5312 0
ind 56
mul0 51
law 5315
mp 5313 5314 5316
* 51 6
= 5318 1
+ 55 51
+ 377 51
= 5321 1
+ 55 0
s 5323
+ 377 0
s 5325
= 5326 1
s 55
= 378 185
refl 5328
law 5330
subst 5329 55 1 568 5331
= 5326 185
add0 55
law 5334
refl 5324
law 5336
subst 5333 5323 55 5335 5337
subst 5327 5328 185 5332 5338
addS 55 0
law 5340
subst 5322 5324 185 5339 5341
mulS 51 1
law 5343
subst 5319 5320 185 5342 5344
intro 5345
gen 5346
mp 5311 5317 5347
mp 57 5307 5348
intro 5349
* 5 51
= 5351 1
+ 4973 1
+ 4979 5
= 5354 1
= 5354 13
refl 5353
law 5357
subst 5356 4973 0 4984 5358
subst 5355 2 1 4953 5359
mulS 1 0
law 5361
subst 5352 5353 1 5360 5362
gen 5363
mp 54 5350 5364
intro 5365
* 0 185
= 5367 0
imp 49 5368
all 5369
* 0 0
= 5371 0
ind 49
mul0 0
law 5374
mp 5372 5373 5375
* 0 6
= 5377 1
+ 48 0
+ 5191 0
= 5380 1
add0 48
law 5382
subst 5381 48 0 568 5383
mulS 0 1
law 5385
subst 5378 5379 0 5384 5386
intro 5387
gen 5388
mp 5370 5376 5389
mp 50 5366 5390
intro 5391
= 114 25
imp 5393 1422
= 129 8
imp 5395 2390
all 5396
spec 40 17 568
spec 5397 5 5398
spec 5394 1 5399
= 136 1
= 4228 1
spec 14 5 3869
subst 5402 13 8 5403 568
subst 5401 42 8 5404 4271
mp 36 5400 5405
intro 5406
gen 5407
gen 5408
gen 5409
mp 47 5392 5410
intro 5411
+ 17 185
= 5413 4111
imp 5414 37
imp 38 5415
all 5416
= 3876 3874
imp 5418 105
ind 38
subst 4935 3874 1 3880 568
subst 243 3876 1 5421 4134
intro 5422
mp 5419 5420 5423
= 4223 9
inj 25 8
law 5426
+ 113 6
= 5428 1
subst 5429 4111 9 5172 568
= 1 5428
addS 17 1
law 5432
refl 5413
law 5434
subst 5431 5413 4223 5433 5435
subst 4226 5413 9 5430 5436
mp 5425 5427 5437
mp 36 568 5438
intro 5439
intro 5440
gen 5441
mp 5417 5424 5442
gen 5443
gen 5444
mp 41 5412 5445
intro 5446
+ 113 18
= 5448 1
+ 230 5
= 5450 1
+ 4754 1
+ 2855 1
+ 17 114
= 5453 5454
spec 4732 17 4733
spec 5455 1 5456
= 5450 13
spec 4239 5 4240
refl 19
law 5460
subst 5458 18 4754 5459 5461
subst 5451 5452 31 5457 5462
= 1 5450
+ 113 25
= 2539 5465
spec 2949 5 2950
spec 5466 1 5467
subst 5464 19 20 5468 5461
subst 5449 19 31 5463 5469
gen 5470
gen 5471
gen 5472
mp 35 5447 5473
intro 5474
+ 17 13
+ 136 17
= 1 5477
spec 2949 1 2950
spec 4731 5 5479
refl 26
law 5481
subst 5478 26 5476 5480 5482
= 5448 114
refl 20
law 5485
subst 5484 8 13 4144 5486
subst 5449 5476 26 5483 5487
subst 5451 20 26 5488 5468
gen 5489
gen 5490
gen 5491
mp 30 5475 5492
intro 5493
+ 18 185
+ 17 4111
= 5495 5496
imp 21 5497
all 5498
+ 8 0
+ 5 3874
= 5500 5501
ind 21
+ 18 0
= 5504 1
= 18 25
= 1 3876
refl 3874
law 5508
subst 5507 3874 1 3880 5509
subst 5506 1 3874 5510 2430
add0 8
law 5512
subst 5505 8 5501 5511 5513
mp 5502 5503 5514
+ 230 6
= 5516 1
s 19
s 5450
= 5519 1
s 20
s 5448
= 5522 1
+ 17 9
+ 113 2491
= 5525 114
= 1 4125
subst 5527 4111 9 5172 4192
refl 5524
law 5529
subst 5526 9 4111 5528 5530
= 1 5525
addS 17 8
law 5533
subst 5532 5524 5521 5534 5530
subst 5523 5524 5496 5531 5535
= 5519 185
refl 5518
law 5538
subst 5537 19 20 568 5539
subst 5520 5521 5496 5536 5540
addS 18 1
law 5542
subst 5517 5518 5496 5541 5543
intro 5544
gen 5545
mp 5499 5515 5546
gen 5547
gen 5548
mp 24 5494 5549
intro 5550
+ 185 5
= 4111 5552
imp 14 5553
all 5554
= 3874 2
ind 14
+ 0 5
= 1 5558
refl 2
law 5560
subst 5559 2 1 4953 5561
subst 4933 1 2 5562 3880
mp 5556 5557 5563
= 2491 1
s 13
+ 6 17
= 1 5567
spec 11 1 568
spec 10 5 5569
refl 5552
law 5571
subst 5568 5552 5566 5570 5572
= 2491 185
refl 9
law 5575
subst 5574 8 13 568 5576
subst 5565 5566 5552 5573 5577
subst 4126 9 5552 5578 5172
intro 5579
gen 5580
mp 5555 5564 5581
gen 5582
mp 16 5551 5583
intro 5584
+ 6 185
s 4111
= 5586 5587
imp 10 5588
all 5589
+ 185 0
= 5591 3875
ind 10
+ 6 0
= 5594 1
subst 4062 1 3874 5510 4087
add0 185
law 5597
subst 5595 185 3875 5596 5598
mp 5592 5593 5599
+ 160 6
= 5601 1
s 7
s 4127
= 5604 1
s 9
s 2491
= 5607 185
refl 5606
law 5609
subst 5608 9 4111 5528 5610
= 5604 185
refl 5603
law 5613
subst 5612 7 9 568 5614
subst 5605 5606 5587 5611 5615
addS 6 1
law 5617
subst 5602 5603 5587 5616 5618
intro 5619
gen 5620
mp 5590 5600 5621
gen 5622
mp 12 5585 5623
intro 5624
+ 0 185
= 5626 185
imp 3 5627
all 5628
= 601 0
ind 3
add0 0
law 5632
mp 5630 5631 5633
+ 0 6
= 5635 1
s 2
s 5558
= 5638 185
refl 5637
law 5640
subst 5639 2 1 568 5641
addS 0 1
law 5643
subst 5636 5637 185 5642 5644
intro 5645
gen 5646
mp 5629 5634 5647
mp 4 5625 5648"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = 0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, ((((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) → ((((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) → (((((n19 * n20) = 0) → ((((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) → (((((n21 * n22) = 0) → ((((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((Nat.succ 0) = n6) → ((((0 = n7) → ((((0 = n8) → ((0 = n9) → False)) → False) → False)) → False) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n12 : Nat, (((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = 0)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) ∧ ((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) ∧ (((n19 * n20) = 0) ∧ ((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) ∧ (((n21 * n22) = 0) ∧ (((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21))))))))))))))))))))))))) → (((Nat.succ 0) = n6) ∧ ((0 = n7) ∧ ((0 = n8) ∧ (0 = n9))))))))))))))) :=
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
