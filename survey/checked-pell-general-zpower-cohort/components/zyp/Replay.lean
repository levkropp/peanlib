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
v n4
* 0 1
z
= 2 3
v n3
v n2
* 5 6
= 7 3
v n1
v n0
* 9 10
= 11 3
* 5 5
* 6 6
+ 13 14
* 9 9
* 10 10
+ 16 17
* 1 18
* 10 9
+ 20 11
* 0 21
+ 19 22
+ 15 23
+ 24 3
* 6 5
+ 26 7
* 0 18
* 1 21
+ 28 29
+ 27 30
s 3
+ 31 32
= 25 33
s 5
+ 35 10
= 36 1
bot
imp 37 38
all 39
imp 40 38
s 9
+ 42 10
= 43 6
imp 44 38
all 45
imp 46 38
+ 32 3
* 48 48
+ 49 32
+ 3 3
* 51 51
+ 52 3
+ 50 53
* 54 54
+ 55 50
s 56
+ 57 10
* 32 9
s 59
= 58 60
imp 61 38
all 62
imp 63 38
* 10 60
+ 65 56
= 6 66
imp 67 38
all 68
imp 69 38
imp 70 38
imp 64 71
imp 72 38
v n6
+ 74 0
* 75 75
+ 76 74
+ 1 5
* 78 78
+ 79 1
+ 77 80
* 81 81
+ 82 77
s 83
+ 84 10
v n7
s 86
s 87
* 88 9
s 89
= 85 90
imp 91 38
all 92
imp 93 38
* 10 90
+ 95 83
= 6 96
imp 97 38
all 98
imp 99 38
imp 100 38
imp 94 101
imp 102 38
v n10
s 104
= 36 105
imp 106 38
all 107
imp 108 38
s 6
+ 110 10
* 35 1
s 112
= 111 113
imp 114 38
all 115
imp 116 38
* 10 113
+ 118 6
= 0 119
imp 120 38
all 121
imp 122 38
imp 123 38
imp 117 124
imp 125 38
s 35
* 127 1
s 128
= 43 129
imp 130 38
all 131
imp 132 38
* 10 129
+ 134 9
= 0 135
imp 136 38
all 137
imp 138 38
imp 139 38
imp 133 140
imp 141 38
v n9
+ 86 74
* 144 144
+ 145 86
+ 0 1
* 147 147
+ 148 0
+ 146 149
* 150 150
+ 151 146
= 143 152
v n8
+ 5 6
* 155 155
+ 156 5
+ 9 10
* 158 158
+ 159 9
+ 157 160
* 161 161
+ 162 157
= 154 163
v n21
* 86 165
v n20
* 74 167
+ 166 168
v n23
v n19
* 0 171
v n18
* 1 173
+ 172 174
* 170 175
v n22
* 1 171
* 0 173
+ 178 179
* 177 180
+ 176 181
+ 169 182
+ 183 6
* 74 165
* 86 167
+ 185 186
* 177 175
* 170 180
+ 188 189
+ 187 190
+ 191 5
= 184 192
* 86 171
* 74 173
+ 194 195
* 0 165
* 1 167
+ 197 198
+ 196 199
+ 200 10
* 74 171
* 86 173
+ 202 203
* 1 165
* 0 167
+ 205 206
+ 204 207
+ 208 9
= 201 209
imp 210 38
imp 12 211
imp 212 38
imp 213 38
imp 193 214
imp 215 38
imp 216 38
imp 8 217
imp 218 38
imp 219 38
imp 164 220
imp 221 38
imp 222 38
imp 153 223
imp 224 38
imp 225 38
all 226
imp 227 38
imp 228 38
all 229
imp 230 38
imp 231 38
all 232
imp 233 38
imp 234 38
all 235
imp 236 38
imp 237 38
all 238
imp 239 38
imp 240 38
all 241
imp 242 38
imp 243 38
all 244
imp 245 38
imp 246 38
all 247
imp 248 38
imp 142 249
imp 126 250
imp 109 251
all 252
all 253
all 254
imp 255 38
imp 103 256
imp 257 38
imp 258 38
imp 73 259
imp 260 38
imp 261 38
all 262
imp 263 38
imp 264 38
all 265
imp 266 38
imp 267 47
all 268
all 269
all 270
all 271
all 272
imp 47 273
imp 41 274
imp 34 275
imp 12 276
imp 8 277
imp 4 278
all 279
all 280
all 281
all 282
all 283
all 284
v n11
* 286 104
= 287 3
* 143 154
= 289 3
* 86 74
= 291 3
* 143 143
* 154 154
+ 293 294
* 86 86
* 74 74
+ 296 297
* 104 298
* 74 86
+ 300 291
* 286 301
+ 299 302
+ 295 303
+ 304 3
* 154 143
+ 306 289
* 286 298
* 104 301
+ 308 309
+ 307 310
+ 311 32
= 305 312
= 1 3
s 154
* 315 9
s 316
= 85 317
imp 318 38
all 319
imp 320 38
* 10 317
+ 322 83
= 6 323
imp 324 38
all 325
imp 326 38
imp 327 38
imp 321 328
imp 329 38
= 36 286
imp 331 38
all 332
imp 333 38
* 86 177
+ 335 185
v n24
+ 206 178
* 337 338
+ 198 172
* 170 340
+ 339 341
+ 336 342
+ 343 6
* 74 177
+ 345 166
* 170 338
* 337 340
+ 347 348
+ 346 349
+ 350 5
= 344 351
+ 186 202
* 0 177
+ 354 205
+ 353 355
+ 356 10
+ 168 194
* 1 177
+ 359 197
+ 358 360
+ 361 9
= 357 362
imp 363 38
imp 12 364
imp 365 38
imp 366 38
imp 352 367
imp 368 38
imp 369 38
imp 8 370
imp 371 38
imp 372 38
imp 164 373
imp 374 38
imp 375 38
imp 153 376
imp 377 38
imp 378 38
all 379
imp 380 38
imp 381 38
all 382
imp 383 38
imp 384 38
all 385
imp 386 38
imp 387 38
all 388
imp 389 38
imp 390 38
all 391
imp 392 38
imp 393 38
all 394
imp 395 38
imp 396 38
all 397
imp 398 38
imp 399 38
all 400
imp 401 38
imp 142 402
imp 126 403
imp 334 404
all 405
all 406
all 407
imp 408 38
imp 330 409
imp 410 38
imp 411 38
imp 73 412
imp 413 38
imp 414 38
all 415
imp 416 38
imp 417 38
all 418
imp 419 38
imp 314 420
= 0 3
+ 32 10
= 423 0
imp 424 38
all 425
imp 426 38
s 286
* 428 9
s 429
= 85 430
imp 431 38
all 432
imp 433 38
* 10 430
+ 435 83
= 6 436
imp 437 38
all 438
imp 439 38
imp 440 38
imp 434 441
imp 442 38
v n14
= 36 444
imp 445 38
all 446
imp 447 38
v n26
* 86 449
v n25
* 74 451
+ 450 452
v n28
* 0 337
* 1 170
+ 455 456
* 454 457
v n27
* 1 337
* 0 170
+ 460 461
* 459 462
+ 458 463
+ 453 464
+ 465 6
* 74 449
* 86 451
+ 467 468
* 459 457
* 454 462
+ 470 471
+ 469 472
+ 473 5
= 466 474
* 86 337
* 74 170
+ 476 477
* 0 449
* 1 451
+ 479 480
+ 478 481
+ 482 10
* 74 337
* 86 170
+ 484 485
* 1 449
* 0 451
+ 487 488
+ 486 489
+ 490 9
= 483 491
imp 492 38
imp 12 493
imp 494 38
imp 495 38
imp 475 496
imp 497 38
imp 498 38
imp 8 499
imp 500 38
imp 501 38
imp 164 502
imp 503 38
imp 504 38
imp 153 505
imp 506 38
imp 507 38
all 508
imp 509 38
imp 510 38
all 511
imp 512 38
imp 513 38
all 514
imp 515 38
imp 516 38
all 517
imp 518 38
imp 519 38
all 520
imp 521 38
imp 522 38
all 523
imp 524 38
imp 525 38
all 526
imp 527 38
imp 528 38
all 529
imp 530 38
imp 142 531
imp 126 532
imp 448 533
all 534
all 535
all 536
imp 537 38
imp 443 538
imp 539 38
imp 540 38
imp 73 541
imp 542 38
imp 543 38
all 544
imp 545 38
imp 546 38
all 547
imp 548 38
= 86 5
= 74 6
= 0 10
= 1 9
imp 553 38
imp 552 554
imp 555 38
imp 556 38
imp 551 557
imp 558 38
imp 559 38
imp 550 560
imp 561 38
imp 549 562
all 563
all 564
all 565
all 566
imp 427 567
imp 422 568
imp 569 38
imp 421 570
imp 571 38
s 143
+ 573 10
= 574 104
imp 575 38
all 576
imp 577 38
+ 87 10
= 579 154
imp 580 38
all 581
imp 582 38
s 0
+ 584 10
= 585 74
imp 586 38
all 587
imp 588 38
imp 589 47
imp 583 590
imp 578 591
imp 572 592
imp 4 593
imp 313 594
imp 292 595
imp 290 596
imp 288 597
all 598
all 599
all 600
all 601
all 602
all 603
all 604
all 605
all 606
all 607
all 608
all 609
imp 285 610"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 2 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 5 1
= 25 5
imp 86 80
all 87
imp 88 80
imp 85 89
all 90
all 91
v n3
+ 93 1
= 94 17
imp 95 80
all 96
imp 97 80
= 94 5
imp 99 80
all 100
imp 101 80
imp 89 102
imp 98 103
all 104
all 105
all 106
s 17
+ 108 1
= 109 6
imp 110 80
all 111
imp 112 80
imp 89 113
all 114
all 115
= 7 5
imp 117 80
all 118
imp 119 80
imp 120 80
all 121
= 109 5
imp 123 80
all 124
imp 125 80
imp 85 80
imp 126 127
all 128
all 129
= 1 0
imp 131 80
s 1
= 5 133
imp 134 80
all 135
imp 136 80
imp 132 137
all 138
imp 89 80
= 8 17
imp 141 80
all 142
imp 143 80
imp 140 144
all 145
all 146
= 8 0
imp 148 131
all 149
all 150
* 17 133
* 5 133
= 152 153
imp 154 37
imp 98 155
all 156
all 157
all 158
all 155
all 160
all 161
= 56 0
= 5 0
imp 132 164
imp 163 165
all 166
all 167
= 7 17
imp 169 80
all 170
imp 171 80
imp 172 131
imp 163 173
all 174
all 175
+ 51 1
= 177 5
imp 178 80
all 179
imp 180 80
imp 181 137
all 182
v n5
v n4
* 184 185
= 186 0
* 93 17
= 188 0
* 93 93
* 17 17
+ 190 191
* 5 5
* 1 1
+ 193 194
* 185 195
+ 61 56
* 184 197
+ 196 198
+ 192 199
+ 200 0
* 17 93
+ 202 188
* 184 195
* 185 197
+ 204 205
+ 203 206
+ 207 51
= 201 208
s 93
+ 210 1
= 211 185
imp 212 80
all 213
imp 214 80
+ 51 0
* 216 216
+ 217 51
+ 0 0
* 219 219
+ 220 0
+ 218 221
* 222 222
+ 223 218
s 224
+ 225 1
* 51 5
s 227
= 226 228
imp 229 80
all 230
imp 231 80
* 1 228
+ 233 224
= 17 234
imp 235 80
all 236
imp 237 80
imp 238 80
imp 232 239
imp 240 80
v n6
+ 242 184
* 243 243
+ 244 242
+ 185 93
* 246 246
+ 247 185
+ 245 248
* 249 249
+ 250 245
s 251
+ 252 1
v n7
s 254
s 255
* 256 5
s 257
= 253 258
imp 259 80
all 260
imp 261 80
* 1 258
+ 263 251
= 17 264
imp 265 80
all 266
imp 267 80
imp 268 80
imp 262 269
imp 270 80
v n10
s 272
= 211 273
imp 274 80
all 275
imp 276 80
* 210 185
s 278
= 109 279
imp 280 80
all 281
imp 282 80
* 1 279
+ 284 17
= 184 285
imp 286 80
all 287
imp 288 80
imp 289 80
imp 283 290
imp 291 80
s 210
* 293 185
s 294
= 7 295
imp 296 80
all 297
imp 298 80
* 1 295
+ 300 5
= 184 301
imp 302 80
all 303
imp 304 80
imp 305 80
imp 299 306
imp 307 80
v n9
+ 254 242
* 310 310
+ 311 254
+ 184 185
* 313 313
+ 314 184
+ 312 315
* 316 316
+ 317 312
= 309 318
v n8
+ 93 17
* 321 321
+ 322 93
* 8 8
+ 324 5
+ 323 325
* 326 326
+ 327 323
= 320 328
v n21
* 254 330
v n20
* 242 332
+ 331 333
v n23
v n19
* 184 336
v n18
* 185 338
+ 337 339
* 335 340
v n22
* 185 336
* 184 338
+ 343 344
* 342 345
+ 341 346
+ 334 347
+ 348 17
* 242 330
* 254 332
+ 350 351
* 342 340
* 335 345
+ 353 354
+ 352 355
+ 356 93
= 349 357
* 254 336
* 242 338
+ 359 360
* 184 330
* 185 332
+ 362 363
+ 361 364
+ 365 1
* 242 336
* 254 338
+ 367 368
* 185 330
* 184 332
+ 370 371
+ 369 372
+ 373 5
= 366 374
imp 375 80
imp 163 376
imp 377 80
imp 378 80
imp 358 379
imp 380 80
imp 381 80
imp 189 382
imp 383 80
imp 384 80
imp 329 385
imp 386 80
imp 387 80
imp 319 388
imp 389 80
imp 390 80
all 391
imp 392 80
imp 393 80
all 394
imp 395 80
imp 396 80
all 397
imp 398 80
imp 399 80
all 400
imp 401 80
imp 402 80
all 403
imp 404 80
imp 405 80
all 406
imp 407 80
imp 408 80
all 409
imp 410 80
imp 411 80
all 412
imp 413 80
imp 308 414
imp 292 415
imp 277 416
all 417
all 418
all 419
imp 420 80
imp 271 421
imp 422 80
imp 423 80
imp 241 424
imp 425 80
imp 426 80
all 427
imp 428 80
imp 429 80
all 430
imp 431 80
imp 432 172
all 433
all 434
all 435
all 436
all 437
imp 172 438
imp 215 439
imp 209 440
imp 163 441
imp 189 442
imp 187 443
all 444
all 445
all 446
all 447
all 448
all 449
imp 450 450
= 185 0
= 177 242
imp 453 80
all 454
imp 455 80
= 242 133
imp 457 80
all 458
hyp
spec 182 184 460
mp 456 461 460
= 109 93
imp 463 80
all 464
imp 465 80
s 318
+ 467 1
* 293 5
s 469
= 468 470
imp 471 80
all 472
imp 473 80
* 1 470
+ 475 318
= 17 476
imp 477 80
all 478
imp 479 80
imp 480 80
imp 474 481
imp 482 80
s 242
= 211 484
imp 485 80
all 486
imp 487 80
* 254 335
* 242 342
+ 489 490
v n25
* 492 364
v n24
* 494 372
+ 493 495
+ 491 496
+ 497 17
* 242 335
* 254 342
+ 499 500
* 494 364
* 492 372
+ 502 503
+ 501 504
+ 505 93
= 498 506
* 184 335
* 185 342
+ 508 509
+ 334 510
+ 511 1
* 185 335
* 184 342
+ 513 514
+ 352 515
+ 516 5
= 512 517
imp 518 80
imp 163 519
imp 520 80
imp 521 80
imp 507 522
imp 523 80
imp 524 80
imp 189 525
imp 526 80
imp 527 80
imp 329 528
imp 529 80
imp 530 80
imp 319 531
imp 532 80
imp 533 80
all 534
imp 535 80
imp 536 80
all 537
imp 538 80
imp 539 80
all 540
imp 541 80
imp 542 80
all 543
imp 544 80
imp 545 80
all 546
imp 547 80
imp 548 80
all 549
imp 550 80
imp 551 80
all 552
imp 553 80
imp 554 80
all 555
imp 556 80
imp 308 557
imp 292 558
imp 488 559
all 560
all 561
all 562
imp 563 80
imp 483 564
imp 565 80
imp 566 80
imp 241 567
imp 568 80
imp 569 80
all 570
imp 571 80
imp 572 80
all 573
imp 574 80
+ 320 254
* 576 576
+ 577 320
+ 242 93
* 579 579
+ 580 242
+ 578 581
* 582 582
+ 583 578
s 584
+ 585 1
s 185
s 587
* 588 5
s 589
= 586 590
imp 591 80
all 592
imp 593 80
* 1 590
+ 595 584
= 17 596
imp 597 80
all 598
imp 599 80
imp 600 80
imp 594 601
imp 602 80
= 211 255
imp 604 80
all 605
imp 606 80
* 254 494
+ 608 499
v n26
+ 514 370
* 610 611
+ 509 362
* 492 613
+ 612 614
+ 609 615
+ 616 17
* 242 494
+ 618 489
* 492 611
* 610 613
+ 620 621
+ 619 622
+ 623 93
= 617 624
+ 500 350
* 184 494
+ 627 513
+ 626 628
+ 629 1
+ 490 331
* 185 494
+ 632 508
+ 631 633
+ 634 5
= 630 635
imp 636 80
imp 163 637
imp 638 80
imp 639 80
imp 625 640
imp 641 80
imp 642 80
imp 189 643
imp 644 80
imp 645 80
imp 329 646
imp 647 80
imp 648 80
imp 319 649
imp 650 80
imp 651 80
all 652
imp 653 80
imp 654 80
all 655
imp 656 80
imp 657 80
all 658
imp 659 80
imp 660 80
all 661
imp 662 80
imp 663 80
all 664
imp 665 80
imp 666 80
all 667
imp 668 80
imp 669 80
all 670
imp 671 80
imp 672 80
all 673
imp 674 80
imp 308 675
imp 292 676
imp 607 677
all 678
all 679
all 680
imp 681 80
imp 603 682
imp 683 80
imp 684 80
imp 241 685
imp 686 80
imp 687 80
all 688
imp 689 80
imp 690 80
all 691
imp 692 80
= 7 185
imp 694 80
all 695
imp 696 80
imp 693 697
+ 309 320
* 699 699
+ 700 309
+ 701 248
* 702 702
+ 703 701
s 704
+ 705 1
s 184
s 707
* 708 5
s 709
= 706 710
imp 711 80
all 712
imp 713 80
* 1 710
+ 715 704
= 17 716
imp 717 80
all 718
imp 719 80
imp 720 80
imp 714 721
imp 722 80
s 320
= 211 724
imp 725 80
all 726
imp 727 80
* 254 492
+ 729 618
v n27
* 731 510
* 610 515
+ 732 733
+ 730 734
+ 735 17
* 242 492
+ 737 608
* 610 510
* 731 515
+ 739 740
+ 738 741
+ 742 93
= 736 743
* 184 492
+ 745 632
+ 491 746
+ 747 1
* 185 492
+ 749 627
+ 501 750
+ 751 5
= 748 752
imp 753 80
imp 163 754
imp 755 80
imp 756 80
imp 744 757
imp 758 80
imp 759 80
imp 189 760
imp 761 80
imp 762 80
imp 329 763
imp 764 80
imp 765 80
imp 319 766
imp 767 80
imp 768 80
all 769
imp 770 80
imp 771 80
all 772
imp 773 80
imp 774 80
all 775
imp 776 80
imp 777 80
all 778
imp 779 80
imp 780 80
all 781
imp 782 80
imp 783 80
all 784
imp 785 80
imp 786 80
all 787
imp 788 80
imp 789 80
all 790
imp 791 80
imp 308 792
imp 292 793
imp 728 794
all 795
all 796
all 797
imp 798 80
imp 723 799
imp 800 80
imp 801 80
imp 241 802
imp 803 80
imp 804 80
all 805
imp 806 80
imp 807 80
all 808
imp 809 80
imp 810 172
all 811
+ 272 184
* 813 813
+ 814 272
+ 815 248
* 816 816
+ 817 815
s 818
+ 819 1
s 484
* 821 5
s 822
= 820 823
imp 824 80
all 825
imp 826 80
* 1 823
+ 828 818
= 17 829
imp 830 80
all 831
imp 832 80
imp 833 80
imp 827 834
imp 835 80
s 309
= 211 837
imp 838 80
all 839
imp 840 80
* 254 610
+ 842 737
v n28
* 844 628
* 731 633
+ 845 846
+ 843 847
+ 848 17
* 242 610
+ 850 729
* 731 628
* 844 633
+ 852 853
+ 851 854
+ 855 93
= 849 856
* 184 610
+ 858 749
+ 609 859
+ 860 1
* 185 610
+ 862 745
+ 619 863
+ 864 5
= 861 865
imp 866 80
imp 163 867
imp 868 80
imp 869 80
imp 857 870
imp 871 80
imp 872 80
imp 189 873
imp 874 80
imp 875 80
imp 329 876
imp 877 80
imp 878 80
imp 319 879
imp 880 80
imp 881 80
all 882
imp 883 80
imp 884 80
all 885
imp 886 80
imp 887 80
all 888
imp 889 80
imp 890 80
all 891
imp 892 80
imp 893 80
all 894
imp 895 80
imp 896 80
all 897
imp 898 80
imp 899 80
all 900
imp 901 80
imp 902 80
all 903
imp 904 80
imp 308 905
imp 292 906
imp 841 907
all 908
all 909
all 910
imp 911 80
imp 836 912
imp 913 80
imp 914 80
imp 241 915
imp 916 80
imp 917 80
all 918
imp 919 80
imp 920 80
all 921
imp 922 80
imp 923 172
all 924
all 925
* 254 731
+ 927 850
v n29
* 929 746
* 844 750
+ 930 931
+ 928 932
+ 933 17
* 242 731
+ 935 842
* 844 746
* 929 750
+ 937 938
+ 936 939
+ 940 93
= 934 941
* 184 731
+ 943 862
+ 730 944
+ 945 1
* 185 731
+ 947 858
+ 738 948
+ 949 5
= 946 950
imp 951 80
imp 163 952
imp 953 80
imp 954 80
imp 942 955
imp 956 80
imp 957 80
imp 189 958
imp 959 80
imp 960 80
imp 329 961
imp 962 80
imp 963 80
imp 319 964
imp 965 80
imp 966 80
all 967
imp 968 80
imp 969 80
all 970
imp 971 80
imp 972 80
all 973
imp 974 80
imp 975 80
all 976
imp 977 80
imp 978 80
all 979
imp 980 80
imp 981 80
all 982
imp 983 80
imp 984 80
all 985
imp 986 80
imp 987 80
all 988
imp 989 80
imp 308 990
imp 292 991
imp 277 992
all 993
all 994
all 995
imp 996 80
imp 271 997
imp 998 80
imp 999 80
imp 241 1000
imp 1001 80
imp 1002 80
all 1003
imp 1004 80
imp 1005 80
all 1006
imp 1007 80
imp 1008 172
all 1009
all 1010
all 1011
* 254 844
+ 1013 935
v n30
* 1015 859
* 929 863
+ 1016 1017
+ 1014 1018
+ 1019 17
* 242 844
+ 1021 927
* 929 859
* 1015 863
+ 1023 1024
+ 1022 1025
+ 1026 93
= 1020 1027
* 184 844
+ 1029 947
+ 843 1030
+ 1031 1
* 185 844
+ 1033 943
+ 851 1034
+ 1035 5
= 1032 1036
imp 1037 80
imp 163 1038
imp 1039 80
imp 1040 80
imp 1028 1041
imp 1042 80
imp 1043 80
imp 189 1044
imp 1045 80
imp 1046 80
imp 329 1047
imp 1048 80
imp 1049 80
imp 319 1050
imp 1051 80
imp 1052 80
all 1053
imp 1054 80
imp 1055 80
all 1056
imp 1057 80
imp 1058 80
all 1059
imp 1060 80
imp 1061 80
all 1062
imp 1063 80
imp 1064 80
all 1065
imp 1066 80
imp 1067 80
all 1068
imp 1069 80
imp 1070 80
all 1071
imp 1072 80
imp 1073 80
all 1074
imp 1075 80
imp 308 1076
imp 292 1077
imp 277 1078
all 1079
all 1080
all 1081
imp 1082 80
imp 271 1083
imp 1084 80
imp 1085 80
imp 241 1086
imp 1087 80
imp 1088 80
all 1089
imp 1090 80
imp 1091 80
all 1092
imp 1093 80
imp 1094 172
all 1095
all 1096
all 1097
all 1098
+ 724 1
= 1100 309
imp 1101 80
all 1102
imp 1103 80
+ 273 1
v n11
= 1105 1106
imp 1107 80
all 1108
imp 1109 80
* 272 272
* 309 309
+ 1111 1112
* 320 320
* 254 254
+ 1114 1115
* 1106 1116
v n12
* 254 320
* 320 254
+ 1119 1120
* 1118 1121
+ 1117 1122
+ 1113 1123
+ 1124 0
* 309 272
* 272 309
+ 1126 1127
* 1118 1116
* 1106 1121
+ 1129 1130
+ 1128 1131
+ 1132 51
= 1125 1133
= 1120 0
= 1127 0
* 1118 1106
= 1137 0
v n13
* 1139 1118
= 1140 0
* 1106 272
= 1142 0
* 309 1
= 1144 0
* 1106 1106
+ 1146 1111
+ 1112 194
* 1118 1148
* 1 309
+ 1150 1144
* 1139 1151
+ 1149 1152
+ 1147 1153
+ 1154 0
* 272 1106
+ 1156 1142
* 1139 1148
* 1118 1151
+ 1158 1159
+ 1157 1160
+ 1161 51
= 1155 1162
s 1106
+ 1164 1
= 1165 1118
imp 1166 80
all 1167
imp 1168 80
= 7 272
imp 1170 80
all 1171
imp 1172 80
* 254 929
+ 1174 1021
v n31
+ 943 339
* 1176 1177
+ 947 344
* 1015 1179
+ 1178 1180
+ 1175 1181
+ 1182 17
* 242 929
+ 1184 1013
* 1015 1177
* 1176 1179
+ 1186 1187
+ 1185 1188
+ 1189 93
= 1183 1190
+ 927 360
* 184 929
+ 1193 1033
+ 1192 1194
+ 1195 1
+ 935 368
* 185 929
+ 1198 1029
+ 1197 1199
+ 1200 5
= 1196 1201
imp 1202 80
imp 163 1203
imp 1204 80
imp 1205 80
imp 1191 1206
imp 1207 80
imp 1208 80
imp 189 1209
imp 1210 80
imp 1211 80
imp 329 1212
imp 1213 80
imp 1214 80
imp 319 1215
imp 1216 80
imp 1217 80
all 1218
imp 1219 80
imp 1220 80
all 1221
imp 1222 80
imp 1223 80
all 1224
imp 1225 80
imp 1226 80
all 1227
imp 1228 80
imp 1229 80
all 1230
imp 1231 80
imp 1232 80
all 1233
imp 1234 80
imp 1235 80
all 1236
imp 1237 80
imp 1238 80
all 1239
imp 1240 80
imp 308 1241
imp 292 1242
imp 277 1243
all 1244
all 1245
all 1246
imp 1247 80
imp 271 1248
imp 1249 80
imp 1250 80
imp 241 1251
imp 1252 80
imp 1253 80
all 1254
imp 1255 80
imp 1256 80
all 1257
imp 1258 80
imp 1259 172
all 1260
all 1261
all 1262
all 1263
all 1264
imp 1173 1265
imp 1169 1266
imp 1163 1267
imp 1145 1268
imp 1143 1269
imp 1141 1270
v n14
* 1272 1139
= 1273 0
* 1118 1118
+ 1275 1146
* 1139 195
* 1272 197
+ 1277 1278
+ 1276 1279
+ 1280 0
* 1106 1118
+ 1282 1137
* 1272 195
* 1139 197
+ 1284 1285
+ 1283 1286
+ 1287 51
= 1281 1288
s 1118
+ 1290 1
= 1291 1139
imp 1292 80
all 1293
imp 1294 80
* 254 1015
+ 1296 1184
v n32
* 1298 340
* 1176 345
+ 1299 1300
+ 1297 1301
+ 1302 17
* 242 1015
+ 1304 1174
* 1176 340
* 1298 345
+ 1306 1307
+ 1305 1308
+ 1309 93
= 1303 1310
* 184 1015
+ 1312 1198
+ 361 1313
+ 1314 1
* 185 1015
+ 1316 1193
+ 369 1317
+ 1318 5
= 1315 1319
imp 1320 80
imp 163 1321
imp 1322 80
imp 1323 80
imp 1311 1324
imp 1325 80
imp 1326 80
imp 189 1327
imp 1328 80
imp 1329 80
imp 329 1330
imp 1331 80
imp 1332 80
imp 319 1333
imp 1334 80
imp 1335 80
all 1336
imp 1337 80
imp 1338 80
all 1339
imp 1340 80
imp 1341 80
all 1342
imp 1343 80
imp 1344 80
all 1345
imp 1346 80
imp 1347 80
all 1348
imp 1349 80
imp 1350 80
all 1351
imp 1352 80
imp 1353 80
all 1354
imp 1355 80
imp 1356 80
all 1357
imp 1358 80
imp 308 1359
imp 292 1360
imp 277 1361
all 1362
all 1363
all 1364
imp 1365 80
imp 271 1366
imp 1367 80
imp 1368 80
imp 241 1369
imp 1370 80
imp 1371 80
all 1372
imp 1373 80
imp 1374 80
all 1375
imp 1376 80
imp 1377 172
all 1378
all 1379
all 1380
all 1381
all 1382
imp 172 1383
imp 1295 1384
imp 1289 1385
imp 163 1386
imp 1138 1387
imp 1274 1388
all 1389
v n15
* 1391 1272
= 1392 0
* 1139 17
= 1394 0
* 1139 1139
+ 1396 191
* 1391 197
+ 1284 1398
+ 1397 1399
+ 1400 0
* 17 1139
+ 1402 1394
* 1391 195
+ 1404 1278
+ 1403 1405
+ 1406 51
= 1401 1407
= 211 1272
imp 1409 80
all 1410
imp 1411 80
* 254 1176
+ 1413 333
v n33
* 1415 340
+ 1416 1307
+ 1414 1417
+ 1418 17
* 242 1176
+ 1420 351
* 1415 345
+ 1299 1422
+ 1421 1423
+ 1424 93
= 1419 1425
* 184 1176
+ 1427 363
+ 361 1428
+ 1429 1
* 185 1176
+ 1431 371
+ 369 1432
+ 1433 5
= 1430 1434
imp 1435 80
imp 163 1436
imp 1437 80
imp 1438 80
imp 1426 1439
imp 1440 80
imp 1441 80
imp 189 1442
imp 1443 80
imp 1444 80
imp 329 1445
imp 1446 80
imp 1447 80
imp 319 1448
imp 1449 80
imp 1450 80
all 1451
imp 1452 80
imp 1453 80
all 1454
imp 1455 80
imp 1456 80
all 1457
imp 1458 80
imp 1459 80
all 1460
imp 1461 80
imp 1462 80
all 1463
imp 1464 80
imp 1465 80
all 1466
imp 1467 80
imp 1468 80
all 1469
imp 1470 80
imp 1471 80
all 1472
imp 1473 80
imp 308 1474
imp 292 1475
imp 277 1476
all 1477
all 1478
all 1479
imp 1480 80
imp 271 1481
imp 1482 80
imp 1483 80
imp 241 1484
imp 1485 80
imp 1486 80
all 1487
imp 1488 80
imp 1489 80
all 1490
imp 1491 80
imp 1492 172
all 1493
all 1494
all 1495
all 1496
all 1497
imp 172 1498
imp 1412 1499
imp 1408 1500
imp 163 1501
imp 1395 1502
imp 1393 1503
all 1504
all 1505
v n16
* 1507 1391
= 1508 0
* 1507 197
+ 1404 1510
+ 192 1511
+ 1512 0
* 1507 195
+ 1514 1398
+ 203 1515
+ 1516 51
= 1513 1517
v n34
* 1519 340
+ 1520 1422
+ 334 1521
+ 1522 17
* 1519 345
+ 1416 1524
+ 352 1525
+ 1526 93
= 1523 1527
imp 1528 379
imp 1529 80
imp 1530 80
imp 189 1531
imp 1532 80
imp 1533 80
imp 329 1534
imp 1535 80
imp 1536 80
imp 319 1537
imp 1538 80
imp 1539 80
all 1540
imp 1541 80
imp 1542 80
all 1543
imp 1544 80
imp 1545 80
all 1546
imp 1547 80
imp 1548 80
all 1549
imp 1550 80
imp 1551 80
all 1552
imp 1553 80
imp 1554 80
all 1555
imp 1556 80
imp 1557 80
all 1558
imp 1559 80
imp 1560 80
all 1561
imp 1562 80
imp 308 1563
imp 292 1564
imp 277 1565
all 1566
all 1567
all 1568
imp 1569 80
imp 271 1570
imp 1571 80
imp 1572 80
imp 241 1573
imp 1574 80
imp 1575 80
all 1576
imp 1577 80
imp 1578 80
all 1579
imp 1580 80
imp 1581 172
all 1582
all 1583
all 1584
all 1585
all 1586
imp 172 1587
imp 215 1588
imp 1518 1589
imp 163 1590
imp 189 1591
imp 1509 1592
all 1593
all 1594
all 1595
v n17
* 1597 185
= 1598 0
* 1597 197
+ 196 1600
+ 192 1601
+ 1602 0
* 1597 195
+ 1604 205
+ 203 1605
+ 1606 51
= 1603 1607
v n35
* 1609 340
+ 1610 346
+ 334 1611
+ 1612 17
* 1609 345
+ 353 1614
+ 352 1615
+ 1616 93
= 1613 1617
imp 1618 379
imp 1619 80
imp 1620 80
imp 189 1621
imp 1622 80
imp 1623 80
imp 329 1624
imp 1625 80
imp 1626 80
imp 319 1627
imp 1628 80
imp 1629 80
all 1630
imp 1631 80
imp 1632 80
all 1633
imp 1634 80
imp 1635 80
all 1636
imp 1637 80
imp 1638 80
all 1639
imp 1640 80
imp 1641 80
all 1642
imp 1643 80
imp 1644 80
all 1645
imp 1646 80
imp 1647 80
all 1648
imp 1649 80
imp 1650 80
all 1651
imp 1652 80
imp 308 1653
imp 292 1654
imp 277 1655
all 1656
all 1657
all 1658
imp 1659 80
imp 271 1660
imp 1661 80
imp 1662 80
imp 241 1663
imp 1664 80
imp 1665 80
all 1666
imp 1667 80
imp 1668 80
all 1669
imp 1670 80
imp 1671 172
all 1672
all 1673
all 1674
all 1675
all 1676
imp 172 1677
imp 215 1678
imp 1608 1679
imp 163 1680
imp 189 1681
imp 1599 1682
all 1683
all 1684
all 1685
all 1686
mp 450 460 460
spec 449 1118 1688
spec 1687 1106 1689
spec 1596 272 1690
spec 1506 309 1691
spec 1390 320 1692
spec 1271 254 1693
mp 1138 1694 460
mp 1136 1695 460
mp 1135 1696 460
mp 1134 1697 460
mp 1110 1698 460
mp 1104 1699 460
spec 1099 1 1700
spec 1012 185 1701
spec 926 93 1702
spec 812 17 1703
spec 698 5 1704
+ 578 245
* 1706 1706
+ 1707 578
s 1708
+ 1709 1
* 210 5
s 1711
= 1710 1712
imp 1713 80
all 1714
imp 1715 80
* 1 1712
+ 1717 1708
= 17 1718
imp 1719 80
all 1720
imp 1721 80
imp 1722 80
imp 1716 1723
imp 1724 80
= 211 242
imp 1726 80
all 1727
imp 1728 80
imp 1729 677
all 1730
all 1731
all 1732
imp 1733 80
imp 1725 1734
imp 1735 80
imp 1736 80
imp 241 1737
imp 1738 80
imp 1739 80
all 1740
imp 1741 80
imp 1742 80
all 1743
imp 1744 80
= 184 0
* 837 5
s 1747
= 468 1748
imp 1749 80
all 1750
imp 1751 80
* 1 1748
+ 1753 318
= 17 1754
imp 1755 80
all 1756
imp 1757 80
imp 1758 80
imp 1752 1759
imp 1760 80
= 211 1118
imp 1762 80
all 1763
imp 1764 80
imp 1765 559
all 1766
all 1767
all 1768
imp 1769 80
imp 1761 1770
imp 1771 80
imp 1772 80
imp 241 1773
imp 1774 80
imp 1775 80
all 1776
imp 1777 80
imp 1778 80
all 1779
imp 1780 80
imp 1746 1781
= 242 0
* 1290 5
s 1784
= 253 1785
imp 1786 80
all 1787
imp 1788 80
* 1 1785
+ 1790 251
= 17 1791
imp 1792 80
all 1793
imp 1794 80
imp 1795 80
imp 1789 1796
imp 1797 80
= 211 1391
imp 1799 80
all 1800
imp 1801 80
imp 1802 992
all 1803
all 1804
all 1805
imp 1806 80
imp 1798 1807
imp 1808 80
imp 1809 80
imp 241 1810
imp 1811 80
imp 1812 80
all 1813
imp 1814 80
imp 1815 80
all 1816
imp 1817 80
= 320 93
= 254 17
= 242 1
= 184 5
imp 1822 80
imp 1821 1823
imp 1824 80
imp 1825 80
imp 1820 1826
imp 1827 80
imp 1828 80
imp 1819 1829
imp 1830 80
imp 1818 1831
all 1832
all 1833
all 1834
all 1835
imp 456 1836
imp 1783 1837
imp 1838 80
imp 1782 1839
mp 1782 460 460
intro 1841
intro 1842
mp 1840 460 1843
intro 1844
dne 1845
mp 1746 1846 460
subst 1745 242 133 460 1847
mp 575 1705 1848
mp 466 460 1849
intro 1850
gen 1851
mp 459 462 1852
intro 1853
dne 1854
intro 1855
+ 707 1
= 1857 242
imp 1858 80
all 1859
imp 1860 80
= 177 707
imp 1862 80
all 1863
imp 1864 80
= 177 484
imp 1866 80
all 1867
imp 1868 80
+ 484 1
= 1870 5
imp 1871 80
all 1872
imp 1873 80
imp 1874 181
imp 1869 1875
= 177 17
imp 1877 80
all 1878
imp 1879 80
imp 89 181
imp 1880 1881
all 1882
spec 106 51 460
spec 1883 587 1884
spec 1876 184 1885
= 2 184
imp 1887 80
all 1888
imp 1889 80
= 177 6
imp 1891 80
all 1892
imp 1893 80
imp 83 1894
spec 115 0 460
spec 1895 185 1896
spec 83 185 460
mp 1890 1897 1898
mp 1865 1886 1899
mp 1861 1900 460
mp 456 1856 1901
intro 1902
* 242 1
= 1904 0
= 7 254
imp 1906 80
all 1907
imp 1908 80
imp 1909 131
imp 1905 1910
spec 175 184 460
spec 1911 185 1912
mp 187 1913 460
mp 1861 1914 460
mp 452 1903 1915
intro 1916
intro 1917
intro 1918
intro 1919
intro 1920
intro 1921
intro 1922
intro 1923
intro 1924
gen 1925
gen 1926
gen 1927
gen 1928
gen 1929
gen 1930
gen 1931
gen 1932
gen 1933
gen 1934
gen 1935
gen 1936
intro 1937
intro 1938
intro 460
mp 451 1939 1940
intro 1941
spec 138 1 460
= 0 1
imp 1944 80
imp 181 1945
spec 129 0 460
spec 1946 1 1947
mp 181 1948 460
= 1 5
refl 1
law 1951
subst 1950 1 0 460 1952
mp 1944 1949 1953
intro 1954
mp 132 1943 1955
intro 1956
gen 1957
mp 183 1942 1958
intro 1959
imp 164 80
= 61 0
spec 167 1 460
spec 166 5 1963
* 5 17
= 1965 1
= 1 66
* 1 17
= 67 1968
spec 63 5 460
spec 1969 1 1970
refl 56
law 1972
subst 1967 56 61 1971 1973
subst 1966 56 0 460 1974
mp 1962 1964 1975
= 0 5
spec 1946 5 1947
= 177 108
imp 1979 80
all 1980
imp 1981 80
imp 126 181
imp 1982 1983
spec 1883 133 1884
spec 1984 5 1985
spec 1895 1 1896
spec 83 1 460
mp 83 1987 1988
mp 1894 1986 1989
mp 172 1990 460
mp 1880 1978 1991
= 1 17
refl 5
law 1994
subst 1993 5 0 460 1995
mp 1977 1992 1996
intro 1997
mp 1961 1976 1998
intro 1999
intro 2000
gen 2001
gen 2002
mp 176 1960 2003
intro 2004
mp 132 1943 460
= 17 0
* 0 133
= 152 2008
* 93 133
= 2010 2008
= 93 0
imp 2011 2012
* 185 133
= 2014 153
= 185 5
imp 2015 2016
all 2017
spec 161 17 460
spec 2018 0 2019
spec 2013 1 2020
mp 2009 2021 460
intro 2022
* 93 6
= 2024 1
= 188 1
* 0 6
= 1 2027
spec 49 133 460
refl 2008
law 2030
subst 2028 2008 0 2029 2031
subst 2026 0 2008 2032 460
* 93 1
= 2024 2034
subst 1993 5 133 460 1995
refl 152
law 2037
subst 2035 133 5 2036 2038
subst 2025 66 2008 2033 2039
mp 2009 2023 2040
mp 2007 460 2041
intro 2042
gen 2043
mp 136 2006 2044
intro 2045
dne 2046
intro 2047
intro 2048
gen 2049
gen 2050
mp 168 2005 2051
intro 2052
imp 98 80
= 153 152
= 25 93
imp 2056 80
all 2057
imp 2058 80
= 94 185
imp 2060 80
all 2061
imp 2062 80
= 152 2010
= 17 93
imp 2064 2065
imp 2063 2066
+ 185 1
= 2068 17
imp 2069 80
all 2070
imp 2071 80
= 2010 153
= 93 5
imp 2073 2074
imp 2072 2075
all 2076
spec 158 5 460
spec 2077 17 2078
spec 2067 1 2079
= 2068 5
imp 2081 80
all 2082
imp 2083 80
imp 2084 80
= 8 185
imp 2086 80
all 2087
imp 2088 80
imp 2085 2089
spec 146 17 460
spec 2090 5 2091
mp 2054 2092 460
mp 2059 2080 2093
= 1 2024
subst 2095 152 153 460 2038
mp 2055 2094 2096
subst 1993 5 17 2097 1995
mp 37 460 2098
intro 2099
= 2068 93
imp 2101 80
all 2102
imp 2103 80
= 2010 152
= 93 17
imp 2105 2106
imp 2104 2107
+ 184 1
= 2109 17
imp 2110 80
all 2111
imp 2112 80
imp 2113 2017
all 2114
spec 158 17 460
spec 2115 5 2116
spec 2108 1 2117
mp 98 2118 460
mp 154 2119 460
mp 37 460 2120
intro 2121
mp 2054 2100 2122
intro 2123
dne 2124
intro 2125
gen 2126
gen 2127
gen 2128
mp 162 2053 2129
intro 2130
* 1 6
= 2132 0
= 185 1
= 185 2068
+ 185 0
= 1 2136
+ 93 0
add0 93
law 2139
refl 2138
law 2141
subst 2137 2138 93 2140 2142
subst 2135 0 1 1953 2143
subst 2134 94 17 460 2144
intro 2145
+ 61 1
= 2147 0
+ 1965 1
= 2149 0
imp 2150 131
spec 150 61 460
spec 2151 1 2152
+ 1965 5
= 2154 1
* 5 108
= 1 2156
mulS 1 5
law 2158
refl 2132
law 2160
subst 2157 2132 2147 2159 2161
subst 2155 2132 0 460 2162
mp 2148 2153 2163
mp 131 2146 2164
intro 2165
+ 2024 2132
+ 2024 0
= 2167 2168
+ 1 2156
+ 1 0
= 2170 2171
= 2156 0
imp 2172 2173
* 17 210
+ 1 2175
= 2176 13
= 2175 5
imp 2177 2178
all 2179
spec 46 2132 460
spec 2180 0 2181
spec 2174 2024 2182
* 185 108
+ 2184 2156
= 2185 1
* 94 6
+ 185 5
* 2188 108
= 2189 1
* 17 6
* 93 108
= 2192 1
+ 2184 0
= 1 2194
add0 2024
law 2196
refl 2168
law 2198
subst 2195 2168 2024 2197 2199
= 1 2184
refl 2024
law 2202
subst 2201 2024 2191 460 2203
subst 2193 2024 2168 2200 2204
* 1 108
= 2189 2206
refl 2187
law 2208
subst 2207 94 17 460 2209
subst 2190 2191 2168 2205 2210
* 5 93
+ 2212 93
+ 61 2213
+ 1 2214
= 1 2189
+ 1 93
+ 51 5
* 2217 2218
+ 5 185
+ 51 17
* 2220 2221
= 2222 1
+ 1 61
+ 2224 2213
+ 5 1965
+ 2226 1
+ 5 2149
= 2227 2228
spec 23 1 460
spec 22 61 2230
spec 2229 2213 2231
* 1 2218
* 93 2218
+ 2233 2234
* 5 2221
* 185 2221
+ 2236 2237
= 2238 1
+ 2224 2234
+ 2226 2237
= 2241 2227
= 2237 1
+ 93 2212
+ 1 185
= 2068 2245
spec 15 93 460
spec 2246 2212 2247
* 93 51
* 93 5
+ 2249 2250
* 185 51
* 185 17
+ 2252 2253
= 2254 1
+ 93 2250
+ 185 2253
= 2257 2068
* 185 1
* 1 185
= 2259 2260
spec 63 93 460
spec 2261 5 2262
refl 2256
law 2264
subst 2258 2250 2212 2263 2265
+ 1 2253
= 2254 2267
spec 53 93 460
refl 2251
law 2270
subst 2268 2249 93 2269 2271
subst 2255 2256 2244 2266 2272
* 185 177
+ 2252 2259
= 2274 2275
* 184 8
* 184 5
* 184 1
+ 2278 2279
= 2277 2280
all 2281
spec 71 93 460
spec 2282 51 2283
spec 2276 5 2284
subst 2243 2251 2244 2273 2285
subst 2243 2244 2213 2248 2286
refl 2240
law 2288
subst 2242 2234 2213 2287 2289
+ 1 2237
= 2238 2291
= 2236 1
+ 52 61
* 5 51
+ 2295 1965
+ 1 1965
= 2296 2297
spec 53 1 460
refl 2294
law 2300
subst 2298 52 1 2299 2301
* 5 177
+ 2295 56
= 2303 2304
spec 71 1 460
spec 70 51 2306
spec 2305 5 2307
subst 2293 2294 2224 2302 2308
refl 2235
law 2310
subst 2292 2233 2224 2309 2311
subst 2239 2240 2225 2290 2312
* 2220 1
+ 56 2259
= 2314 2315
spec 77 1 460
spec 76 93 2317
spec 2316 2218 2318
subst 2223 2235 2225 2313 2319
subst 2223 2225 2215 2232 2320
* 2217 6
* 2220 108
= 2323 2314
= 108 1
+ 5 51
= 25 42
spec 15 5 460
spec 2327 51 2328
+ 17 51
= 1 2330
= 2330 1
+ 5 0
s 2333
+ 17 0
s 2335
= 2336 133
add0 5
law 2338
refl 2334
law 2340
subst 2337 2333 5 2339 2341
addS 5 0
law 2343
subst 2332 2334 6 2342 2344
refl 2326
law 2346
subst 2331 2326 6 2345 2347
subst 2325 2326 2218 2329 2348
refl 2322
law 2350
subst 2324 6 2218 2349 2351
spec 2246 1 2247
subst 2207 94 2217 2353 2209
subst 2190 2322 2219 2352 2354
subst 2190 2219 2215 2321 2355
subst 2216 2187 2215 2356 2209
+ 2213 2224
* 17 185
+ 2359 185
+ 2360 2226
= 2361 1
+ 61 93
+ 1 2363
+ 2212 2364
+ 1965 185
+ 5 2366
+ 2359 2367
= 2368 1
+ 2212 2363
+ 1 2370
+ 2359 2366
+ 5 2372
= 2373 8
+ 2359 2149
+ 2359 1
+ 1965 2376
= 2375 2377
* 93 184
+ 2379 8
+ 2379 1
+ 5 2381
= 2380 2382
all 2383
spec 34 2212 460
spec 2384 61 2385
spec 2378 93 2386
refl 2371
law 2388
subst 2374 2370 2214 2387 2389
+ 2359 8
+ 5 2376
= 2391 2392
spec 2384 1 2385
spec 2393 2363 2394
subst 2369 2371 2215 2390 2395
+ 93 2224
+ 2212 2397
+ 185 2226
+ 2359 2399
= 2400 2376
= 2399 1
+ 93 61
+ 1 2403
+ 185 1965
+ 5 2405
= 2406 8
spec 2246 61 2247
refl 2404
law 2409
subst 2407 2403 2363 2408 2410
+ 185 8
+ 5 2068
= 2412 2413
+ 184 8
+ 5 2109
= 2415 2416
all 2417
spec 34 93 460
spec 2418 1 2419
spec 2414 61 2420
subst 2402 2404 2364 2411 2421
refl 2398
law 2423
subst 2401 2397 2364 2422 2424
+ 2360 1
+ 2359 2068
= 2426 2427
+ 2379 5
+ 2429 1
= 2430 2380
all 2431
spec 23 2212 460
spec 2432 93 2433
spec 2428 2224 2434
subst 2362 2398 2365 2425 2435
subst 2362 2365 2215 2396 2436
+ 2213 2132
+ 2360 2156
= 2439 2426
= 2156 1
= 2156 56
subst 2442 6 2218 2349 2161
subst 2441 2233 2224 2309 2443
refl 2438
law 2445
subst 2440 2132 2224 2444 2446
= 2185 2170
= 2184 1
= 2184 2259
subst 2450 6 2218 2349 2203
subst 2449 2234 2213 2287 2451
refl 2167
law 2453
subst 2448 2024 2213 2452 2454
subst 2186 2438 2358 2447 2455
subst 2186 2358 2215 2437 2456
subst 2186 2215 2187 2357 2457
subst 2186 2187 2168 2211 2458
mp 2169 2183 2459
mp 2133 2166 2460
mp 2106 460 2461
intro 2462
gen 2463
mp 97 460 2464
intro 2465
dne 2466
intro 2467
intro 2468
gen 2469
gen 2470
gen 2471
mp 159 2131 2472
intro 2473
+ 5 133
= 2475 0
= 133 0
imp 2476 2477
imp 149 2478
all 2479
= 2171 0
= 0 0
imp 2481 2482
ind 149
refl 0
law 2485
intro 2486
mp 2483 2484 2487
= 9 0
nz 8
law 2490
s 18
= 2492 1
+ 17 6
= 1 2494
addS 5 1
law 2496
refl 2475
law 2498
subst 2495 2475 9 2497 2499
subst 2493 2475 0 460 2500
mp 2489 2491 2501
intro 2502
dne 2503
intro 2504
intro 2505
gen 2506
mp 2480 2488 2507
gen 2508
mp 151 2474 2509
intro 2510
imp 126 80
= 8 108
imp 2513 80
all 2514
imp 2515 80
imp 2512 2516
all 2517
imp 146 2518
all 2519
imp 83 80
imp 148 80
all 2522
imp 2523 80
imp 2521 2524
all 2525
ind 146
mp 83 460 1988
intro 2528
dne 2529
intro 2530
gen 2531
mp 2526 2527 2532
= 25 210
imp 2534 80
all 2535
imp 2536 80
= 8 587
imp 2538 80
all 2539
imp 2540 80
= 8 93
imp 2542 80
all 2543
imp 2544 80
spec 115 1 460
spec 114 17 2546
imp 102 80
spec 2090 1 460
= 211 17
imp 2550 80
all 2551
imp 2552 80
+ 587 1
= 2554 5
imp 2555 80
all 2556
imp 2557 80
= 2554 6
imp 2559 80
all 2560
imp 2561 80
imp 2084 2562
spec 115 17 460
spec 2563 1 2564
mp 102 2565 460
subst 2558 133 5 2036 2566
mp 2553 460 2567
intro 2568
mp 2548 2549 2569
mp 2545 2547 2570
subst 2541 133 5 2036 2571
mp 2537 460 2572
intro 2573
gen 2574
mp 136 2006 2575
intro 2576
dne 2577
mp 2516 460 2578
intro 2579
= 8 210
imp 2581 80
all 2582
imp 2583 80
spec 83 6 460
subst 2584 0 1 1953 2585
mp 2516 460 2586
intro 2587
mp 132 2580 2588
intro 2589
dne 2590
intro 2591
gen 2592
intro 2593
gen 2594
mp 2520 2533 2595
mp 147 2511 2596
intro 2597
imp 2477 80
= 6 133
imp 2600 80
all 2601
imp 2602 80
imp 2599 2603
imp 138 2604
all 2605
imp 2482 80
= 0 133
imp 2608 80
all 2609
imp 2610 80
imp 2607 2611
ind 138
mp 2482 460 2486
intro 2614
dne 2615
intro 2616
mp 2612 2613 2617
= 133 133
spec 2601 1 460
refl 133
law 2621
mp 2619 2620 2622
intro 2623
intro 2624
intro 2625
gen 2626
mp 2606 2618 2627
mp 139 2598 2628
intro 2629
= 109 17
imp 2631 80
all 2632
imp 2633 80
spec 121 5 460
= 211 5
imp 2636 80
all 2637
imp 2638 80
imp 89 2639
imp 2553 2640
= 2554 17
imp 2642 80
all 2643
imp 2644 80
imp 89 2558
imp 2645 2646
all 2647
spec 106 6 460
spec 2648 1 2649
spec 2641 5 2650
mp 126 2651 460
spec 91 1 460
spec 90 5 2653
subst 1993 5 1 460 1995
mp 1950 2654 2655
mp 144 2652 2656
mp 2634 2635 2657
intro 2658
intro 2659
gen 2660
gen 2661
mp 130 2630 2662
intro 2663
nz 1
law 2665
= 2475 2333
+ 1 6
= 2668 2171
= 6 0
imp 2669 2670
+ 1 108
= 2672 13
= 108 5
imp 2673 2674
all 2675
spec 46 133 460
spec 2676 0 2677
spec 2671 5 2678
= 2494 1
+ 108 5
= 2681 1
= 1 2335
refl 2333
law 2684
subst 2683 2333 5 2339 2685
subst 2682 5 2333 2686 460
+ 51 13
= 1 2681
+ 2218 1
+ 2221 5
= 2691 1
+ 51 8
+ 51 18
= 2694 177
spec 2327 1 2328
refl 2693
law 2697
subst 2695 8 13 2696 2698
+ 2221 1
+ 51 25
= 2700 2701
= 2690 2693
all 2703
spec 23 51 460
spec 2704 5 2705
spec 2702 1 2706
subst 2692 2693 2688 2699 2707
= 2681 13
refl 7
law 2710
subst 2709 6 2218 2349 2711
subst 2682 2690 2688 2708 2712
subst 2689 7 2688 2713 2711
+ 5 177
+ 17 2218
= 2716 1
+ 17 177
= 2718 2701
+ 93 8
+ 5 94
= 2720 2721
all 2722
spec 34 5 460
spec 2723 51 2724
spec 2719 1 2725
subst 2717 2693 2688 2699 2726
= 2494 25
= 6 1
+ 1 51
spec 15 1 460
spec 14 51 2731
= 1 2326
= 2326 1
s 2171
= 2334 133
add0 1
law 2737
refl 2735
law 2739
subst 2736 2171 1 2738 2740
addS 1 0
law 2742
subst 2734 2735 133 2741 2743
refl 2730
law 2745
subst 2733 2730 133 2744 2746
subst 2729 2730 177 2732 2747
subst 2728 133 177 2748 2499
subst 2680 2715 2688 2727 2749
subst 2680 2688 7 2714 2750
subst 2680 7 2333 2687 2751
mp 2667 2679 2752
mp 2477 2666 2753
mp 80 460 2754
intro 2755
gen 2756
mp 119 460 2757
intro 2758
dne 2759
intro 2760
gen 2761
mp 122 2664 2762
intro 2763
= 211 108
imp 2765 80
all 2766
imp 2767 80
spec 2766 1 460
+ 210 5
= 2770 133
+ 93 5
= 1 2772
refl 25
law 2774
subst 2773 25 5 460 2775
subst 1993 5 25 2776 1995
= 2770 1
+ 51 42
s 25
s 2772
= 1 2781
= 2781 1
+ 42 51
+ 5 93
+ 2785 51
= 2786 1
+ 1 2221
= 2715 2693
spec 34 1 460
spec 33 51 2790
spec 2789 17 2791
+ 1 2330
+ 93 51
+ 5 2794
= 2795 8
= 94 2217
spec 15 17 460
spec 2797 51 2798
refl 2793
law 2800
subst 2796 2330 2221 2799 2801
+ 2785 1
= 2803 2721
spec 22 17 2230
spec 2804 51 2805
subst 2787 2793 2788 2802 2806
subst 2787 2788 2779 2792 2807
s 42
= 1 2786
+ 42 0
s 2811
+ 2785 0
s 2813
= 2814 133
add0 42
law 2816
refl 2812
law 2818
subst 2815 2811 42 2817 2819
addS 42 0
law 2821
subst 2787 2812 2809 2820 2822
refl 2784
law 2824
subst 2810 2784 2809 2823 2825
= 2781 133
spec 2797 1 2798
refl 2780
law 2829
subst 2827 25 42 2828 2830
subst 2783 2809 2784 2826 2831
subst 2783 2784 2779 2808 2832
subst 2782 2780 2779 2833 2830
+ 51 93
+ 2835 5
= 2836 1
+ 51 2772
= 2838 177
refl 2701
law 2840
subst 2839 25 42 2828 2841
+ 2835 1
+ 51 94
= 2843 2844
spec 2704 17 2705
spec 2845 1 2846
subst 2837 2701 2779 2842 2847
= 2770 13
= 210 1
= 1 2794
= 2794 1
s 2138
= 2853 133
add0 17
law 2855
refl 2336
law 2857
subst 2854 2335 17 2856 2858
addS 17 0
law 2860
subst 2852 2336 108 2859 2861
refl 2330
law 2863
subst 2851 2330 108 2862 2864
subst 2850 2330 2221 2799 2865
refl 109
law 2867
subst 2849 108 2221 2866 2868
subst 2778 2700 2779 2848 2869
subst 2778 2779 2780 2834 2870
subst 2771 25 5 2777 2871
mp 110 2769 2872
intro 2873
mp 2768 460 2874
intro 2875
gen 2876
mp 88 460 2877
intro 2878
dne 2879
intro 2880
gen 2881
gen 2882
mp 116 2764 2883
intro 2884
= 2109 93
imp 2886 80
all 2887
imp 2888 80
= 2412 17
spec 2887 8 460
+ 184 18
= 2892 1
= 1 93
= 1 2188
refl 94
law 2896
subst 2895 94 17 460 2897
refl 17
law 2899
subst 2894 17 94 2898 2900
= 2892 13
= 1 185
+ 184 17
= 1 2904
refl 2188
law 2906
subst 2905 2188 93 460 2907
refl 93
law 2909
subst 2903 93 2188 2908 2910
+ 1 2220
+ 2188 1
+ 2904 5
= 1 2914
= 2914 1
+ 2220 1
+ 17 184
+ 2918 5
= 2919 1
+ 5 2245
spec 2723 1 2724
spec 32 185 2922
+ 184 5
+ 17 2924
= 2925 25
+ 1 184
= 2109 2927
spec 15 185 460
spec 2928 1 2929
refl 2413
law 2931
subst 2926 2068 2245 2930 2932
+ 2918 1
+ 17 2109
= 2934 2935
+ 2772 1
= 2937 2720
all 2938
spec 23 5 460
spec 2939 185 2940
spec 2936 1 2941
subst 2920 2413 2921 2933 2942
subst 2920 2921 2912 2923 2943
= 2914 13
spec 2928 5 2929
refl 2913
law 2947
subst 2945 2188 2220 2946 2948
subst 2916 2917 2912 2944 2949
subst 2915 2913 2912 2950 2948
+ 185 13
+ 5 17
+ 184 2953
= 2954 1
+ 1 2188
+ 5 2904
= 2957 8
refl 2956
law 2959
subst 2958 2188 2220 2946 2960
+ 242 8
+ 242 1
+ 5 2963
= 2962 2964
all 2965
spec 34 185 460
spec 2966 1 2967
spec 2417 5 2968
subst 2955 2956 2912 2961 2969
= 2892 2109
refl 2412
law 2972
subst 2971 8 13 2696 2973
subst 2893 2952 2912 2970 2974
subst 2893 2912 2913 2951 2975
subst 2902 2188 93 2911 2976
subst 2893 94 17 2901 2977
mp 2890 2891 2978
intro 2979
mp 2889 460 2980
intro 2981
gen 2982
mp 97 460 2983
intro 2984
dne 2985
mp 2072 460 2986
intro 2987
gen 2988
mp 97 460 2989
intro 2990
dne 2991
intro 2992
intro 2993
gen 2994
gen 2995
gen 2996
mp 107 2885 2997
intro 2998
= 2333 1
spec 87 0 460
= 2335 1
subst 3002 5 1 460 2339
mp 3000 3001 3003
intro 3004
intro 3005
gen 3006
gen 3007
mp 92 2999 3008
intro 3009
spec 81 1 460
spec 3 1 460
mp 3 3011 3012
intro 3013
gen 3014
mp 84 3010 3015
intro 3016
* 321 5
= 3018 1
* 1 18
* 5 321
= 3021 1
+ 1968 61
+ 2212 1965
= 3024 1
+ 67 61
+ 2250 1965
+ 2250 1
= 3027 3028
spec 63 1 460
spec 62 5 3030
refl 3026
law 3032
subst 3029 61 56 3031 3033
= 3024 2297
spec 62 17 3030
refl 3023
law 3037
subst 3035 1968 67 3036 3038
subst 3025 3026 74 3034 3039
* 5 94
+ 2212 56
= 3041 3042
spec 70 17 2306
spec 3043 5 3044
subst 3022 3023 74 3040 3045
* 321 1
* 1 321
= 3047 3048
spec 63 18 460
spec 3049 1 3050
subst 3019 3020 74 3046 3051
gen 3052
gen 3053
gen 3054
mp 78 3017 3055
intro 3056
* 17 2475
+ 66 152
= 3058 3059
imp 69 3060
all 3061
* 5 2171
* 5 0
+ 56 3064
= 3063 3065
ind 69
* 17 2333
= 3068 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 3072 3073
* 17 0
= 1 3075
mul0 5
law 3077
refl 3064
law 3079
subst 3076 3064 0 3078 3080
refl 3071
law 3082
subst 3074 0 3064 3081 3083
= 1 3072
add0 56
law 3086
subst 3085 3071 56 3087 3083
subst 3070 3071 3065 3084 3088
= 3068 67
refl 3063
law 3091
subst 3090 2171 1 2738 3092
subst 3069 56 3065 3089 3093
mp 3066 3067 3094
* 93 2494
= 3096 1
* 17 9
* 93 2492
= 3099 1
+ 65 17
* 93 18
+ 3102 93
= 3103 1
+ 68 17
+ 188 2250
+ 3106 93
= 3107 1
+ 67 17
+ 66 3109
+ 2250 93
+ 188 3111
+ 188 1
= 3112 3113
mulS 17 1
law 3115
subst 2095 152 3109 3116 2038
refl 3110
law 3118
subst 3114 3109 152 3117 3119
+ 3106 1
+ 188 3028
= 3121 3122
* 185 93
+ 3124 5
+ 3125 1
+ 3124 8
= 3126 3127
all 3128
spec 23 66 460
spec 3129 67 3130
spec 3123 17 3131
subst 3108 3110 3059 3120 3132
= 3103 2217
refl 3101
law 3135
subst 3134 65 68 460 3136
subst 3104 3105 3059 3133 3137
mulS 17 8
law 3139
subst 3100 3101 3059 3138 3140
= 3096 2034
refl 3058
law 3143
subst 3142 2475 9 2497 3144
subst 3097 3098 3059 3141 3145
intro 3146
gen 3147
mp 3062 3095 3148
gen 3149
gen 3150
mp 72 3057 3151
intro 3152
* 133 5
= 153 3154
imp 62 3155
all 3156
* 1 0
= 3158 48
ind 62
= 3064 1
* 0 5
= 1 3162
spec 49 1 460
refl 48
law 3165
subst 3163 48 0 3164 3166
mul0 1
law 3168
subst 3161 0 48 3167 3169
mp 3159 3160 3170
= 2191 1
+ 56 5
+ 66 17
= 3174 1
+ 61 5
* 6 17
= 1 3177
spec 59 1 460
spec 58 5 3179
refl 3154
law 3181
subst 3178 3154 3176 3180 3182
= 3174 42
refl 3173
law 3185
subst 3184 56 61 460 3186
subst 3175 3176 3154 3183 3187
mulS 5 1
law 3189
subst 3172 3173 3154 3188 3190
intro 3191
gen 3192
mp 3157 3171 3193
gen 3194
mp 64 3153 3195
intro 3196
* 6 133
+ 153 133
= 3198 3199
imp 58 3200
all 3201
* 133 0
+ 3158 0
= 3203 3204
ind 58
* 6 0
= 3207 1
+ 3064 0
= 1 3209
add0 3158
law 3211
refl 3204
law 3213
subst 3210 3204 3158 3212 3214
= 1 3064
refl 3158
law 3217
subst 3216 3158 0 3169 3218
subst 1944 3158 3204 3215 3219
mul0 133
law 3221
subst 3208 0 3204 3220 3222
mp 3205 3206 3223
* 108 6
= 3225 1
+ 55 6
* 108 5
+ 3228 108
= 3229 1
+ 57 6
+ 66 5
+ 3232 108
= 3233 1
+ 57 5
s 3235
+ 3232 17
s 3237
= 3238 1
+ 3173 1
s 3240
+ 3174 5
s 3242
= 3243 1
+ 3173 133
+ 3174 6
= 3246 2668
= 1 2191
refl 153
law 3249
subst 3248 153 3173 3190 3250
refl 3245
law 3252
subst 3247 3173 153 3251 3253
= 1 3246
addS 3173 1
law 3256
subst 3255 3245 3241 3257 3253
subst 3244 3245 3199 3254 3258
= 3238 133
+ 3232 1
+ 3073 5
= 3261 3262
+ 188 5
+ 3264 1
+ 3113 5
= 3265 3266
all 3267
spec 29 56 460
spec 3268 1 3269
spec 3263 5 3270
refl 3236
law 3272
subst 3260 3235 3240 3271 3273
subst 3239 3241 3199 3259 3274
addS 57 5
law 3276
subst 3234 3236 3199 3275 3277
= 3229 2672
refl 3227
law 3280
subst 3279 55 57 460 3281
subst 3230 3231 3199 3278 3282
mulS 6 1
law 3284
subst 3226 3227 3199 3283 3285
intro 3286
gen 3287
mp 3202 3224 3288
gen 3289
mp 60 3197 3290
intro 3291
= 2295 1
+ 3158 1
+ 3064 5
= 3295 1
= 3295 13
refl 3294
law 3298
subst 3297 3158 0 3169 3299
subst 3296 2 1 3012 3300
mulS 1 0
law 3302
subst 3293 3294 1 3301 3303
gen 3304
mp 54 3292 3305
intro 3306
= 2008 0
imp 49 3308
all 3309
* 0 0
= 3311 0
ind 49
mul0 0
law 3314
mp 3312 3313 3315
= 2027 1
+ 48 0
+ 3162 0
= 3319 1
add0 48
law 3321
subst 3320 48 0 460 3322
mulS 0 1
law 3324
subst 3317 3318 0 3323 3325
intro 3326
gen 3327
mp 3310 3316 3328
mp 50 3307 3329
intro 3330
= 94 25
imp 3332 2106
= 2068 8
imp 3334 2016
all 3335
spec 40 17 460
spec 3336 5 3337
spec 3333 1 3338
= 2772 1
= 2785 1
spec 14 5 2731
subst 3341 13 8 3342 460
subst 3340 42 8 3343 2828
mp 36 3339 3344
intro 3345
gen 3346
gen 3347
gen 3348
mp 47 3331 3349
intro 3350
+ 17 133
= 3352 2475
imp 3353 37
imp 38 3354
all 3355
= 2333 2171
imp 3357 85
ind 38
= 17 1
subst 3002 2171 1 2738 460
subst 3360 2333 1 3361 2686
intro 3362
mp 3358 3359 3363
= 2780 9
inj 25 8
law 3366
+ 93 6
= 3368 1
subst 3369 2475 9 2497 460
= 1 3368
addS 17 1
law 3372
refl 3352
law 3374
subst 3371 3352 2780 3373 3375
subst 2783 3352 9 3370 3376
mp 3365 3367 3377
mp 36 460 3378
intro 3379
intro 3380
gen 3381
mp 3356 3364 3382
gen 3383
gen 3384
mp 41 3351 3385
intro 3386
+ 93 18
= 3388 1
+ 321 5
= 3390 1
+ 2953 1
+ 17 93
+ 3393 1
+ 17 94
= 3394 3395
spec 2939 17 2940
spec 3396 1 3397
= 3390 13
spec 2797 5 2798
refl 19
law 3401
subst 3399 18 2953 3400 3402
subst 3391 3392 31 3398 3403
= 1 3390
+ 321 1
+ 93 25
= 3406 3407
= 2913 2412
all 3409
spec 23 17 460
spec 3410 5 3411
spec 3408 1 3412
subst 3405 19 20 3413 3402
subst 3389 19 31 3404 3414
gen 3415
gen 3416
gen 3417
mp 35 3387 3418
intro 3419
+ 17 13
+ 2772 17
= 1 3422
spec 3410 1 3411
spec 2938 5 3424
refl 26
law 3426
subst 3423 26 3421 3425 3427
= 3388 94
refl 20
law 3430
subst 3429 8 13 2696 3431
subst 3389 3421 26 3428 3432
subst 3391 20 26 3433 3413
gen 3434
gen 3435
gen 3436
mp 30 3420 3437
intro 3438
+ 18 133
+ 17 2475
= 3440 3441
imp 21 3442
all 3443
+ 8 0
+ 5 2171
= 3445 3446
ind 21
+ 18 0
= 3449 1
= 18 25
= 1 2333
refl 2171
law 3453
subst 3452 2171 1 2738 3454
refl 8
law 3456
subst 3451 1 2171 3455 3457
add0 8
law 3459
subst 3450 8 3446 3458 3460
mp 3447 3448 3461
+ 321 6
= 3463 1
s 19
s 3390
= 3466 1
s 20
s 3388
= 3469 1
+ 17 9
+ 93 2492
= 3472 94
refl 3471
law 3474
subst 3473 9 2475 2500 3475
= 1 3472
addS 17 8
law 3478
subst 3477 3471 3468 3479 3475
subst 3470 3471 3441 3476 3480
= 3466 133
refl 3465
law 3483
subst 3482 19 20 460 3484
subst 3467 3468 3441 3481 3485
addS 18 1
law 3487
subst 3464 3465 3441 3486 3488
intro 3489
gen 3490
mp 3444 3462 3491
gen 3492
gen 3493
mp 24 3439 3494
intro 3495
+ 133 5
= 2475 3497
imp 14 3498
all 3499
= 2171 2
ind 14
+ 0 5
= 1 3503
refl 2
law 3505
subst 3504 2 1 3012 3506
subst 3000 1 2 3507 2738
mp 3501 3502 3508
s 13
+ 6 17
= 1 3511
spec 11 1 460
spec 10 5 3513
refl 3497
law 3515
subst 3512 3497 3510 3514 3516
= 2492 133
refl 9
law 3519
subst 3518 8 13 460 3520
subst 2493 3510 3497 3517 3521
subst 2680 9 3497 3522 2497
intro 3523
gen 3524
mp 3500 3509 3525
gen 3526
mp 16 3496 3527
intro 3528
+ 6 133
s 2475
= 3530 3531
imp 10 3532
all 3533
+ 133 0
= 3535 2735
ind 10
+ 6 0
= 3538 1
subst 2600 1 2171 3455 2622
add0 133
law 3541
subst 3539 133 2735 3540 3542
mp 3536 3537 3543
+ 108 6
= 3545 1
s 7
s 2681
= 3548 1
s 9
s 2492
= 3551 133
refl 3550
law 3553
subst 3552 9 2475 2500 3554
= 3548 133
refl 3547
law 3557
subst 3556 7 9 460 3558
subst 3549 3550 3531 3555 3559
addS 6 1
law 3561
subst 3546 3547 3531 3560 3562
intro 3563
gen 3564
mp 3534 3544 3565
gen 3566
mp 12 3529 3567
intro 3568
+ 0 133
= 3570 133
imp 3 3571
all 3572
= 219 0
ind 3
add0 0
law 3576
mp 3574 3575 3577
+ 0 6
= 3579 1
s 2
s 3503
= 3582 133
refl 3581
law 3584
subst 3583 2 1 460 3585
addS 0 1
law 3587
subst 3580 3581 133 3586 3588
intro 3589
gen 3590
mp 3573 3578 3591
mp 4 3569 3592"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ n6)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n9) → False)) → False))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((n6 * n7) = 0) → (((((n7 = 0) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n14) = (Nat.succ ((Nat.succ n6) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n6) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, ((((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) → ((((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → (((((n21 * n22) = 0) → ((((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) → (((((n23 * n24) = 0) → ((((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n7) → False)) → False) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n7) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 = n12) → ((((n9 = n13) → ((((n10 = n15) → ((n11 = n14) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n3) + n12) = n2) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n5) + n12) = n4) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n7) + n12) = n6) → False)) → False) → ((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n10) → False)) → False))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ n6))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (((Nat.succ n10) + n11) = n9)))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((n6 * n7) = 0) → ((((n7 = 0) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n14 : Nat, (((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n14) = (Nat.succ ((Nat.succ n6) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))))) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n6)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)))) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, ((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) ∧ ((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ (((n21 * n22) = 0) ∧ ((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) ∧ (((n23 * n24) = 0) ∧ (((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n7)) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n7)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27))))))))))))))))))))))))) → ((n8 = n12) ∧ ((n9 = n13) ∧ ((n10 = n15) ∧ (n11 = n14)))))))))))) → ((∃ n12 : Nat, (((Nat.succ n3) + n12) = n2)) → ((∃ n12 : Nat, (((Nat.succ n5) + n12) = n4)) → ((∃ n12 : Nat, (((Nat.succ n7) + n12) = n6)) → (∃ n12 : Nat, (((Nat.succ n11) + n12) = n10)))))))))))))))))))))))) :=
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
