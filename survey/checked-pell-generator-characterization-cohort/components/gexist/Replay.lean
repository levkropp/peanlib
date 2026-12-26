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
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
* 2 2
= 4 10
imp 11 6
all 12
s 1
+ 14 2
v n1
* 1 16
s 17
= 15 18
imp 19 6
all 20
imp 21 6
* 2 18
+ 23 1
= 4 24
imp 25 6
all 26
imp 27 6
imp 28 6
imp 22 29
imp 30 6
s 4
+ 32 2
s 14
s 34
v n7
* 35 36
+ 37 14
* 38 38
* 38 39
* 38 40
s 41
= 33 42
imp 43 6
all 44
imp 45 6
s 16
+ 47 2
v n3
* 32 49
s 50
= 48 51
imp 52 6
all 53
imp 54 6
v n4
* 2 51
+ 57 16
= 56 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 55 63
imp 64 6
* 16 34
s 66
+ 67 2
s 32
* 69 49
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 2 71
+ 76 66
= 56 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
imp 65 84
imp 46 85
all 86
all 87
s 49
+ 89 2
v n5
* 35 91
+ 92 14
* 93 93
* 93 94
* 93 95
s 96
s 97
* 98 16
s 99
= 90 100
imp 101 6
all 102
imp 103 6
* 2 100
+ 105 49
= 4 106
imp 107 6
all 108
imp 109 6
imp 110 6
imp 104 111
imp 112 6
imp 113 6
imp 88 114
imp 115 6
imp 116 6
imp 31 117
imp 118 6
imp 119 6
all 120
imp 121 6
imp 122 6
all 123
imp 124 6
= 33 91
imp 126 6
all 127
imp 128 6
s 35
+ 37 130
* 16 131
s 132
+ 133 2
= 134 71
imp 135 6
all 136
imp 137 6
+ 76 132
= 56 139
imp 140 6
all 141
imp 142 6
imp 143 6
imp 138 144
imp 145 6
imp 65 146
imp 129 147
all 148
all 149
s 56
+ 151 2
* 89 16
s 153
= 152 154
imp 155 6
all 156
imp 157 6
* 2 154
+ 159 56
= 4 160
imp 161 6
all 162
imp 163 6
imp 164 6
imp 158 165
imp 166 6
imp 167 6
imp 150 168
imp 169 6
imp 170 6
imp 31 171
imp 172 6
imp 173 6
all 174
imp 175 6
imp 176 6
all 177
imp 178 6
imp 179 6
imp 125 180
imp 181 6
imp 182 6
all 183
imp 184 6
+ 4 2
* 56 56
* 14 56
+ 187 188
+ 189 14
* 49 49
* 190 191
= 186 192
imp 193 6
all 194
imp 195 6
+ 16 2
= 197 192
imp 198 6
all 199
imp 200 6
= 15 4
imp 202 6
all 203
imp 204 6
= 3 16
imp 206 6
all 207
imp 208 6
* 16 16
* 49 10
+ 211 1
= 210 212
imp 213 6
imp 209 214
imp 215 6
* 91 10
+ 217 1
= 210 218
imp 219 6
imp 209 220
imp 221 6
imp 222 6
all 223
imp 224 6
+ 49 2
= 226 16
imp 227 6
all 228
imp 229 6
imp 225 230
all 231
imp 232 6
imp 216 233
imp 234 6
imp 235 6
imp 205 236
imp 237 6
imp 238 6
imp 201 239
imp 240 6
imp 241 6
imp 196 242
imp 243 6
imp 244 6
all 245
imp 246 6
imp 247 6
all 248
imp 249 6
imp 185 250
imp 13 251
imp 9 252
all 253
all 254
* 4 10
+ 256 1
= 210 257
imp 258 6
imp 209 259
imp 260 6
* 56 10
+ 262 1
= 210 263
imp 264 6
imp 209 265
imp 266 6
imp 267 6
all 268
imp 269 6
imp 270 230
all 271
* 16 0
= 273 0
* 2 0
= 275 0
* 0 0
+ 210 277
+ 10 277
* 0 279
* 0 2
+ 281 275
* 4 282
+ 280 283
+ 278 284
+ 285 0
* 0 16
+ 287 273
* 4 279
* 0 282
+ 289 290
+ 288 291
+ 292 1
= 286 293
+ 1 0
s 295
+ 296 2
= 297 4
imp 298 6
all 299
imp 300 6
* 49 4
= 302 0
* 16 2
= 304 0
* 4 4
+ 191 306
+ 210 10
* 0 308
v n6
* 2 16
+ 311 304
* 310 312
+ 309 313
+ 307 314
+ 315 0
* 4 49
+ 317 302
* 310 308
* 0 312
+ 319 320
+ 318 321
+ 322 1
= 316 323
+ 1 49
s 325
+ 326 2
= 327 56
imp 328 6
all 329
imp 330 6
+ 310 0
+ 332 2
+ 56 49
= 333 334
imp 335 6
all 336
imp 337 6
imp 331 338
imp 324 339
imp 305 340
imp 303 341
all 342
all 343
all 344
all 345
imp 346 6
imp 209 347
imp 348 6
imp 349 6
imp 301 350
imp 351 6
imp 352 6
imp 294 353
imp 354 6
imp 355 6
imp 276 356
imp 357 6
imp 358 6
imp 274 359
imp 360 6
imp 272 361
imp 261 362
imp 205 363
all 364
all 365
all 366
* 91 56
= 368 0
* 56 308
* 91 312
+ 370 371
+ 307 372
+ 373 0
* 91 308
* 56 312
+ 375 376
+ 318 377
+ 378 1
= 374 379
= 48 4
imp 381 6
all 382
imp 383 6
v n8
* 385 308
v n9
* 387 312
+ 386 388
+ 307 389
+ 390 0
* 387 308
* 385 312
+ 392 393
+ 318 394
+ 395 1
= 391 396
+ 385 36
+ 398 2
= 399 334
imp 400 6
all 401
imp 402 6
imp 331 403
imp 397 404
imp 305 405
imp 303 406
all 407
all 408
all 409
all 410
imp 411 6
imp 384 412
imp 413 6
imp 414 6
imp 331 415
imp 416 6
= 56 0
* 295 295
+ 419 1
+ 0 0
* 421 421
+ 422 0
+ 420 423
* 424 424
+ 425 420
s 426
+ 427 2
= 428 18
imp 429 6
all 430
imp 431 6
+ 23 426
= 4 433
imp 434 6
all 435
imp 436 6
imp 437 6
imp 432 438
imp 439 6
+ 310 91
* 441 441
+ 442 310
* 334 334
+ 444 56
+ 443 445
* 446 446
+ 447 443
s 448
+ 449 2
s 385
* 451 16
s 452
= 450 453
imp 454 6
all 455
imp 456 6
* 2 453
+ 458 448
= 4 459
imp 460 6
all 461
imp 462 6
imp 463 6
imp 457 464
imp 465 6
v n11
= 90 467
imp 468 6
all 469
imp 470 6
* 89 56
s 472
= 33 473
imp 474 6
all 475
imp 476 6
* 2 473
+ 478 4
= 91 479
imp 480 6
all 481
imp 482 6
imp 483 6
imp 477 484
imp 485 6
s 89
* 487 56
s 488
= 48 489
imp 490 6
all 491
imp 492 6
* 2 489
+ 494 16
= 91 495
imp 496 6
all 497
imp 498 6
imp 499 6
imp 493 500
imp 501 6
+ 36 310
* 503 503
+ 504 36
+ 91 56
* 506 506
+ 507 91
+ 505 508
* 509 509
+ 510 505
= 387 511
+ 49 4
* 513 513
+ 514 49
* 197 197
+ 516 16
+ 515 517
* 518 518
+ 519 515
= 385 520
v n26
* 36 522
v n25
* 310 524
+ 523 525
v n28
v n24
* 91 528
v n23
* 56 530
+ 529 531
* 527 532
v n27
* 56 528
* 91 530
+ 535 536
* 534 537
+ 533 538
+ 526 539
+ 540 4
* 310 522
* 36 524
+ 542 543
* 534 532
* 527 537
+ 545 546
+ 544 547
+ 548 49
= 541 549
* 36 528
* 310 530
+ 551 552
* 91 522
* 56 524
+ 554 555
+ 553 556
+ 557 2
* 310 528
* 36 530
+ 559 560
* 56 522
* 91 524
+ 562 563
+ 561 564
+ 565 16
= 558 566
imp 567 6
imp 305 568
imp 569 6
imp 570 6
imp 550 571
imp 572 6
imp 573 6
imp 303 574
imp 575 6
imp 576 6
imp 521 577
imp 578 6
imp 579 6
imp 512 580
imp 581 6
imp 582 6
all 583
imp 584 6
imp 585 6
all 586
imp 587 6
imp 588 6
all 589
imp 590 6
imp 591 6
all 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 6
all 598
imp 599 6
imp 600 6
all 601
imp 602 6
imp 603 6
all 604
imp 605 6
imp 502 606
imp 486 607
imp 471 608
all 609
all 610
all 611
imp 612 6
imp 466 613
imp 614 6
imp 615 6
imp 440 616
imp 617 6
imp 618 6
all 619
imp 620 6
imp 621 6
all 622
imp 623 6
imp 418 624
= 91 0
= 3 91
imp 627 6
all 628
imp 629 6
s 467
* 631 16
s 632
= 450 633
imp 634 6
all 635
imp 636 6
* 2 633
+ 638 448
= 4 639
imp 640 6
all 641
imp 642 6
imp 643 6
imp 637 644
imp 645 6
v n14
= 90 647
imp 648 6
all 649
imp 650 6
v n30
* 36 652
v n29
* 310 654
+ 653 655
v n32
* 91 527
* 56 534
+ 658 659
* 657 660
v n31
* 56 527
* 91 534
+ 663 664
* 662 665
+ 661 666
+ 656 667
+ 668 4
* 310 652
* 36 654
+ 670 671
* 662 660
* 657 665
+ 673 674
+ 672 675
+ 676 49
= 669 677
* 36 527
* 310 534
+ 679 680
* 91 652
* 56 654
+ 682 683
+ 681 684
+ 685 2
* 310 527
* 36 534
+ 687 688
* 56 652
* 91 654
+ 690 691
+ 689 692
+ 693 16
= 686 694
imp 695 6
imp 305 696
imp 697 6
imp 698 6
imp 678 699
imp 700 6
imp 701 6
imp 303 702
imp 703 6
imp 704 6
imp 521 705
imp 706 6
imp 707 6
imp 512 708
imp 709 6
imp 710 6
all 711
imp 712 6
imp 713 6
all 714
imp 715 6
imp 716 6
all 717
imp 718 6
imp 719 6
all 720
imp 721 6
imp 722 6
all 723
imp 724 6
imp 725 6
all 726
imp 727 6
imp 728 6
all 729
imp 730 6
imp 731 6
all 732
imp 733 6
imp 502 734
imp 486 735
imp 651 736
all 737
all 738
all 739
imp 740 6
imp 646 741
imp 742 6
imp 743 6
imp 440 744
imp 745 6
imp 746 6
all 747
imp 748 6
imp 749 6
all 750
imp 751 6
= 36 49
= 310 4
= 91 2
= 56 16
imp 756 6
imp 755 757
imp 758 6
imp 759 6
imp 754 760
imp 761 6
imp 762 6
imp 753 763
imp 764 6
imp 752 765
all 766
all 767
all 768
all 769
imp 630 770
imp 626 771
imp 772 6
imp 625 773
imp 774 6
= 387 49
= 385 4
= 36 16
= 310 2
imp 779 6
imp 778 780
imp 781 6
imp 782 6
imp 777 783
imp 784 6
imp 785 6
imp 776 786
imp 787 6
imp 788 6
= 387 4
= 385 49
= 36 2
= 310 16
imp 793 6
imp 792 794
imp 795 6
imp 796 6
imp 791 797
imp 798 6
imp 799 6
imp 790 800
imp 801 6
imp 789 802
imp 803 6
imp 775 804
imp 805 6
imp 806 6
imp 369 807
imp 808 6
imp 809 6
all 810
imp 811 6
imp 812 6
all 813
imp 814 6
imp 815 6
all 816
imp 817 6
imp 818 6
all 819
imp 820 6
imp 821 6
all 822
imp 823 6
imp 824 6
all 825
imp 826 6
imp 397 827
imp 305 828
imp 303 829
all 830
all 831
all 832
all 833
imp 834 6
imp 384 835
imp 836 6
imp 837 6
imp 331 838
imp 839 6
imp 417 840
imp 380 841
imp 305 842
imp 303 843
imp 369 844
all 845
all 846
all 847
all 848
all 849
all 850
* 387 385
= 852 0
* 36 310
= 854 0
* 36 36
* 310 310
+ 856 857
* 91 91
+ 859 187
* 385 860
* 56 91
+ 862 368
* 387 863
+ 861 864
+ 858 865
+ 866 0
* 310 36
+ 868 854
* 387 860
* 385 863
+ 870 871
+ 869 872
+ 873 1
= 867 874
+ 1 36
s 876
+ 877 2
= 878 385
imp 879 6
all 880
imp 881 6
s 91
+ 883 2
= 884 310
imp 885 6
all 886
imp 887 6
v n12
* 889 308
v n13
* 891 312
+ 890 892
+ 307 893
+ 894 0
* 891 308
* 889 312
+ 896 897
+ 318 898
+ 899 1
= 895 900
imp 471 736
all 902
all 903
all 904
imp 905 6
imp 466 906
imp 907 6
imp 908 6
imp 440 909
imp 910 6
imp 911 6
all 912
imp 913 6
imp 914 6
all 915
imp 916 6
imp 418 917
v n34
* 36 919
v n33
* 310 921
+ 920 922
v n36
* 91 657
* 56 662
+ 925 926
* 924 927
v n35
* 56 657
* 91 662
+ 930 931
* 929 932
+ 928 933
+ 923 934
+ 935 4
* 310 919
* 36 921
+ 937 938
* 929 927
* 924 932
+ 940 941
+ 939 942
+ 943 49
= 936 944
* 36 657
* 310 662
+ 946 947
* 91 919
* 56 921
+ 949 950
+ 948 951
+ 952 2
* 310 657
* 36 662
+ 954 955
* 56 919
* 91 921
+ 957 958
+ 956 959
+ 960 16
= 953 961
imp 962 6
imp 305 963
imp 964 6
imp 965 6
imp 945 966
imp 967 6
imp 968 6
imp 303 969
imp 970 6
imp 971 6
imp 521 972
imp 973 6
imp 974 6
imp 512 975
imp 976 6
imp 977 6
all 978
imp 979 6
imp 980 6
all 981
imp 982 6
imp 983 6
all 984
imp 985 6
imp 986 6
all 987
imp 988 6
imp 989 6
all 990
imp 991 6
imp 992 6
all 993
imp 994 6
imp 995 6
all 996
imp 997 6
imp 998 6
all 999
imp 1000 6
imp 502 1001
imp 486 1002
imp 651 1003
all 1004
all 1005
all 1006
imp 1007 6
imp 646 1008
imp 1009 6
imp 1010 6
imp 440 1011
imp 1012 6
imp 1013 6
all 1014
imp 1015 6
imp 1016 6
all 1017
imp 1018 6
imp 1019 765
all 1020
all 1021
all 1022
all 1023
imp 630 1024
imp 626 1025
imp 1026 6
imp 918 1027
imp 1028 6
imp 1029 804
imp 1030 6
imp 1031 6
imp 369 1032
imp 1033 6
imp 1034 6
all 1035
imp 1036 6
imp 1037 6
all 1038
imp 1039 6
imp 1040 6
all 1041
imp 1042 6
imp 1043 6
all 1044
imp 1045 6
imp 1046 6
all 1047
imp 1048 6
imp 1049 6
all 1050
imp 1051 6
imp 901 1052
imp 305 1053
imp 303 1054
all 1055
all 1056
all 1057
all 1058
imp 1059 6
imp 888 1060
imp 1061 6
imp 1062 6
imp 882 1063
imp 1064 6
* 657 532
* 662 537
+ 1066 1067
+ 526 1068
+ 1069 4
* 662 532
* 657 537
+ 1071 1072
+ 544 1073
+ 1074 49
= 1070 1075
imp 1076 571
imp 1077 6
imp 1078 6
imp 303 1079
imp 1080 6
imp 1081 6
imp 521 1082
imp 1083 6
imp 1084 6
imp 512 1085
imp 1086 6
imp 1087 6
all 1088
imp 1089 6
imp 1090 6
all 1091
imp 1092 6
imp 1093 6
all 1094
imp 1095 6
imp 1096 6
all 1097
imp 1098 6
imp 1099 6
all 1100
imp 1101 6
imp 1102 6
all 1103
imp 1104 6
imp 1105 6
all 1106
imp 1107 6
imp 1108 6
all 1109
imp 1110 6
imp 502 1111
imp 486 1112
imp 471 1113
all 1114
all 1115
all 1116
imp 1117 6
imp 466 1118
imp 1119 6
imp 1120 6
imp 440 1121
imp 1122 6
imp 1123 6
all 1124
imp 1125 6
imp 1126 6
all 1127
imp 1128 6
imp 418 1129
* 924 660
* 929 665
+ 1131 1132
+ 656 1133
+ 1134 4
* 929 660
* 924 665
+ 1136 1137
+ 672 1138
+ 1139 49
= 1135 1140
imp 1141 699
imp 1142 6
imp 1143 6
imp 303 1144
imp 1145 6
imp 1146 6
imp 521 1147
imp 1148 6
imp 1149 6
imp 512 1150
imp 1151 6
imp 1152 6
all 1153
imp 1154 6
imp 1155 6
all 1156
imp 1157 6
imp 1158 6
all 1159
imp 1160 6
imp 1161 6
all 1162
imp 1163 6
imp 1164 6
all 1165
imp 1166 6
imp 1167 6
all 1168
imp 1169 6
imp 1170 6
all 1171
imp 1172 6
imp 1173 6
all 1174
imp 1175 6
imp 502 1176
imp 486 1177
imp 651 1178
all 1179
all 1180
all 1181
imp 1182 6
imp 646 1183
imp 1184 6
imp 1185 6
imp 440 1186
imp 1187 6
imp 1188 6
all 1189
imp 1190 6
imp 1191 6
all 1192
imp 1193 6
imp 1194 765
all 1195
all 1196
all 1197
all 1198
imp 630 1199
imp 626 1200
imp 1201 6
imp 1130 1202
imp 1203 6
imp 1204 804
imp 1205 6
imp 1206 6
imp 369 1207
imp 1208 6
imp 1209 6
all 1210
imp 1211 6
imp 1212 6
all 1213
imp 1214 6
imp 1215 6
all 1216
imp 1217 6
imp 1218 6
all 1219
imp 1220 6
imp 1221 6
all 1222
imp 1223 6
imp 1224 6
all 1225
imp 1226 6
imp 901 1227
imp 305 1228
imp 303 1229
all 1230
all 1231
all 1232
all 1233
imp 1234 6
imp 384 1235
imp 1236 6
imp 1237 6
imp 331 1238
imp 1239 6
= 91 16
= 56 2
imp 1242 6
imp 1241 1243
imp 1244 6
imp 1245 6
imp 754 1246
imp 1247 6
imp 1248 6
imp 753 1249
imp 1250 6
imp 1240 1251
imp 1065 1252
imp 397 1253
imp 305 1254
imp 303 1255
imp 875 1256
imp 369 1257
imp 855 1258
imp 853 1259
all 1260
all 1261
all 1262
all 1263
all 1264
all 1265
all 1266
all 1267
all 1268
all 1269
* 49 282
+ 280 1271
+ 278 1272
+ 1273 0
* 49 279
+ 1275 290
+ 288 1276
+ 1277 1
= 1274 1278
* 36 312
+ 309 1280
+ 307 1281
+ 1282 0
* 36 308
+ 1284 320
+ 318 1285
+ 1286 1
= 1283 1287
* 310 0
+ 551 1289
* 56 0
+ 536 1291
* 522 1292
* 91 0
+ 531 1294
* 0 1295
+ 1293 1296
+ 1290 1297
+ 1298 4
* 36 0
+ 559 1300
* 0 1292
* 522 1295
+ 1302 1303
+ 1301 1304
+ 1305 49
= 1299 1306
+ 560 1289
+ 529 1291
+ 1308 1309
+ 1310 2
+ 552 1300
+ 535 1294
+ 1312 1313
+ 1314 16
= 1311 1315
imp 1316 6
imp 305 1317
imp 1318 6
imp 1319 6
imp 1307 1320
imp 1321 6
imp 1322 6
imp 303 1323
imp 1324 6
imp 1325 6
imp 521 1326
imp 1327 6
imp 1328 6
imp 512 1329
imp 1330 6
imp 1331 6
all 1332
imp 1333 6
imp 1334 6
all 1335
imp 1336 6
imp 1337 6
all 1338
imp 1339 6
imp 1340 6
all 1341
imp 1342 6
imp 1343 6
all 1344
imp 1345 6
imp 1346 6
all 1347
imp 1348 6
imp 1349 6
all 1350
imp 1351 6
imp 1352 6
all 1353
imp 1354 6
imp 502 1355
imp 486 1356
imp 471 1357
all 1358
all 1359
all 1360
imp 1361 6
imp 466 1362
imp 1363 6
imp 1364 6
imp 440 1365
imp 1366 6
imp 1367 6
all 1368
imp 1369 6
imp 1370 6
all 1371
imp 1372 6
imp 418 1373
+ 679 1289
+ 664 1291
* 652 1376
+ 659 1294
* 0 1378
+ 1377 1379
+ 1375 1380
+ 1381 4
+ 687 1300
* 0 1376
* 652 1378
+ 1384 1385
+ 1383 1386
+ 1387 49
= 1382 1388
+ 688 1289
+ 658 1291
+ 1390 1391
+ 1392 2
+ 680 1300
+ 663 1294
+ 1394 1395
+ 1396 16
= 1393 1397
imp 1398 6
imp 305 1399
imp 1400 6
imp 1401 6
imp 1389 1402
imp 1403 6
imp 1404 6
imp 303 1405
imp 1406 6
imp 1407 6
imp 521 1408
imp 1409 6
imp 1410 6
imp 512 1411
imp 1412 6
imp 1413 6
all 1414
imp 1415 6
imp 1416 6
all 1417
imp 1418 6
imp 1419 6
all 1420
imp 1421 6
imp 1422 6
all 1423
imp 1424 6
imp 1425 6
all 1426
imp 1427 6
imp 1428 6
all 1429
imp 1430 6
imp 1431 6
all 1432
imp 1433 6
imp 1434 6
all 1435
imp 1436 6
imp 502 1437
imp 486 1438
imp 651 1439
all 1440
all 1441
all 1442
imp 1443 6
imp 646 1444
imp 1445 6
imp 1446 6
imp 440 1447
imp 1448 6
imp 1449 6
all 1450
imp 1451 6
imp 1452 6
all 1453
imp 1454 6
imp 1455 765
all 1456
all 1457
all 1458
all 1459
imp 630 1460
imp 626 1461
imp 1462 6
imp 1374 1463
imp 1464 6
imp 1465 804
imp 1466 6
imp 1467 6
imp 369 1468
imp 1469 6
imp 1470 6
all 1471
imp 1472 6
imp 1473 6
all 1474
imp 1475 6
imp 1476 6
all 1477
imp 1478 6
imp 1479 6
all 1480
imp 1481 6
imp 1482 6
all 1483
imp 1484 6
imp 1485 6
all 1486
imp 1487 6
imp 1288 1488
imp 305 1489
imp 303 1490
all 1491
all 1492
all 1493
all 1494
imp 1495 6
imp 209 1496
imp 1497 6
imp 1498 6
imp 301 1499
imp 1500 6
imp 1501 6
imp 1279 1502
imp 1503 6
imp 1504 6
imp 276 1505
imp 1506 6
imp 1507 6
imp 274 1508
imp 1509 6
* 467 312
+ 309 1511
+ 307 1512
+ 1513 0
* 467 308
+ 1515 320
+ 318 1516
+ 1517 1
= 1514 1518
* 652 532
* 0 537
+ 1520 1521
+ 526 1522
+ 1523 4
* 0 532
* 652 537
+ 1525 1526
+ 544 1527
+ 1528 49
= 1524 1529
imp 1530 571
imp 1531 6
imp 1532 6
imp 303 1533
imp 1534 6
imp 1535 6
imp 521 1536
imp 1537 6
imp 1538 6
imp 512 1539
imp 1540 6
imp 1541 6
all 1542
imp 1543 6
imp 1544 6
all 1545
imp 1546 6
imp 1547 6
all 1548
imp 1549 6
imp 1550 6
all 1551
imp 1552 6
imp 1553 6
all 1554
imp 1555 6
imp 1556 6
all 1557
imp 1558 6
imp 1559 6
all 1560
imp 1561 6
imp 1562 6
all 1563
imp 1564 6
imp 502 1565
imp 486 1566
imp 471 1567
all 1568
all 1569
all 1570
imp 1571 6
imp 466 1572
imp 1573 6
imp 1574 6
imp 440 1575
imp 1576 6
imp 1577 6
all 1578
imp 1579 6
imp 1580 6
all 1581
imp 1582 6
imp 418 1583
* 919 660
* 0 665
+ 1585 1586
+ 656 1587
+ 1588 4
* 0 660
* 919 665
+ 1590 1591
+ 672 1592
+ 1593 49
= 1589 1594
imp 1595 699
imp 1596 6
imp 1597 6
imp 303 1598
imp 1599 6
imp 1600 6
imp 521 1601
imp 1602 6
imp 1603 6
imp 512 1604
imp 1605 6
imp 1606 6
all 1607
imp 1608 6
imp 1609 6
all 1610
imp 1611 6
imp 1612 6
all 1613
imp 1614 6
imp 1615 6
all 1616
imp 1617 6
imp 1618 6
all 1619
imp 1620 6
imp 1621 6
all 1622
imp 1623 6
imp 1624 6
all 1625
imp 1626 6
imp 1627 6
all 1628
imp 1629 6
imp 502 1630
imp 486 1631
imp 651 1632
all 1633
all 1634
all 1635
imp 1636 6
imp 646 1637
imp 1638 6
imp 1639 6
imp 440 1640
imp 1641 6
imp 1642 6
all 1643
imp 1644 6
imp 1645 6
all 1646
imp 1647 6
imp 1648 765
all 1649
all 1650
all 1651
all 1652
imp 630 1653
imp 626 1654
imp 1655 6
imp 1584 1656
imp 1657 6
imp 1658 804
imp 1659 6
imp 1660 6
imp 369 1661
imp 1662 6
imp 1663 6
all 1664
imp 1665 6
imp 1666 6
all 1667
imp 1668 6
imp 1669 6
all 1670
imp 1671 6
imp 1672 6
all 1673
imp 1674 6
imp 1675 6
all 1676
imp 1677 6
imp 1678 6
all 1679
imp 1680 6
imp 1519 1681
imp 305 1682
imp 303 1683
all 1684
all 1685
all 1686
all 1687
imp 1688 6
imp 384 1689
imp 1690 6
imp 1691 6
imp 331 1692
imp 1693 6
= 91 49
= 0 4
= 0 2
imp 1697 6
imp 756 1698
imp 1699 6
imp 1700 6
imp 1696 1701
imp 1702 6
imp 1703 6
imp 1695 1704
imp 1705 6
imp 1694 1706
imp 1288 1707
imp 305 1708
imp 303 1709
all 1710
all 1711
all 1712
all 1713
imp 1714 6
imp 1510 1715
imp 1716 6
imp 1717 6
imp 201 1718
imp 1719 6
imp 1720 6
imp 196 1721
imp 1722 6
imp 1723 6
all 1724
imp 1725 6
imp 1726 6
all 1727
imp 1728 6
imp 185 1729
imp 13 1730
imp 9 1731
all 1732
all 1733
imp 1270 1734
imp 851 1735
imp 367 1736
imp 255 1737"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
* 2 2
= 4 10
imp 11 6
all 12
s 1
+ 14 2
v n1
* 1 16
s 17
= 15 18
imp 19 6
all 20
imp 21 6
* 2 18
+ 23 1
= 4 24
imp 25 6
all 26
imp 27 6
imp 28 6
imp 22 29
imp 30 6
s 4
+ 32 2
s 14
s 34
v n7
* 35 36
+ 37 14
* 38 38
* 38 39
* 38 40
s 41
= 33 42
imp 43 6
all 44
imp 45 6
s 16
+ 47 2
v n3
* 32 49
s 50
= 48 51
imp 52 6
all 53
imp 54 6
v n4
* 2 51
+ 57 16
= 56 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 55 63
imp 64 6
* 16 34
s 66
+ 67 2
s 32
* 69 49
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 2 71
+ 76 66
= 56 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
imp 65 84
imp 46 85
all 86
all 87
s 49
+ 89 2
v n5
* 35 91
+ 92 14
* 93 93
* 93 94
* 93 95
s 96
s 97
* 98 16
s 99
= 90 100
imp 101 6
all 102
imp 103 6
* 2 100
+ 105 49
= 4 106
imp 107 6
all 108
imp 109 6
imp 110 6
imp 104 111
imp 112 6
imp 113 6
imp 88 114
imp 115 6
imp 116 6
imp 31 117
imp 118 6
imp 119 6
all 120
imp 121 6
imp 122 6
all 123
imp 124 6
= 33 91
imp 126 6
all 127
imp 128 6
s 35
+ 37 130
* 16 131
s 132
+ 133 2
= 134 71
imp 135 6
all 136
imp 137 6
+ 76 132
= 56 139
imp 140 6
all 141
imp 142 6
imp 143 6
imp 138 144
imp 145 6
imp 65 146
imp 129 147
all 148
all 149
s 56
+ 151 2
* 89 16
s 153
= 152 154
imp 155 6
all 156
imp 157 6
* 2 154
+ 159 56
= 4 160
imp 161 6
all 162
imp 163 6
imp 164 6
imp 158 165
imp 166 6
imp 167 6
imp 150 168
imp 169 6
imp 170 6
imp 31 171
imp 172 6
imp 173 6
all 174
imp 175 6
imp 176 6
all 177
imp 178 6
imp 179 6
imp 125 180
imp 181 6
imp 182 6
all 183
imp 184 6
+ 4 2
* 56 56
* 14 56
+ 187 188
+ 189 14
* 49 49
* 190 191
= 186 192
imp 193 6
all 194
imp 195 6
+ 16 2
= 197 192
imp 198 6
all 199
imp 200 6
= 15 4
imp 202 6
all 203
imp 204 6
= 3 16
imp 206 6
all 207
imp 208 6
* 16 16
* 49 10
+ 211 1
= 210 212
imp 213 6
imp 209 214
imp 215 6
* 91 10
+ 217 1
= 210 218
imp 219 6
imp 209 220
imp 221 6
imp 222 6
all 223
imp 224 6
+ 49 2
= 226 16
imp 227 6
all 228
imp 229 6
imp 225 230
all 231
imp 232 6
imp 216 233
imp 234 6
imp 235 6
imp 205 236
imp 237 6
imp 238 6
imp 201 239
imp 240 6
imp 241 6
imp 196 242
imp 243 6
imp 244 6
all 245
imp 246 6
imp 247 6
all 248
imp 249 6
imp 185 250
imp 13 251
imp 9 252
all 253
all 254
imp 255 255
* 4 10
+ 257 1
= 210 258
imp 259 6
imp 209 260
imp 261 6
* 56 10
+ 263 1
= 210 264
imp 265 6
imp 209 266
imp 267 6
imp 268 6
all 269
imp 270 6
imp 271 230
all 272
* 16 0
= 274 0
* 2 0
= 276 0
* 0 0
+ 210 278
+ 10 278
* 0 280
* 0 2
+ 282 276
* 4 283
+ 281 284
+ 279 285
+ 286 0
* 0 16
+ 288 274
* 4 280
* 0 283
+ 290 291
+ 289 292
+ 293 1
= 287 294
+ 1 0
s 296
+ 297 2
= 298 4
imp 299 6
all 300
imp 301 6
* 49 4
= 303 0
* 16 2
= 305 0
* 4 4
+ 191 307
+ 210 10
* 0 309
v n6
* 2 16
+ 312 305
* 311 313
+ 310 314
+ 308 315
+ 316 0
* 4 49
+ 318 303
* 311 309
* 0 313
+ 320 321
+ 319 322
+ 323 1
= 317 324
+ 1 49
s 326
+ 327 2
= 328 56
imp 329 6
all 330
imp 331 6
+ 311 0
+ 333 2
+ 56 49
= 334 335
imp 336 6
all 337
imp 338 6
imp 332 339
imp 325 340
imp 306 341
imp 304 342
all 343
all 344
all 345
all 346
imp 347 6
imp 209 348
imp 349 6
imp 350 6
imp 302 351
imp 352 6
imp 353 6
imp 295 354
imp 355 6
imp 356 6
imp 277 357
imp 358 6
imp 359 6
imp 275 360
imp 361 6
imp 273 362
imp 262 363
imp 205 364
all 365
all 366
all 367
imp 368 368
* 91 56
= 370 0
* 56 309
* 91 313
+ 372 373
+ 308 374
+ 375 0
* 91 309
* 56 313
+ 377 378
+ 319 379
+ 380 1
= 376 381
= 48 4
imp 383 6
all 384
imp 385 6
v n8
* 387 309
v n9
* 389 313
+ 388 390
+ 308 391
+ 392 0
* 389 309
* 387 313
+ 394 395
+ 319 396
+ 397 1
= 393 398
+ 387 36
+ 400 2
= 401 335
imp 402 6
all 403
imp 404 6
imp 332 405
imp 399 406
imp 306 407
imp 304 408
all 409
all 410
all 411
all 412
imp 413 6
imp 386 414
imp 415 6
imp 416 6
imp 332 417
imp 418 6
= 56 0
* 296 296
+ 421 1
+ 0 0
* 423 423
+ 424 0
+ 422 425
* 426 426
+ 427 422
s 428
+ 429 2
= 430 18
imp 431 6
all 432
imp 433 6
+ 23 428
= 4 435
imp 436 6
all 437
imp 438 6
imp 439 6
imp 434 440
imp 441 6
+ 311 91
* 443 443
+ 444 311
* 335 335
+ 446 56
+ 445 447
* 448 448
+ 449 445
s 450
+ 451 2
s 387
* 453 16
s 454
= 452 455
imp 456 6
all 457
imp 458 6
* 2 455
+ 460 450
= 4 461
imp 462 6
all 463
imp 464 6
imp 465 6
imp 459 466
imp 467 6
v n11
= 90 469
imp 470 6
all 471
imp 472 6
* 89 56
s 474
= 33 475
imp 476 6
all 477
imp 478 6
* 2 475
+ 480 4
= 91 481
imp 482 6
all 483
imp 484 6
imp 485 6
imp 479 486
imp 487 6
s 89
* 489 56
s 490
= 48 491
imp 492 6
all 493
imp 494 6
* 2 491
+ 496 16
= 91 497
imp 498 6
all 499
imp 500 6
imp 501 6
imp 495 502
imp 503 6
+ 36 311
* 505 505
+ 506 36
+ 91 56
* 508 508
+ 509 91
+ 507 510
* 511 511
+ 512 507
= 389 513
+ 49 4
* 515 515
+ 516 49
* 197 197
+ 518 16
+ 517 519
* 520 520
+ 521 517
= 387 522
v n26
* 36 524
v n25
* 311 526
+ 525 527
v n28
v n24
* 91 530
v n23
* 56 532
+ 531 533
* 529 534
v n27
* 56 530
* 91 532
+ 537 538
* 536 539
+ 535 540
+ 528 541
+ 542 4
* 311 524
* 36 526
+ 544 545
* 536 534
* 529 539
+ 547 548
+ 546 549
+ 550 49
= 543 551
* 36 530
* 311 532
+ 553 554
* 91 524
* 56 526
+ 556 557
+ 555 558
+ 559 2
* 311 530
* 36 532
+ 561 562
* 56 524
* 91 526
+ 564 565
+ 563 566
+ 567 16
= 560 568
imp 569 6
imp 306 570
imp 571 6
imp 572 6
imp 552 573
imp 574 6
imp 575 6
imp 304 576
imp 577 6
imp 578 6
imp 523 579
imp 580 6
imp 581 6
imp 514 582
imp 583 6
imp 584 6
all 585
imp 586 6
imp 587 6
all 588
imp 589 6
imp 590 6
all 591
imp 592 6
imp 593 6
all 594
imp 595 6
imp 596 6
all 597
imp 598 6
imp 599 6
all 600
imp 601 6
imp 602 6
all 603
imp 604 6
imp 605 6
all 606
imp 607 6
imp 504 608
imp 488 609
imp 473 610
all 611
all 612
all 613
imp 614 6
imp 468 615
imp 616 6
imp 617 6
imp 442 618
imp 619 6
imp 620 6
all 621
imp 622 6
imp 623 6
all 624
imp 625 6
imp 420 626
= 91 0
= 3 91
imp 629 6
all 630
imp 631 6
s 469
* 633 16
s 634
= 452 635
imp 636 6
all 637
imp 638 6
* 2 635
+ 640 450
= 4 641
imp 642 6
all 643
imp 644 6
imp 645 6
imp 639 646
imp 647 6
v n14
= 90 649
imp 650 6
all 651
imp 652 6
v n30
* 36 654
v n29
* 311 656
+ 655 657
v n32
* 91 529
* 56 536
+ 660 661
* 659 662
v n31
* 56 529
* 91 536
+ 665 666
* 664 667
+ 663 668
+ 658 669
+ 670 4
* 311 654
* 36 656
+ 672 673
* 664 662
* 659 667
+ 675 676
+ 674 677
+ 678 49
= 671 679
* 36 529
* 311 536
+ 681 682
* 91 654
* 56 656
+ 684 685
+ 683 686
+ 687 2
* 311 529
* 36 536
+ 689 690
* 56 654
* 91 656
+ 692 693
+ 691 694
+ 695 16
= 688 696
imp 697 6
imp 306 698
imp 699 6
imp 700 6
imp 680 701
imp 702 6
imp 703 6
imp 304 704
imp 705 6
imp 706 6
imp 523 707
imp 708 6
imp 709 6
imp 514 710
imp 711 6
imp 712 6
all 713
imp 714 6
imp 715 6
all 716
imp 717 6
imp 718 6
all 719
imp 720 6
imp 721 6
all 722
imp 723 6
imp 724 6
all 725
imp 726 6
imp 727 6
all 728
imp 729 6
imp 730 6
all 731
imp 732 6
imp 733 6
all 734
imp 735 6
imp 504 736
imp 488 737
imp 653 738
all 739
all 740
all 741
imp 742 6
imp 648 743
imp 744 6
imp 745 6
imp 442 746
imp 747 6
imp 748 6
all 749
imp 750 6
imp 751 6
all 752
imp 753 6
= 36 49
= 311 4
= 91 2
= 56 16
imp 758 6
imp 757 759
imp 760 6
imp 761 6
imp 756 762
imp 763 6
imp 764 6
imp 755 765
imp 766 6
imp 754 767
all 768
all 769
all 770
all 771
imp 632 772
imp 628 773
imp 774 6
imp 627 775
imp 776 6
= 389 49
= 387 4
= 36 16
= 311 2
imp 781 6
imp 780 782
imp 783 6
imp 784 6
imp 779 785
imp 786 6
imp 787 6
imp 778 788
imp 789 6
imp 790 6
= 389 4
= 387 49
= 36 2
= 311 16
imp 795 6
imp 794 796
imp 797 6
imp 798 6
imp 793 799
imp 800 6
imp 801 6
imp 792 802
imp 803 6
imp 791 804
imp 805 6
imp 777 806
imp 807 6
imp 808 6
imp 371 809
imp 810 6
imp 811 6
all 812
imp 813 6
imp 814 6
all 815
imp 816 6
imp 817 6
all 818
imp 819 6
imp 820 6
all 821
imp 822 6
imp 823 6
all 824
imp 825 6
imp 826 6
all 827
imp 828 6
imp 399 829
imp 306 830
imp 304 831
all 832
all 833
all 834
all 835
imp 836 6
imp 386 837
imp 838 6
imp 839 6
imp 332 840
imp 841 6
imp 419 842
imp 382 843
imp 306 844
imp 304 845
imp 371 846
all 847
all 848
all 849
all 850
all 851
all 852
imp 853 853
* 389 387
= 855 0
* 36 311
= 857 0
* 36 36
* 311 311
+ 859 860
* 91 91
+ 862 187
* 387 863
* 56 91
+ 865 370
* 389 866
+ 864 867
+ 861 868
+ 869 0
* 311 36
+ 871 857
* 389 863
* 387 866
+ 873 874
+ 872 875
+ 876 1
= 870 877
+ 1 36
s 879
+ 880 2
= 881 387
imp 882 6
all 883
imp 884 6
s 91
+ 886 2
= 887 311
imp 888 6
all 889
imp 890 6
v n12
* 892 309
v n13
* 894 313
+ 893 895
+ 308 896
+ 897 0
* 894 309
* 892 313
+ 899 900
+ 319 901
+ 902 1
= 898 903
imp 473 738
all 905
all 906
all 907
imp 908 6
imp 468 909
imp 910 6
imp 911 6
imp 442 912
imp 913 6
imp 914 6
all 915
imp 916 6
imp 917 6
all 918
imp 919 6
imp 420 920
v n34
* 36 922
v n33
* 311 924
+ 923 925
v n36
* 91 659
* 56 664
+ 928 929
* 927 930
v n35
* 56 659
* 91 664
+ 933 934
* 932 935
+ 931 936
+ 926 937
+ 938 4
* 311 922
* 36 924
+ 940 941
* 932 930
* 927 935
+ 943 944
+ 942 945
+ 946 49
= 939 947
* 36 659
* 311 664
+ 949 950
* 91 922
* 56 924
+ 952 953
+ 951 954
+ 955 2
* 311 659
* 36 664
+ 957 958
* 56 922
* 91 924
+ 960 961
+ 959 962
+ 963 16
= 956 964
imp 965 6
imp 306 966
imp 967 6
imp 968 6
imp 948 969
imp 970 6
imp 971 6
imp 304 972
imp 973 6
imp 974 6
imp 523 975
imp 976 6
imp 977 6
imp 514 978
imp 979 6
imp 980 6
all 981
imp 982 6
imp 983 6
all 984
imp 985 6
imp 986 6
all 987
imp 988 6
imp 989 6
all 990
imp 991 6
imp 992 6
all 993
imp 994 6
imp 995 6
all 996
imp 997 6
imp 998 6
all 999
imp 1000 6
imp 1001 6
all 1002
imp 1003 6
imp 504 1004
imp 488 1005
imp 653 1006
all 1007
all 1008
all 1009
imp 1010 6
imp 648 1011
imp 1012 6
imp 1013 6
imp 442 1014
imp 1015 6
imp 1016 6
all 1017
imp 1018 6
imp 1019 6
all 1020
imp 1021 6
imp 1022 767
all 1023
all 1024
all 1025
all 1026
imp 632 1027
imp 628 1028
imp 1029 6
imp 921 1030
imp 1031 6
imp 1032 806
imp 1033 6
imp 1034 6
imp 371 1035
imp 1036 6
imp 1037 6
all 1038
imp 1039 6
imp 1040 6
all 1041
imp 1042 6
imp 1043 6
all 1044
imp 1045 6
imp 1046 6
all 1047
imp 1048 6
imp 1049 6
all 1050
imp 1051 6
imp 1052 6
all 1053
imp 1054 6
imp 904 1055
imp 306 1056
imp 304 1057
all 1058
all 1059
all 1060
all 1061
imp 1062 6
imp 891 1063
imp 1064 6
imp 1065 6
imp 885 1066
imp 1067 6
* 659 534
* 664 539
+ 1069 1070
+ 528 1071
+ 1072 4
* 664 534
* 659 539
+ 1074 1075
+ 546 1076
+ 1077 49
= 1073 1078
imp 1079 573
imp 1080 6
imp 1081 6
imp 304 1082
imp 1083 6
imp 1084 6
imp 523 1085
imp 1086 6
imp 1087 6
imp 514 1088
imp 1089 6
imp 1090 6
all 1091
imp 1092 6
imp 1093 6
all 1094
imp 1095 6
imp 1096 6
all 1097
imp 1098 6
imp 1099 6
all 1100
imp 1101 6
imp 1102 6
all 1103
imp 1104 6
imp 1105 6
all 1106
imp 1107 6
imp 1108 6
all 1109
imp 1110 6
imp 1111 6
all 1112
imp 1113 6
imp 504 1114
imp 488 1115
imp 473 1116
all 1117
all 1118
all 1119
imp 1120 6
imp 468 1121
imp 1122 6
imp 1123 6
imp 442 1124
imp 1125 6
imp 1126 6
all 1127
imp 1128 6
imp 1129 6
all 1130
imp 1131 6
imp 420 1132
* 927 662
* 932 667
+ 1134 1135
+ 658 1136
+ 1137 4
* 932 662
* 927 667
+ 1139 1140
+ 674 1141
+ 1142 49
= 1138 1143
imp 1144 701
imp 1145 6
imp 1146 6
imp 304 1147
imp 1148 6
imp 1149 6
imp 523 1150
imp 1151 6
imp 1152 6
imp 514 1153
imp 1154 6
imp 1155 6
all 1156
imp 1157 6
imp 1158 6
all 1159
imp 1160 6
imp 1161 6
all 1162
imp 1163 6
imp 1164 6
all 1165
imp 1166 6
imp 1167 6
all 1168
imp 1169 6
imp 1170 6
all 1171
imp 1172 6
imp 1173 6
all 1174
imp 1175 6
imp 1176 6
all 1177
imp 1178 6
imp 504 1179
imp 488 1180
imp 653 1181
all 1182
all 1183
all 1184
imp 1185 6
imp 648 1186
imp 1187 6
imp 1188 6
imp 442 1189
imp 1190 6
imp 1191 6
all 1192
imp 1193 6
imp 1194 6
all 1195
imp 1196 6
imp 1197 767
all 1198
all 1199
all 1200
all 1201
imp 632 1202
imp 628 1203
imp 1204 6
imp 1133 1205
imp 1206 6
imp 1207 806
imp 1208 6
imp 1209 6
imp 371 1210
imp 1211 6
imp 1212 6
all 1213
imp 1214 6
imp 1215 6
all 1216
imp 1217 6
imp 1218 6
all 1219
imp 1220 6
imp 1221 6
all 1222
imp 1223 6
imp 1224 6
all 1225
imp 1226 6
imp 1227 6
all 1228
imp 1229 6
imp 904 1230
imp 306 1231
imp 304 1232
all 1233
all 1234
all 1235
all 1236
imp 1237 6
imp 386 1238
imp 1239 6
imp 1240 6
imp 332 1241
imp 1242 6
= 91 16
= 56 2
imp 1245 6
imp 1244 1246
imp 1247 6
imp 1248 6
imp 756 1249
imp 1250 6
imp 1251 6
imp 755 1252
imp 1253 6
imp 1243 1254
imp 1068 1255
imp 399 1256
imp 306 1257
imp 304 1258
imp 878 1259
imp 371 1260
imp 858 1261
imp 856 1262
all 1263
all 1264
all 1265
all 1266
all 1267
all 1268
all 1269
all 1270
all 1271
all 1272
imp 1273 1273
= 3 49
imp 1275 6
all 1276
imp 1277 6
= 49 10
imp 1279 6
all 1280
* 35 387
+ 1282 14
* 1283 1283
* 1283 1284
* 1283 1285
s 1286
= 33 1287
imp 1288 6
all 1289
imp 1290 6
imp 1291 85
all 1292
all 1293
* 35 311
+ 1295 14
* 1296 1296
* 1296 1297
* 1296 1298
s 1299
s 1300
* 1301 16
s 1302
= 90 1303
imp 1304 6
all 1305
imp 1306 6
* 2 1303
+ 1308 49
= 4 1309
imp 1310 6
all 1311
imp 1312 6
imp 1313 6
imp 1307 1314
imp 1315 6
imp 1316 6
imp 1294 1317
imp 1318 6
imp 1319 6
imp 31 1320
imp 1321 6
imp 1322 6
all 1323
imp 1324 6
imp 1325 6
all 1326
imp 1327 6
+ 1282 130
* 16 1329
s 1330
+ 1331 2
= 1332 71
imp 1333 6
all 1334
imp 1335 6
+ 76 1330
= 56 1337
imp 1338 6
all 1339
imp 1340 6
imp 1341 6
imp 1336 1342
imp 1343 6
imp 65 1344
imp 129 1345
all 1346
all 1347
imp 1348 168
imp 1349 6
imp 1350 6
imp 31 1351
imp 1352 6
imp 1353 6
all 1354
imp 1355 6
imp 1356 6
all 1357
imp 1358 6
imp 1359 6
imp 1328 1360
imp 1361 6
imp 1362 6
all 1363
imp 1364 6
* 14 91
+ 862 1366
+ 1367 14
* 1368 191
= 186 1369
imp 1370 6
all 1371
imp 1372 6
= 197 1369
imp 1374 6
all 1375
imp 1376 6
* 311 10
+ 1378 1
= 210 1379
imp 1380 6
imp 209 1381
imp 1382 6
imp 1383 6
all 1384
imp 1385 6
imp 1386 230
all 1387
imp 1388 6
imp 268 1389
imp 1390 6
imp 1391 6
imp 205 1392
imp 1393 6
imp 1394 6
imp 1377 1395
imp 1396 6
imp 1397 6
imp 1373 1398
imp 1399 6
imp 1400 6
all 1401
imp 1402 6
imp 1403 6
all 1404
imp 1405 6
imp 1365 1406
imp 1281 1407
imp 1278 1408
hyp
mp 255 1410 1410
spec 254 16 1411
spec 1409 2 1412
mp 9 1413 1410
mp 13 1414 1410
mp 185 1415 1410
* 1368 187
= 186 1417
imp 1418 6
all 1419
imp 1420 6
= 197 1417
imp 1422 6
all 1423
imp 1424 6
* 56 283
+ 281 1426
+ 279 1427
+ 1428 0
* 56 280
+ 1430 291
+ 289 1431
+ 1432 1
= 1429 1433
+ 310 395
+ 308 1435
+ 1436 0
+ 388 321
+ 319 1438
+ 1439 1
= 1437 1440
* 311 0
+ 553 1442
* 56 0
+ 538 1444
* 536 1445
* 91 0
+ 533 1447
* 0 1448
+ 1446 1449
+ 1443 1450
+ 1451 4
* 36 0
+ 561 1453
* 0 1445
* 536 1448
+ 1455 1456
+ 1454 1457
+ 1458 49
= 1452 1459
+ 562 1442
+ 531 1444
+ 1461 1462
+ 1463 2
+ 554 1453
+ 537 1447
+ 1465 1466
+ 1467 16
= 1464 1468
imp 1469 6
imp 306 1470
imp 1471 6
imp 1472 6
imp 1460 1473
imp 1474 6
imp 1475 6
imp 304 1476
imp 1477 6
imp 1478 6
imp 523 1479
imp 1480 6
imp 1481 6
imp 514 1482
imp 1483 6
imp 1484 6
all 1485
imp 1486 6
imp 1487 6
all 1488
imp 1489 6
imp 1490 6
all 1491
imp 1492 6
imp 1493 6
all 1494
imp 1495 6
imp 1496 6
all 1497
imp 1498 6
imp 1499 6
all 1500
imp 1501 6
imp 1502 6
all 1503
imp 1504 6
imp 1505 6
all 1506
imp 1507 6
imp 504 1508
imp 488 1509
imp 473 1510
all 1511
all 1512
all 1513
imp 1514 6
imp 468 1515
imp 1516 6
imp 1517 6
imp 442 1518
imp 1519 6
imp 1520 6
all 1521
imp 1522 6
imp 1523 6
all 1524
imp 1525 6
imp 420 1526
+ 681 1442
+ 666 1444
* 664 1529
+ 661 1447
* 0 1531
+ 1530 1532
+ 1528 1533
+ 1534 4
+ 689 1453
* 0 1529
* 664 1531
+ 1537 1538
+ 1536 1539
+ 1540 49
= 1535 1541
+ 690 1442
+ 660 1444
+ 1543 1544
+ 1545 2
+ 682 1453
+ 665 1447
+ 1547 1548
+ 1549 16
= 1546 1550
imp 1551 6
imp 306 1552
imp 1553 6
imp 1554 6
imp 1542 1555
imp 1556 6
imp 1557 6
imp 304 1558
imp 1559 6
imp 1560 6
imp 523 1561
imp 1562 6
imp 1563 6
imp 514 1564
imp 1565 6
imp 1566 6
all 1567
imp 1568 6
imp 1569 6
all 1570
imp 1571 6
imp 1572 6
all 1573
imp 1574 6
imp 1575 6
all 1576
imp 1577 6
imp 1578 6
all 1579
imp 1580 6
imp 1581 6
all 1582
imp 1583 6
imp 1584 6
all 1585
imp 1586 6
imp 1587 6
all 1588
imp 1589 6
imp 504 1590
imp 488 1591
imp 653 1592
all 1593
all 1594
all 1595
imp 1596 6
imp 648 1597
imp 1598 6
imp 1599 6
imp 442 1600
imp 1601 6
imp 1602 6
all 1603
imp 1604 6
imp 1605 6
all 1606
imp 1607 6
imp 1608 767
all 1609
all 1610
all 1611
all 1612
imp 632 1613
imp 628 1614
imp 1615 6
imp 1527 1616
imp 1617 6
imp 1618 806
imp 1619 6
imp 1620 6
imp 371 1621
imp 1622 6
imp 1623 6
all 1624
imp 1625 6
imp 1626 6
all 1627
imp 1628 6
imp 1629 6
all 1630
imp 1631 6
imp 1632 6
all 1633
imp 1634 6
imp 1635 6
all 1636
imp 1637 6
imp 1638 6
all 1639
imp 1640 6
imp 1441 1641
imp 306 1642
imp 304 1643
all 1644
all 1645
all 1646
all 1647
imp 1648 6
imp 209 1649
imp 1650 6
imp 1651 6
imp 302 1652
imp 1653 6
imp 1654 6
imp 1434 1655
imp 1656 6
imp 1657 6
imp 277 1658
imp 1659 6
imp 1660 6
imp 275 1661
imp 1662 6
+ 310 900
+ 308 1664
+ 1665 0
+ 893 321
+ 319 1667
+ 1668 1
= 1666 1669
* 0 539
+ 1074 1671
+ 528 1672
+ 1673 4
* 0 534
+ 1675 1070
+ 546 1676
+ 1677 49
= 1674 1678
imp 1679 573
imp 1680 6
imp 1681 6
imp 304 1682
imp 1683 6
imp 1684 6
imp 523 1685
imp 1686 6
imp 1687 6
imp 514 1688
imp 1689 6
imp 1690 6
all 1691
imp 1692 6
imp 1693 6
all 1694
imp 1695 6
imp 1696 6
all 1697
imp 1698 6
imp 1699 6
all 1700
imp 1701 6
imp 1702 6
all 1703
imp 1704 6
imp 1705 6
all 1706
imp 1707 6
imp 1708 6
all 1709
imp 1710 6
imp 1711 6
all 1712
imp 1713 6
imp 504 1714
imp 488 1715
imp 473 1716
all 1717
all 1718
all 1719
imp 1720 6
imp 468 1721
imp 1722 6
imp 1723 6
imp 442 1724
imp 1725 6
imp 1726 6
all 1727
imp 1728 6
imp 1729 6
all 1730
imp 1731 6
imp 420 1732
* 0 667
+ 1139 1734
+ 658 1735
+ 1736 4
* 0 662
+ 1738 1135
+ 674 1739
+ 1740 49
= 1737 1741
imp 1742 701
imp 1743 6
imp 1744 6
imp 304 1745
imp 1746 6
imp 1747 6
imp 523 1748
imp 1749 6
imp 1750 6
imp 514 1751
imp 1752 6
imp 1753 6
all 1754
imp 1755 6
imp 1756 6
all 1757
imp 1758 6
imp 1759 6
all 1760
imp 1761 6
imp 1762 6
all 1763
imp 1764 6
imp 1765 6
all 1766
imp 1767 6
imp 1768 6
all 1769
imp 1770 6
imp 1771 6
all 1772
imp 1773 6
imp 1774 6
all 1775
imp 1776 6
imp 504 1777
imp 488 1778
imp 653 1779
all 1780
all 1781
all 1782
imp 1783 6
imp 648 1784
imp 1785 6
imp 1786 6
imp 442 1787
imp 1788 6
imp 1789 6
all 1790
imp 1791 6
imp 1792 6
all 1793
imp 1794 6
imp 1795 767
all 1796
all 1797
all 1798
all 1799
imp 632 1800
imp 628 1801
imp 1802 6
imp 1733 1803
imp 1804 6
imp 1805 806
imp 1806 6
imp 1807 6
imp 371 1808
imp 1809 6
imp 1810 6
all 1811
imp 1812 6
imp 1813 6
all 1814
imp 1815 6
imp 1816 6
all 1817
imp 1818 6
imp 1819 6
all 1820
imp 1821 6
imp 1822 6
all 1823
imp 1824 6
imp 1825 6
all 1826
imp 1827 6
imp 1670 1828
imp 306 1829
imp 304 1830
all 1831
all 1832
all 1833
all 1834
imp 1835 6
imp 386 1836
imp 1837 6
imp 1838 6
imp 332 1839
imp 1840 6
= 91 49
= 0 4
= 0 2
imp 1844 6
imp 758 1845
imp 1846 6
imp 1847 6
imp 1843 1848
imp 1849 6
imp 1850 6
imp 1842 1851
imp 1852 6
imp 1841 1853
imp 1441 1854
imp 306 1855
imp 304 1856
all 1857
all 1858
all 1859
all 1860
imp 1861 6
imp 1663 1862
imp 1863 6
imp 1864 6
imp 1425 1865
imp 1866 6
imp 1867 6
imp 1421 1868
imp 1869 6
imp 1870 6
all 1871
imp 1872 6
imp 1873 6
all 1874
imp 1875 6
* 14 311
+ 860 1877
+ 1878 14
* 1879 862
= 186 1880
imp 1881 6
all 1882
imp 1883 6
= 197 1880
imp 1885 6
all 1886
imp 1887 6
* 91 283
+ 281 1889
+ 279 1890
+ 1891 0
* 91 280
+ 1893 291
+ 289 1894
+ 1895 1
= 1892 1896
+ 310 390
+ 308 1898
+ 1899 0
+ 394 321
+ 319 1901
+ 1902 1
= 1900 1903
* 529 1445
+ 1905 1449
+ 1443 1906
+ 1907 4
* 529 1448
+ 1455 1909
+ 1454 1910
+ 1911 49
= 1908 1912
imp 1913 1473
imp 1914 6
imp 1915 6
imp 304 1916
imp 1917 6
imp 1918 6
imp 523 1919
imp 1920 6
imp 1921 6
imp 514 1922
imp 1923 6
imp 1924 6
all 1925
imp 1926 6
imp 1927 6
all 1928
imp 1929 6
imp 1930 6
all 1931
imp 1932 6
imp 1933 6
all 1934
imp 1935 6
imp 1936 6
all 1937
imp 1938 6
imp 1939 6
all 1940
imp 1941 6
imp 1942 6
all 1943
imp 1944 6
imp 1945 6
all 1946
imp 1947 6
imp 504 1948
imp 488 1949
imp 473 1950
all 1951
all 1952
all 1953
imp 1954 6
imp 468 1955
imp 1956 6
imp 1957 6
imp 442 1958
imp 1959 6
imp 1960 6
all 1961
imp 1962 6
imp 1963 6
all 1964
imp 1965 6
imp 420 1966
* 659 1529
+ 1968 1532
+ 1528 1969
+ 1970 4
* 659 1531
+ 1537 1972
+ 1536 1973
+ 1974 49
= 1971 1975
imp 1976 1555
imp 1977 6
imp 1978 6
imp 304 1979
imp 1980 6
imp 1981 6
imp 523 1982
imp 1983 6
imp 1984 6
imp 514 1985
imp 1986 6
imp 1987 6
all 1988
imp 1989 6
imp 1990 6
all 1991
imp 1992 6
imp 1993 6
all 1994
imp 1995 6
imp 1996 6
all 1997
imp 1998 6
imp 1999 6
all 2000
imp 2001 6
imp 2002 6
all 2003
imp 2004 6
imp 2005 6
all 2006
imp 2007 6
imp 2008 6
all 2009
imp 2010 6
imp 504 2011
imp 488 2012
imp 653 2013
all 2014
all 2015
all 2016
imp 2017 6
imp 648 2018
imp 2019 6
imp 2020 6
imp 442 2021
imp 2022 6
imp 2023 6
all 2024
imp 2025 6
imp 2026 6
all 2027
imp 2028 6
imp 2029 767
all 2030
all 2031
all 2032
all 2033
imp 632 2034
imp 628 2035
imp 2036 6
imp 1967 2037
imp 2038 6
imp 2039 806
imp 2040 6
imp 2041 6
imp 371 2042
imp 2043 6
imp 2044 6
all 2045
imp 2046 6
imp 2047 6
all 2048
imp 2049 6
imp 2050 6
all 2051
imp 2052 6
imp 2053 6
all 2054
imp 2055 6
imp 2056 6
all 2057
imp 2058 6
imp 2059 6
all 2060
imp 2061 6
imp 1904 2062
imp 306 2063
imp 304 2064
all 2065
all 2066
all 2067
all 2068
imp 2069 6
imp 209 2070
imp 2071 6
imp 2072 6
imp 302 2073
imp 2074 6
imp 2075 6
imp 1897 2076
imp 2077 6
imp 2078 6
imp 277 2079
imp 2080 6
imp 2081 6
imp 275 2082
imp 2083 6
+ 310 895
+ 308 2085
+ 2086 0
+ 899 321
+ 319 2088
+ 2089 1
= 2087 2090
+ 1069 1671
+ 528 2092
+ 2093 4
+ 1675 1075
+ 546 2095
+ 2096 49
= 2094 2097
imp 2098 573
imp 2099 6
imp 2100 6
imp 304 2101
imp 2102 6
imp 2103 6
imp 523 2104
imp 2105 6
imp 2106 6
imp 514 2107
imp 2108 6
imp 2109 6
all 2110
imp 2111 6
imp 2112 6
all 2113
imp 2114 6
imp 2115 6
all 2116
imp 2117 6
imp 2118 6
all 2119
imp 2120 6
imp 2121 6
all 2122
imp 2123 6
imp 2124 6
all 2125
imp 2126 6
imp 2127 6
all 2128
imp 2129 6
imp 2130 6
all 2131
imp 2132 6
imp 504 2133
imp 488 2134
imp 473 2135
all 2136
all 2137
all 2138
imp 2139 6
imp 468 2140
imp 2141 6
imp 2142 6
imp 442 2143
imp 2144 6
imp 2145 6
all 2146
imp 2147 6
imp 2148 6
all 2149
imp 2150 6
imp 420 2151
+ 1134 1734
+ 658 2153
+ 2154 4
+ 1738 1140
+ 674 2156
+ 2157 49
= 2155 2158
imp 2159 701
imp 2160 6
imp 2161 6
imp 304 2162
imp 2163 6
imp 2164 6
imp 523 2165
imp 2166 6
imp 2167 6
imp 514 2168
imp 2169 6
imp 2170 6
all 2171
imp 2172 6
imp 2173 6
all 2174
imp 2175 6
imp 2176 6
all 2177
imp 2178 6
imp 2179 6
all 2180
imp 2181 6
imp 2182 6
all 2183
imp 2184 6
imp 2185 6
all 2186
imp 2187 6
imp 2188 6
all 2189
imp 2190 6
imp 2191 6
all 2192
imp 2193 6
imp 504 2194
imp 488 2195
imp 653 2196
all 2197
all 2198
all 2199
imp 2200 6
imp 648 2201
imp 2202 6
imp 2203 6
imp 442 2204
imp 2205 6
imp 2206 6
all 2207
imp 2208 6
imp 2209 6
all 2210
imp 2211 6
imp 2212 767
all 2213
all 2214
all 2215
all 2216
imp 632 2217
imp 628 2218
imp 2219 6
imp 2152 2220
imp 2221 6
imp 2222 806
imp 2223 6
imp 2224 6
imp 371 2225
imp 2226 6
imp 2227 6
all 2228
imp 2229 6
imp 2230 6
all 2231
imp 2232 6
imp 2233 6
all 2234
imp 2235 6
imp 2236 6
all 2237
imp 2238 6
imp 2239 6
all 2240
imp 2241 6
imp 2242 6
all 2243
imp 2244 6
imp 2091 2245
imp 306 2246
imp 304 2247
all 2248
all 2249
all 2250
all 2251
imp 2252 6
imp 386 2253
imp 2254 6
imp 2255 6
imp 332 2256
imp 2257 6
imp 2258 1853
imp 1904 2259
imp 306 2260
imp 304 2261
all 2262
all 2263
all 2264
all 2265
imp 2266 6
imp 2084 2267
imp 2268 6
imp 2269 6
imp 1888 2270
imp 2271 6
imp 2272 6
imp 1884 2273
imp 2274 6
imp 2275 6
all 2276
imp 2277 6
imp 2278 6
all 2279
imp 2280 6
* 49 283
+ 281 2282
+ 279 2283
+ 2284 0
* 49 280
+ 2286 291
+ 289 2287
+ 2288 1
= 2285 2289
* 36 313
+ 310 2291
+ 308 2292
+ 2293 0
* 36 309
+ 2295 321
+ 319 2296
+ 2297 1
= 2294 2298
imp 2299 340
imp 306 2300
imp 304 2301
all 2302
all 2303
all 2304
all 2305
imp 2306 6
imp 209 2307
imp 2308 6
imp 2309 6
imp 302 2310
imp 2311 6
imp 2312 6
imp 2290 2313
imp 2314 6
imp 2315 6
imp 277 2316
imp 2317 6
imp 2318 6
imp 275 2319
imp 2320 6
* 524 1445
+ 2322 1449
+ 1443 2323
+ 2324 4
* 524 1448
+ 1455 2326
+ 1454 2327
+ 2328 49
= 2325 2329
imp 2330 1473
imp 2331 6
imp 2332 6
imp 304 2333
imp 2334 6
imp 2335 6
imp 523 2336
imp 2337 6
imp 2338 6
imp 514 2339
imp 2340 6
imp 2341 6
all 2342
imp 2343 6
imp 2344 6
all 2345
imp 2346 6
imp 2347 6
all 2348
imp 2349 6
imp 2350 6
all 2351
imp 2352 6
imp 2353 6
all 2354
imp 2355 6
imp 2356 6
all 2357
imp 2358 6
imp 2359 6
all 2360
imp 2361 6
imp 2362 6
all 2363
imp 2364 6
imp 504 2365
imp 488 2366
imp 473 2367
all 2368
all 2369
all 2370
imp 2371 6
imp 468 2372
imp 2373 6
imp 2374 6
imp 442 2375
imp 2376 6
imp 2377 6
all 2378
imp 2379 6
imp 2380 6
all 2381
imp 2382 6
imp 420 2383
* 654 1529
+ 2385 1532
+ 1528 2386
+ 2387 4
* 654 1531
+ 1537 2389
+ 1536 2390
+ 2391 49
= 2388 2392
imp 2393 1555
imp 2394 6
imp 2395 6
imp 304 2396
imp 2397 6
imp 2398 6
imp 523 2399
imp 2400 6
imp 2401 6
imp 514 2402
imp 2403 6
imp 2404 6
all 2405
imp 2406 6
imp 2407 6
all 2408
imp 2409 6
imp 2410 6
all 2411
imp 2412 6
imp 2413 6
all 2414
imp 2415 6
imp 2416 6
all 2417
imp 2418 6
imp 2419 6
all 2420
imp 2421 6
imp 2422 6
all 2423
imp 2424 6
imp 2425 6
all 2426
imp 2427 6
imp 504 2428
imp 488 2429
imp 653 2430
all 2431
all 2432
all 2433
imp 2434 6
imp 648 2435
imp 2436 6
imp 2437 6
imp 442 2438
imp 2439 6
imp 2440 6
all 2441
imp 2442 6
imp 2443 6
all 2444
imp 2445 6
imp 2446 767
all 2447
all 2448
all 2449
all 2450
imp 632 2451
imp 628 2452
imp 2453 6
imp 2384 2454
imp 2455 6
imp 2456 806
imp 2457 6
imp 2458 6
imp 371 2459
imp 2460 6
imp 2461 6
all 2462
imp 2463 6
imp 2464 6
all 2465
imp 2466 6
imp 2467 6
all 2468
imp 2469 6
imp 2470 6
all 2471
imp 2472 6
imp 2473 6
all 2474
imp 2475 6
imp 2476 6
all 2477
imp 2478 6
imp 2299 2479
imp 306 2480
imp 304 2481
all 2482
all 2483
all 2484
all 2485
imp 2486 6
imp 209 2487
imp 2488 6
imp 2489 6
imp 302 2490
imp 2491 6
= 226 1417
imp 2493 6
all 2494
imp 2495 6
* 4 0
= 2497 0
+ 307 278
+ 2499 1427
+ 2500 0
* 0 4
+ 2502 2497
+ 2503 1431
+ 2504 1
= 2501 2505
= 298 49
imp 2507 6
all 2508
imp 2509 6
+ 545 1442
+ 2511 1450
+ 2512 4
+ 527 1453
+ 2514 1457
+ 2515 49
= 2513 2516
+ 565 1444
+ 1461 2518
+ 2519 2
+ 557 1447
+ 1465 2521
+ 2522 16
= 2520 2523
imp 2524 6
imp 306 2525
imp 2526 6
imp 2527 6
imp 2517 2528
imp 2529 6
imp 2530 6
imp 304 2531
imp 2532 6
imp 2533 6
imp 523 2534
imp 2535 6
imp 2536 6
imp 514 2537
imp 2538 6
imp 2539 6
all 2540
imp 2541 6
imp 2542 6
all 2543
imp 2544 6
imp 2545 6
all 2546
imp 2547 6
imp 2548 6
all 2549
imp 2550 6
imp 2551 6
all 2552
imp 2553 6
imp 2554 6
all 2555
imp 2556 6
imp 2557 6
all 2558
imp 2559 6
imp 2560 6
all 2561
imp 2562 6
imp 504 2563
imp 488 2564
imp 473 2565
all 2566
all 2567
all 2568
imp 2569 6
imp 468 2570
imp 2571 6
imp 2572 6
imp 442 2573
imp 2574 6
imp 2575 6
all 2576
imp 2577 6
imp 2578 6
all 2579
imp 2580 6
imp 420 2581
+ 673 1442
+ 2583 1533
+ 2584 4
+ 657 1453
+ 2586 1539
+ 2587 49
= 2585 2588
+ 693 1444
+ 1543 2590
+ 2591 2
+ 685 1447
+ 1547 2593
+ 2594 16
= 2592 2595
imp 2596 6
imp 306 2597
imp 2598 6
imp 2599 6
imp 2589 2600
imp 2601 6
imp 2602 6
imp 304 2603
imp 2604 6
imp 2605 6
imp 523 2606
imp 2607 6
imp 2608 6
imp 514 2609
imp 2610 6
imp 2611 6
all 2612
imp 2613 6
imp 2614 6
all 2615
imp 2616 6
imp 2617 6
all 2618
imp 2619 6
imp 2620 6
all 2621
imp 2622 6
imp 2623 6
all 2624
imp 2625 6
imp 2626 6
all 2627
imp 2628 6
imp 2629 6
all 2630
imp 2631 6
imp 2632 6
all 2633
imp 2634 6
imp 504 2635
imp 488 2636
imp 653 2637
all 2638
all 2639
all 2640
imp 2641 6
imp 648 2642
imp 2643 6
imp 2644 6
imp 442 2645
imp 2646 6
imp 2647 6
all 2648
imp 2649 6
imp 2650 6
all 2651
imp 2652 6
imp 2653 767
all 2654
all 2655
all 2656
all 2657
imp 632 2658
imp 628 2659
imp 2660 6
imp 2582 2661
imp 2662 6
imp 2663 806
imp 2664 6
imp 2665 6
imp 371 2666
imp 2667 6
imp 2668 6
all 2669
imp 2670 6
imp 2671 6
all 2672
imp 2673 6
imp 2674 6
all 2675
imp 2676 6
imp 2677 6
all 2678
imp 2679 6
imp 2680 6
all 2681
imp 2682 6
imp 2683 6
all 2684
imp 2685 6
imp 1441 2686
imp 306 2687
imp 304 2688
all 2689
all 2690
all 2691
all 2692
imp 2693 6
imp 209 2694
imp 2695 6
imp 2696 6
imp 2510 2697
imp 2698 6
imp 2699 6
imp 2506 2700
imp 2701 6
imp 2702 6
imp 277 2703
imp 2704 6
imp 2705 6
imp 2498 2706
imp 2707 6
= 311 49
imp 2709 1851
imp 2710 6
imp 1841 2711
imp 1441 2712
imp 306 2713
imp 304 2714
all 2715
all 2716
all 2717
all 2718
imp 2719 6
imp 2708 2720
imp 2721 6
imp 2722 6
imp 1425 2723
imp 2724 6
imp 2725 6
imp 2496 2726
imp 2727 6
imp 2728 6
all 2729
imp 2730 6
spec 2279 16 1410
imp 2492 6
imp 2290 2733
imp 2734 6
imp 2735 6
imp 277 2736
imp 2737 6
imp 2738 6
imp 275 2739
imp 2740 6
* 469 313
+ 310 2742
+ 308 2743
+ 2744 0
* 469 309
+ 2746 321
+ 319 2747
+ 2748 1
= 2745 2749
* 654 534
+ 2751 1671
+ 528 2752
+ 2753 4
* 654 539
+ 1675 2755
+ 546 2756
+ 2757 49
= 2754 2758
imp 2759 573
imp 2760 6
imp 2761 6
imp 304 2762
imp 2763 6
imp 2764 6
imp 523 2765
imp 2766 6
imp 2767 6
imp 514 2768
imp 2769 6
imp 2770 6
all 2771
imp 2772 6
imp 2773 6
all 2774
imp 2775 6
imp 2776 6
all 2777
imp 2778 6
imp 2779 6
all 2780
imp 2781 6
imp 2782 6
all 2783
imp 2784 6
imp 2785 6
all 2786
imp 2787 6
imp 2788 6
all 2789
imp 2790 6
imp 2791 6
all 2792
imp 2793 6
imp 504 2794
imp 488 2795
imp 473 2796
all 2797
all 2798
all 2799
imp 2800 6
imp 468 2801
imp 2802 6
imp 2803 6
imp 442 2804
imp 2805 6
imp 2806 6
all 2807
imp 2808 6
imp 2809 6
all 2810
imp 2811 6
imp 420 2812
* 922 662
+ 2814 1734
+ 658 2815
+ 2816 4
* 922 667
+ 1738 2818
+ 674 2819
+ 2820 49
= 2817 2821
imp 2822 701
imp 2823 6
imp 2824 6
imp 304 2825
imp 2826 6
imp 2827 6
imp 523 2828
imp 2829 6
imp 2830 6
imp 514 2831
imp 2832 6
imp 2833 6
all 2834
imp 2835 6
imp 2836 6
all 2837
imp 2838 6
imp 2839 6
all 2840
imp 2841 6
imp 2842 6
all 2843
imp 2844 6
imp 2845 6
all 2846
imp 2847 6
imp 2848 6
all 2849
imp 2850 6
imp 2851 6
all 2852
imp 2853 6
imp 2854 6
all 2855
imp 2856 6
imp 504 2857
imp 488 2858
imp 653 2859
all 2860
all 2861
all 2862
imp 2863 6
imp 648 2864
imp 2865 6
imp 2866 6
imp 442 2867
imp 2868 6
imp 2869 6
all 2870
imp 2871 6
imp 2872 6
all 2873
imp 2874 6
imp 2875 767
all 2876
all 2877
all 2878
all 2879
imp 632 2880
imp 628 2881
imp 2882 6
imp 2813 2883
imp 2884 6
imp 2885 806
imp 2886 6
imp 2887 6
imp 371 2888
imp 2889 6
imp 2890 6
all 2891
imp 2892 6
imp 2893 6
all 2894
imp 2895 6
imp 2896 6
all 2897
imp 2898 6
imp 2899 6
all 2900
imp 2901 6
imp 2902 6
all 2903
imp 2904 6
imp 2905 6
all 2906
imp 2907 6
imp 2750 2908
imp 306 2909
imp 304 2910
all 2911
all 2912
all 2913
all 2914
imp 2915 6
imp 386 2916
imp 2917 6
imp 2918 6
imp 332 2919
imp 2920 6
imp 2921 1853
imp 2299 2922
imp 306 2923
imp 304 2924
all 2925
all 2926
all 2927
all 2928
imp 2929 6
imp 2741 2930
imp 2931 6
imp 2932 6
imp 201 2933
imp 2934 6
imp 2935 6
imp 196 2936
imp 2937 6
spec 2729 2 1410
mp 196 1410 1410
mp 201 1410 1410
mp 275 1410 1410
mp 277 1410 1410
mp 2290 1410 1410
mp 2492 2944 1410
intro 2945
mp 2735 2943 2946
intro 2947
mp 2738 2942 2948
intro 2949
mp 2741 1410 2950
= 298 311
imp 2952 6
all 2953
imp 2954 6
imp 473 2430
all 2956
all 2957
all 2958
imp 2959 6
imp 468 2960
imp 2961 6
imp 2962 6
imp 442 2963
imp 2964 6
imp 2965 6
all 2966
imp 2967 6
imp 2968 6
all 2969
imp 2970 6
imp 420 2971
+ 949 1442
+ 934 1444
* 922 2974
+ 929 1447
* 0 2976
+ 2975 2977
+ 2973 2978
+ 2979 4
+ 957 1453
* 0 2974
* 922 2976
+ 2982 2983
+ 2981 2984
+ 2985 49
= 2980 2986
+ 958 1442
+ 928 1444
+ 2988 2989
+ 2990 2
+ 950 1453
+ 933 1447
+ 2992 2993
+ 2994 16
= 2991 2995
imp 2996 6
imp 306 2997
imp 2998 6
imp 2999 6
imp 2987 3000
imp 3001 6
imp 3002 6
imp 304 3003
imp 3004 6
imp 3005 6
imp 523 3006
imp 3007 6
imp 3008 6
imp 514 3009
imp 3010 6
imp 3011 6
all 3012
imp 3013 6
imp 3014 6
all 3015
imp 3016 6
imp 3017 6
all 3018
imp 3019 6
imp 3020 6
all 3021
imp 3022 6
imp 3023 6
all 3024
imp 3025 6
imp 3026 6
all 3027
imp 3028 6
imp 3029 6
all 3030
imp 3031 6
imp 3032 6
all 3033
imp 3034 6
imp 504 3035
imp 488 3036
imp 653 3037
all 3038
all 3039
all 3040
imp 3041 6
imp 648 3042
imp 3043 6
imp 3044 6
imp 442 3045
imp 3046 6
imp 3047 6
all 3048
imp 3049 6
imp 3050 6
all 3051
imp 3052 6
imp 3053 767
all 3054
all 3055
all 3056
all 3057
imp 632 3058
imp 628 3059
imp 3060 6
imp 2972 3061
imp 3062 6
imp 3063 806
imp 3064 6
imp 3065 6
imp 371 3066
imp 3067 6
imp 3068 6
all 3069
imp 3070 6
imp 3071 6
all 3072
imp 3073 6
imp 3074 6
all 3075
imp 3076 6
imp 3077 6
all 3078
imp 3079 6
imp 3080 6
all 3081
imp 3082 6
imp 3083 6
all 3084
imp 3085 6
imp 2750 3086
imp 306 3087
imp 304 3088
all 3089
all 3090
all 3091
all 3092
imp 3093 6
imp 632 3094
imp 3095 6
imp 3096 6
imp 2955 3097
imp 3098 6
+ 862 278
+ 187 278
* 0 3101
* 0 56
+ 3103 1444
* 36 3104
+ 3102 3105
+ 3100 3106
+ 3107 0
* 0 91
+ 3109 1447
* 36 3101
* 0 3104
+ 3111 3112
+ 3110 3113
+ 3114 1
= 3108 3115
= 1444 0
= 1447 0
= 1453 0
* 387 0
= 3120 0
= 1442 0
+ 860 278
* 0 3100
* 387 3110
+ 3124 3125
+ 3123 3126
+ 3127 0
* 0 311
+ 3129 1442
* 387 3100
* 0 3110
+ 3131 3132
+ 3130 3133
+ 3134 1
= 3128 3135
* 56 49
= 3137 0
* 4 2
= 3139 0
+ 187 191
+ 307 10
* 0 3142
* 2 4
+ 3144 3139
* 387 3145
+ 3143 3146
+ 3141 3147
+ 3148 0
* 49 56
+ 3150 3137
* 387 3142
* 0 3145
+ 3152 3153
+ 3151 3154
+ 3155 1
= 3149 3156
= 298 36
imp 3158 6
all 3159
imp 3160 6
= 3 311
imp 3162 6
all 3163
imp 3164 6
* 664 1544
* 0 1548
+ 3166 3167
+ 2583 3168
+ 3169 4
* 0 1544
* 664 1548
+ 3171 3172
+ 2586 3173
+ 3174 49
= 3170 3175
+ 1528 2590
+ 3177 2
+ 1536 2593
+ 3179 16
= 3178 3180
imp 3181 6
imp 306 3182
imp 3183 6
imp 3184 6
imp 3176 3185
imp 3186 6
imp 3187 6
imp 304 3188
imp 3189 6
imp 3190 6
imp 523 3191
imp 3192 6
imp 3193 6
imp 514 3194
imp 3195 6
imp 3196 6
all 3197
imp 3198 6
imp 3199 6
all 3200
imp 3201 6
imp 3202 6
all 3203
imp 3204 6
imp 3205 6
all 3206
imp 3207 6
imp 3208 6
all 3209
imp 3210 6
imp 3211 6
all 3212
imp 3213 6
imp 3214 6
all 3215
imp 3216 6
imp 3217 6
all 3218
imp 3219 6
imp 504 3220
imp 488 3221
imp 473 3222
all 3223
all 3224
all 3225
imp 3226 6
imp 468 3227
imp 3228 6
imp 3229 6
imp 442 3230
imp 3231 6
imp 3232 6
all 3233
imp 3234 6
imp 3235 6
all 3236
imp 3237 6
imp 420 3238
+ 941 1442
* 932 2989
* 0 2993
+ 3241 3242
+ 3240 3243
+ 3244 4
+ 925 1453
* 0 2989
* 932 2993
+ 3247 3248
+ 3246 3249
+ 3250 49
= 3245 3251
+ 961 1444
+ 2973 3253
+ 3254 2
+ 953 1447
+ 2981 3256
+ 3257 16
= 3255 3258
imp 3259 6
imp 306 3260
imp 3261 6
imp 3262 6
imp 3252 3263
imp 3264 6
imp 3265 6
imp 304 3266
imp 3267 6
imp 3268 6
imp 523 3269
imp 3270 6
imp 3271 6
imp 514 3272
imp 3273 6
imp 3274 6
all 3275
imp 3276 6
imp 3277 6
all 3278
imp 3279 6
imp 3280 6
all 3281
imp 3282 6
imp 3283 6
all 3284
imp 3285 6
imp 3286 6
all 3287
imp 3288 6
imp 3289 6
all 3290
imp 3291 6
imp 3292 6
all 3293
imp 3294 6
imp 3295 6
all 3296
imp 3297 6
imp 504 3298
imp 488 3299
imp 653 3300
all 3301
all 3302
all 3303
imp 3304 6
imp 648 3305
imp 3306 6
imp 3307 6
imp 442 3308
imp 3309 6
imp 3310 6
all 3311
imp 3312 6
imp 3313 6
all 3314
imp 3315 6
imp 3316 767
all 3317
all 3318
all 3319
all 3320
imp 632 3321
imp 628 3322
imp 3323 6
imp 3239 3324
imp 3325 6
imp 3326 806
imp 3327 6
imp 3328 6
imp 371 3329
imp 3330 6
imp 3331 6
all 3332
imp 3333 6
imp 3334 6
all 3335
imp 3336 6
imp 3337 6
all 3338
imp 3339 6
imp 3340 6
all 3341
imp 3342 6
imp 3343 6
all 3344
imp 3345 6
imp 3346 6
all 3347
imp 3348 6
imp 1670 3349
imp 306 3350
imp 304 3351
all 3352
all 3353
all 3354
all 3355
imp 3356 6
imp 3165 3357
imp 3358 6
imp 3359 6
imp 3161 3360
imp 3361 6
+ 1 56
s 3363
+ 3364 2
= 3365 91
imp 3366 6
all 3367
imp 3368 6
= 48 49
imp 3370 6
all 3371
imp 3372 6
+ 690 544
+ 565 533
* 664 3375
+ 557 538
* 0 3377
+ 3376 3378
+ 3374 3379
+ 3380 4
+ 682 525
* 0 3375
* 664 3377
+ 3383 3384
+ 3382 3385
+ 3386 49
= 3381 3387
+ 545 554
+ 666 564
+ 3389 3390
+ 3391 2
+ 527 562
+ 661 556
+ 3393 3394
+ 3395 16
= 3392 3396
imp 3397 6
imp 306 3398
imp 3399 6
imp 3400 6
imp 3388 3401
imp 3402 6
imp 3403 6
imp 304 3404
imp 3405 6
imp 3406 6
imp 523 3407
imp 3408 6
imp 3409 6
imp 514 3410
imp 3411 6
imp 3412 6
all 3413
imp 3414 6
imp 3415 6
all 3416
imp 3417 6
imp 3418 6
all 3419
imp 3420 6
imp 3421 6
all 3422
imp 3423 6
imp 3424 6
all 3425
imp 3426 6
imp 3427 6
all 3428
imp 3429 6
imp 3430 6
all 3431
imp 3432 6
imp 3433 6
all 3434
imp 3435 6
imp 504 3436
imp 488 3437
imp 473 3438
all 3439
all 3440
all 3441
imp 3442 6
imp 468 3443
imp 3444 6
imp 3445 6
imp 442 3446
imp 3447 6
imp 3448 6
all 3449
imp 3450 6
imp 3451 6
all 3452
imp 3453 6
imp 420 3454
+ 958 672
+ 693 661
* 932 3457
+ 685 666
* 0 3459
+ 3458 3460
+ 3456 3461
+ 3462 4
+ 950 655
* 0 3457
* 932 3459
+ 3465 3466
+ 3464 3467
+ 3468 49
= 3463 3469
+ 673 682
+ 934 692
+ 3471 3472
+ 3473 2
+ 657 690
+ 929 684
+ 3475 3476
+ 3477 16
= 3474 3478
imp 3479 6
imp 306 3480
imp 3481 6
imp 3482 6
imp 3470 3483
imp 3484 6
imp 3485 6
imp 304 3486
imp 3487 6
imp 3488 6
imp 523 3489
imp 3490 6
imp 3491 6
imp 514 3492
imp 3493 6
imp 3494 6
all 3495
imp 3496 6
imp 3497 6
all 3498
imp 3499 6
imp 3500 6
all 3501
imp 3502 6
imp 3503 6
all 3504
imp 3505 6
imp 3506 6
all 3507
imp 3508 6
imp 3509 6
all 3510
imp 3511 6
imp 3512 6
all 3513
imp 3514 6
imp 3515 6
all 3516
imp 3517 6
imp 504 3518
imp 488 3519
imp 653 3520
all 3521
all 3522
all 3523
imp 3524 6
imp 648 3525
imp 3526 6
imp 3527 6
imp 442 3528
imp 3529 6
imp 3530 6
all 3531
imp 3532 6
imp 3533 6
all 3534
imp 3535 6
imp 3536 767
all 3537
all 3538
all 3539
all 3540
imp 632 3541
imp 628 3542
imp 3543 6
imp 3455 3544
imp 3545 6
imp 3546 806
imp 3547 6
imp 3548 6
imp 371 3549
imp 3550 6
imp 3551 6
all 3552
imp 3553 6
imp 3554 6
all 3555
imp 3556 6
imp 3557 6
all 3558
imp 3559 6
imp 3560 6
all 3561
imp 3562 6
imp 3563 6
all 3564
imp 3565 6
imp 3566 6
all 3567
imp 3568 6
imp 1670 3569
imp 306 3570
imp 304 3571
all 3572
all 3573
all 3574
all 3575
imp 3576 6
imp 3373 3577
imp 3578 6
imp 3579 6
imp 3369 3580
imp 3581 6
= 311 56
= 0 49
= 91 4
imp 3585 1845
imp 3586 6
imp 3587 6
imp 3584 3588
imp 3589 6
imp 3590 6
imp 3583 3591
imp 3592 6
imp 3582 3593
imp 3362 3594
imp 3157 3595
imp 3140 3596
imp 3138 3597
imp 3136 3598
imp 3118 3599
imp 3122 3600
imp 3121 3601
* 389 0
= 3603 0
+ 859 278
* 0 3123
* 389 3130
+ 3606 3607
+ 3605 3608
+ 3609 0
* 0 36
+ 3611 1453
* 389 3123
* 0 3130
+ 3613 3614
+ 3612 3615
+ 3616 1
= 3610 3617
+ 863 1898
+ 3619 0
+ 866 1901
+ 3621 1
= 3620 3622
= 298 387
imp 3624 6
all 3625
imp 3626 6
= 3 36
imp 3628 6
all 3629
imp 3630 6
+ 655 1442
* 659 2590
* 0 2593
+ 3633 3634
+ 3632 3635
+ 3636 4
+ 672 1453
* 0 2590
* 659 2593
+ 3639 3640
+ 3638 3641
+ 3642 49
= 3637 3643
+ 684 1444
+ 2583 3645
+ 3646 2
+ 692 1447
+ 2586 3648
+ 3649 16
= 3647 3650
imp 3651 6
imp 306 3652
imp 3653 6
imp 3654 6
imp 3644 3655
imp 3656 6
imp 3657 6
imp 304 3658
imp 3659 6
imp 3660 6
imp 523 3661
imp 3662 6
imp 3663 6
imp 514 3664
imp 3665 6
imp 3666 6
all 3667
imp 3668 6
imp 3669 6
all 3670
imp 3671 6
imp 3672 6
all 3673
imp 3674 6
imp 3675 6
all 3676
imp 3677 6
imp 3678 6
all 3679
imp 3680 6
imp 3681 6
all 3682
imp 3683 6
imp 3684 6
all 3685
imp 3686 6
imp 3687 6
all 3688
imp 3689 6
imp 504 3690
imp 488 3691
imp 473 3692
all 3693
all 3694
all 3695
imp 3696 6
imp 468 3697
imp 3698 6
imp 3699 6
imp 442 3700
imp 3701 6
imp 3702 6
all 3703
imp 3704 6
imp 3705 6
all 3706
imp 3707 6
imp 420 3708
+ 923 1442
* 927 3253
* 0 3256
+ 3711 3712
+ 3710 3713
+ 3714 4
+ 940 1453
* 0 3253
* 927 3256
+ 3717 3718
+ 3716 3719
+ 3720 49
= 3715 3721
+ 952 1444
+ 3240 3723
+ 3724 2
+ 960 1447
+ 3246 3726
+ 3727 16
= 3725 3728
imp 3729 6
imp 306 3730
imp 3731 6
imp 3732 6
imp 3722 3733
imp 3734 6
imp 3735 6
imp 304 3736
imp 3737 6
imp 3738 6
imp 523 3739
imp 3740 6
imp 3741 6
imp 514 3742
imp 3743 6
imp 3744 6
all 3745
imp 3746 6
imp 3747 6
all 3748
imp 3749 6
imp 3750 6
all 3751
imp 3752 6
imp 3753 6
all 3754
imp 3755 6
imp 3756 6
all 3757
imp 3758 6
imp 3759 6
all 3760
imp 3761 6
imp 3762 6
all 3763
imp 3764 6
imp 3765 6
all 3766
imp 3767 6
imp 504 3768
imp 488 3769
imp 653 3770
all 3771
all 3772
all 3773
imp 3774 6
imp 648 3775
imp 3776 6
imp 3777 6
imp 442 3778
imp 3779 6
imp 3780 6
all 3781
imp 3782 6
imp 3783 6
all 3784
imp 3785 6
imp 3786 767
all 3787
all 3788
all 3789
all 3790
imp 632 3791
imp 628 3792
imp 3793 6
imp 3709 3794
imp 3795 6
imp 3796 806
imp 3797 6
imp 3798 6
imp 371 3799
imp 3800 6
imp 3801 6
all 3802
imp 3803 6
imp 3804 6
all 3805
imp 3806 6
imp 3807 6
all 3808
imp 3809 6
imp 3810 6
all 3811
imp 3812 6
imp 3813 6
all 3814
imp 3815 6
imp 3816 6
all 3817
imp 3818 6
imp 2091 3819
imp 306 3820
imp 304 3821
all 3822
all 3823
all 3824
all 3825
imp 3826 6
imp 3631 3827
imp 3828 6
imp 3829 6
imp 3627 3830
imp 3831 6
+ 1 91
s 3833
+ 3834 2
= 3835 311
imp 3836 6
all 3837
imp 3838 6
+ 683 2092
+ 3840 4
+ 691 2095
+ 3842 49
= 3841 3843
+ 555 662
+ 3845 2
+ 563 667
+ 3847 16
= 3846 3848
imp 3849 6
imp 306 3850
imp 3851 6
imp 3852 6
imp 3844 3853
imp 3854 6
imp 3855 6
imp 304 3856
imp 3857 6
imp 3858 6
imp 523 3859
imp 3860 6
imp 3861 6
imp 514 3862
imp 3863 6
imp 3864 6
all 3865
imp 3866 6
imp 3867 6
all 3868
imp 3869 6
imp 3870 6
all 3871
imp 3872 6
imp 3873 6
all 3874
imp 3875 6
imp 3876 6
all 3877
imp 3878 6
imp 3879 6
all 3880
imp 3881 6
imp 3882 6
all 3883
imp 3884 6
imp 3885 6
all 3886
imp 3887 6
imp 504 3888
imp 488 3889
imp 473 3890
all 3891
all 3892
all 3893
imp 3894 6
imp 468 3895
imp 3896 6
imp 3897 6
imp 442 3898
imp 3899 6
imp 3900 6
all 3901
imp 3902 6
imp 3903 6
all 3904
imp 3905 6
imp 420 3906
+ 951 2153
+ 3908 4
+ 959 2156
+ 3910 49
= 3909 3911
+ 683 930
+ 3913 2
+ 691 935
+ 3915 16
= 3914 3916
imp 3917 6
imp 306 3918
imp 3919 6
imp 3920 6
imp 3912 3921
imp 3922 6
imp 3923 6
imp 304 3924
imp 3925 6
imp 3926 6
imp 523 3927
imp 3928 6
imp 3929 6
imp 514 3930
imp 3931 6
imp 3932 6
all 3933
imp 3934 6
imp 3935 6
all 3936
imp 3937 6
imp 3938 6
all 3939
imp 3940 6
imp 3941 6
all 3942
imp 3943 6
imp 3944 6
all 3945
imp 3946 6
imp 3947 6
all 3948
imp 3949 6
imp 3950 6
all 3951
imp 3952 6
imp 3953 6
all 3954
imp 3955 6
imp 504 3956
imp 488 3957
imp 653 3958
all 3959
all 3960
all 3961
imp 3962 6
imp 648 3963
imp 3964 6
imp 3965 6
imp 442 3966
imp 3967 6
imp 3968 6
all 3969
imp 3970 6
imp 3971 6
all 3972
imp 3973 6
imp 3974 767
all 3975
all 3976
all 3977
all 3978
imp 632 3979
imp 628 3980
imp 3981 6
imp 3907 3982
imp 3983 6
imp 3984 806
imp 3985 6
imp 3986 6
imp 371 3987
imp 3988 6
imp 3989 6
all 3990
imp 3991 6
imp 3992 6
all 3993
imp 3994 6
imp 3995 6
all 3996
imp 3997 6
imp 3998 6
all 3999
imp 4000 6
imp 4001 6
all 4002
imp 4003 6
imp 4004 6
all 4005
imp 4006 6
imp 2091 4007
imp 306 4008
imp 304 4009
all 4010
all 4011
all 4012
all 4013
imp 4014 6
imp 386 4015
imp 4016 6
imp 4017 6
imp 3839 4018
imp 4019 6
= 36 91
= 0 56
imp 795 1845
imp 4023 6
imp 4024 6
imp 4022 4025
imp 4026 6
imp 4027 6
imp 4021 4028
imp 4029 6
imp 4020 4030
imp 3832 4031
imp 3623 4032
imp 306 4033
imp 371 4034
imp 3618 4035
imp 3122 4036
imp 3119 4037
imp 3604 4038
all 4039
v n10
* 4041 0
= 4042 0
* 387 387
+ 4044 278
* 0 3605
* 4041 3612
+ 4046 4047
+ 4045 4048
+ 4049 0
* 0 387
+ 4051 3120
* 4041 3605
* 0 3612
+ 4053 4054
+ 4052 4055
+ 4056 1
= 4050 4057
* 311 4
= 4059 0
+ 860 307
* 4041 313
+ 310 4062
+ 4061 4063
+ 4064 0
* 4 311
+ 4066 4059
* 4041 309
+ 4068 321
+ 4067 4069
+ 4070 1
= 4065 4071
= 298 389
imp 4073 6
all 4074
imp 4075 6
= 3 387
imp 4077 6
all 4078
imp 4079 6
* 649 313
+ 310 4081
+ 308 4082
+ 4083 0
* 649 309
+ 4085 321
+ 319 4086
+ 4087 1
= 4084 4088
* 924 3645
* 0 3648
+ 4090 4091
+ 2988 4092
+ 4093 4
* 0 3645
* 924 3648
+ 4095 4096
+ 2992 4097
+ 4098 49
= 4094 4099
+ 3632 2974
+ 4101 2
+ 3638 2976
+ 4103 16
= 4102 4104
imp 4105 6
imp 306 4106
imp 4107 6
imp 4108 6
imp 4100 4109
imp 4110 6
imp 4111 6
imp 304 4112
imp 4113 6
imp 4114 6
imp 523 4115
imp 4116 6
imp 4117 6
imp 514 4118
imp 4119 6
imp 4120 6
all 4121
imp 4122 6
imp 4123 6
all 4124
imp 4125 6
imp 4126 6
all 4127
imp 4128 6
imp 4129 6
all 4130
imp 4131 6
imp 4132 6
all 4133
imp 4134 6
imp 4135 6
all 4136
imp 4137 6
imp 4138 6
all 4139
imp 4140 6
imp 4141 6
all 4142
imp 4143 6
imp 504 4144
imp 488 4145
imp 473 4146
all 4147
all 4148
all 4149
imp 4150 6
imp 468 4151
imp 4152 6
imp 4153 6
imp 442 4154
imp 4155 6
imp 4156 6
all 4157
imp 4158 6
imp 4159 6
all 4160
imp 4161 6
imp 420 4162
* 36 932
+ 4164 1442
v n37
* 4166 3723
* 0 3726
+ 4167 4168
+ 4165 4169
+ 4170 4
* 311 932
+ 4172 1453
* 0 3723
* 4166 3726
+ 4174 4175
+ 4173 4176
+ 4177 49
= 4171 4178
* 91 932
+ 4180 1444
+ 3710 4181
+ 4182 2
* 56 932
+ 4184 1447
+ 3716 4185
+ 4186 16
= 4183 4187
imp 4188 6
imp 306 4189
imp 4190 6
imp 4191 6
imp 4179 4192
imp 4193 6
imp 4194 6
imp 304 4195
imp 4196 6
imp 4197 6
imp 523 4198
imp 4199 6
imp 4200 6
imp 514 4201
imp 4202 6
imp 4203 6
all 4204
imp 4205 6
imp 4206 6
all 4207
imp 4208 6
imp 4209 6
all 4210
imp 4211 6
imp 4212 6
all 4213
imp 4214 6
imp 4215 6
all 4216
imp 4217 6
imp 4218 6
all 4219
imp 4220 6
imp 4221 6
all 4222
imp 4223 6
imp 4224 6
all 4225
imp 4226 6
imp 504 4227
imp 488 4228
imp 653 4229
all 4230
all 4231
all 4232
imp 4233 6
imp 648 4234
imp 4235 6
imp 4236 6
imp 442 4237
imp 4238 6
imp 4239 6
all 4240
imp 4241 6
imp 4242 6
all 4243
imp 4244 6
imp 4245 767
all 4246
all 4247
all 4248
all 4249
imp 632 4250
imp 628 4251
imp 4252 6
imp 4163 4253
imp 4254 6
imp 4255 806
imp 4256 6
imp 4257 6
imp 371 4258
imp 4259 6
imp 4260 6
all 4261
imp 4262 6
imp 4263 6
all 4264
imp 4265 6
imp 4266 6
all 4267
imp 4268 6
imp 4269 6
all 4270
imp 4271 6
imp 4272 6
all 4273
imp 4274 6
imp 4275 6
all 4276
imp 4277 6
imp 4089 4278
imp 306 4279
imp 304 4280
all 4281
all 4282
all 4283
all 4284
imp 4285 6
imp 4080 4286
imp 4287 6
imp 4288 6
imp 4076 4289
imp 4290 6
= 328 36
imp 4292 6
all 4293
imp 4294 6
+ 673 527
* 924 534
+ 4297 1671
+ 4296 4298
+ 4299 4
+ 657 545
* 924 539
+ 1675 4302
+ 4301 4303
+ 4304 49
= 4300 4305
+ 693 557
+ 555 4307
+ 4308 2
+ 685 565
+ 563 4310
+ 4311 16
= 4309 4312
imp 4313 6
imp 306 4314
imp 4315 6
imp 4316 6
imp 4306 4317
imp 4318 6
imp 4319 6
imp 304 4320
imp 4321 6
imp 4322 6
imp 523 4323
imp 4324 6
imp 4325 6
imp 514 4326
imp 4327 6
imp 4328 6
all 4329
imp 4330 6
imp 4331 6
all 4332
imp 4333 6
imp 4334 6
all 4335
imp 4336 6
imp 4337 6
all 4338
imp 4339 6
imp 4340 6
all 4341
imp 4342 6
imp 4343 6
all 4344
imp 4345 6
imp 4346 6
all 4347
imp 4348 6
imp 4349 6
all 4350
imp 4351 6
imp 504 4352
imp 488 4353
imp 473 4354
all 4355
all 4356
all 4357
imp 4358 6
imp 468 4359
imp 4360 6
imp 4361 6
imp 442 4362
imp 4363 6
imp 4364 6
all 4365
imp 4366 6
imp 4367 6
all 4368
imp 4369 6
imp 420 4370
+ 941 657
* 4166 662
+ 4373 1734
+ 4372 4374
+ 4375 4
+ 925 673
* 4166 667
+ 1738 4378
+ 4377 4379
+ 4380 49
= 4376 4381
+ 961 685
+ 683 4383
+ 4384 2
+ 953 693
+ 691 4386
+ 4387 16
= 4385 4388
imp 4389 6
imp 306 4390
imp 4391 6
imp 4392 6
imp 4382 4393
imp 4394 6
imp 4395 6
imp 304 4396
imp 4397 6
imp 4398 6
imp 523 4399
imp 4400 6
imp 4401 6
imp 514 4402
imp 4403 6
imp 4404 6
all 4405
imp 4406 6
imp 4407 6
all 4408
imp 4409 6
imp 4410 6
all 4411
imp 4412 6
imp 4413 6
all 4414
imp 4415 6
imp 4416 6
all 4417
imp 4418 6
imp 4419 6
all 4420
imp 4421 6
imp 4422 6
all 4423
imp 4424 6
imp 4425 6
all 4426
imp 4427 6
imp 504 4428
imp 488 4429
imp 653 4430
all 4431
all 4432
all 4433
imp 4434 6
imp 648 4435
imp 4436 6
imp 4437 6
imp 442 4438
imp 4439 6
imp 4440 6
all 4441
imp 4442 6
imp 4443 6
all 4444
imp 4445 6
imp 4446 767
all 4447
all 4448
all 4449
all 4450
imp 632 4451
imp 628 4452
imp 4453 6
imp 4371 4454
imp 4455 6
imp 4456 806
imp 4457 6
imp 4458 6
imp 371 4459
imp 4460 6
imp 4461 6
all 4462
imp 4463 6
imp 4464 6
all 4465
imp 4466 6
imp 4467 6
all 4468
imp 4469 6
imp 4470 6
all 4471
imp 4472 6
imp 4473 6
all 4474
imp 4475 6
imp 4476 6
all 4477
imp 4478 6
imp 4089 4479
imp 306 4480
imp 304 4481
all 4482
all 4483
all 4484
all 4485
imp 4486 6
imp 386 4487
imp 4488 6
imp 4489 6
imp 4295 4490
imp 4491 6
= 387 311
imp 780 1845
imp 4494 6
imp 4495 6
imp 1843 4496
imp 4497 6
imp 4498 6
imp 4493 4499
imp 4500 6
imp 4492 4501
imp 4291 4502
imp 4072 4503
imp 306 4504
imp 4060 4505
imp 4058 4506
imp 3119 4507
imp 3121 4508
imp 4043 4509
all 4510
all 4511
* 469 0
= 4513 0
* 389 389
+ 4515 278
* 0 4045
* 469 4052
+ 4517 4518
+ 4516 4519
+ 4520 0
* 0 389
+ 4522 3603
* 469 4045
* 0 4052
+ 4524 4525
+ 4523 4526
+ 4527 1
= 4521 4528
= 298 4041
imp 4530 6
all 4531
imp 4532 6
= 3 389
imp 4534 6
all 4535
imp 4536 6
v n15
* 4538 313
+ 310 4539
+ 308 4540
+ 4541 0
* 4538 309
+ 4543 321
+ 319 4544
+ 4545 1
= 4542 4546
imp 473 3037
all 4548
all 4549
all 4550
imp 4551 6
imp 468 4552
imp 4553 6
imp 4554 6
imp 442 4555
imp 4556 6
imp 4557 6
all 4558
imp 4559 6
imp 4560 6
all 4561
imp 4562 6
imp 420 4563
* 36 927
+ 4565 1442
v n38
* 4567 4181
* 0 4185
+ 4568 4569
+ 4566 4570
+ 4571 4
* 311 927
+ 4573 1453
* 0 4181
* 4567 4185
+ 4575 4576
+ 4574 4577
+ 4578 49
= 4572 4579
* 91 927
+ 4581 1444
+ 4165 4582
+ 4583 2
* 56 927
+ 4585 1447
+ 4173 4586
+ 4587 16
= 4584 4588
imp 4589 6
imp 306 4590
imp 4591 6
imp 4592 6
imp 4580 4593
imp 4594 6
imp 4595 6
imp 304 4596
imp 4597 6
imp 4598 6
imp 523 4599
imp 4600 6
imp 4601 6
imp 514 4602
imp 4603 6
imp 4604 6
all 4605
imp 4606 6
imp 4607 6
all 4608
imp 4609 6
imp 4610 6
all 4611
imp 4612 6
imp 4613 6
all 4614
imp 4615 6
imp 4616 6
all 4617
imp 4618 6
imp 4619 6
all 4620
imp 4621 6
imp 4622 6
all 4623
imp 4624 6
imp 4625 6
all 4626
imp 4627 6
imp 504 4628
imp 488 4629
imp 653 4630
all 4631
all 4632
all 4633
imp 4634 6
imp 648 4635
imp 4636 6
imp 4637 6
imp 442 4638
imp 4639 6
imp 4640 6
all 4641
imp 4642 6
imp 4643 6
all 4644
imp 4645 6
imp 4646 767
all 4647
all 4648
all 4649
all 4650
imp 632 4651
imp 628 4652
imp 4653 6
imp 4564 4654
imp 4655 6
imp 4656 806
imp 4657 6
imp 4658 6
imp 371 4659
imp 4660 6
imp 4661 6
all 4662
imp 4663 6
imp 4664 6
all 4665
imp 4666 6
imp 4667 6
all 4668
imp 4669 6
imp 4670 6
all 4671
imp 4672 6
imp 4673 6
all 4674
imp 4675 6
imp 4676 6
all 4677
imp 4678 6
imp 4547 4679
imp 306 4680
imp 304 4681
all 4682
all 4683
all 4684
all 4685
imp 4686 6
imp 4537 4687
imp 4688 6
imp 4689 6
imp 4533 4690
imp 4691 6
* 922 534
+ 4693 1671
+ 528 4694
+ 4695 4
* 922 539
+ 1675 4697
+ 546 4698
+ 4699 49
= 4696 4700
imp 4701 573
imp 4702 6
imp 4703 6
imp 304 4704
imp 4705 6
imp 4706 6
imp 523 4707
imp 4708 6
imp 4709 6
imp 514 4710
imp 4711 6
imp 4712 6
all 4713
imp 4714 6
imp 4715 6
all 4716
imp 4717 6
imp 4718 6
all 4719
imp 4720 6
imp 4721 6
all 4722
imp 4723 6
imp 4724 6
all 4725
imp 4726 6
imp 4727 6
all 4728
imp 4729 6
imp 4730 6
all 4731
imp 4732 6
imp 4733 6
all 4734
imp 4735 6
imp 504 4736
imp 488 4737
imp 473 4738
all 4739
all 4740
all 4741
imp 4742 6
imp 468 4743
imp 4744 6
imp 4745 6
imp 442 4746
imp 4747 6
imp 4748 6
all 4749
imp 4750 6
imp 4751 6
all 4752
imp 4753 6
imp 420 4754
* 4567 662
+ 4756 1734
+ 658 4757
+ 4758 4
* 4567 667
+ 1738 4760
+ 674 4761
+ 4762 49
= 4759 4763
imp 4764 701
imp 4765 6
imp 4766 6
imp 304 4767
imp 4768 6
imp 4769 6
imp 523 4770
imp 4771 6
imp 4772 6
imp 514 4773
imp 4774 6
imp 4775 6
all 4776
imp 4777 6
imp 4778 6
all 4779
imp 4780 6
imp 4781 6
all 4782
imp 4783 6
imp 4784 6
all 4785
imp 4786 6
imp 4787 6
all 4788
imp 4789 6
imp 4790 6
all 4791
imp 4792 6
imp 4793 6
all 4794
imp 4795 6
imp 4796 6
all 4797
imp 4798 6
imp 504 4799
imp 488 4800
imp 653 4801
all 4802
all 4803
all 4804
imp 4805 6
imp 648 4806
imp 4807 6
imp 4808 6
imp 442 4809
imp 4810 6
imp 4811 6
all 4812
imp 4813 6
imp 4814 6
all 4815
imp 4816 6
imp 4817 767
all 4818
all 4819
all 4820
all 4821
imp 632 4822
imp 628 4823
imp 4824 6
imp 4755 4825
imp 4826 6
imp 4827 806
imp 4828 6
imp 4829 6
imp 371 4830
imp 4831 6
imp 4832 6
all 4833
imp 4834 6
imp 4835 6
all 4836
imp 4837 6
imp 4838 6
all 4839
imp 4840 6
imp 4841 6
all 4842
imp 4843 6
imp 4844 6
all 4845
imp 4846 6
imp 4847 6
all 4848
imp 4849 6
imp 4547 4850
imp 306 4851
imp 304 4852
all 4853
all 4854
all 4855
all 4856
imp 4857 6
imp 386 4858
imp 4859 6
imp 4860 6
imp 332 4861
imp 4862 6
= 387 16
imp 4864 1845
imp 4865 6
imp 4866 6
imp 1843 4867
imp 4868 6
imp 4869 6
imp 778 4870
imp 4871 6
imp 4863 4872
imp 4692 4873
imp 2750 4874
imp 306 4875
imp 304 4876
imp 4529 4877
imp 3121 4878
imp 3604 4879
imp 4514 4880
all 4881
all 4882
all 4883
* 892 0
= 4885 0
* 389 56
= 4887 0
* 4041 4041
+ 4889 278
+ 4515 187
* 0 4891
* 56 389
+ 4893 4887
* 892 4894
+ 4892 4895
+ 4890 4896
+ 4897 0
* 0 4041
+ 4899 4042
* 892 4891
* 0 4894
+ 4901 4902
+ 4900 4903
+ 4904 1
= 4898 4905
= 298 469
imp 4907 6
all 4908
imp 4909 6
= 887 4041
imp 4911 6
all 4912
imp 4913 6
v n16
* 4915 313
+ 310 4916
+ 308 4917
+ 4918 0
* 4915 309
+ 4920 321
+ 319 4921
+ 4922 1
= 4919 4923
+ 928 661
* 932 4925
+ 933 666
* 0 4927
+ 4926 4928
+ 3240 4929
+ 4930 4
* 0 4925
* 932 4927
+ 4932 4933
+ 3246 4934
+ 4935 49
= 4931 4936
+ 949 682
+ 4938 3253
+ 4939 2
+ 957 690
+ 4941 3256
+ 4942 16
= 4940 4943
imp 4944 6
imp 306 4945
imp 4946 6
imp 4947 6
imp 4937 4948
imp 4949 6
imp 4950 6
imp 304 4951
imp 4952 6
imp 4953 6
imp 523 4954
imp 4955 6
imp 4956 6
imp 514 4957
imp 4958 6
imp 4959 6
all 4960
imp 4961 6
imp 4962 6
all 4963
imp 4964 6
imp 4965 6
all 4966
imp 4967 6
imp 4968 6
all 4969
imp 4970 6
imp 4971 6
all 4972
imp 4973 6
imp 4974 6
all 4975
imp 4976 6
imp 4977 6
all 4978
imp 4979 6
imp 4980 6
all 4981
imp 4982 6
imp 504 4983
imp 488 4984
imp 473 4985
all 4986
all 4987
all 4988
imp 4989 6
imp 468 4990
imp 4991 6
imp 4992 6
imp 442 4993
imp 4994 6
imp 4995 6
all 4996
imp 4997 6
imp 4998 6
all 4999
imp 5000 6
imp 420 5001
* 36 4166
+ 5003 1442
v n39
+ 4581 929
* 5005 5006
+ 4585 934
* 0 5008
+ 5007 5009
+ 5004 5010
+ 5011 4
* 311 4166
+ 5013 1453
* 0 5006
* 5005 5008
+ 5015 5016
+ 5014 5017
+ 5018 49
= 5012 5019
+ 4565 950
* 91 4166
+ 5022 1444
+ 5021 5023
+ 5024 2
+ 4573 958
* 56 4166
+ 5027 1447
+ 5026 5028
+ 5029 16
= 5025 5030
imp 5031 6
imp 306 5032
imp 5033 6
imp 5034 6
imp 5020 5035
imp 5036 6
imp 5037 6
imp 304 5038
imp 5039 6
imp 5040 6
imp 523 5041
imp 5042 6
imp 5043 6
imp 514 5044
imp 5045 6
imp 5046 6
all 5047
imp 5048 6
imp 5049 6
all 5050
imp 5051 6
imp 5052 6
all 5053
imp 5054 6
imp 5055 6
all 5056
imp 5057 6
imp 5058 6
all 5059
imp 5060 6
imp 5061 6
all 5062
imp 5063 6
imp 5064 6
all 5065
imp 5066 6
imp 5067 6
all 5068
imp 5069 6
imp 504 5070
imp 488 5071
imp 653 5072
all 5073
all 5074
all 5075
imp 5076 6
imp 648 5077
imp 5078 6
imp 5079 6
imp 442 5080
imp 5081 6
imp 5082 6
all 5083
imp 5084 6
imp 5085 6
all 5086
imp 5087 6
imp 5088 767
all 5089
all 5090
all 5091
all 5092
imp 632 5093
imp 628 5094
imp 5095 6
imp 5002 5096
imp 5097 6
imp 5098 806
imp 5099 6
imp 5100 6
imp 371 5101
imp 5102 6
imp 5103 6
all 5104
imp 5105 6
imp 5106 6
all 5107
imp 5108 6
imp 5109 6
all 5110
imp 5111 6
imp 5112 6
all 5113
imp 5114 6
imp 5115 6
all 5116
imp 5117 6
imp 5118 6
all 5119
imp 5120 6
imp 4924 5121
imp 306 5122
imp 304 5123
all 5124
all 5125
all 5126
all 5127
imp 5128 6
imp 4914 5129
imp 5130 6
imp 5131 6
imp 4910 5132
imp 5133 6
* 932 534
+ 5135 1671
+ 528 5136
+ 5137 4
* 932 539
+ 1675 5139
+ 546 5140
+ 5141 49
= 5138 5142
imp 5143 573
imp 5144 6
imp 5145 6
imp 304 5146
imp 5147 6
imp 5148 6
imp 523 5149
imp 5150 6
imp 5151 6
imp 514 5152
imp 5153 6
imp 5154 6
all 5155
imp 5156 6
imp 5157 6
all 5158
imp 5159 6
imp 5160 6
all 5161
imp 5162 6
imp 5163 6
all 5164
imp 5165 6
imp 5166 6
all 5167
imp 5168 6
imp 5169 6
all 5170
imp 5171 6
imp 5172 6
all 5173
imp 5174 6
imp 5175 6
all 5176
imp 5177 6
imp 504 5178
imp 488 5179
imp 473 5180
all 5181
all 5182
all 5183
imp 5184 6
imp 468 5185
imp 5186 6
imp 5187 6
imp 442 5188
imp 5189 6
imp 5190 6
all 5191
imp 5192 6
imp 5193 6
all 5194
imp 5195 6
imp 420 5196
* 5005 662
+ 5198 1734
+ 658 5199
+ 5200 4
* 5005 667
+ 1738 5202
+ 674 5203
+ 5204 49
= 5201 5205
imp 5206 701
imp 5207 6
imp 5208 6
imp 304 5209
imp 5210 6
imp 5211 6
imp 523 5212
imp 5213 6
imp 5214 6
imp 514 5215
imp 5216 6
imp 5217 6
all 5218
imp 5219 6
imp 5220 6
all 5221
imp 5222 6
imp 5223 6
all 5224
imp 5225 6
imp 5226 6
all 5227
imp 5228 6
imp 5229 6
all 5230
imp 5231 6
imp 5232 6
all 5233
imp 5234 6
imp 5235 6
all 5236
imp 5237 6
imp 5238 6
all 5239
imp 5240 6
imp 504 5241
imp 488 5242
imp 653 5243
all 5244
all 5245
all 5246
imp 5247 6
imp 648 5248
imp 5249 6
imp 5250 6
imp 442 5251
imp 5252 6
imp 5253 6
all 5254
imp 5255 6
imp 5256 6
all 5257
imp 5258 6
imp 5259 767
all 5260
all 5261
all 5262
all 5263
imp 632 5264
imp 628 5265
imp 5266 6
imp 5197 5267
imp 5268 6
imp 5269 806
imp 5270 6
imp 5271 6
imp 371 5272
imp 5273 6
imp 5274 6
all 5275
imp 5276 6
imp 5277 6
all 5278
imp 5279 6
imp 5280 6
all 5281
imp 5282 6
imp 5283 6
all 5284
imp 5285 6
imp 5286 6
all 5287
imp 5288 6
imp 5289 6
all 5290
imp 5291 6
imp 4924 5292
imp 306 5293
imp 304 5294
all 5295
all 5296
all 5297
all 5298
imp 5299 6
imp 386 5300
imp 5301 6
imp 5302 6
imp 332 5303
imp 5304 6
= 4041 49
= 389 16
imp 5307 1246
imp 5308 6
imp 5309 6
imp 1843 5310
imp 5311 6
imp 5312 6
imp 5306 5313
imp 5314 6
imp 5305 5315
imp 5134 5316
imp 1670 5317
imp 306 5318
imp 304 5319
imp 4906 5320
imp 4888 5321
imp 4043 5322
imp 4886 5323
all 5324
all 5325
all 5326
all 5327
* 894 0
= 5329 0
* 469 469
+ 5331 278
* 0 863
* 894 866
+ 5333 5334
+ 5332 5335
+ 5336 0
* 0 469
+ 5338 4513
* 894 863
* 0 866
+ 5340 5341
+ 5339 5342
+ 5343 1
= 5337 5344
= 298 892
imp 5346 6
all 5347
imp 5348 6
v n17
* 5350 313
+ 310 5351
+ 308 5352
+ 5353 0
* 5350 309
+ 5355 321
+ 319 5356
+ 5357 1
= 5354 5358
+ 3710 2153
+ 5360 4
+ 3716 2156
+ 5362 49
= 5361 5363
+ 683 3723
+ 5365 2
+ 691 3726
+ 5367 16
= 5366 5368
imp 5369 6
imp 306 5370
imp 5371 6
imp 5372 6
imp 5364 5373
imp 5374 6
imp 5375 6
imp 304 5376
imp 5377 6
imp 5378 6
imp 523 5379
imp 5380 6
imp 5381 6
imp 514 5382
imp 5383 6
imp 5384 6
all 5385
imp 5386 6
imp 5387 6
all 5388
imp 5389 6
imp 5390 6
all 5391
imp 5392 6
imp 5393 6
all 5394
imp 5395 6
imp 5396 6
all 5397
imp 5398 6
imp 5399 6
all 5400
imp 5401 6
imp 5402 6
all 5403
imp 5404 6
imp 5405 6
all 5406
imp 5407 6
imp 504 5408
imp 488 5409
imp 473 5410
all 5411
all 5412
all 5413
imp 5414 6
imp 468 5415
imp 5416 6
imp 5417 6
imp 442 5418
imp 5419 6
imp 5420 6
all 5421
imp 5422 6
imp 5423 6
all 5424
imp 5425 6
imp 420 5426
* 36 4567
+ 5428 1442
v n40
* 5430 930
* 0 935
+ 5431 5432
+ 5429 5433
+ 5434 4
* 311 4567
+ 5436 1453
* 0 930
* 5430 935
+ 5438 5439
+ 5437 5440
+ 5441 49
= 5435 5442
* 91 4567
+ 5444 1444
+ 951 5445
+ 5446 2
* 56 4567
+ 5448 1447
+ 959 5449
+ 5450 16
= 5447 5451
imp 5452 6
imp 306 5453
imp 5454 6
imp 5455 6
imp 5443 5456
imp 5457 6
imp 5458 6
imp 304 5459
imp 5460 6
imp 5461 6
imp 523 5462
imp 5463 6
imp 5464 6
imp 514 5465
imp 5466 6
imp 5467 6
all 5468
imp 5469 6
imp 5470 6
all 5471
imp 5472 6
imp 5473 6
all 5474
imp 5475 6
imp 5476 6
all 5477
imp 5478 6
imp 5479 6
all 5480
imp 5481 6
imp 5482 6
all 5483
imp 5484 6
imp 5485 6
all 5486
imp 5487 6
imp 5488 6
all 5489
imp 5490 6
imp 504 5491
imp 488 5492
imp 653 5493
all 5494
all 5495
all 5496
imp 5497 6
imp 648 5498
imp 5499 6
imp 5500 6
imp 442 5501
imp 5502 6
imp 5503 6
all 5504
imp 5505 6
imp 5506 6
all 5507
imp 5508 6
imp 5509 767
all 5510
all 5511
all 5512
all 5513
imp 632 5514
imp 628 5515
imp 5516 6
imp 5427 5517
imp 5518 6
imp 5519 806
imp 5520 6
imp 5521 6
imp 371 5522
imp 5523 6
imp 5524 6
all 5525
imp 5526 6
imp 5527 6
all 5528
imp 5529 6
imp 5530 6
all 5531
imp 5532 6
imp 5533 6
all 5534
imp 5535 6
imp 5536 6
all 5537
imp 5538 6
imp 5539 6
all 5540
imp 5541 6
imp 5359 5542
imp 306 5543
imp 304 5544
all 5545
all 5546
all 5547
all 5548
imp 5549 6
imp 891 5550
imp 5551 6
imp 5552 6
imp 5349 5553
imp 5554 6
* 927 534
+ 5556 1671
+ 528 5557
+ 5558 4
* 927 539
+ 1675 5560
+ 546 5561
+ 5562 49
= 5559 5563
imp 5564 573
imp 5565 6
imp 5566 6
imp 304 5567
imp 5568 6
imp 5569 6
imp 523 5570
imp 5571 6
imp 5572 6
imp 514 5573
imp 5574 6
imp 5575 6
all 5576
imp 5577 6
imp 5578 6
all 5579
imp 5580 6
imp 5581 6
all 5582
imp 5583 6
imp 5584 6
all 5585
imp 5586 6
imp 5587 6
all 5588
imp 5589 6
imp 5590 6
all 5591
imp 5592 6
imp 5593 6
all 5594
imp 5595 6
imp 5596 6
all 5597
imp 5598 6
imp 504 5599
imp 488 5600
imp 473 5601
all 5602
all 5603
all 5604
imp 5605 6
imp 468 5606
imp 5607 6
imp 5608 6
imp 442 5609
imp 5610 6
imp 5611 6
all 5612
imp 5613 6
imp 5614 6
all 5615
imp 5616 6
imp 420 5617
* 5430 662
+ 5619 1734
+ 658 5620
+ 5621 4
* 5430 667
+ 1738 5623
+ 674 5624
+ 5625 49
= 5622 5626
imp 5627 701
imp 5628 6
imp 5629 6
imp 304 5630
imp 5631 6
imp 5632 6
imp 523 5633
imp 5634 6
imp 5635 6
imp 514 5636
imp 5637 6
imp 5638 6
all 5639
imp 5640 6
imp 5641 6
all 5642
imp 5643 6
imp 5644 6
all 5645
imp 5646 6
imp 5647 6
all 5648
imp 5649 6
imp 5650 6
all 5651
imp 5652 6
imp 5653 6
all 5654
imp 5655 6
imp 5656 6
all 5657
imp 5658 6
imp 5659 6
all 5660
imp 5661 6
imp 504 5662
imp 488 5663
imp 653 5664
all 5665
all 5666
all 5667
imp 5668 6
imp 648 5669
imp 5670 6
imp 5671 6
imp 442 5672
imp 5673 6
imp 5674 6
all 5675
imp 5676 6
imp 5677 6
all 5678
imp 5679 6
imp 5680 767
all 5681
all 5682
all 5683
all 5684
imp 632 5685
imp 628 5686
imp 5687 6
imp 5618 5688
imp 5689 6
imp 5690 806
imp 5691 6
imp 5692 6
imp 371 5693
imp 5694 6
imp 5695 6
all 5696
imp 5697 6
imp 5698 6
all 5699
imp 5700 6
imp 5701 6
all 5702
imp 5703 6
imp 5704 6
all 5705
imp 5706 6
imp 5707 6
all 5708
imp 5709 6
imp 5710 6
all 5711
imp 5712 6
imp 5359 5713
imp 306 5714
imp 304 5715
all 5716
all 5717
all 5718
all 5719
imp 5720 6
imp 386 5721
imp 5722 6
imp 5723 6
imp 332 5724
imp 5725 6
= 469 49
imp 1843 1249
imp 5728 6
imp 5729 6
imp 5727 5730
imp 5731 6
imp 5726 5732
imp 5555 5733
imp 2091 5734
imp 306 5735
imp 304 5736
imp 5345 5737
imp 371 5738
imp 4514 5739
imp 5330 5740
all 5741
all 5742
all 5743
all 5744
all 5745
* 649 0
= 5747 0
* 892 311
= 5749 0
* 892 892
+ 5751 860
* 649 866
+ 5333 5753
+ 5752 5754
+ 5755 0
* 311 892
+ 5757 5749
* 649 863
+ 5759 5341
+ 5758 5760
+ 5761 1
= 5756 5762
= 881 894
imp 5764 6
all 5765
imp 5766 6
v n18
* 5768 313
+ 310 5769
+ 308 5770
+ 5771 0
* 5768 309
+ 5773 321
+ 319 5774
+ 5775 1
= 5772 5776
+ 4164 657
+ 5778 4374
+ 5779 4
+ 4172 673
+ 5781 4379
+ 5782 49
= 5780 5783
+ 4180 685
+ 683 5785
+ 5786 2
+ 4184 693
+ 691 5788
+ 5789 16
= 5787 5790
imp 5791 6
imp 306 5792
imp 5793 6
imp 5794 6
imp 5784 5795
imp 5796 6
imp 5797 6
imp 304 5798
imp 5799 6
imp 5800 6
imp 523 5801
imp 5802 6
imp 5803 6
imp 514 5804
imp 5805 6
imp 5806 6
all 5807
imp 5808 6
imp 5809 6
all 5810
imp 5811 6
imp 5812 6
all 5813
imp 5814 6
imp 5815 6
all 5816
imp 5817 6
imp 5818 6
all 5819
imp 5820 6
imp 5821 6
all 5822
imp 5823 6
imp 5824 6
all 5825
imp 5826 6
imp 5827 6
all 5828
imp 5829 6
imp 504 5830
imp 488 5831
imp 473 5832
all 5833
all 5834
all 5835
imp 5836 6
imp 468 5837
imp 5838 6
imp 5839 6
imp 442 5840
imp 5841 6
imp 5842 6
all 5843
imp 5844 6
imp 5845 6
all 5846
imp 5847 6
imp 420 5848
* 36 5005
+ 5850 925
v n41
* 5852 930
+ 5853 5432
+ 5851 5854
+ 5855 4
* 311 5005
+ 5857 941
* 5852 935
+ 5438 5859
+ 5858 5860
+ 5861 49
= 5856 5862
* 91 5005
+ 5864 953
+ 951 5865
+ 5866 2
* 56 5005
+ 5868 961
+ 959 5869
+ 5870 16
= 5867 5871
imp 5872 6
imp 306 5873
imp 5874 6
imp 5875 6
imp 5863 5876
imp 5877 6
imp 5878 6
imp 304 5879
imp 5880 6
imp 5881 6
imp 523 5882
imp 5883 6
imp 5884 6
imp 514 5885
imp 5886 6
imp 5887 6
all 5888
imp 5889 6
imp 5890 6
all 5891
imp 5892 6
imp 5893 6
all 5894
imp 5895 6
imp 5896 6
all 5897
imp 5898 6
imp 5899 6
all 5900
imp 5901 6
imp 5902 6
all 5903
imp 5904 6
imp 5905 6
all 5906
imp 5907 6
imp 5908 6
all 5909
imp 5910 6
imp 504 5911
imp 488 5912
imp 653 5913
all 5914
all 5915
all 5916
imp 5917 6
imp 648 5918
imp 5919 6
imp 5920 6
imp 442 5921
imp 5922 6
imp 5923 6
all 5924
imp 5925 6
imp 5926 6
all 5927
imp 5928 6
imp 5929 767
all 5930
all 5931
all 5932
all 5933
imp 632 5934
imp 628 5935
imp 5936 6
imp 5849 5937
imp 5938 6
imp 5939 806
imp 5940 6
imp 5941 6
imp 371 5942
imp 5943 6
imp 5944 6
all 5945
imp 5946 6
imp 5947 6
all 5948
imp 5949 6
imp 5950 6
all 5951
imp 5952 6
imp 5953 6
all 5954
imp 5955 6
imp 5956 6
all 5957
imp 5958 6
imp 5959 6
all 5960
imp 5961 6
imp 5777 5962
imp 306 5963
imp 304 5964
all 5965
all 5966
all 5967
all 5968
imp 5969 6
imp 891 5970
imp 5971 6
imp 5972 6
imp 5767 5973
imp 5974 6
* 4166 534
+ 5976 1671
+ 528 5977
+ 5978 4
* 4166 539
+ 1675 5980
+ 546 5981
+ 5982 49
= 5979 5983
imp 5984 573
imp 5985 6
imp 5986 6
imp 304 5987
imp 5988 6
imp 5989 6
imp 523 5990
imp 5991 6
imp 5992 6
imp 514 5993
imp 5994 6
imp 5995 6
all 5996
imp 5997 6
imp 5998 6
all 5999
imp 6000 6
imp 6001 6
all 6002
imp 6003 6
imp 6004 6
all 6005
imp 6006 6
imp 6007 6
all 6008
imp 6009 6
imp 6010 6
all 6011
imp 6012 6
imp 6013 6
all 6014
imp 6015 6
imp 6016 6
all 6017
imp 6018 6
imp 504 6019
imp 488 6020
imp 473 6021
all 6022
all 6023
all 6024
imp 6025 6
imp 468 6026
imp 6027 6
imp 6028 6
imp 442 6029
imp 6030 6
imp 6031 6
all 6032
imp 6033 6
imp 6034 6
all 6035
imp 6036 6
imp 420 6037
* 5852 662
+ 6039 1734
+ 658 6040
+ 6041 4
* 5852 667
+ 1738 6043
+ 674 6044
+ 6045 49
= 6042 6046
imp 6047 701
imp 6048 6
imp 6049 6
imp 304 6050
imp 6051 6
imp 6052 6
imp 523 6053
imp 6054 6
imp 6055 6
imp 514 6056
imp 6057 6
imp 6058 6
all 6059
imp 6060 6
imp 6061 6
all 6062
imp 6063 6
imp 6064 6
all 6065
imp 6066 6
imp 6067 6
all 6068
imp 6069 6
imp 6070 6
all 6071
imp 6072 6
imp 6073 6
all 6074
imp 6075 6
imp 6076 6
all 6077
imp 6078 6
imp 6079 6
all 6080
imp 6081 6
imp 504 6082
imp 488 6083
imp 653 6084
all 6085
all 6086
all 6087
imp 6088 6
imp 648 6089
imp 6090 6
imp 6091 6
imp 442 6092
imp 6093 6
imp 6094 6
all 6095
imp 6096 6
imp 6097 6
all 6098
imp 6099 6
imp 6100 767
all 6101
all 6102
all 6103
all 6104
imp 632 6105
imp 628 6106
imp 6107 6
imp 6038 6108
imp 6109 6
imp 6110 806
imp 6111 6
imp 6112 6
imp 371 6113
imp 6114 6
imp 6115 6
all 6116
imp 6117 6
imp 6118 6
all 6119
imp 6120 6
imp 6121 6
all 6122
imp 6123 6
imp 6124 6
all 6125
imp 6126 6
imp 6127 6
all 6128
imp 6129 6
imp 6130 6
all 6131
imp 6132 6
imp 5777 6133
imp 306 6134
imp 304 6135
all 6136
all 6137
all 6138
all 6139
imp 6140 6
imp 386 6141
imp 6142 6
imp 6143 6
imp 332 6144
imp 6145 6
= 892 49
imp 6147 1252
imp 6148 6
imp 6146 6149
imp 5975 6150
imp 4089 6151
imp 306 6152
imp 304 6153
imp 5763 6154
imp 371 6155
imp 5750 6156
imp 5748 6157
all 6158
all 6159
all 6160
all 6161
all 6162
all 6163
* 4538 0
= 6165 0
* 4538 866
+ 5333 6167
+ 861 6168
+ 6169 0
* 4538 863
+ 6171 5341
+ 872 6172
+ 6173 1
= 6170 6174
v n19
* 6176 313
+ 310 6177
+ 308 6178
+ 6179 0
* 6176 309
+ 6181 321
+ 319 6182
+ 6183 1
= 6180 6184
imp 473 4801
all 6186
all 6187
all 6188
imp 6189 6
imp 468 6190
imp 6191 6
imp 6192 6
imp 442 6193
imp 6194 6
imp 6195 6
all 6196
imp 6197 6
imp 6198 6
all 6199
imp 6200 6
imp 420 6201
v n42
* 6203 930
+ 6204 5432
+ 926 6205
+ 6206 4
* 6203 935
+ 5438 6208
+ 942 6209
+ 6210 49
= 6207 6211
imp 6212 969
imp 6213 6
imp 6214 6
imp 304 6215
imp 6216 6
imp 6217 6
imp 523 6218
imp 6219 6
imp 6220 6
imp 514 6221
imp 6222 6
imp 6223 6
all 6224
imp 6225 6
imp 6226 6
all 6227
imp 6228 6
imp 6229 6
all 6230
imp 6231 6
imp 6232 6
all 6233
imp 6234 6
imp 6235 6
all 6236
imp 6237 6
imp 6238 6
all 6239
imp 6240 6
imp 6241 6
all 6242
imp 6243 6
imp 6244 6
all 6245
imp 6246 6
imp 504 6247
imp 488 6248
imp 653 6249
all 6250
all 6251
all 6252
imp 6253 6
imp 648 6254
imp 6255 6
imp 6256 6
imp 442 6257
imp 6258 6
imp 6259 6
all 6260
imp 6261 6
imp 6262 6
all 6263
imp 6264 6
imp 6265 767
all 6266
all 6267
all 6268
all 6269
imp 632 6270
imp 628 6271
imp 6272 6
imp 6202 6273
imp 6274 6
imp 6275 806
imp 6276 6
imp 6277 6
imp 371 6278
imp 6279 6
imp 6280 6
all 6281
imp 6282 6
imp 6283 6
all 6284
imp 6285 6
imp 6286 6
all 6287
imp 6288 6
imp 6289 6
all 6290
imp 6291 6
imp 6292 6
all 6293
imp 6294 6
imp 6295 6
all 6296
imp 6297 6
imp 6185 6298
imp 306 6299
imp 304 6300
all 6301
all 6302
all 6303
all 6304
imp 6305 6
imp 891 6306
imp 6307 6
imp 6308 6
imp 885 6309
imp 6310 6
* 4567 534
+ 6312 1671
+ 528 6313
+ 6314 4
* 4567 539
+ 1675 6316
+ 546 6317
+ 6318 49
= 6315 6319
imp 6320 573
imp 6321 6
imp 6322 6
imp 304 6323
imp 6324 6
imp 6325 6
imp 523 6326
imp 6327 6
imp 6328 6
imp 514 6329
imp 6330 6
imp 6331 6
all 6332
imp 6333 6
imp 6334 6
all 6335
imp 6336 6
imp 6337 6
all 6338
imp 6339 6
imp 6340 6
all 6341
imp 6342 6
imp 6343 6
all 6344
imp 6345 6
imp 6346 6
all 6347
imp 6348 6
imp 6349 6
all 6350
imp 6351 6
imp 6352 6
all 6353
imp 6354 6
imp 504 6355
imp 488 6356
imp 473 6357
all 6358
all 6359
all 6360
imp 6361 6
imp 468 6362
imp 6363 6
imp 6364 6
imp 442 6365
imp 6366 6
imp 6367 6
all 6368
imp 6369 6
imp 6370 6
all 6371
imp 6372 6
imp 420 6373
* 6203 662
+ 6375 1734
+ 658 6376
+ 6377 4
* 6203 667
+ 1738 6379
+ 674 6380
+ 6381 49
= 6378 6382
imp 6383 701
imp 6384 6
imp 6385 6
imp 304 6386
imp 6387 6
imp 6388 6
imp 523 6389
imp 6390 6
imp 6391 6
imp 514 6392
imp 6393 6
imp 6394 6
all 6395
imp 6396 6
imp 6397 6
all 6398
imp 6399 6
imp 6400 6
all 6401
imp 6402 6
imp 6403 6
all 6404
imp 6405 6
imp 6406 6
all 6407
imp 6408 6
imp 6409 6
all 6410
imp 6411 6
imp 6412 6
all 6413
imp 6414 6
imp 6415 6
all 6416
imp 6417 6
imp 504 6418
imp 488 6419
imp 653 6420
all 6421
all 6422
all 6423
imp 6424 6
imp 648 6425
imp 6426 6
imp 6427 6
imp 442 6428
imp 6429 6
imp 6430 6
all 6431
imp 6432 6
imp 6433 6
all 6434
imp 6435 6
imp 6436 767
all 6437
all 6438
all 6439
all 6440
imp 632 6441
imp 628 6442
imp 6443 6
imp 6374 6444
imp 6445 6
imp 6446 806
imp 6447 6
imp 6448 6
imp 371 6449
imp 6450 6
imp 6451 6
all 6452
imp 6453 6
imp 6454 6
all 6455
imp 6456 6
imp 6457 6
all 6458
imp 6459 6
imp 6460 6
all 6461
imp 6462 6
imp 6463 6
all 6464
imp 6465 6
imp 6466 6
all 6467
imp 6468 6
imp 6185 6469
imp 306 6470
imp 304 6471
all 6472
all 6473
all 6474
all 6475
imp 6476 6
imp 386 6477
imp 6478 6
imp 6479 6
imp 332 6480
imp 6481 6
imp 6482 1254
imp 6311 6483
imp 4547 6484
imp 306 6485
imp 304 6486
imp 6175 6487
imp 371 6488
imp 858 6489
imp 6166 6490
all 6491
all 6492
all 6493
all 6494
all 6495
all 6496
all 6497
* 4915 387
= 6499 0
* 4915 866
+ 864 6501
+ 861 6502
+ 6503 0
* 4915 863
+ 6505 874
+ 872 6506
+ 6507 1
= 6504 6508
+ 388 4916
+ 308 6510
+ 6511 0
+ 4920 395
+ 319 6513
+ 6514 1
= 6512 6515
v n20
* 6517 313
+ 893 6518
+ 308 6519
+ 6520 0
* 6517 309
+ 6522 900
+ 319 6523
+ 6524 1
= 6521 6525
+ 5198 668
+ 658 6527
+ 6528 4
+ 675 5202
+ 674 6530
+ 6531 49
= 6529 6532
imp 6533 701
imp 6534 6
imp 6535 6
imp 304 6536
imp 6537 6
imp 6538 6
imp 523 6539
imp 6540 6
imp 6541 6
imp 514 6542
imp 6543 6
imp 6544 6
all 6545
imp 6546 6
imp 6547 6
all 6548
imp 6549 6
imp 6550 6
all 6551
imp 6552 6
imp 6553 6
all 6554
imp 6555 6
imp 6556 6
all 6557
imp 6558 6
imp 6559 6
all 6560
imp 6561 6
imp 6562 6
all 6563
imp 6564 6
imp 6565 6
all 6566
imp 6567 6
imp 504 6568
imp 488 6569
imp 473 6570
all 6571
all 6572
all 6573
imp 6574 6
imp 468 6575
imp 6576 6
imp 6577 6
imp 442 6578
imp 6579 6
imp 6580 6
all 6581
imp 6582 6
imp 6583 6
all 6584
imp 6585 6
imp 420 6586
v n43
* 6588 930
+ 6589 936
+ 926 6590
+ 6591 4
* 6588 935
+ 943 6593
+ 942 6594
+ 6595 49
= 6592 6596
imp 6597 969
imp 6598 6
imp 6599 6
imp 304 6600
imp 6601 6
imp 6602 6
imp 523 6603
imp 6604 6
imp 6605 6
imp 514 6606
imp 6607 6
imp 6608 6
all 6609
imp 6610 6
imp 6611 6
all 6612
imp 6613 6
imp 6614 6
all 6615
imp 6616 6
imp 6617 6
all 6618
imp 6619 6
imp 6620 6
all 6621
imp 6622 6
imp 6623 6
all 6624
imp 6625 6
imp 6626 6
all 6627
imp 6628 6
imp 6629 6
all 6630
imp 6631 6
imp 504 6632
imp 488 6633
imp 653 6634
all 6635
all 6636
all 6637
imp 6638 6
imp 648 6639
imp 6640 6
imp 6641 6
imp 442 6642
imp 6643 6
imp 6644 6
all 6645
imp 6646 6
imp 6647 6
all 6648
imp 6649 6
imp 6650 767
all 6651
all 6652
all 6653
all 6654
imp 632 6655
imp 628 6656
imp 6657 6
imp 6587 6658
imp 6659 6
imp 6660 806
imp 6661 6
imp 6662 6
imp 371 6663
imp 6664 6
imp 6665 6
all 6666
imp 6667 6
imp 6668 6
all 6669
imp 6670 6
imp 6671 6
all 6672
imp 6673 6
imp 6674 6
all 6675
imp 6676 6
imp 6677 6
all 6678
imp 6679 6
imp 6680 6
all 6681
imp 6682 6
imp 6526 6683
imp 306 6684
imp 304 6685
all 6686
all 6687
all 6688
all 6689
imp 6690 6
imp 891 6691
imp 6692 6
imp 6693 6
imp 885 6694
imp 6695 6
* 5005 534
+ 6697 1070
+ 528 6698
+ 6699 4
* 5005 539
+ 1074 6701
+ 546 6702
+ 6703 49
= 6700 6704
imp 6705 573
imp 6706 6
imp 6707 6
imp 304 6708
imp 6709 6
imp 6710 6
imp 523 6711
imp 6712 6
imp 6713 6
imp 514 6714
imp 6715 6
imp 6716 6
all 6717
imp 6718 6
imp 6719 6
all 6720
imp 6721 6
imp 6722 6
all 6723
imp 6724 6
imp 6725 6
all 6726
imp 6727 6
imp 6728 6
all 6729
imp 6730 6
imp 6731 6
all 6732
imp 6733 6
imp 6734 6
all 6735
imp 6736 6
imp 6737 6
all 6738
imp 6739 6
imp 504 6740
imp 488 6741
imp 473 6742
all 6743
all 6744
all 6745
imp 6746 6
imp 468 6747
imp 6748 6
imp 6749 6
imp 442 6750
imp 6751 6
imp 6752 6
all 6753
imp 6754 6
imp 6755 6
all 6756
imp 6757 6
imp 420 6758
* 6588 662
+ 6760 1135
+ 658 6761
+ 6762 4
* 6588 667
+ 1139 6764
+ 674 6765
+ 6766 49
= 6763 6767
imp 6768 701
imp 6769 6
imp 6770 6
imp 304 6771
imp 6772 6
imp 6773 6
imp 523 6774
imp 6775 6
imp 6776 6
imp 514 6777
imp 6778 6
imp 6779 6
all 6780
imp 6781 6
imp 6782 6
all 6783
imp 6784 6
imp 6785 6
all 6786
imp 6787 6
imp 6788 6
all 6789
imp 6790 6
imp 6791 6
all 6792
imp 6793 6
imp 6794 6
all 6795
imp 6796 6
imp 6797 6
all 6798
imp 6799 6
imp 6800 6
all 6801
imp 6802 6
imp 504 6803
imp 488 6804
imp 653 6805
all 6806
all 6807
all 6808
imp 6809 6
imp 648 6810
imp 6811 6
imp 6812 6
imp 442 6813
imp 6814 6
imp 6815 6
all 6816
imp 6817 6
imp 6818 6
all 6819
imp 6820 6
imp 6821 767
all 6822
all 6823
all 6824
all 6825
imp 632 6826
imp 628 6827
imp 6828 6
imp 6759 6829
imp 6830 6
imp 6831 806
imp 6832 6
imp 6833 6
imp 371 6834
imp 6835 6
imp 6836 6
all 6837
imp 6838 6
imp 6839 6
all 6840
imp 6841 6
imp 6842 6
all 6843
imp 6844 6
imp 6845 6
all 6846
imp 6847 6
imp 6848 6
all 6849
imp 6850 6
imp 6851 6
all 6852
imp 6853 6
imp 6526 6854
imp 306 6855
imp 304 6856
all 6857
all 6858
all 6859
all 6860
imp 6861 6
imp 386 6862
imp 6863 6
imp 6864 6
imp 332 6865
imp 6866 6
imp 6867 1254
imp 6696 6868
imp 6516 6869
imp 306 6870
imp 304 6871
imp 6509 6872
imp 371 6873
imp 858 6874
imp 6500 6875
all 6876
all 6877
all 6878
all 6879
all 6880
all 6881
all 6882
all 6883
mp 1273 1410 1410
spec 1272 36 6885
spec 6884 0 6886
spec 6498 91 6887
spec 6164 0 6888
spec 5746 56 6889
spec 5328 0 6890
spec 4884 49 6891
spec 4512 4 6892
spec 4040 16 6893
spec 3602 2 6894
mul0 36
law 6896
mp 3119 6895 6897
mp 3118 6898 1410
mp 3117 6899 1410
mp 3116 6900 1410
mp 304 6901 1410
mp 306 6902 1410
mp 2299 6903 1410
mp 3099 6904 1410
mp 2921 6905 1410
intro 6906
intro 6907
intro 6908
intro 6909
gen 6910
gen 6911
gen 6912
gen 6913
mp 2929 2951 6914
intro 6915
mp 2932 2941 6916
intro 6917
mp 2935 2940 6918
intro 6919
mp 2938 2939 6920
intro 6921
mp 2731 2732 6922
intro 6923
intro 6924
* 49 0
= 6926 0
+ 310 378
+ 2499 6928
+ 6929 0
+ 372 321
+ 2503 6931
+ 6932 1
= 6930 6933
+ 36 0
+ 6935 2
= 6936 335
imp 6937 6
all 6938
imp 6939 6
imp 332 6940
imp 1441 6941
imp 306 6942
imp 304 6943
all 6944
all 6945
all 6946
all 6947
imp 6948 6
imp 386 6949
imp 6950 6
imp 6951 6
imp 2510 6952
imp 6953 6
+ 547 1671
+ 2511 6955
+ 6956 4
+ 1675 540
+ 2514 6958
+ 6959 49
= 6957 6960
+ 555 2518
+ 6962 2
+ 563 2521
+ 6964 16
= 6963 6965
imp 6966 6
imp 306 6967
imp 6968 6
imp 6969 6
imp 6961 6970
imp 6971 6
imp 6972 6
imp 304 6973
imp 6974 6
imp 6975 6
imp 523 6976
imp 6977 6
imp 6978 6
imp 514 6979
imp 6980 6
imp 6981 6
all 6982
imp 6983 6
imp 6984 6
all 6985
imp 6986 6
imp 6987 6
all 6988
imp 6989 6
imp 6990 6
all 6991
imp 6992 6
imp 6993 6
all 6994
imp 6995 6
imp 6996 6
all 6997
imp 6998 6
imp 6999 6
all 7000
imp 7001 6
imp 7002 6
all 7003
imp 7004 6
imp 504 7005
imp 488 7006
imp 473 7007
all 7008
all 7009
all 7010
imp 7011 6
imp 468 7012
imp 7013 6
imp 7014 6
imp 442 7015
imp 7016 6
imp 7017 6
all 7018
imp 7019 6
imp 7020 6
all 7021
imp 7022 6
imp 420 7023
+ 675 1734
+ 2583 7025
+ 7026 4
+ 1738 668
+ 2586 7028
+ 7029 49
= 7027 7030
+ 683 2590
+ 7032 2
+ 691 2593
+ 7034 16
= 7033 7035
imp 7036 6
imp 306 7037
imp 7038 6
imp 7039 6
imp 7031 7040
imp 7041 6
imp 7042 6
imp 304 7043
imp 7044 6
imp 7045 6
imp 523 7046
imp 7047 6
imp 7048 6
imp 514 7049
imp 7050 6
imp 7051 6
all 7052
imp 7053 6
imp 7054 6
all 7055
imp 7056 6
imp 7057 6
all 7058
imp 7059 6
imp 7060 6
all 7061
imp 7062 6
imp 7063 6
all 7064
imp 7065 6
imp 7066 6
all 7067
imp 7068 6
imp 7069 6
all 7070
imp 7071 6
imp 7072 6
all 7073
imp 7074 6
imp 504 7075
imp 488 7076
imp 653 7077
all 7078
all 7079
all 7080
imp 7081 6
imp 648 7082
imp 7083 6
imp 7084 6
imp 442 7085
imp 7086 6
imp 7087 6
all 7088
imp 7089 6
imp 7090 6
all 7091
imp 7092 6
imp 7093 767
all 7094
all 7095
all 7096
all 7097
imp 632 7098
imp 628 7099
imp 7100 6
imp 7024 7101
imp 7102 6
imp 7103 806
imp 7104 6
imp 7105 6
imp 371 7106
imp 7107 6
imp 7108 6
all 7109
imp 7110 6
imp 7111 6
all 7112
imp 7113 6
imp 7114 6
all 7115
imp 7116 6
imp 7117 6
all 7118
imp 7119 6
imp 7120 6
all 7121
imp 7122 6
imp 7123 6
all 7124
imp 7125 6
imp 1441 7126
imp 306 7127
imp 304 7128
all 7129
all 7130
all 7131
all 7132
imp 7133 6
imp 386 7134
imp 7135 6
imp 7136 6
imp 2510 7137
imp 7138 6
imp 6954 7139
imp 6934 7140
imp 306 7141
imp 2498 7142
imp 3117 7143
+ 191 278
+ 310 373
+ 7145 7146
+ 7147 0
* 0 49
+ 7149 6926
+ 377 321
+ 7150 7151
+ 7152 1
= 7148 7153
= 298 56
imp 7155 6
all 7156
imp 7157 6
+ 387 0
+ 7159 2
= 7160 335
imp 7161 6
all 7162
imp 7163 6
imp 332 7164
imp 1904 7165
imp 306 7166
imp 304 7167
all 7168
all 7169
all 7170
all 7171
imp 7172 6
imp 386 7173
imp 7174 6
imp 7175 6
imp 7158 7176
imp 7177 6
+ 525 1442
+ 535 1671
+ 7179 7180
+ 7181 4
+ 544 1453
+ 1675 548
+ 7183 7184
+ 7185 49
= 7182 7186
+ 556 1444
+ 555 7188
+ 7189 2
+ 564 1447
+ 563 7191
+ 7192 16
= 7190 7193
imp 7194 6
imp 306 7195
imp 7196 6
imp 7197 6
imp 7187 7198
imp 7199 6
imp 7200 6
imp 304 7201
imp 7202 6
imp 7203 6
imp 523 7204
imp 7205 6
imp 7206 6
imp 514 7207
imp 7208 6
imp 7209 6
all 7210
imp 7211 6
imp 7212 6
all 7213
imp 7214 6
imp 7215 6
all 7216
imp 7217 6
imp 7218 6
all 7219
imp 7220 6
imp 7221 6
all 7222
imp 7223 6
imp 7224 6
all 7225
imp 7226 6
imp 7227 6
all 7228
imp 7229 6
imp 7230 6
all 7231
imp 7232 6
imp 504 7233
imp 488 7234
imp 473 7235
all 7236
all 7237
all 7238
imp 7239 6
imp 468 7240
imp 7241 6
imp 7242 6
imp 442 7243
imp 7244 6
imp 7245 6
all 7246
imp 7247 6
imp 7248 6
all 7249
imp 7250 6
imp 420 7251
+ 663 1734
+ 3632 7253
+ 7254 4
+ 1738 676
+ 3638 7256
+ 7257 49
= 7255 7258
+ 683 3645
+ 7260 2
+ 691 3648
+ 7262 16
= 7261 7263
imp 7264 6
imp 306 7265
imp 7266 6
imp 7267 6
imp 7259 7268
imp 7269 6
imp 7270 6
imp 304 7271
imp 7272 6
imp 7273 6
imp 523 7274
imp 7275 6
imp 7276 6
imp 514 7277
imp 7278 6
imp 7279 6
all 7280
imp 7281 6
imp 7282 6
all 7283
imp 7284 6
imp 7285 6
all 7286
imp 7287 6
imp 7288 6
all 7289
imp 7290 6
imp 7291 6
all 7292
imp 7293 6
imp 7294 6
all 7295
imp 7296 6
imp 7297 6
all 7298
imp 7299 6
imp 7300 6
all 7301
imp 7302 6
imp 504 7303
imp 488 7304
imp 653 7305
all 7306
all 7307
all 7308
imp 7309 6
imp 648 7310
imp 7311 6
imp 7312 6
imp 442 7313
imp 7314 6
imp 7315 6
all 7316
imp 7317 6
imp 7318 6
all 7319
imp 7320 6
imp 7321 767
all 7322
all 7323
all 7324
all 7325
imp 632 7326
imp 628 7327
imp 7328 6
imp 7252 7329
imp 7330 6
imp 7331 806
imp 7332 6
imp 7333 6
imp 371 7334
imp 7335 6
imp 7336 6
all 7337
imp 7338 6
imp 7339 6
all 7340
imp 7341 6
imp 7342 6
all 7343
imp 7344 6
imp 7345 6
all 7346
imp 7347 6
imp 7348 6
all 7349
imp 7350 6
imp 7351 6
all 7352
imp 7353 6
imp 1904 7354
imp 306 7355
imp 304 7356
all 7357
all 7358
all 7359
all 7360
imp 7361 6
imp 386 7362
imp 7363 6
imp 7364 6
imp 7158 7365
imp 7366 6
imp 7178 7367
imp 7154 7368
imp 306 7369
imp 6927 7370
imp 3118 7371
all 7372
* 56 4
= 7374 0
+ 187 307
+ 7376 315
+ 7377 0
* 4 56
+ 7379 7374
+ 7380 322
+ 7381 1
= 7378 7382
= 328 91
imp 7384 6
all 7385
imp 7386 6
+ 308 4063
+ 7388 0
+ 319 4069
+ 7390 1
= 7389 7391
+ 389 36
+ 7393 2
= 7394 335
imp 7395 6
all 7396
imp 7397 6
imp 332 7398
imp 7392 7399
imp 306 7400
imp 304 7401
all 7402
all 7403
all 7404
all 7405
imp 7406 6
imp 386 7407
imp 7408 6
imp 7409 6
imp 7387 7410
imp 7411 6
+ 690 527
* 656 534
+ 7414 1671
+ 7413 7415
+ 7416 4
+ 682 545
* 656 539
+ 1675 7419
+ 7418 7420
+ 7421 49
= 7417 7422
+ 666 557
+ 555 7424
+ 7425 2
+ 661 565
+ 563 7427
+ 7428 16
= 7426 7429
imp 7430 6
imp 306 7431
imp 7432 6
imp 7433 6
imp 7423 7434
imp 7435 6
imp 7436 6
imp 304 7437
imp 7438 6
imp 7439 6
imp 523 7440
imp 7441 6
imp 7442 6
imp 514 7443
imp 7444 6
imp 7445 6
all 7446
imp 7447 6
imp 7448 6
all 7449
imp 7450 6
imp 7451 6
all 7452
imp 7453 6
imp 7454 6
all 7455
imp 7456 6
imp 7457 6
all 7458
imp 7459 6
imp 7460 6
all 7461
imp 7462 6
imp 7463 6
all 7464
imp 7465 6
imp 7466 6
all 7467
imp 7468 6
imp 504 7469
imp 488 7470
imp 473 7471
all 7472
all 7473
all 7474
imp 7475 6
imp 468 7476
imp 7477 6
imp 7478 6
imp 442 7479
imp 7480 6
imp 7481 6
all 7482
imp 7483 6
imp 7484 6
all 7485
imp 7486 6
imp 420 7487
+ 958 657
* 924 662
+ 7490 1734
+ 7489 7491
+ 7492 4
+ 950 673
* 924 667
+ 1738 7495
+ 7494 7496
+ 7497 49
= 7493 7498
+ 934 685
+ 683 7500
+ 7501 2
+ 929 693
+ 691 7503
+ 7504 16
= 7502 7505
imp 7506 6
imp 306 7507
imp 7508 6
imp 7509 6
imp 7499 7510
imp 7511 6
imp 7512 6
imp 304 7513
imp 7514 6
imp 7515 6
imp 523 7516
imp 7517 6
imp 7518 6
imp 514 7519
imp 7520 6
imp 7521 6
all 7522
imp 7523 6
imp 7524 6
all 7525
imp 7526 6
imp 7527 6
all 7528
imp 7529 6
imp 7530 6
all 7531
imp 7532 6
imp 7533 6
all 7534
imp 7535 6
imp 7536 6
all 7537
imp 7538 6
imp 7539 6
all 7540
imp 7541 6
imp 7542 6
all 7543
imp 7544 6
imp 504 7545
imp 488 7546
imp 653 7547
all 7548
all 7549
all 7550
imp 7551 6
imp 648 7552
imp 7553 6
imp 7554 6
imp 442 7555
imp 7556 6
imp 7557 6
all 7558
imp 7559 6
imp 7560 6
all 7561
imp 7562 6
imp 7563 767
all 7564
all 7565
all 7566
all 7567
imp 632 7568
imp 628 7569
imp 7570 6
imp 7488 7571
imp 7572 6
imp 7573 806
imp 7574 6
imp 7575 6
imp 371 7576
imp 7577 6
imp 7578 6
all 7579
imp 7580 6
imp 7581 6
all 7582
imp 7583 6
imp 7584 6
all 7585
imp 7586 6
imp 7587 6
all 7588
imp 7589 6
imp 7590 6
all 7591
imp 7592 6
imp 7593 6
all 7594
imp 7595 6
imp 7392 7596
imp 306 7597
imp 304 7598
all 7599
all 7600
all 7601
all 7602
imp 7603 6
imp 386 7604
imp 7605 6
imp 7606 6
imp 7387 7607
imp 7608 6
imp 7412 7609
imp 7383 7610
imp 306 7611
imp 7375 7612
imp 3122 7613
all 7614
all 7615
imp 2750 406
imp 306 7617
imp 304 7618
all 7619
all 7620
all 7621
all 7622
imp 7623 6
imp 386 7624
imp 7625 6
imp 7626 6
imp 332 7627
imp 7628 6
imp 7629 2921
imp 2299 7630
imp 306 7631
imp 304 7632
imp 3119 7633
all 7634
all 7635
all 7636
* 387 56
= 7638 0
+ 372 395
+ 308 7640
+ 7641 0
+ 388 378
+ 319 7643
+ 7644 1
= 7642 7645
+ 388 900
+ 308 7647
+ 7648 0
+ 893 395
+ 319 7650
+ 7651 1
= 7649 7652
imp 7653 406
imp 306 7654
imp 304 7655
all 7656
all 7657
all 7658
all 7659
imp 7660 6
imp 386 7661
imp 7662 6
imp 7663 6
imp 332 7664
imp 7665 6
+ 1074 540
+ 528 7667
+ 7668 4
+ 547 1070
+ 546 7670
+ 7671 49
= 7669 7672
imp 7673 573
imp 7674 6
imp 7675 6
imp 304 7676
imp 7677 6
imp 7678 6
imp 523 7679
imp 7680 6
imp 7681 6
imp 514 7682
imp 7683 6
imp 7684 6
all 7685
imp 7686 6
imp 7687 6
all 7688
imp 7689 6
imp 7690 6
all 7691
imp 7692 6
imp 7693 6
all 7694
imp 7695 6
imp 7696 6
all 7697
imp 7698 6
imp 7699 6
all 7700
imp 7701 6
imp 7702 6
all 7703
imp 7704 6
imp 7705 6
all 7706
imp 7707 6
imp 504 7708
imp 488 7709
imp 473 7710
all 7711
all 7712
all 7713
imp 7714 6
imp 468 7715
imp 7716 6
imp 7717 6
imp 442 7718
imp 7719 6
imp 7720 6
all 7721
imp 7722 6
imp 7723 6
all 7724
imp 7725 6
imp 420 7726
+ 1139 668
+ 658 7728
+ 7729 4
+ 675 1135
+ 674 7731
+ 7732 49
= 7730 7733
imp 7734 701
imp 7735 6
imp 7736 6
imp 304 7737
imp 7738 6
imp 7739 6
imp 523 7740
imp 7741 6
imp 7742 6
imp 514 7743
imp 7744 6
imp 7745 6
all 7746
imp 7747 6
imp 7748 6
all 7749
imp 7750 6
imp 7751 6
all 7752
imp 7753 6
imp 7754 6
all 7755
imp 7756 6
imp 7757 6
all 7758
imp 7759 6
imp 7760 6
all 7761
imp 7762 6
imp 7763 6
all 7764
imp 7765 6
imp 7766 6
all 7767
imp 7768 6
imp 504 7769
imp 488 7770
imp 653 7771
all 7772
all 7773
all 7774
imp 7775 6
imp 648 7776
imp 7777 6
imp 7778 6
imp 442 7779
imp 7780 6
imp 7781 6
all 7782
imp 7783 6
imp 7784 6
all 7785
imp 7786 6
imp 7787 767
all 7788
all 7789
all 7790
all 7791
imp 632 7792
imp 628 7793
imp 7794 6
imp 7727 7795
imp 7796 6
imp 7797 806
imp 7798 6
imp 7799 6
imp 371 7800
imp 7801 6
imp 7802 6
all 7803
imp 7804 6
imp 7805 6
all 7806
imp 7807 6
imp 7808 6
all 7809
imp 7810 6
imp 7811 6
all 7812
imp 7813 6
imp 7814 6
all 7815
imp 7816 6
imp 7817 6
all 7818
imp 7819 6
imp 7653 7820
imp 306 7821
imp 304 7822
all 7823
all 7824
all 7825
all 7826
imp 7827 6
imp 386 7828
imp 7829 6
imp 7830 6
imp 332 7831
imp 7832 6
imp 7666 7833
imp 7646 7834
imp 306 7835
imp 304 7836
imp 7639 7837
all 7838
all 7839
all 7840
all 7841
mp 853 1410 1410
spec 852 49 7843
spec 7842 0 7844
spec 7637 16 7845
spec 7616 0 7846
spec 7373 2 7847
spec 7144 0 7848
mul0 49
law 7850
mp 6927 7849 7851
mp 275 7852 1410
mp 277 7853 1410
mp 2290 7854 1410
mp 2312 7855 1410
mp 2492 6925 7856
intro 7857
mp 2312 1410 1410
intro 7859
intro 7860
mp 2314 1410 7861
intro 7862
dne 7863
mp 2312 7858 7864
intro 7865
intro 2944
intro 7867
mp 2314 1410 7868
intro 7869
dne 7870
mp 2290 7866 7871
intro 7872
mp 2315 1410 1410
intro 7874
intro 7875
mp 2317 1410 7876
intro 7877
dne 7878
mp 2315 7873 7879
intro 7880
intro 2943
intro 7882
mp 2317 1410 7883
intro 7884
dne 7885
mp 277 7881 7886
intro 7887
mp 2318 1410 1410
intro 7889
intro 7890
mp 2320 1410 7891
intro 7892
dne 7893
mp 2318 7888 7894
intro 7895
intro 2942
intro 7897
mp 2320 1410 7898
intro 7899
dne 7900
mp 275 7896 7901
intro 7902
= 15 49
imp 7904 6
all 7905
imp 7906 6
= 307 264
imp 7908 6
imp 209 7909
imp 7910 6
+ 56 2
= 7912 16
imp 7913 6
all 7914
imp 7915 6
imp 1386 7916
all 7917
imp 209 6949
imp 7919 6
imp 7920 6
imp 2510 7921
imp 7922 6
imp 7923 6
imp 2506 7924
imp 7925 6
imp 7926 6
imp 277 7927
imp 7928 6
imp 7929 6
imp 2498 7930
imp 7931 6
imp 7918 7932
imp 7911 7933
imp 7907 7934
* 36 10
+ 7936 1
= 210 7937
imp 7938 6
imp 209 7939
imp 7940 6
imp 7941 6
all 7942
imp 7943 6
imp 7944 230
all 7945
imp 1904 340
imp 306 7947
imp 304 7948
all 7949
all 7950
all 7951
all 7952
imp 7953 6
imp 209 7954
imp 7955 6
imp 7956 6
imp 302 7957
imp 7958 6
imp 7959 6
imp 1897 7960
imp 7961 6
imp 7962 6
imp 277 7963
imp 7964 6
imp 7965 6
imp 275 7966
imp 7967 6
imp 7946 7968
imp 222 7969
imp 205 7970
all 7971
mp 368 1410 1410
spec 367 49 7973
spec 7972 16 7974
spec 7935 2 7975
mp 205 7976 1410
mp 216 7977 1410
mp 232 7978 1410
mp 2321 7903 7979
intro 7980
mp 232 1410 1410
intro 7982
intro 7983
mp 234 1410 7984
intro 7985
dne 7986
mp 232 7981 7987
intro 7988
mp 216 1410 1410
intro 7990
intro 7991
mp 234 1410 7992
intro 7993
dne 7994
mp 216 7989 7995
intro 7996
mp 235 1410 1410
intro 7998
intro 7999
mp 237 1410 8000
intro 8001
dne 8002
mp 235 7997 8003
intro 8004
mp 205 1410 1410
intro 8006
intro 8007
mp 237 1410 8008
intro 8009
dne 8010
mp 205 8005 8011
intro 8012
mp 238 1410 1410
intro 8014
intro 8015
mp 240 1410 8016
intro 8017
dne 8018
mp 238 8013 8019
intro 8020
intro 2941
intro 8022
mp 240 1410 8023
intro 8024
dne 8025
mp 201 8021 8026
intro 8027
mp 241 1410 1410
intro 8029
intro 8030
mp 243 1410 8031
intro 8032
dne 8033
mp 241 8028 8034
intro 8035
intro 2940
intro 8037
mp 243 1410 8038
intro 8039
dne 8040
mp 196 8036 8041
intro 8042
mp 244 8043 1410
mp 2281 1410 8044
intro 8045
gen 8046
mp 246 1410 8047
intro 8048
dne 8049
mp 1876 1410 8050
intro 8051
gen 8052
mp 249 1416 8053
intro 8054
dne 8055
intro 8056
intro 8057
intro 8058
gen 8059
gen 8060
intro 8061
intro 8062
intro 8063
intro 8064
intro 8065
intro 1410
mp 1274 8066 8067
intro 8068
mp 854 8069 8067
intro 8070
mp 369 8071 8067
intro 8072
mp 256 8073 8067"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((n2 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1))) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((n2 * n2) = ((n0 * (n3 * n3)) + (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n5) → False)) → False) → (((n4 * n4) = ((n0 * (n5 * n5)) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n2 + n5) = n4) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → (((n3 * n3) = ((n0 * (n4 * n4)) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False))) → ((((n1 * 0) = 0) → (((((n2 * 0) = 0) → ((((((((n1 * n1) + (0 * 0)) + ((0 * ((n2 * n2) + (0 * 0))) + (n0 * ((0 * n2) + (n2 * 0))))) + 0) = ((((0 * n1) + (n1 * 0)) + ((n0 * ((n2 * n2) + (0 * 0))) + (0 * ((0 * n2) + (n2 * 0))))) + (Nat.succ 0))) → (((((∀ n3 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n3 * n4) = 0) → (((n5 * n6) = 0) → ((((((n3 * n3) + (n4 * n4)) + ((0 * ((n5 * n5) + (n6 * n6))) + (n0 * ((n6 * n5) + (n5 * n6))))) + 0) = ((((n4 * n3) + (n3 * n4)) + ((n0 * ((n5 * n5) + (n6 * n6))) + (0 * ((n6 * n5) + (n5 * n6))))) + (Nat.succ 0))) → (((∀ n7 : Nat, ((((Nat.succ ((Nat.succ 0) + n4)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, ((((n1 + 0) + n7) = (n3 + n4)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → ((∀ n10 : Nat, ((((n2 + n3) + n10) = (n6 + n7)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n10 * n11) = 0) → (((((((n11 = 0) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n10) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n10) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n10) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n10 = 0) → (((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n11) → False)) → False) → (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) + n22) = (Nat.succ ((Nat.succ n11) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n11) * n21))) + ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16)))) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n22) + n25) = n11) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n25 : Nat, ((n20 = ((n25 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n25 : Nat, ((n20 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n24)) → False)) → False) → False)) → False) → ((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((n23 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → ((((n24 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) → (((((n29 * n30) = 0) → ((((((((n25 * n2) + (n26 * n3)) + ((n0 * ((n27 * n4) + (n28 * n5))) + (n1 * ((n28 * n4) + (n27 * n5))))) + n30) = ((((n26 * n2) + (n25 * n3)) + ((n1 * ((n27 * n4) + (n28 * n5))) + (n0 * ((n28 * n4) + (n27 * n5))))) + n29)) → (((((n31 * n32) = 0) → ((((((n25 * n4) + (n26 * n5)) + ((n27 * n2) + (n28 * n3))) + n32) = ((((n26 * n4) + (n25 * n5)) + ((n28 * n2) + (n27 * n3))) + n31)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n12 = n16) → ((((n13 = n17) → ((((n14 = n19) → ((n15 = n18) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → ((((((n6 = n12) → ((((n7 = n13) → ((((n8 = n14) → ((n9 = n15) → False)) → False) → False)) → False) → False)) → False) → False) → (((n6 = n13) → ((((n7 = n12) → ((((n8 = n15) → ((n9 = n14) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → False)) → False)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((((n14 * n15) = 0) → (((((((n15 = 0) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) + n22) = (Nat.succ ((Nat.succ n14) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n14) * n21))) + ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16)))) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n22) + n25) = n14) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n25 : Nat, ((n20 = ((n25 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n25 : Nat, ((n20 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n24)) → False)) → False) → False)) → False) → ((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((n23 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → ((((n24 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) → (((((n29 * n30) = 0) → ((((((((n25 * n2) + (n26 * n3)) + ((n0 * ((n27 * n4) + (n28 * n5))) + (n1 * ((n28 * n4) + (n27 * n5))))) + n30) = ((((n26 * n2) + (n25 * n3)) + ((n1 * ((n27 * n4) + (n28 * n5))) + (n0 * ((n28 * n4) + (n27 * n5))))) + n29)) → (((((n31 * n32) = 0) → ((((((n25 * n4) + (n26 * n5)) + ((n27 * n2) + (n28 * n3))) + n32) = ((((n26 * n4) + (n25 * n5)) + ((n28 * n2) + (n27 * n3))) + n31)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n14 = 0) → (((∀ n20 : Nat, ((((Nat.succ 0) + n20) = n15) → False)) → False) → (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) + n26) = (Nat.succ ((Nat.succ n15) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20)))) → False)) → False) → False)) → False) → ((∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n26) + n29) = n15) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n29 : Nat, ((n24 = ((n29 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n29 : Nat, ((n24 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + n28)) → False)) → False) → False)) → False) → ((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, (((∀ n35 : Nat, (((∀ n36 : Nat, ((((n27 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) → ((((n28 = ((((((n33 + n34) * (n33 + n34)) + n33) + (((n35 + n36) * (n35 + n36)) + n35)) * ((((n33 + n34) * (n33 + n34)) + n33) + (((n35 + n36) * (n35 + n36)) + n35))) + (((n33 + n34) * (n33 + n34)) + n33))) → (((((n33 * n34) = 0) → ((((((((n29 * n2) + (n30 * n3)) + ((n0 * ((n31 * n4) + (n32 * n5))) + (n1 * ((n32 * n4) + (n31 * n5))))) + n34) = ((((n30 * n2) + (n29 * n3)) + ((n1 * ((n31 * n4) + (n32 * n5))) + (n0 * ((n32 * n4) + (n31 * n5))))) + n33)) → (((((n35 * n36) = 0) → ((((((n29 * n4) + (n30 * n5)) + ((n31 * n2) + (n32 * n3))) + n36) = ((((n30 * n4) + (n29 * n5)) + ((n32 * n2) + (n31 * n3))) + n35)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n16 = n20) → ((((n17 = n21) → ((((n18 = n23) → ((n19 = n22) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → ((((((n10 = n16) → ((((n11 = n17) → ((((n12 = n18) → ((n13 = n19) → False)) → False) → False)) → False) → False)) → False) → False) → (((n10 = n17) → ((((n11 = n16) → ((((n12 = n19) → ((n13 = n18) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n8) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((((n14 * n15) = 0) → (((((((n15 = 0) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) + n22) = (Nat.succ ((Nat.succ n14) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n14) * n21))) + ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16)))) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n22) + n25) = n14) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n25 : Nat, ((n20 = ((n25 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n25 : Nat, ((n20 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n24)) → False)) → False) → False)) → False) → ((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((n23 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → ((((n24 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) → (((((n29 * n30) = 0) → ((((((((n25 * n6) + (n26 * n7)) + ((n0 * ((n27 * n8) + (n28 * n9))) + (n1 * ((n28 * n8) + (n27 * n9))))) + n30) = ((((n26 * n6) + (n25 * n7)) + ((n1 * ((n27 * n8) + (n28 * n9))) + (n0 * ((n28 * n8) + (n27 * n9))))) + n29)) → (((((n31 * n32) = 0) → ((((((n25 * n8) + (n26 * n9)) + ((n27 * n6) + (n28 * n7))) + n32) = ((((n26 * n8) + (n25 * n9)) + ((n28 * n6) + (n27 * n7))) + n31)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n14 = 0) → (((∀ n20 : Nat, ((((Nat.succ 0) + n20) = n15) → False)) → False) → (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) + n26) = (Nat.succ ((Nat.succ n15) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20)))) → False)) → False) → False)) → False) → ((∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n26) + n29) = n15) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n29 : Nat, ((n24 = ((n29 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n29 : Nat, ((n24 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + n28)) → False)) → False) → False)) → False) → ((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, (((∀ n35 : Nat, (((∀ n36 : Nat, ((((n27 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) → ((((n28 = ((((((n33 + n34) * (n33 + n34)) + n33) + (((n35 + n36) * (n35 + n36)) + n35)) * ((((n33 + n34) * (n33 + n34)) + n33) + (((n35 + n36) * (n35 + n36)) + n35))) + (((n33 + n34) * (n33 + n34)) + n33))) → (((((n33 * n34) = 0) → ((((((((n29 * n6) + (n30 * n7)) + ((n0 * ((n31 * n8) + (n32 * n9))) + (n1 * ((n32 * n8) + (n31 * n9))))) + n34) = ((((n30 * n6) + (n29 * n7)) + ((n1 * ((n31 * n8) + (n32 * n9))) + (n0 * ((n32 * n8) + (n31 * n9))))) + n33)) → (((((n35 * n36) = 0) → ((((((n29 * n8) + (n30 * n9)) + ((n31 * n6) + (n32 * n7))) + n36) = ((((n30 * n8) + (n29 * n9)) + ((n32 * n6) + (n31 * n7))) + n35)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n16 = n20) → ((((n17 = n21) → ((((n18 = n23) → ((n19 = n22) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → ((((((n10 = n16) → ((((n11 = n17) → ((((n12 = n18) → ((n13 = n19) → False)) → False) → False)) → False) → False)) → False) → False) → (((n10 = n17) → ((((n11 = n16) → ((((n12 = n19) → ((n13 = n18) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → False)) → False) → (((n2 = n6) → ((((n3 = n7) → ((((n4 = n8) → ((n5 = n9) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((n2 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1))) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1))) → False)) → False) → (((((((n2 * 0) = 0) → (((((n3 * 0) = 0) → ((((((((n2 * n2) + (0 * 0)) + ((0 * ((n3 * n3) + (0 * 0))) + (n0 * ((0 * n3) + (n3 * 0))))) + 0) = ((((0 * n2) + (n2 * 0)) + ((n0 * ((n3 * n3) + (0 * 0))) + (0 * ((0 * n3) + (n3 * 0))))) + (Nat.succ 0))) → (((((∀ n4 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n4 * n5) = 0) → (((n6 * n7) = 0) → ((((((n4 * n4) + (n5 * n5)) + ((0 * ((n6 * n6) + (n7 * n7))) + (n0 * ((n7 * n6) + (n6 * n7))))) + 0) = ((((n5 * n4) + (n4 * n5)) + ((n0 * ((n6 * n6) + (n7 * n7))) + (0 * ((n7 * n6) + (n6 * n7))))) + (Nat.succ 0))) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n8 * n9) = 0) → (((((((n9 = 0) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n16) = (Nat.succ ((Nat.succ n8) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n8) * n15))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n16) + n19) = n8) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n19 : Nat, ((n14 = ((n19 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n19 : Nat, ((n14 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + n18)) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, ((((n17 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) → ((((n18 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → (((((n23 * n24) = 0) → ((((((((n19 * n2) + (n20 * 0)) + ((n0 * ((n21 * n3) + (n22 * 0))) + (0 * ((n22 * n3) + (n21 * 0))))) + n24) = ((((n20 * n2) + (n19 * 0)) + ((0 * ((n21 * n3) + (n22 * 0))) + (n0 * ((n22 * n3) + (n21 * 0))))) + n23)) → (((((n25 * n26) = 0) → ((((((n19 * n3) + (n20 * 0)) + ((n21 * n2) + (n22 * 0))) + n26) = ((((n20 * n3) + (n19 * 0)) + ((n22 * n2) + (n21 * 0))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n8 = 0) → (((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n9) → False)) → False) → (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n9) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n9) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * 0)) + ((n0 * ((n25 * n3) + (n26 * 0))) + (0 * ((n26 * n3) + (n25 * 0))))) + n28) = ((((n24 * n2) + (n23 * 0)) + ((0 * ((n25 * n3) + (n26 * 0))) + (n0 * ((n26 * n3) + (n25 * 0))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n3) + (n24 * 0)) + ((n25 * n2) + (n26 * 0))) + n30) = ((((n24 * n3) + (n23 * 0)) + ((n26 * n2) + (n25 * 0))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 = n14) → ((((n11 = n15) → ((((n12 = n17) → ((n13 = n16) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → ((((((n4 = n10) → ((((n5 = n11) → ((((n6 = n12) → ((n7 = n13) → False)) → False) → False)) → False) → False)) → False) → False) → (((n4 = n11) → ((((n5 = n10) → ((((n6 = n13) → ((n7 = n12) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n4 * n5) = 0) → (((n6 * n7) = 0) → ((((((n4 * n4) + (n5 * n5)) + ((0 * ((n6 * n6) + (n7 * n7))) + (n0 * ((n7 * n6) + (n6 * n7))))) + 0) = ((((n5 * n4) + (n4 * n5)) + ((n0 * ((n6 * n6) + (n7 * n7))) + (0 * ((n7 * n6) + (n6 * n7))))) + (Nat.succ 0))) → (((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ 0) + n5)) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((((n8 * n8) + (n9 * n9)) + ((0 * ((n10 * n10) + (n11 * n11))) + (n0 * ((n11 * n10) + (n10 * n11))))) + 0) = ((((n9 * n8) + (n8 * n9)) + ((n0 * ((n10 * n10) + (n11 * n11))) + (0 * ((n11 * n10) + (n10 * n11))))) + (Nat.succ 0))) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n12 * n13) = 0) → (((((((n13 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n12) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n12) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n12) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n4) + (n24 * n5)) + ((n0 * ((n25 * n6) + (n26 * n7))) + (0 * ((n26 * n6) + (n25 * n7))))) + n28) = ((((n24 * n4) + (n23 * n5)) + ((0 * ((n25 * n6) + (n26 * n7))) + (n0 * ((n26 * n6) + (n25 * n7))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n6) + (n24 * n7)) + ((n25 * n4) + (n26 * n5))) + n30) = ((((n24 * n6) + (n23 * n7)) + ((n26 * n4) + (n25 * n5))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n12 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n13) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n13) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n13) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n13) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n4) + (n28 * n5)) + ((n0 * ((n29 * n6) + (n30 * n7))) + (0 * ((n30 * n6) + (n29 * n7))))) + n32) = ((((n28 * n4) + (n27 * n5)) + ((0 * ((n29 * n6) + (n30 * n7))) + (n0 * ((n30 * n6) + (n29 * n7))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n6) + (n28 * n7)) + ((n29 * n4) + (n30 * n5))) + n34) = ((((n28 * n6) + (n27 * n7)) + ((n30 * n4) + (n29 * n5))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n14 = n18) → ((((n15 = n19) → ((((n16 = n21) → ((n17 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → ((((((n8 = n14) → ((((n9 = n15) → ((((n10 = n16) → ((n11 = n17) → False)) → False) → False)) → False) → False)) → False) → False) → (((n8 = n15) → ((((n9 = n14) → ((((n10 = n17) → ((n11 = n16) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → False)) → False) → (((n2 = n4) → ((((0 = n5) → ((((n3 = n6) → ((0 = n7) → False)) → False) → False)) → False) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → ((∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) + n2)))))))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n1)))))))))) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, ((n2 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1)))) ∧ ((∃ n4 : Nat, ((n3 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1)))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ ((n2 * n2) = ((n0 * (n3 * n3)) + (Nat.succ 0)))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n5)) ∧ ((n4 * n4) = ((n0 * (n5 * n5)) + (Nat.succ 0))))) → (∃ n5 : Nat, ((n2 + n5) = n4))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0)))) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) ∧ ((n3 * n3) = ((n0 * (n4 * n4)) + (Nat.succ 0))))) → (∃ n4 : Nat, ((n1 + n4) = n3)))) → (((n1 * 0) = 0) ∧ (((n2 * 0) = 0) ∧ ((((((n1 * n1) + (0 * 0)) + ((0 * ((n2 * n2) + (0 * 0))) + (n0 * ((0 * n2) + (n2 * 0))))) + 0) = ((((0 * n1) + (n1 * 0)) + ((n0 * ((n2 * n2) + (0 * 0))) + (0 * ((0 * n2) + (n2 * 0))))) + (Nat.succ 0))) ∧ ((∃ n3 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n3) = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n3 * n4) = 0) → (((n5 * n6) = 0) → ((((((n3 * n3) + (n4 * n4)) + ((0 * ((n5 * n5) + (n6 * n6))) + (n0 * ((n6 * n5) + (n5 * n6))))) + 0) = ((((n4 * n3) + (n3 * n4)) + ((n0 * ((n5 * n5) + (n6 * n6))) + (0 * ((n6 * n5) + (n5 * n6))))) + (Nat.succ 0))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ 0) + n4)) + n7) = n3)) → (∃ n7 : Nat, (((n1 + 0) + n7) = (n3 + n4)))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n6 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2)) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) → (∃ n10 : Nat, (((n2 + n3) + n10) = (n6 + n7))))))))))))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2)) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n10 * n11) = 0) ∧ ((((n11 = 0) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n10) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n10) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n10)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)))))))))))))))))))))))))) ∧ ((n10 = 0) → ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n11)) → (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n22 : Nat, (((Nat.succ ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) + n22) = (Nat.succ ((Nat.succ n11) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n11) * n21))) + ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16)))))) ∧ (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n22) + n25) = n11)) → (((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n25 : Nat, (n20 = ((n25 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n25 : Nat, (n20 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n24)))) → (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((n23 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ ((n24 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) ∧ (((n29 * n30) = 0) ∧ ((((((n25 * n2) + (n26 * n3)) + ((n0 * ((n27 * n4) + (n28 * n5))) + (n1 * ((n28 * n4) + (n27 * n5))))) + n30) = ((((n26 * n2) + (n25 * n3)) + ((n1 * ((n27 * n4) + (n28 * n5))) + (n0 * ((n28 * n4) + (n27 * n5))))) + n29)) ∧ (((n31 * n32) = 0) ∧ (((((n25 * n4) + (n26 * n5)) + ((n27 * n2) + (n28 * n3))) + n32) = ((((n26 * n4) + (n25 * n5)) + ((n28 * n2) + (n27 * n3))) + n31))))))))))))))))))))))))) → ((n12 = n16) ∧ ((n13 = n17) ∧ ((n14 = n19) ∧ (n15 = n18)))))))))))) ∧ ((((n6 = n12) ∧ ((n7 = n13) ∧ ((n8 = n14) ∧ (n9 = n15)))) → False) → ((n6 = n13) ∧ ((n7 = n12) ∧ ((n8 = n15) ∧ (n9 = n14))))))))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n14 * n15) = 0) ∧ ((((n15 = 0) → (∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n22 : Nat, (((Nat.succ ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) + n22) = (Nat.succ ((Nat.succ n14) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n14) * n21))) + ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16)))))) ∧ (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n22) + n25) = n14)) → (((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n25 : Nat, (n20 = ((n25 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n25 : Nat, (n20 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n24)))) → (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((n23 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ ((n24 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) ∧ (((n29 * n30) = 0) ∧ ((((((n25 * n2) + (n26 * n3)) + ((n0 * ((n27 * n4) + (n28 * n5))) + (n1 * ((n28 * n4) + (n27 * n5))))) + n30) = ((((n26 * n2) + (n25 * n3)) + ((n1 * ((n27 * n4) + (n28 * n5))) + (n0 * ((n28 * n4) + (n27 * n5))))) + n29)) ∧ (((n31 * n32) = 0) ∧ (((((n25 * n4) + (n26 * n5)) + ((n27 * n2) + (n28 * n3))) + n32) = ((((n26 * n4) + (n25 * n5)) + ((n28 * n2) + (n27 * n3))) + n31)))))))))))))))))))))))))) ∧ ((n14 = 0) → ((∃ n20 : Nat, (((Nat.succ 0) + n20) = n15)) → (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n26 : Nat, (((Nat.succ ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) + n26) = (Nat.succ ((Nat.succ n15) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20)))))) ∧ (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n26) + n29) = n15)) → (((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n29 : Nat, (n24 = ((n29 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n29 : Nat, (n24 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + n28)))) → (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, (∃ n35 : Nat, (∃ n36 : Nat, ((n27 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) ∧ ((n28 = ((((((n33 + n34) * (n33 + n34)) + n33) + (((n35 + n36) * (n35 + n36)) + n35)) * ((((n33 + n34) * (n33 + n34)) + n33) + (((n35 + n36) * (n35 + n36)) + n35))) + (((n33 + n34) * (n33 + n34)) + n33))) ∧ (((n33 * n34) = 0) ∧ ((((((n29 * n2) + (n30 * n3)) + ((n0 * ((n31 * n4) + (n32 * n5))) + (n1 * ((n32 * n4) + (n31 * n5))))) + n34) = ((((n30 * n2) + (n29 * n3)) + ((n1 * ((n31 * n4) + (n32 * n5))) + (n0 * ((n32 * n4) + (n31 * n5))))) + n33)) ∧ (((n35 * n36) = 0) ∧ (((((n29 * n4) + (n30 * n5)) + ((n31 * n2) + (n32 * n3))) + n36) = ((((n30 * n4) + (n29 * n5)) + ((n32 * n2) + (n31 * n3))) + n35))))))))))))))))))))))))) → ((n16 = n20) ∧ ((n17 = n21) ∧ ((n18 = n23) ∧ (n19 = n22)))))))))))) ∧ ((((n10 = n16) ∧ ((n11 = n17) ∧ ((n12 = n18) ∧ (n13 = n19)))) → False) → ((n10 = n17) ∧ ((n11 = n16) ∧ ((n12 = n19) ∧ (n13 = n18)))))))))))))))))))))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) ∧ ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n8)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n14 * n15) = 0) ∧ ((((n15 = 0) → (∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n22 : Nat, (((Nat.succ ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) + n22) = (Nat.succ ((Nat.succ n14) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n14) * n21))) + ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16)))))) ∧ (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n22) + n25) = n14)) → (((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n25 : Nat, (n20 = ((n25 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n25 : Nat, (n20 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n24)))) → (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((n23 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ ((n24 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) ∧ (((n29 * n30) = 0) ∧ ((((((n25 * n6) + (n26 * n7)) + ((n0 * ((n27 * n8) + (n28 * n9))) + (n1 * ((n28 * n8) + (n27 * n9))))) + n30) = ((((n26 * n6) + (n25 * n7)) + ((n1 * ((n27 * n8) + (n28 * n9))) + (n0 * ((n28 * n8) + (n27 * n9))))) + n29)) ∧ (((n31 * n32) = 0) ∧ (((((n25 * n8) + (n26 * n9)) + ((n27 * n6) + (n28 * n7))) + n32) = ((((n26 * n8) + (n25 * n9)) + ((n28 * n6) + (n27 * n7))) + n31)))))))))))))))))))))))))) ∧ ((n14 = 0) → ((∃ n20 : Nat, (((Nat.succ 0) + n20) = n15)) → (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n26 : Nat, (((Nat.succ ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) + n26) = (Nat.succ ((Nat.succ n15) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20)))))) ∧ (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n26) + n29) = n15)) → (((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n29 : Nat, (n24 = ((n29 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n29 : Nat, (n24 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + n28)))) → (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, (∃ n35 : Nat, (∃ n36 : Nat, ((n27 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) ∧ ((n28 = ((((((n33 + n34) * (n33 + n34)) + n33) + (((n35 + n36) * (n35 + n36)) + n35)) * ((((n33 + n34) * (n33 + n34)) + n33) + (((n35 + n36) * (n35 + n36)) + n35))) + (((n33 + n34) * (n33 + n34)) + n33))) ∧ (((n33 * n34) = 0) ∧ ((((((n29 * n6) + (n30 * n7)) + ((n0 * ((n31 * n8) + (n32 * n9))) + (n1 * ((n32 * n8) + (n31 * n9))))) + n34) = ((((n30 * n6) + (n29 * n7)) + ((n1 * ((n31 * n8) + (n32 * n9))) + (n0 * ((n32 * n8) + (n31 * n9))))) + n33)) ∧ (((n35 * n36) = 0) ∧ (((((n29 * n8) + (n30 * n9)) + ((n31 * n6) + (n32 * n7))) + n36) = ((((n30 * n8) + (n29 * n9)) + ((n32 * n6) + (n31 * n7))) + n35))))))))))))))))))))))))) → ((n16 = n20) ∧ ((n17 = n21) ∧ ((n18 = n23) ∧ (n19 = n22)))))))))))) ∧ ((((n10 = n16) ∧ ((n11 = n17) ∧ ((n12 = n18) ∧ (n13 = n19)))) → False) → ((n10 = n17) ∧ ((n11 = n16) ∧ ((n12 = n19) ∧ (n13 = n18)))))))))))))))))))))) → ((n2 = n6) ∧ ((n3 = n7) ∧ ((n4 = n8) ∧ (n5 = n9))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → ((∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) + n2)))))))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n1)))))))))) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, ((n2 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1)))) ∧ ((∃ n4 : Nat, ((n3 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1)))) ∧ ((((n2 * 0) = 0) ∧ (((n3 * 0) = 0) ∧ ((((((n2 * n2) + (0 * 0)) + ((0 * ((n3 * n3) + (0 * 0))) + (n0 * ((0 * n3) + (n3 * 0))))) + 0) = ((((0 * n2) + (n2 * 0)) + ((n0 * ((n3 * n3) + (0 * 0))) + (0 * ((0 * n3) + (n3 * 0))))) + (Nat.succ 0))) ∧ ((∃ n4 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n4) = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n4 * n5) = 0) → (((n6 * n7) = 0) → ((((((n4 * n4) + (n5 * n5)) + ((0 * ((n6 * n6) + (n7 * n7))) + (n0 * ((n7 * n6) + (n6 * n7))))) + 0) = ((((n5 * n4) + (n4 * n5)) + ((n0 * ((n6 * n6) + (n7 * n7))) + (0 * ((n7 * n6) + (n6 * n7))))) + (Nat.succ 0))) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n8 * n9) = 0) ∧ ((((n9 = 0) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n16 : Nat, (((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n16) = (Nat.succ ((Nat.succ n8) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n8) * n15))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))))) ∧ (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n16) + n19) = n8)) → (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n19 : Nat, (n14 = ((n19 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n19 : Nat, (n14 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + n18)))) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, ((n17 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) ∧ ((n18 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ (((n23 * n24) = 0) ∧ ((((((n19 * n2) + (n20 * 0)) + ((n0 * ((n21 * n3) + (n22 * 0))) + (0 * ((n22 * n3) + (n21 * 0))))) + n24) = ((((n20 * n2) + (n19 * 0)) + ((0 * ((n21 * n3) + (n22 * 0))) + (n0 * ((n22 * n3) + (n21 * 0))))) + n23)) ∧ (((n25 * n26) = 0) ∧ (((((n19 * n3) + (n20 * 0)) + ((n21 * n2) + (n22 * 0))) + n26) = ((((n20 * n3) + (n19 * 0)) + ((n22 * n2) + (n21 * 0))) + n25)))))))))))))))))))))))))) ∧ ((n8 = 0) → ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n9)) → (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n9) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n9)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * 0)) + ((n0 * ((n25 * n3) + (n26 * 0))) + (0 * ((n26 * n3) + (n25 * 0))))) + n28) = ((((n24 * n2) + (n23 * 0)) + ((0 * ((n25 * n3) + (n26 * 0))) + (n0 * ((n26 * n3) + (n25 * 0))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n3) + (n24 * 0)) + ((n25 * n2) + (n26 * 0))) + n30) = ((((n24 * n3) + (n23 * 0)) + ((n26 * n2) + (n25 * 0))) + n29))))))))))))))))))))))))) → ((n10 = n14) ∧ ((n11 = n15) ∧ ((n12 = n17) ∧ (n13 = n16)))))))))))) ∧ ((((n4 = n10) ∧ ((n5 = n11) ∧ ((n6 = n12) ∧ (n7 = n13)))) → False) → ((n4 = n11) ∧ ((n5 = n10) ∧ ((n6 = n13) ∧ (n7 = n12))))))))))))))))))))))))) ∧ (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n4 * n5) = 0) → (((n6 * n7) = 0) → ((((((n4 * n4) + (n5 * n5)) + ((0 * ((n6 * n6) + (n7 * n7))) + (n0 * ((n7 * n6) + (n6 * n7))))) + 0) = ((((n5 * n4) + (n4 * n5)) + ((n0 * ((n6 * n6) + (n7 * n7))) + (0 * ((n7 * n6) + (n6 * n7))))) + (Nat.succ 0))) → (((∃ n8 : Nat, (((Nat.succ ((Nat.succ 0) + n5)) + n8) = n4)) ∧ ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n6)) ∧ (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((((n8 * n8) + (n9 * n9)) + ((0 * ((n10 * n10) + (n11 * n11))) + (n0 * ((n11 * n10) + (n10 * n11))))) + 0) = ((((n9 * n8) + (n8 * n9)) + ((n0 * ((n10 * n10) + (n11 * n11))) + (0 * ((n11 * n10) + (n10 * n11))))) + (Nat.succ 0))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n12 * n13) = 0) ∧ ((((n13 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n12) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n12) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n12)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n4) + (n24 * n5)) + ((n0 * ((n25 * n6) + (n26 * n7))) + (0 * ((n26 * n6) + (n25 * n7))))) + n28) = ((((n24 * n4) + (n23 * n5)) + ((0 * ((n25 * n6) + (n26 * n7))) + (n0 * ((n26 * n6) + (n25 * n7))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n6) + (n24 * n7)) + ((n25 * n4) + (n26 * n5))) + n30) = ((((n24 * n6) + (n23 * n7)) + ((n26 * n4) + (n25 * n5))) + n29)))))))))))))))))))))))))) ∧ ((n12 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n13)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n13) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n13) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n13)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n4) + (n28 * n5)) + ((n0 * ((n29 * n6) + (n30 * n7))) + (0 * ((n30 * n6) + (n29 * n7))))) + n32) = ((((n28 * n4) + (n27 * n5)) + ((0 * ((n29 * n6) + (n30 * n7))) + (n0 * ((n30 * n6) + (n29 * n7))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n6) + (n28 * n7)) + ((n29 * n4) + (n30 * n5))) + n34) = ((((n28 * n6) + (n27 * n7)) + ((n30 * n4) + (n29 * n5))) + n33))))))))))))))))))))))))) → ((n14 = n18) ∧ ((n15 = n19) ∧ ((n16 = n21) ∧ (n17 = n20)))))))))))) ∧ ((((n8 = n14) ∧ ((n9 = n15) ∧ ((n10 = n16) ∧ (n11 = n17)))) → False) → ((n8 = n15) ∧ ((n9 = n14) ∧ ((n10 = n17) ∧ (n11 = n16)))))))))))))))))))))) → ((n2 = n4) ∧ ((0 = n5) ∧ ((n3 = n6) ∧ (0 = n7)))))))))))))))))))))))))) :=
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
