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
  peanis_table% "v n11
v n10
* 0 1
z
= 2 3
v n9
v n8
* 5 6
= 7 3
v n7
v n6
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
+ 32 5
s 35
v n0
+ 36 37
= 38 1
bot
imp 39 40
all 41
imp 42 40
s 9
+ 44 37
= 45 6
imp 46 40
all 47
imp 48 40
v n5
v n4
* 50 51
= 52 3
= 51 3
+ 32 3
* 55 55
+ 56 32
+ 3 3
* 58 58
+ 59 3
+ 57 60
* 61 61
+ 62 57
s 63
+ 64 37
v n1
* 32 66
s 67
= 65 68
imp 69 40
all 70
imp 71 40
v n2
* 37 68
+ 74 63
= 73 75
imp 76 40
all 77
imp 78 40
imp 79 40
imp 72 80
imp 81 40
+ 10 50
* 83 83
+ 84 10
v n3
+ 51 86
* 87 87
+ 88 51
+ 85 89
* 90 90
+ 91 85
s 92
+ 93 37
s 6
* 95 66
s 96
= 94 97
imp 98 40
all 99
imp 100 40
* 37 97
+ 102 92
= 73 103
imp 104 40
all 105
imp 106 40
imp 107 40
imp 101 108
imp 109 40
s 86
+ 111 37
= 112 0
imp 113 40
all 114
imp 115 40
s 73
+ 117 37
* 111 51
s 119
= 118 120
imp 121 40
all 122
imp 123 40
* 37 120
+ 125 73
= 50 126
imp 127 40
all 128
imp 129 40
imp 130 40
imp 124 131
imp 132 40
s 66
+ 134 37
s 111
* 136 51
s 137
= 135 138
imp 139 40
all 140
imp 141 40
* 37 138
+ 143 66
= 50 144
imp 145 40
all 146
imp 147 40
imp 148 40
imp 142 149
imp 150 40
+ 9 10
* 152 152
+ 153 9
+ 50 51
* 155 155
+ 156 50
+ 154 157
* 158 158
+ 159 154
= 5 160
+ 86 73
* 162 162
+ 163 86
+ 66 37
* 165 165
+ 166 66
+ 164 167
* 168 168
+ 169 164
= 6 170
* 86 73
= 172 3
v n22
* 9 174
v n21
* 10 176
+ 175 177
v n24
v n20
* 50 180
v n19
* 51 182
+ 181 183
* 179 184
v n23
* 51 180
* 50 182
+ 187 188
* 186 189
+ 185 190
+ 178 191
+ 192 73
* 10 174
* 9 176
+ 194 195
* 186 184
* 179 189
+ 197 198
+ 196 199
+ 200 86
= 193 201
* 66 37
= 203 3
* 9 180
* 10 182
+ 205 206
* 50 174
* 51 176
+ 208 209
+ 207 210
+ 211 37
* 10 180
* 9 182
+ 213 214
* 51 174
* 50 176
+ 216 217
+ 215 218
+ 219 66
= 212 220
imp 221 40
imp 204 222
imp 223 40
imp 224 40
imp 202 225
imp 226 40
imp 227 40
imp 173 228
imp 229 40
imp 230 40
imp 171 231
imp 232 40
imp 233 40
imp 161 234
imp 235 40
imp 236 40
all 237
imp 238 40
imp 239 40
all 240
imp 241 40
imp 242 40
all 243
imp 244 40
imp 245 40
all 246
imp 247 40
imp 248 40
all 249
imp 250 40
imp 251 40
all 252
imp 253 40
imp 254 40
all 255
imp 256 40
imp 257 40
all 258
imp 259 40
imp 151 260
imp 133 261
imp 116 262
all 263
all 264
all 265
imp 266 40
imp 110 267
imp 268 40
imp 269 40
imp 82 270
imp 271 40
imp 272 40
all 273
imp 274 40
imp 275 40
all 276
imp 277 40
imp 54 278
= 50 3
+ 32 37
= 281 50
imp 282 40
all 283
imp 284 40
s 0
* 286 66
s 287
= 94 288
imp 289 40
all 290
imp 291 40
* 37 288
+ 293 92
= 73 294
imp 295 40
all 296
imp 297 40
imp 298 40
imp 292 299
imp 300 40
v n14
= 112 302
imp 303 40
all 304
imp 305 40
v n26
* 9 307
v n25
* 10 309
+ 308 310
v n28
* 50 179
* 51 186
+ 313 314
* 312 315
v n27
* 51 179
* 50 186
+ 318 319
* 317 320
+ 316 321
+ 311 322
+ 323 73
* 10 307
* 9 309
+ 325 326
* 317 315
* 312 320
+ 328 329
+ 327 330
+ 331 86
= 324 332
* 9 179
* 10 186
+ 334 335
* 50 307
* 51 309
+ 337 338
+ 336 339
+ 340 37
* 10 179
* 9 186
+ 342 343
* 51 307
* 50 309
+ 345 346
+ 344 347
+ 348 66
= 341 349
imp 350 40
imp 204 351
imp 352 40
imp 353 40
imp 333 354
imp 355 40
imp 356 40
imp 173 357
imp 358 40
imp 359 40
imp 171 360
imp 361 40
imp 362 40
imp 161 363
imp 364 40
imp 365 40
all 366
imp 367 40
imp 368 40
all 369
imp 370 40
imp 371 40
all 372
imp 373 40
imp 374 40
all 375
imp 376 40
imp 377 40
all 378
imp 379 40
imp 380 40
all 381
imp 382 40
imp 383 40
all 384
imp 385 40
imp 386 40
all 387
imp 388 40
imp 151 389
imp 133 390
imp 306 391
all 392
all 393
all 394
imp 395 40
imp 301 396
imp 397 40
imp 398 40
imp 82 399
imp 400 40
imp 401 40
all 402
imp 403 40
imp 404 40
all 405
imp 406 40
= 9 86
= 10 73
= 50 37
= 51 66
imp 411 40
imp 410 412
imp 413 40
imp 414 40
imp 409 415
imp 416 40
imp 417 40
imp 408 418
imp 419 40
imp 407 420
all 421
all 422
all 423
all 424
imp 285 425
imp 280 426
imp 427 40
imp 279 428
imp 429 40
+ 32 86
s 431
+ 432 37
= 433 51
imp 434 40
all 435
imp 436 40
+ 1 5
+ 438 37
= 439 87
imp 440 40
all 441
imp 442 40
imp 437 443
imp 430 444
imp 53 445
imp 49 446
imp 43 447
imp 34 448
imp 12 449
imp 8 450
imp 4 451
all 452
all 453
all 454
all 455
all 456
all 457
all 458
all 459
all 460
all 461
all 462
all 463
s 5
+ 465 37
= 466 1
imp 467 40
all 468
imp 469 40
= 112 51
imp 471 40
all 472
imp 473 40
imp 470 474
imp 430 475
imp 53 476
imp 34 477
imp 12 478
imp 8 479
imp 4 480
all 481
all 482
all 483
all 484
all 485
all 486
all 487
all 488
all 489
all 490
all 491
all 492
* 50 50
* 51 51
+ 494 495
* 6 496
* 51 50
+ 498 52
* 5 499
+ 497 500
+ 18 501
+ 502 3
* 5 496
* 6 499
+ 504 505
+ 21 506
+ 507 32
= 503 508
+ 32 9
s 510
+ 511 37
= 512 6
imp 513 40
all 514
imp 515 40
s 50
+ 517 37
= 518 10
imp 519 40
all 520
imp 521 40
* 86 86
* 73 73
+ 523 524
v n12
* 66 66
* 37 37
+ 527 528
* 526 529
v n13
* 37 66
+ 532 203
* 531 533
+ 530 534
+ 525 535
+ 536 3
* 73 86
+ 538 172
* 531 529
* 526 533
+ 540 541
+ 539 542
+ 543 32
= 537 544
v n30
* 9 546
v n29
* 10 548
+ 547 549
v n32
* 50 312
* 51 317
+ 552 553
* 551 554
v n31
* 51 312
* 50 317
+ 557 558
* 556 559
+ 555 560
+ 550 561
+ 562 73
* 10 546
* 9 548
+ 564 565
* 556 554
* 551 559
+ 567 568
+ 566 569
+ 570 86
= 563 571
* 9 312
* 10 317
+ 573 574
* 50 546
* 51 548
+ 576 577
+ 575 578
+ 579 37
* 10 312
* 9 317
+ 581 582
* 51 546
* 50 548
+ 584 585
+ 583 586
+ 587 66
= 580 588
imp 589 40
imp 204 590
imp 591 40
imp 592 40
imp 572 593
imp 594 40
imp 595 40
imp 173 596
imp 597 40
imp 598 40
imp 171 599
imp 600 40
imp 601 40
imp 161 602
imp 603 40
imp 604 40
all 605
imp 606 40
imp 607 40
all 608
imp 609 40
imp 610 40
all 611
imp 612 40
imp 613 40
all 614
imp 615 40
imp 616 40
all 617
imp 618 40
imp 619 40
all 620
imp 621 40
imp 622 40
all 623
imp 624 40
imp 625 40
all 626
imp 627 40
imp 151 628
imp 133 629
imp 116 630
all 631
all 632
all 633
imp 634 40
imp 110 635
imp 636 40
imp 637 40
imp 82 638
imp 639 40
imp 640 40
all 641
imp 642 40
imp 643 40
all 644
imp 645 40
imp 54 646
v n34
* 9 648
v n33
* 10 650
+ 649 651
v n36
* 50 551
* 51 556
+ 654 655
* 653 656
v n35
* 51 551
* 50 556
+ 659 660
* 658 661
+ 657 662
+ 652 663
+ 664 73
* 10 648
* 9 650
+ 666 667
* 658 656
* 653 661
+ 669 670
+ 668 671
+ 672 86
= 665 673
* 9 551
* 10 556
+ 675 676
* 50 648
* 51 650
+ 678 679
+ 677 680
+ 681 37
* 10 551
* 9 556
+ 683 684
* 51 648
* 50 650
+ 686 687
+ 685 688
+ 689 66
= 682 690
imp 691 40
imp 204 692
imp 693 40
imp 694 40
imp 674 695
imp 696 40
imp 697 40
imp 173 698
imp 699 40
imp 700 40
imp 171 701
imp 702 40
imp 703 40
imp 161 704
imp 705 40
imp 706 40
all 707
imp 708 40
imp 709 40
all 710
imp 711 40
imp 712 40
all 713
imp 714 40
imp 715 40
all 716
imp 717 40
imp 718 40
all 719
imp 720 40
imp 721 40
all 722
imp 723 40
imp 724 40
all 725
imp 726 40
imp 727 40
all 728
imp 729 40
imp 151 730
imp 133 731
imp 306 732
all 733
all 734
all 735
imp 736 40
imp 301 737
imp 738 40
imp 739 40
imp 82 740
imp 741 40
imp 742 40
all 743
imp 744 40
imp 745 40
all 746
imp 747 40
imp 748 420
all 749
all 750
all 751
all 752
imp 285 753
imp 280 754
imp 755 40
imp 647 756
imp 757 40
= 5 86
= 6 73
= 9 66
= 10 37
imp 762 40
imp 761 763
imp 764 40
imp 765 40
imp 760 766
imp 767 40
imp 768 40
imp 759 769
imp 770 40
imp 771 40
= 5 73
= 6 86
= 9 37
= 10 66
imp 776 40
imp 775 777
imp 778 40
imp 779 40
imp 774 780
imp 781 40
imp 782 40
imp 773 783
imp 784 40
imp 772 785
imp 786 40
imp 758 787
imp 788 40
imp 789 40
imp 53 790
imp 791 40
imp 792 40
all 793
imp 794 40
imp 795 40
all 796
imp 797 40
imp 798 40
all 799
imp 800 40
imp 801 40
all 802
imp 803 40
imp 804 40
all 805
imp 806 40
imp 807 40
all 808
imp 809 40
imp 545 810
imp 204 811
imp 173 812
all 813
all 814
all 815
all 816
* 6 529
* 5 533
+ 818 819
+ 525 820
+ 821 3
* 5 529
* 6 533
+ 823 824
+ 539 825
+ 826 32
= 822 827
+ 6 9
+ 829 37
= 830 87
imp 831 40
all 832
imp 833 40
imp 437 834
imp 828 835
imp 204 836
imp 173 837
imp 817 838
imp 522 839
imp 516 840
imp 509 841
imp 53 842
imp 12 843
imp 8 844
all 845
all 846
all 847
all 848
all 849
all 850
all 851
all 852
all 853
all 854
imp 493 855
imp 464 856"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 8 6
bot
imp 43 44
all 45
imp 46 44
all 47
= 5 1
= 25 5
imp 50 44
all 51
imp 52 44
imp 49 53
all 54
all 55
v n3
+ 57 1
= 58 17
imp 59 44
all 60
imp 61 44
= 58 5
imp 63 44
all 64
imp 65 44
imp 53 66
imp 62 67
all 68
all 69
all 70
s 17
+ 72 1
= 73 6
imp 74 44
all 75
imp 76 44
imp 53 77
all 78
all 79
= 7 5
imp 81 44
all 82
imp 83 44
imp 84 44
all 85
s 0
+ 87 5
s 88
+ 89 1
= 90 17
imp 91 44
all 92
imp 93 44
= 7 17
imp 95 44
all 96
imp 97 44
imp 94 98
all 99
all 100
v n11
v n10
* 102 103
= 104 0
v n9
v n8
* 106 107
= 108 0
v n7
v n6
* 110 111
= 112 0
* 106 106
* 107 107
+ 114 115
* 110 110
* 111 111
+ 117 118
* 103 119
* 111 110
+ 121 112
* 102 122
+ 120 123
+ 116 124
+ 125 0
* 107 106
+ 127 108
* 102 119
* 103 122
+ 129 130
+ 128 131
+ 132 87
= 126 133
v n5
v n4
* 135 136
= 137 0
= 136 0
+ 87 0
* 140 140
+ 141 87
+ 0 0
* 143 143
+ 144 0
+ 142 145
* 146 146
+ 147 142
s 148
+ 149 1
* 87 5
s 151
= 150 152
imp 153 44
all 154
imp 155 44
* 1 152
+ 157 148
= 17 158
imp 159 44
all 160
imp 161 44
imp 162 44
imp 156 163
imp 164 44
+ 111 135
* 166 166
+ 167 111
+ 136 57
* 169 169
+ 170 136
+ 168 171
* 172 172
+ 173 168
s 174
+ 175 1
s 107
* 177 5
s 178
= 176 179
imp 180 44
all 181
imp 182 44
* 1 179
+ 184 174
= 17 185
imp 186 44
all 187
imp 188 44
imp 189 44
imp 183 190
imp 191 44
s 57
+ 193 1
= 194 102
imp 195 44
all 196
imp 197 44
* 193 136
s 199
= 73 200
imp 201 44
all 202
imp 203 44
* 1 200
+ 205 17
= 135 206
imp 207 44
all 208
imp 209 44
imp 210 44
imp 204 211
imp 212 44
s 193
* 214 136
s 215
= 7 216
imp 217 44
all 218
imp 219 44
* 1 216
+ 221 5
= 135 222
imp 223 44
all 224
imp 225 44
imp 226 44
imp 220 227
imp 228 44
+ 110 111
* 230 230
+ 231 110
+ 135 136
* 233 233
+ 234 135
+ 232 235
* 236 236
+ 237 232
= 106 238
+ 57 17
* 240 240
+ 241 57
* 8 8
+ 243 5
+ 242 244
* 245 245
+ 246 242
= 107 247
* 57 17
= 249 0
v n22
* 110 251
v n21
* 111 253
+ 252 254
v n24
v n20
* 135 257
v n19
* 136 259
+ 258 260
* 256 261
v n23
* 136 257
* 135 259
+ 264 265
* 263 266
+ 262 267
+ 255 268
+ 269 17
* 111 251
* 110 253
+ 271 272
* 263 261
* 256 266
+ 274 275
+ 273 276
+ 277 57
= 270 278
* 5 1
= 280 0
* 110 257
* 111 259
+ 282 283
* 135 251
* 136 253
+ 285 286
+ 284 287
+ 288 1
* 111 257
* 110 259
+ 290 291
* 136 251
* 135 253
+ 293 294
+ 292 295
+ 296 5
= 289 297
imp 298 44
imp 281 299
imp 300 44
imp 301 44
imp 279 302
imp 303 44
imp 304 44
imp 250 305
imp 306 44
imp 307 44
imp 248 308
imp 309 44
imp 310 44
imp 239 311
imp 312 44
imp 313 44
all 314
imp 315 44
imp 316 44
all 317
imp 318 44
imp 319 44
all 320
imp 321 44
imp 322 44
all 323
imp 324 44
imp 325 44
all 326
imp 327 44
imp 328 44
all 329
imp 330 44
imp 331 44
all 332
imp 333 44
imp 334 44
all 335
imp 336 44
imp 229 337
imp 213 338
imp 198 339
all 340
all 341
all 342
imp 343 44
imp 192 344
imp 345 44
imp 346 44
imp 165 347
imp 348 44
imp 349 44
all 350
imp 351 44
imp 352 44
all 353
imp 354 44
imp 139 355
= 135 0
+ 87 1
= 358 135
imp 359 44
all 360
imp 361 44
s 102
* 363 5
s 364
= 176 365
imp 366 44
all 367
imp 368 44
* 1 365
+ 370 174
= 17 371
imp 372 44
all 373
imp 374 44
imp 375 44
imp 369 376
imp 377 44
v n14
= 194 379
imp 380 44
all 381
imp 382 44
v n26
* 110 384
v n25
* 111 386
+ 385 387
v n28
* 135 256
* 136 263
+ 390 391
* 389 392
v n27
* 136 256
* 135 263
+ 395 396
* 394 397
+ 393 398
+ 388 399
+ 400 17
* 111 384
* 110 386
+ 402 403
* 394 392
* 389 397
+ 405 406
+ 404 407
+ 408 57
= 401 409
* 110 256
* 111 263
+ 411 412
* 135 384
* 136 386
+ 414 415
+ 413 416
+ 417 1
* 111 256
* 110 263
+ 419 420
* 136 384
* 135 386
+ 422 423
+ 421 424
+ 425 5
= 418 426
imp 427 44
imp 281 428
imp 429 44
imp 430 44
imp 410 431
imp 432 44
imp 433 44
imp 250 434
imp 435 44
imp 436 44
imp 248 437
imp 438 44
imp 439 44
imp 239 440
imp 441 44
imp 442 44
all 443
imp 444 44
imp 445 44
all 446
imp 447 44
imp 448 44
all 449
imp 450 44
imp 451 44
all 452
imp 453 44
imp 454 44
all 455
imp 456 44
imp 457 44
all 458
imp 459 44
imp 460 44
all 461
imp 462 44
imp 463 44
all 464
imp 465 44
imp 229 466
imp 213 467
imp 383 468
all 469
all 470
all 471
imp 472 44
imp 378 473
imp 474 44
imp 475 44
imp 165 476
imp 477 44
imp 478 44
all 479
imp 480 44
imp 481 44
all 482
imp 483 44
= 110 57
= 111 17
= 135 1
= 136 5
imp 488 44
imp 487 489
imp 490 44
imp 491 44
imp 486 492
imp 493 44
imp 494 44
imp 485 495
imp 496 44
imp 484 497
all 498
all 499
all 500
all 501
imp 362 502
imp 357 503
imp 504 44
imp 356 505
imp 506 44
s 106
+ 508 1
= 509 103
imp 510 44
all 511
imp 512 44
= 194 136
imp 514 44
all 515
imp 516 44
imp 513 517
imp 507 518
imp 138 519
imp 134 520
imp 113 521
imp 109 522
imp 105 523
all 524
all 525
all 526
all 527
all 528
all 529
all 530
all 531
all 532
all 533
all 534
all 535
imp 536 536
+ 87 106
s 538
+ 539 1
= 540 103
imp 541 44
all 542
imp 543 44
s 110
+ 545 1
= 546 107
imp 547 44
all 548
imp 549 44
+ 87 57
s 551
+ 552 1
= 553 136
imp 554 44
all 555
imp 556 44
+ 103 106
+ 558 1
= 559 169
imp 560 44
all 561
imp 562 44
imp 557 563
imp 507 564
imp 138 565
imp 550 566
imp 544 567
imp 134 568
imp 113 569
imp 109 570
imp 105 571
all 572
all 573
all 574
all 575
all 576
all 577
all 578
all 579
all 580
all 581
all 582
all 583
imp 584 584
imp 198 468
all 586
all 587
all 588
imp 589 44
imp 192 590
imp 591 44
imp 592 44
imp 165 593
imp 594 44
imp 595 44
all 596
imp 597 44
imp 598 44
all 599
imp 600 44
imp 139 601
v n30
* 110 603
v n29
* 111 605
+ 604 606
v n32
* 135 389
* 136 394
+ 609 610
* 608 611
v n31
* 136 389
* 135 394
+ 614 615
* 613 616
+ 612 617
+ 607 618
+ 619 17
* 111 603
* 110 605
+ 621 622
* 613 611
* 608 616
+ 624 625
+ 623 626
+ 627 57
= 620 628
* 110 389
* 111 394
+ 630 631
* 135 603
* 136 605
+ 633 634
+ 632 635
+ 636 1
* 111 389
* 110 394
+ 638 639
* 136 603
* 135 605
+ 641 642
+ 640 643
+ 644 5
= 637 645
imp 646 44
imp 281 647
imp 648 44
imp 649 44
imp 629 650
imp 651 44
imp 652 44
imp 250 653
imp 654 44
imp 655 44
imp 248 656
imp 657 44
imp 658 44
imp 239 659
imp 660 44
imp 661 44
all 662
imp 663 44
imp 664 44
all 665
imp 666 44
imp 667 44
all 668
imp 669 44
imp 670 44
all 671
imp 672 44
imp 673 44
all 674
imp 675 44
imp 676 44
all 677
imp 678 44
imp 679 44
all 680
imp 681 44
imp 682 44
all 683
imp 684 44
imp 229 685
imp 213 686
imp 383 687
all 688
all 689
all 690
imp 691 44
imp 378 692
imp 693 44
imp 694 44
imp 165 695
imp 696 44
imp 697 44
all 698
imp 699 44
imp 700 44
all 701
imp 702 44
imp 703 497
all 704
all 705
all 706
all 707
imp 362 708
imp 357 709
imp 710 44
imp 602 711
imp 712 44
= 106 57
= 107 17
= 110 5
= 111 1
imp 717 44
imp 716 718
imp 719 44
imp 720 44
imp 715 721
imp 722 44
imp 723 44
imp 714 724
imp 725 44
imp 726 44
= 106 17
= 107 57
= 110 1
= 111 5
imp 731 44
imp 730 732
imp 733 44
imp 734 44
imp 729 735
imp 736 44
imp 737 44
imp 728 738
imp 739 44
imp 727 740
imp 741 44
imp 713 742
imp 743 44
imp 744 44
imp 138 745
imp 746 44
imp 747 44
all 748
imp 749 44
imp 750 44
all 751
imp 752 44
imp 753 44
all 754
imp 755 44
imp 756 44
all 757
imp 758 44
imp 759 44
all 760
imp 761 44
imp 762 44
all 763
* 57 57
* 17 17
+ 765 766
* 5 5
* 1 1
+ 768 769
* 107 770
* 1 5
+ 772 280
* 106 773
+ 771 774
+ 767 775
+ 776 0
* 17 57
+ 778 249
* 106 770
* 107 773
+ 780 781
+ 779 782
+ 783 87
= 777 784
* 136 57
= 786 0
* 17 1
= 788 0
* 136 136
+ 790 765
+ 766 769
* 106 792
* 1 17
+ 794 788
* 103 795
+ 793 796
+ 791 797
+ 798 0
* 57 136
+ 800 786
* 103 792
* 106 795
+ 802 803
+ 801 804
+ 805 87
= 799 806
+ 639 402
+ 423 395
* 605 809
+ 415 390
* 389 811
+ 810 812
+ 808 813
+ 814 17
+ 631 385
* 389 809
* 605 811
+ 817 818
+ 816 819
+ 820 57
= 815 821
+ 403 419
+ 615 422
+ 823 824
+ 825 1
+ 387 411
+ 610 414
+ 827 828
+ 829 5
= 826 830
imp 831 44
imp 281 832
imp 833 44
imp 834 44
imp 822 835
imp 836 44
imp 837 44
imp 250 838
imp 839 44
imp 840 44
imp 248 841
imp 842 44
imp 843 44
imp 239 844
imp 845 44
imp 846 44
all 847
imp 848 44
imp 849 44
all 850
imp 851 44
imp 852 44
all 853
imp 854 44
imp 855 44
all 856
imp 857 44
imp 858 44
all 859
imp 860 44
imp 861 44
all 862
imp 863 44
imp 864 44
all 865
imp 866 44
imp 867 44
all 868
imp 869 44
imp 229 870
imp 213 871
imp 198 872
all 873
all 874
all 875
imp 876 44
imp 192 877
imp 878 44
imp 879 44
imp 165 880
imp 881 44
imp 882 44
all 883
imp 884 44
imp 885 44
all 886
imp 887 44
imp 139 888
* 110 613
+ 890 621
v n33
+ 642 614
* 892 893
+ 634 609
* 608 895
+ 894 896
+ 891 897
+ 898 17
* 111 613
+ 900 604
* 608 893
* 892 895
+ 902 903
+ 901 904
+ 905 57
= 899 906
+ 622 638
* 135 613
+ 909 641
+ 908 910
+ 911 1
+ 606 630
* 136 613
+ 914 633
+ 913 915
+ 916 5
= 912 917
imp 918 44
imp 281 919
imp 920 44
imp 921 44
imp 907 922
imp 923 44
imp 924 44
imp 250 925
imp 926 44
imp 927 44
imp 248 928
imp 929 44
imp 930 44
imp 239 931
imp 932 44
imp 933 44
all 934
imp 935 44
imp 936 44
all 937
imp 938 44
imp 939 44
all 940
imp 941 44
imp 942 44
all 943
imp 944 44
imp 945 44
all 946
imp 947 44
imp 948 44
all 949
imp 950 44
imp 951 44
all 952
imp 953 44
imp 954 44
all 955
imp 956 44
imp 229 957
imp 213 958
imp 383 959
all 960
all 961
all 962
imp 963 44
imp 378 964
imp 965 44
imp 966 44
imp 165 967
imp 968 44
imp 969 44
all 970
imp 971 44
imp 972 44
all 973
imp 974 44
imp 975 497
all 976
all 977
all 978
all 979
imp 362 980
imp 357 981
imp 982 44
imp 889 983
imp 984 44
= 103 57
= 107 5
imp 987 718
imp 988 44
imp 989 44
imp 728 990
imp 991 44
imp 992 44
imp 986 993
imp 994 44
imp 995 44
= 103 17
= 107 1
imp 998 732
imp 999 44
imp 1000 44
imp 714 1001
imp 1002 44
imp 1003 44
imp 997 1004
imp 1005 44
imp 996 1006
imp 1007 44
imp 985 1008
imp 1009 44
imp 1010 44
imp 138 1011
imp 1012 44
imp 1013 44
all 1014
imp 1015 44
imp 1016 44
all 1017
imp 1018 44
imp 1019 44
all 1020
imp 1021 44
imp 1022 44
all 1023
imp 1024 44
imp 1025 44
all 1026
imp 1027 44
imp 1028 44
all 1029
imp 1030 44
imp 807 1031
imp 789 1032
imp 787 1033
* 135 135
+ 1035 790
* 103 770
* 102 773
+ 1037 1038
+ 1036 1039
+ 1040 0
* 136 135
+ 1042 137
* 102 770
* 103 773
+ 1044 1045
+ 1043 1046
+ 1047 87
= 1041 1048
* 603 416
* 605 424
+ 1050 1051
+ 632 1052
+ 1053 17
* 605 416
* 603 424
+ 1055 1056
+ 640 1057
+ 1058 57
= 1054 1059
+ 388 611
+ 1061 1
+ 404 616
+ 1063 5
= 1062 1064
imp 1065 44
imp 281 1066
imp 1067 44
imp 1068 44
imp 1060 1069
imp 1070 44
imp 1071 44
imp 250 1072
imp 1073 44
imp 1074 44
imp 248 1075
imp 1076 44
imp 1077 44
imp 239 1078
imp 1079 44
imp 1080 44
all 1081
imp 1082 44
imp 1083 44
all 1084
imp 1085 44
imp 1086 44
all 1087
imp 1088 44
imp 1089 44
all 1090
imp 1091 44
imp 1092 44
all 1093
imp 1094 44
imp 1095 44
all 1096
imp 1097 44
imp 1098 44
all 1099
imp 1100 44
imp 1101 44
all 1102
imp 1103 44
imp 229 1104
imp 213 1105
imp 198 1106
all 1107
all 1108
all 1109
imp 1110 44
imp 192 1111
imp 1112 44
imp 1113 44
imp 165 1114
imp 1115 44
imp 1116 44
all 1117
imp 1118 44
imp 1119 44
all 1120
imp 1121 44
imp 139 1122
* 110 608
+ 1124 900
v n34
* 1126 635
* 892 643
+ 1127 1128
+ 1125 1129
+ 1130 17
* 111 608
+ 1132 890
* 892 635
* 1126 643
+ 1134 1135
+ 1133 1136
+ 1137 57
= 1131 1138
* 135 608
+ 1140 914
+ 607 1141
+ 1142 1
* 136 608
+ 1144 909
+ 623 1145
+ 1146 5
= 1143 1147
imp 1148 44
imp 281 1149
imp 1150 44
imp 1151 44
imp 1139 1152
imp 1153 44
imp 1154 44
imp 250 1155
imp 1156 44
imp 1157 44
imp 248 1158
imp 1159 44
imp 1160 44
imp 239 1161
imp 1162 44
imp 1163 44
all 1164
imp 1165 44
imp 1166 44
all 1167
imp 1168 44
imp 1169 44
all 1170
imp 1171 44
imp 1172 44
all 1173
imp 1174 44
imp 1175 44
all 1176
imp 1177 44
imp 1178 44
all 1179
imp 1180 44
imp 1181 44
all 1182
imp 1183 44
imp 1184 44
all 1185
imp 1186 44
imp 229 1187
imp 213 1188
imp 383 1189
all 1190
all 1191
all 1192
imp 1193 44
imp 378 1194
imp 1195 44
imp 1196 44
imp 165 1197
imp 1198 44
imp 1199 44
all 1200
imp 1201 44
imp 1202 44
all 1203
imp 1204 44
imp 1205 497
all 1206
all 1207
all 1208
all 1209
imp 362 1210
imp 357 1211
imp 1212 44
imp 1123 1213
imp 1214 44
= 102 57
imp 997 721
imp 1217 44
imp 1218 44
imp 1216 1219
imp 1220 44
imp 1221 44
= 102 17
imp 986 735
imp 1224 44
imp 1225 44
imp 1223 1226
imp 1227 44
imp 1222 1228
imp 1229 44
imp 1215 1230
imp 1231 44
imp 1232 44
imp 138 1233
imp 1234 44
imp 1235 44
all 1236
imp 1237 44
imp 1238 44
all 1239
imp 1240 44
imp 1241 44
all 1242
imp 1243 44
imp 1244 44
all 1245
imp 1246 44
imp 1247 44
all 1248
imp 1249 44
imp 1250 44
all 1251
imp 1252 44
imp 1049 1253
imp 281 1254
imp 138 1255
all 1256
* 111 17
= 1258 0
+ 118 766
v n12
* 1261 773
+ 1044 1262
+ 1260 1263
+ 1264 0
* 17 111
+ 1266 1258
* 1261 770
+ 1268 1038
+ 1267 1269
+ 1270 87
= 1265 1271
* 613 824
* 603 828
+ 1273 1274
+ 908 1275
+ 1276 17
* 603 824
* 613 828
+ 1278 1279
+ 913 1280
+ 1281 57
= 1277 1282
+ 808 893
+ 1284 1
+ 816 895
+ 1286 5
= 1285 1287
imp 1288 44
imp 281 1289
imp 1290 44
imp 1291 44
imp 1283 1292
imp 1293 44
imp 1294 44
imp 250 1295
imp 1296 44
imp 1297 44
imp 248 1298
imp 1299 44
imp 1300 44
imp 239 1301
imp 1302 44
imp 1303 44
all 1304
imp 1305 44
imp 1306 44
all 1307
imp 1308 44
imp 1309 44
all 1310
imp 1311 44
imp 1312 44
all 1313
imp 1314 44
imp 1315 44
all 1316
imp 1317 44
imp 1318 44
all 1319
imp 1320 44
imp 1321 44
all 1322
imp 1323 44
imp 1324 44
all 1325
imp 1326 44
imp 229 1327
imp 213 1328
imp 198 1329
all 1330
all 1331
all 1332
imp 1333 44
imp 192 1334
imp 1335 44
imp 1336 44
imp 165 1337
imp 1338 44
imp 1339 44
all 1340
imp 1341 44
imp 1342 44
all 1343
imp 1344 44
imp 139 1345
* 110 892
+ 1347 1132
v n35
* 1349 910
* 1126 915
+ 1350 1351
+ 1348 1352
+ 1353 17
* 111 892
+ 1355 1124
* 1126 910
* 1349 915
+ 1357 1358
+ 1356 1359
+ 1360 57
= 1354 1361
* 135 892
+ 1363 1144
+ 891 1364
+ 1365 1
* 136 892
+ 1367 1140
+ 901 1368
+ 1369 5
= 1366 1370
imp 1371 44
imp 281 1372
imp 1373 44
imp 1374 44
imp 1362 1375
imp 1376 44
imp 1377 44
imp 250 1378
imp 1379 44
imp 1380 44
imp 248 1381
imp 1382 44
imp 1383 44
imp 239 1384
imp 1385 44
imp 1386 44
all 1387
imp 1388 44
imp 1389 44
all 1390
imp 1391 44
imp 1392 44
all 1393
imp 1394 44
imp 1395 44
all 1396
imp 1397 44
imp 1398 44
all 1399
imp 1400 44
imp 1401 44
all 1402
imp 1403 44
imp 1404 44
all 1405
imp 1406 44
imp 1407 44
all 1408
imp 1409 44
imp 229 1410
imp 213 1411
imp 383 1412
all 1413
all 1414
all 1415
imp 1416 44
imp 378 1417
imp 1418 44
imp 1419 44
imp 165 1420
imp 1421 44
imp 1422 44
all 1423
imp 1424 44
imp 1425 44
all 1426
imp 1427 44
imp 1428 497
all 1429
all 1430
all 1431
all 1432
imp 362 1433
imp 357 1434
imp 1435 44
imp 1346 1436
imp 1437 44
= 1261 57
imp 1439 724
imp 1440 44
imp 1441 44
= 1261 17
imp 1443 738
imp 1444 44
imp 1442 1445
imp 1446 44
imp 1438 1447
imp 1448 44
imp 1449 44
imp 138 1450
imp 1451 44
imp 1452 44
all 1453
imp 1454 44
imp 1455 44
all 1456
imp 1457 44
imp 1458 44
all 1459
imp 1460 44
imp 1461 44
all 1462
imp 1463 44
imp 1464 44
all 1465
imp 1466 44
imp 1467 44
all 1468
imp 1469 44
imp 1272 1470
imp 281 1471
imp 1259 1472
all 1473
all 1474
v n13
* 1476 773
+ 1268 1477
+ 767 1478
+ 1479 0
* 1476 770
+ 1481 1262
+ 779 1482
+ 1483 87
= 1480 1484
imp 198 687
all 1486
all 1487
all 1488
imp 1489 44
imp 192 1490
imp 1491 44
imp 1492 44
imp 165 1493
imp 1494 44
imp 1495 44
all 1496
imp 1497 44
imp 1498 44
all 1499
imp 1500 44
imp 139 1501
* 110 1126
+ 1503 1355
v n36
* 1505 1141
* 1349 1145
+ 1506 1507
+ 1504 1508
+ 1509 17
* 111 1126
+ 1511 1347
* 1349 1141
* 1505 1145
+ 1513 1514
+ 1512 1515
+ 1516 57
= 1510 1517
* 135 1126
+ 1519 1367
+ 1125 1520
+ 1521 1
* 136 1126
+ 1523 1363
+ 1133 1524
+ 1525 5
= 1522 1526
imp 1527 44
imp 281 1528
imp 1529 44
imp 1530 44
imp 1518 1531
imp 1532 44
imp 1533 44
imp 250 1534
imp 1535 44
imp 1536 44
imp 248 1537
imp 1538 44
imp 1539 44
imp 239 1540
imp 1541 44
imp 1542 44
all 1543
imp 1544 44
imp 1545 44
all 1546
imp 1547 44
imp 1548 44
all 1549
imp 1550 44
imp 1551 44
all 1552
imp 1553 44
imp 1554 44
all 1555
imp 1556 44
imp 1557 44
all 1558
imp 1559 44
imp 1560 44
all 1561
imp 1562 44
imp 1563 44
all 1564
imp 1565 44
imp 229 1566
imp 213 1567
imp 383 1568
all 1569
all 1570
all 1571
imp 1572 44
imp 378 1573
imp 1574 44
imp 1575 44
imp 165 1576
imp 1577 44
imp 1578 44
all 1579
imp 1580 44
imp 1581 44
all 1582
imp 1583 44
imp 1584 497
all 1585
all 1586
all 1587
all 1588
imp 362 1589
imp 357 1590
imp 1591 44
imp 1502 1592
imp 1593 44
imp 1594 742
imp 1595 44
imp 1596 44
imp 138 1597
imp 1598 44
imp 1599 44
all 1600
imp 1601 44
imp 1602 44
all 1603
imp 1604 44
imp 1605 44
all 1606
imp 1607 44
imp 1608 44
all 1609
imp 1610 44
imp 1611 44
all 1612
imp 1613 44
imp 1614 44
all 1615
imp 1616 44
imp 1485 1617
imp 281 1618
imp 250 1619
all 1620
all 1621
all 1622
hyp
spec 1623 57 1624
spec 1475 17 1625
spec 1257 5 1626
spec 1034 1 1627
mp 250 1628 1624
mp 281 1629 1624
mp 785 1630 1624
+ 106 107
+ 1632 1
= 1633 233
imp 1634 44
all 1635
imp 1636 44
= 559 166
imp 1638 44
all 1639
imp 1640 44
+ 102 103
+ 1642 1
= 1643 230
imp 1644 44
all 1645
imp 1646 44
+ 1261 102
+ 1648 1
+ 107 110
= 1649 1650
imp 1651 44
all 1652
imp 1653 44
+ 1476 1261
+ 1655 1
= 1656 1632
imp 1657 44
all 1658
imp 1659 44
+ 379 1476
+ 1661 1
= 1662 558
imp 1663 44
all 1664
imp 1665 44
= 509 106
imp 1667 44
all 1668
imp 1669 44
spec 85 107 1624
+ 103 1
= 1672 106
imp 1673 44
all 1674
imp 1675 44
s 103
+ 1677 1
= 1678 102
imp 1679 44
all 1680
imp 1681 44
+ 102 1
= 1683 5
imp 1684 44
all 1685
imp 1686 44
= 1678 5
imp 1688 44
all 1689
imp 1690 44
imp 1687 1691
imp 1682 1692
+ 363 1
= 1694 17
imp 1695 44
all 1696
imp 1697 44
= 1694 5
imp 1699 44
all 1700
imp 1701 44
imp 53 1702
imp 1698 1703
all 1704
spec 70 177 1624
spec 1705 106 1706
spec 1693 107 1707
= 90 102
imp 1709 44
all 1710
imp 1711 44
= 7 102
imp 1713 44
all 1714
imp 1715 44
imp 1712 1716
spec 100 106 1624
spec 1717 107 1718
mp 544 1719 1624
mp 513 1708 1720
= 58 106
imp 1722 44
all 1723
imp 1724 44
= 1672 57
imp 1726 44
all 1727
imp 1728 44
= 1683 136
imp 1730 44
all 1731
imp 1732 44
+ 136 1
= 1734 5
imp 1735 44
all 1736
imp 1737 44
imp 1738 1687
imp 1733 1739
+ 1261 1
= 1741 17
imp 1742 44
all 1743
imp 1744 44
= 1741 5
imp 1746 44
all 1747
imp 1748 44
imp 53 1749
imp 1745 1750
all 1751
spec 70 106 1624
spec 1752 17 1753
spec 1740 107 1754
= 103 1
imp 1756 1687
spec 55 106 1624
spec 1757 17 1758
mp 728 1759 1624
mp 1729 1755 1760
= 1734 106
imp 1762 44
all 1763
imp 1764 44
= 58 136
imp 1766 44
all 1767
imp 1768 44
= 1734 135
imp 1770 44
all 1771
imp 1772 44
+ 135 1
= 1774 5
imp 1775 44
all 1776
imp 1777 44
imp 1778 1738
imp 1773 1779
= 1774 17
imp 1781 44
all 1782
imp 1783 44
imp 53 1778
imp 1784 1785
all 1786
spec 70 17 1624
spec 1787 57 1788
spec 1780 107 1789
= 58 193
imp 1791 44
all 1792
imp 1793 44
s 136
= 1734 1795
imp 1796 44
all 1797
imp 1798 44
+ 1795 1
= 1800 5
imp 1801 44
all 1802
imp 1803 44
imp 1804 1738
imp 1799 1805
spec 1787 72 1788
spec 1806 57 1807
spec 47 17 1624
mp 1794 1808 1809
mp 517 1810 1624
mp 1769 1790 1811
= 57 107
= 136 1
imp 1814 1778
spec 55 57 1624
spec 1815 107 1816
= 1 106
refl 107
law 1819
subst 1818 107 57 1624 1820
mp 1813 1817 1821
mp 1765 1812 1822
mp 1725 1761 1823
mp 1676 1721 1824
mp 1670 1671 1825
intro 1826
dne 1827
intro 1828
s 1476
+ 1830 1
= 1831 379
imp 1832 44
all 1833
imp 1834 44
* 1476 1476
* 1261 1261
+ 1836 1837
* 102 102
* 103 103
+ 1839 1840
* 379 1841
v n15
* 103 102
+ 1844 104
* 1843 1845
+ 1842 1846
+ 1838 1847
+ 1848 0
* 1261 1476
* 1476 1261
+ 1850 1851
* 1843 1841
* 379 1845
+ 1853 1854
+ 1852 1855
+ 1856 87
= 1849 1857
= 1851 0
* 1843 379
= 1860 0
v n16
* 1862 1843
= 1863 0
* 379 1476
= 1865 0
* 1261 102
= 1867 0
* 379 379
+ 1869 1836
+ 1837 1839
* 1843 1871
* 102 1261
+ 1873 1867
* 1862 1874
+ 1872 1875
+ 1870 1876
+ 1877 0
* 1476 379
+ 1879 1865
* 1862 1871
* 1843 1874
+ 1881 1882
+ 1880 1883
+ 1884 87
= 1878 1885
* 111 135
= 1887 0
+ 135 57
* 1889 1889
+ 1890 135
+ 232 1891
* 1892 1892
+ 1893 232
s 1894
+ 1895 1
* 508 5
s 1897
= 1896 1898
imp 1899 44
all 1900
imp 1901 44
* 1 1898
+ 1903 1894
= 17 1904
imp 1905 44
all 1906
imp 1907 44
imp 1908 44
imp 1902 1909
imp 1910 44
= 194 1261
imp 1912 44
all 1913
imp 1914 44
imp 1915 872
all 1916
all 1917
all 1918
imp 1919 44
imp 1911 1920
imp 1921 44
imp 1922 44
imp 165 1923
imp 1924 44
imp 1925 44
all 1926
imp 1927 44
imp 1928 44
all 1929
imp 1930 44
imp 357 1931
= 111 0
= 358 111
imp 1934 44
all 1935
imp 1936 44
s 1261
* 1938 5
s 1939
= 176 1940
imp 1941 44
all 1942
imp 1943 44
* 1 1940
+ 1945 174
= 17 1946
imp 1947 44
all 1948
imp 1949 44
imp 1950 44
imp 1944 1951
imp 1952 44
= 194 1843
imp 1954 44
all 1955
imp 1956 44
imp 1957 959
all 1958
all 1959
all 1960
imp 1961 44
imp 1953 1962
imp 1963 44
imp 1964 44
imp 165 1965
imp 1966 44
imp 1967 44
all 1968
imp 1969 44
imp 1970 44
all 1971
imp 1972 44
= 110 17
imp 717 489
imp 1975 44
imp 1976 44
imp 1974 1977
imp 1978 44
imp 1979 44
imp 729 1980
imp 1981 44
imp 1973 1982
all 1983
all 1984
all 1985
all 1986
imp 1937 1987
imp 1933 1988
imp 1989 44
imp 1932 1990
imp 1991 44
s 379
+ 1993 1
= 1994 1843
imp 1995 44
all 1996
imp 1997 44
= 1800 135
imp 1999 44
all 2000
imp 2001 44
imp 1998 2002
imp 1992 2003
imp 1888 2004
imp 1886 2005
imp 1868 2006
imp 1866 2007
imp 1864 2008
v n17
* 2010 1862
= 2011 0
* 1843 1843
+ 2013 1869
* 1862 1838
* 2010 1852
+ 2015 2016
+ 2014 2017
+ 2018 0
* 379 1843
+ 2020 1860
* 2010 1838
* 1862 1852
+ 2022 2023
+ 2021 2024
+ 2025 87
= 2019 2026
* 1650 1650
+ 2028 107
+ 2029 171
* 2030 2030
+ 2031 2029
s 2032
+ 2033 1
* 1677 5
s 2035
= 2034 2036
imp 2037 44
all 2038
imp 2039 44
* 1 2036
+ 2041 2032
= 17 2042
imp 2043 44
all 2044
imp 2045 44
imp 2046 44
imp 2040 2047
imp 2048 44
= 194 1476
imp 2050 44
all 2051
imp 2052 44
imp 2053 1106
all 2054
all 2055
all 2056
imp 2057 44
imp 2049 2058
imp 2059 44
imp 2060 44
imp 165 2061
imp 2062 44
imp 2063 44
all 2064
imp 2065 44
imp 2066 44
all 2067
imp 2068 44
imp 1933 2069
= 110 0
= 358 110
imp 2072 44
all 2073
imp 2074 44
* 1830 5
s 2076
= 176 2077
imp 2078 44
all 2079
imp 2080 44
* 1 2077
+ 2082 174
= 17 2083
imp 2084 44
all 2085
imp 2086 44
imp 2087 44
imp 2081 2088
imp 2089 44
= 194 1862
imp 2091 44
all 2092
imp 2093 44
imp 2094 1189
all 2095
all 2096
all 2097
imp 2098 44
imp 2090 2099
imp 2100 44
imp 2101 44
imp 165 2102
imp 2103 44
imp 2104 44
all 2105
imp 2106 44
imp 2107 44
all 2108
imp 2109 44
imp 715 492
imp 2111 44
imp 2112 44
imp 714 2113
imp 2114 44
imp 2110 2115
all 2116
all 2117
all 2118
all 2119
imp 2075 2120
imp 2071 2121
imp 2122 44
imp 2070 2123
imp 2124 44
s 1843
+ 2126 1
= 2127 1862
imp 2128 44
all 2129
imp 2130 44
s 135
+ 2132 1
= 2133 111
imp 2134 44
all 2135
imp 2136 44
imp 2131 2137
imp 2125 2138
imp 113 2139
imp 2027 2140
imp 1859 2141
imp 1861 2142
imp 2012 2143
all 2144
v n18
* 2146 2010
= 2147 0
* 1862 1862
+ 2149 2013
* 2010 1870
* 2146 1880
+ 2151 2152
+ 2150 2153
+ 2154 0
* 1843 1862
+ 2156 1863
* 2146 1870
* 2010 1880
+ 2158 2159
+ 2157 2160
+ 2161 87
= 2155 2162
* 107 110
= 2164 0
+ 106 135
* 2166 2166
+ 2167 106
+ 2168 171
* 2169 2169
+ 2170 2168
s 2171
+ 2172 1
= 2173 365
imp 2174 44
all 2175
imp 2176 44
+ 370 2171
= 17 2178
imp 2179 44
all 2180
imp 2181 44
imp 2182 44
imp 2177 2183
imp 2184 44
imp 383 1329
all 2186
all 2187
all 2188
imp 2189 44
imp 2185 2190
imp 2191 44
imp 2192 44
imp 165 2193
imp 2194 44
imp 2195 44
all 2196
imp 2197 44
imp 2198 44
all 2199
imp 2200 44
imp 2071 2201
= 107 0
= 358 107
imp 2204 44
all 2205
imp 2206 44
* 1993 5
s 2208
= 176 2209
imp 2210 44
all 2211
imp 2212 44
* 1 2209
+ 2214 174
= 17 2215
imp 2216 44
all 2217
imp 2218 44
imp 2219 44
imp 2213 2220
imp 2221 44
= 194 2010
imp 2223 44
all 2224
imp 2225 44
imp 2226 1412
all 2227
all 2228
all 2229
imp 2230 44
imp 2222 2231
imp 2232 44
imp 2233 44
imp 165 2234
imp 2235 44
imp 2236 44
all 2237
imp 2238 44
imp 2239 44
all 2240
imp 2241 44
imp 986 495
imp 2243 44
imp 2242 2244
all 2245
all 2246
all 2247
all 2248
imp 2207 2249
imp 2203 2250
imp 2251 44
imp 2202 2252
imp 2253 44
s 1862
+ 2255 1
= 2256 2010
imp 2257 44
all 2258
imp 2259 44
= 194 110
imp 2261 44
all 2262
imp 2263 44
imp 2260 2264
imp 2254 2265
imp 2165 2266
imp 2163 2267
imp 1866 2268
imp 1864 2269
imp 2148 2270
all 2271
all 2272
* 259 2146
= 2274 0
* 2010 2010
+ 2276 2149
* 2146 2014
* 259 2021
+ 2278 2279
+ 2277 2280
+ 2281 0
* 1862 2010
+ 2283 2011
* 259 2014
* 2146 2021
+ 2285 2286
+ 2284 2287
+ 2288 87
= 2282 2289
imp 1957 687
all 2291
all 2292
all 2293
imp 2294 44
imp 1953 2295
imp 2296 44
imp 2297 44
imp 165 2298
imp 2299 44
imp 2300 44
all 2301
imp 2302 44
imp 2303 44
all 2304
imp 2305 44
imp 2203 2306
= 106 0
= 358 106
imp 2309 44
all 2310
imp 2311 44
* 2126 5
s 2313
= 176 2314
imp 2315 44
all 2316
imp 2317 44
* 1 2314
+ 2319 174
= 17 2320
imp 2321 44
all 2322
imp 2323 44
imp 2324 44
imp 2318 2325
imp 2326 44
= 194 2146
imp 2328 44
all 2329
imp 2330 44
imp 2331 1568
all 2332
all 2333
all 2334
imp 2335 44
imp 2327 2336
imp 2337 44
imp 2338 44
imp 165 2339
imp 2340 44
imp 2341 44
all 2342
imp 2343 44
imp 2344 44
all 2345
imp 2346 44
imp 2347 497
all 2348
all 2349
all 2350
all 2351
imp 2312 2352
imp 2308 2353
imp 2354 44
imp 2307 2355
imp 2356 44
s 2010
+ 2358 1
= 2359 2146
imp 2360 44
all 2361
imp 2362 44
imp 2363 517
imp 2357 2364
imp 109 2365
imp 2290 2366
imp 1861 2367
imp 2012 2368
imp 2275 2369
all 2370
all 2371
all 2372
* 257 259
= 2374 0
* 2146 2146
+ 2376 2276
* 259 2150
* 257 2157
+ 2378 2379
+ 2377 2380
+ 2381 0
* 2010 2146
+ 2383 2147
* 257 2150
* 259 2157
+ 2385 2386
+ 2384 2387
+ 2388 87
= 2382 2389
* 103 136
= 2391 0
imp 2094 959
all 2393
all 2394
all 2395
imp 2396 44
imp 2090 2397
imp 2398 44
imp 2399 44
imp 165 2400
imp 2401 44
imp 2402 44
all 2403
imp 2404 44
imp 2405 44
all 2406
imp 2407 44
imp 139 2408
= 103 0
* 110 1349
+ 2411 1511
v n37
* 2413 1364
* 1505 1368
+ 2414 2415
+ 2412 2416
+ 2417 17
* 111 1349
+ 2419 1503
* 1505 1364
* 2413 1368
+ 2421 2422
+ 2420 2423
+ 2424 57
= 2418 2425
* 135 1349
+ 2427 1523
+ 1348 2428
+ 2429 1
* 136 1349
+ 2431 1519
+ 1356 2432
+ 2433 5
= 2430 2434
imp 2435 44
imp 281 2436
imp 2437 44
imp 2438 44
imp 2426 2439
imp 2440 44
imp 2441 44
imp 250 2442
imp 2443 44
imp 2444 44
imp 248 2445
imp 2446 44
imp 2447 44
imp 239 2448
imp 2449 44
imp 2450 44
all 2451
imp 2452 44
imp 2453 44
all 2454
imp 2455 44
imp 2456 44
all 2457
imp 2458 44
imp 2459 44
all 2460
imp 2461 44
imp 2462 44
all 2463
imp 2464 44
imp 2465 44
all 2466
imp 2467 44
imp 2468 44
all 2469
imp 2470 44
imp 2471 44
all 2472
imp 2473 44
imp 229 2474
imp 213 2475
imp 383 2476
all 2477
all 2478
all 2479
imp 2480 44
imp 378 2481
imp 2482 44
imp 2483 44
imp 165 2484
imp 2485 44
imp 2486 44
all 2487
imp 2488 44
imp 2489 44
all 2490
imp 2491 44
imp 2492 497
all 2493
all 2494
all 2495
all 2496
imp 362 2497
imp 2410 2498
imp 2499 44
imp 2409 2500
imp 2501 44
s 2146
+ 2503 1
= 2504 259
imp 2505 44
all 2506
imp 2507 44
imp 2508 517
imp 2502 2509
imp 2392 2510
imp 2390 2511
imp 1864 2512
imp 2148 2513
imp 2375 2514
all 2515
all 2516
all 2517
all 2518
* 253 257
= 2520 0
* 259 259
+ 2522 2376
* 257 2277
* 253 2284
+ 2524 2525
+ 2523 2526
+ 2527 0
* 2146 259
+ 2529 2274
* 253 2277
* 257 2284
+ 2531 2532
+ 2530 2533
+ 2534 87
= 2528 2535
imp 198 1189
all 2537
all 2538
all 2539
imp 2540 44
imp 192 2541
imp 2542 44
imp 2543 44
imp 165 2544
imp 2545 44
imp 2546 44
all 2547
imp 2548 44
imp 2549 44
all 2550
imp 2551 44
imp 139 2552
* 110 1505
+ 2554 2419
v n38
* 2556 1520
* 2413 1524
+ 2557 2558
+ 2555 2559
+ 2560 17
* 111 1505
+ 2562 2411
* 2413 1520
* 2556 1524
+ 2564 2565
+ 2563 2566
+ 2567 57
= 2561 2568
* 135 1505
+ 2570 2431
+ 1504 2571
+ 2572 1
* 136 1505
+ 2574 2427
+ 1512 2575
+ 2576 5
= 2573 2577
imp 2578 44
imp 281 2579
imp 2580 44
imp 2581 44
imp 2569 2582
imp 2583 44
imp 2584 44
imp 250 2585
imp 2586 44
imp 2587 44
imp 248 2588
imp 2589 44
imp 2590 44
imp 239 2591
imp 2592 44
imp 2593 44
all 2594
imp 2595 44
imp 2596 44
all 2597
imp 2598 44
imp 2599 44
all 2600
imp 2601 44
imp 2602 44
all 2603
imp 2604 44
imp 2605 44
all 2606
imp 2607 44
imp 2608 44
all 2609
imp 2610 44
imp 2611 44
all 2612
imp 2613 44
imp 2614 44
all 2615
imp 2616 44
imp 229 2617
imp 213 2618
imp 383 2619
all 2620
all 2621
all 2622
imp 2623 44
imp 378 2624
imp 2625 44
imp 2626 44
imp 165 2627
imp 2628 44
imp 2629 44
all 2630
imp 2631 44
imp 2632 44
all 2633
imp 2634 44
imp 2635 497
all 2636
all 2637
all 2638
all 2639
imp 362 2640
imp 357 2641
imp 2642 44
imp 2553 2643
imp 2644 44
s 259
+ 2646 1
= 2647 257
imp 2648 44
all 2649
imp 2650 44
imp 2651 517
imp 2645 2652
imp 138 2653
imp 2536 2654
imp 2012 2655
imp 2275 2656
imp 2521 2657
all 2658
all 2659
all 2660
all 2661
all 2662
* 251 253
= 2664 0
* 2146 111
= 2666 0
* 257 257
+ 2668 2522
+ 2376 118
* 253 2670
* 111 2146
+ 2672 2666
* 251 2673
+ 2671 2674
+ 2669 2675
+ 2676 0
* 259 257
+ 2678 2374
* 251 2670
* 253 2673
+ 2680 2681
+ 2679 2682
+ 2683 87
= 2677 2684
+ 909 260
* 1349 2686
+ 914 265
* 1126 2688
+ 2687 2689
+ 1348 2690
+ 2691 17
* 1126 2686
* 1349 2688
+ 2693 2694
+ 1356 2695
+ 2696 57
= 2692 2697
+ 890 283
+ 2699 1364
+ 2700 1
+ 900 291
+ 2702 1368
+ 2703 5
= 2701 2704
imp 2705 44
imp 281 2706
imp 2707 44
imp 2708 44
imp 2698 2709
imp 2710 44
imp 2711 44
imp 250 2712
imp 2713 44
imp 2714 44
imp 248 2715
imp 2716 44
imp 2717 44
imp 239 2718
imp 2719 44
imp 2720 44
all 2721
imp 2722 44
imp 2723 44
all 2724
imp 2725 44
imp 2726 44
all 2727
imp 2728 44
imp 2729 44
all 2730
imp 2731 44
imp 2732 44
all 2733
imp 2734 44
imp 2735 44
all 2736
imp 2737 44
imp 2738 44
all 2739
imp 2740 44
imp 2741 44
all 2742
imp 2743 44
imp 229 2744
imp 213 2745
imp 198 2746
all 2747
all 2748
all 2749
imp 2750 44
imp 192 2751
imp 2752 44
imp 2753 44
imp 165 2754
imp 2755 44
imp 2756 44
all 2757
imp 2758 44
imp 2759 44
all 2760
imp 2761 44
imp 139 2762
* 110 2413
+ 2764 2562
v n39
+ 2427 391
* 2766 2767
+ 2431 396
* 2556 2769
+ 2768 2770
+ 2765 2771
+ 2772 17
* 111 2413
+ 2774 2554
* 2556 2767
* 2766 2769
+ 2776 2777
+ 2775 2778
+ 2779 57
= 2773 2780
+ 2411 412
* 135 2413
+ 2783 2574
+ 2782 2784
+ 2785 1
+ 2419 420
* 136 2413
+ 2788 2570
+ 2787 2789
+ 2790 5
= 2786 2791
imp 2792 44
imp 281 2793
imp 2794 44
imp 2795 44
imp 2781 2796
imp 2797 44
imp 2798 44
imp 250 2799
imp 2800 44
imp 2801 44
imp 248 2802
imp 2803 44
imp 2804 44
imp 239 2805
imp 2806 44
imp 2807 44
all 2808
imp 2809 44
imp 2810 44
all 2811
imp 2812 44
imp 2813 44
all 2814
imp 2815 44
imp 2816 44
all 2817
imp 2818 44
imp 2819 44
all 2820
imp 2821 44
imp 2822 44
all 2823
imp 2824 44
imp 2825 44
all 2826
imp 2827 44
imp 2828 44
all 2829
imp 2830 44
imp 229 2831
imp 213 2832
imp 383 2833
all 2834
all 2835
all 2836
imp 2837 44
imp 378 2838
imp 2839 44
imp 2840 44
imp 165 2841
imp 2842 44
imp 2843 44
all 2844
imp 2845 44
imp 2846 44
all 2847
imp 2848 44
imp 2849 497
all 2850
all 2851
all 2852
all 2853
imp 362 2854
imp 357 2855
imp 2856 44
imp 2763 2857
imp 2858 44
s 257
+ 2860 1
= 2861 253
imp 2862 44
all 2863
imp 2864 44
imp 2865 517
imp 2859 2866
imp 138 2867
imp 2685 2868
imp 2667 2869
imp 2375 2870
imp 2665 2871
all 2872
all 2873
all 2874
all 2875
all 2876
all 2877
* 263 251
= 2879 0
* 253 253
+ 2881 2668
* 251 119
* 263 122
+ 2883 2884
+ 2882 2885
+ 2886 0
* 257 253
+ 2888 2520
* 263 119
* 251 122
+ 2890 2891
+ 2889 2892
+ 2893 87
= 2887 2894
* 1505 261
* 1349 266
+ 2896 2897
+ 1504 2898
+ 2899 17
* 1349 261
* 1505 266
+ 2901 2902
+ 1512 2903
+ 2904 57
= 2900 2905
+ 284 1520
+ 2907 1
+ 292 1524
+ 2909 5
= 2908 2910
imp 2911 44
imp 281 2912
imp 2913 44
imp 2914 44
imp 2906 2915
imp 2916 44
imp 2917 44
imp 250 2918
imp 2919 44
imp 2920 44
imp 248 2921
imp 2922 44
imp 2923 44
imp 239 2924
imp 2925 44
imp 2926 44
all 2927
imp 2928 44
imp 2929 44
all 2930
imp 2931 44
imp 2932 44
all 2933
imp 2934 44
imp 2935 44
all 2936
imp 2937 44
imp 2938 44
all 2939
imp 2940 44
imp 2941 44
all 2942
imp 2943 44
imp 2944 44
all 2945
imp 2946 44
imp 2947 44
all 2948
imp 2949 44
imp 229 2950
imp 213 2951
imp 198 2952
all 2953
all 2954
all 2955
imp 2956 44
imp 192 2957
imp 2958 44
imp 2959 44
imp 165 2960
imp 2961 44
imp 2962 44
all 2963
imp 2964 44
imp 2965 44
all 2966
imp 2967 44
imp 139 2968
* 110 2556
+ 2970 2774
v n40
* 2972 392
* 2766 397
+ 2973 2974
+ 2971 2975
+ 2976 17
* 111 2556
+ 2978 2764
* 2766 392
* 2972 397
+ 2980 2981
+ 2979 2982
+ 2983 57
= 2977 2984
* 135 2556
+ 2986 2788
+ 413 2987
+ 2988 1
* 136 2556
+ 2990 2783
+ 421 2991
+ 2992 5
= 2989 2993
imp 2994 44
imp 281 2995
imp 2996 44
imp 2997 44
imp 2985 2998
imp 2999 44
imp 3000 44
imp 250 3001
imp 3002 44
imp 3003 44
imp 248 3004
imp 3005 44
imp 3006 44
imp 239 3007
imp 3008 44
imp 3009 44
all 3010
imp 3011 44
imp 3012 44
all 3013
imp 3014 44
imp 3015 44
all 3016
imp 3017 44
imp 3018 44
all 3019
imp 3020 44
imp 3021 44
all 3022
imp 3023 44
imp 3024 44
all 3025
imp 3026 44
imp 3027 44
all 3028
imp 3029 44
imp 3030 44
all 3031
imp 3032 44
imp 229 3033
imp 213 3034
imp 383 3035
all 3036
all 3037
all 3038
imp 3039 44
imp 378 3040
imp 3041 44
imp 3042 44
imp 165 3043
imp 3044 44
imp 3045 44
all 3046
imp 3047 44
imp 3048 44
all 3049
imp 3050 44
imp 3051 497
all 3052
all 3053
all 3054
all 3055
imp 362 3056
imp 357 3057
imp 3058 44
imp 2969 3059
imp 3060 44
s 253
+ 3062 1
= 3063 251
imp 3064 44
all 3065
imp 3066 44
imp 3067 517
imp 3061 3068
imp 138 3069
imp 2895 3070
imp 113 3071
imp 2521 3072
imp 2880 3073
all 3074
all 3075
all 3076
all 3077
all 3078
all 3079
all 3080
* 256 263
= 3082 0
* 251 107
= 3084 0
* 251 251
+ 3086 115
* 256 122
+ 2890 3088
+ 3087 3089
+ 3090 0
* 107 251
+ 3092 3084
* 256 119
+ 3094 2884
+ 3093 3095
+ 3096 87
= 3091 3097
+ 2411 254
* 2413 261
+ 3100 2902
+ 3099 3101
+ 3102 17
+ 2419 272
* 2413 266
+ 2896 3105
+ 3104 3106
+ 3107 57
= 3103 3108
+ 2427 286
+ 284 3110
+ 3111 1
+ 2431 294
+ 292 3113
+ 3114 5
= 3112 3115
imp 3116 44
imp 281 3117
imp 3118 44
imp 3119 44
imp 3109 3120
imp 3121 44
imp 3122 44
imp 250 3123
imp 3124 44
imp 3125 44
imp 248 3126
imp 3127 44
imp 3128 44
imp 239 3129
imp 3130 44
imp 3131 44
all 3132
imp 3133 44
imp 3134 44
all 3135
imp 3136 44
imp 3137 44
all 3138
imp 3139 44
imp 3140 44
all 3141
imp 3142 44
imp 3143 44
all 3144
imp 3145 44
imp 3146 44
all 3147
imp 3148 44
imp 3149 44
all 3150
imp 3151 44
imp 3152 44
all 3153
imp 3154 44
imp 229 3155
imp 213 3156
imp 198 3157
all 3158
all 3159
all 3160
imp 3161 44
imp 192 3162
imp 3163 44
imp 3164 44
imp 165 3165
imp 3166 44
imp 3167 44
all 3168
imp 3169 44
imp 3170 44
all 3171
imp 3172 44
imp 139 3173
* 110 2766
+ 3175 387
v n41
* 3177 392
+ 3178 2981
+ 3176 3179
+ 3180 17
* 111 2766
+ 3182 403
* 3177 397
+ 2973 3184
+ 3183 3185
+ 3186 57
= 3181 3187
* 135 2766
+ 3189 415
+ 413 3190
+ 3191 1
* 136 2766
+ 3193 423
+ 421 3194
+ 3195 5
= 3192 3196
imp 3197 44
imp 281 3198
imp 3199 44
imp 3200 44
imp 3188 3201
imp 3202 44
imp 3203 44
imp 250 3204
imp 3205 44
imp 3206 44
imp 248 3207
imp 3208 44
imp 3209 44
imp 239 3210
imp 3211 44
imp 3212 44
all 3213
imp 3214 44
imp 3215 44
all 3216
imp 3217 44
imp 3218 44
all 3219
imp 3220 44
imp 3221 44
all 3222
imp 3223 44
imp 3224 44
all 3225
imp 3226 44
imp 3227 44
all 3228
imp 3229 44
imp 3230 44
all 3231
imp 3232 44
imp 3233 44
all 3234
imp 3235 44
imp 229 3236
imp 213 3237
imp 383 3238
all 3239
all 3240
all 3241
imp 3242 44
imp 378 3243
imp 3244 44
imp 3245 44
imp 165 3246
imp 3247 44
imp 3248 44
all 3249
imp 3250 44
imp 3251 44
all 3252
imp 3253 44
imp 3254 497
all 3255
all 3256
all 3257
all 3258
imp 362 3259
imp 357 3260
imp 3261 44
imp 3174 3262
imp 3263 44
= 509 263
imp 3265 44
all 3266
imp 3267 44
imp 3268 517
imp 3264 3269
imp 138 3270
imp 3098 3271
imp 113 3272
imp 3085 3273
imp 3083 3274
all 3275
all 3276
all 3277
all 3278
all 3279
all 3280
all 3281
all 3282
* 386 256
= 3284 0
* 386 122
+ 3094 3286
+ 116 3287
+ 3288 0
* 386 119
+ 3290 3088
+ 128 3291
+ 3292 87
= 3289 3293
* 2556 261
+ 3295 3105
+ 255 3296
+ 3297 17
* 2556 266
+ 3100 3299
+ 273 3300
+ 3301 57
= 3298 3302
imp 3303 302
imp 3304 44
imp 3305 44
imp 250 3306
imp 3307 44
imp 3308 44
imp 248 3309
imp 3310 44
imp 3311 44
imp 239 3312
imp 3313 44
imp 3314 44
all 3315
imp 3316 44
imp 3317 44
all 3318
imp 3319 44
imp 3320 44
all 3321
imp 3322 44
imp 3323 44
all 3324
imp 3325 44
imp 3326 44
all 3327
imp 3328 44
imp 3329 44
all 3330
imp 3331 44
imp 3332 44
all 3333
imp 3334 44
imp 3335 44
all 3336
imp 3337 44
imp 229 3338
imp 213 3339
imp 198 3340
all 3341
all 3342
all 3343
imp 3344 44
imp 192 3345
imp 3346 44
imp 3347 44
imp 165 3348
imp 3349 44
imp 3350 44
all 3351
imp 3352 44
imp 3353 44
all 3354
imp 3355 44
imp 139 3356
v n42
* 3358 392
+ 3359 3184
+ 388 3360
+ 3361 17
* 3358 397
+ 3178 3363
+ 404 3364
+ 3365 57
= 3362 3366
imp 3367 431
imp 3368 44
imp 3369 44
imp 250 3370
imp 3371 44
imp 3372 44
imp 248 3373
imp 3374 44
imp 3375 44
imp 239 3376
imp 3377 44
imp 3378 44
all 3379
imp 3380 44
imp 3381 44
all 3382
imp 3383 44
imp 3384 44
all 3385
imp 3386 44
imp 3387 44
all 3388
imp 3389 44
imp 3390 44
all 3391
imp 3392 44
imp 3393 44
all 3394
imp 3395 44
imp 3396 44
all 3397
imp 3398 44
imp 3399 44
all 3400
imp 3401 44
imp 229 3402
imp 213 3403
imp 383 3404
all 3405
all 3406
all 3407
imp 3408 44
imp 378 3409
imp 3410 44
imp 3411 44
imp 165 3412
imp 3413 44
imp 3414 44
all 3415
imp 3416 44
imp 3417 44
all 3418
imp 3419 44
imp 3420 497
all 3421
all 3422
all 3423
all 3424
imp 362 3425
imp 357 3426
imp 3427 44
imp 3357 3428
imp 3429 44
imp 3430 518
imp 138 3431
imp 3294 3432
imp 113 3433
imp 109 3434
imp 3285 3435
all 3436
all 3437
all 3438
all 3439
all 3440
all 3441
all 3442
all 3443
all 3444
* 384 103
= 3446 0
* 384 122
+ 120 3448
+ 116 3449
+ 3450 0
* 384 119
+ 3452 130
+ 128 3453
+ 3454 87
= 3451 3455
* 2766 261
+ 3457 267
+ 255 3458
+ 3459 17
* 2766 266
+ 274 3461
+ 273 3462
+ 3463 57
= 3460 3464
imp 3465 302
imp 3466 44
imp 3467 44
imp 250 3468
imp 3469 44
imp 3470 44
imp 248 3471
imp 3472 44
imp 3473 44
imp 239 3474
imp 3475 44
imp 3476 44
all 3477
imp 3478 44
imp 3479 44
all 3480
imp 3481 44
imp 3482 44
all 3483
imp 3484 44
imp 3485 44
all 3486
imp 3487 44
imp 3488 44
all 3489
imp 3490 44
imp 3491 44
all 3492
imp 3493 44
imp 3494 44
all 3495
imp 3496 44
imp 3497 44
all 3498
imp 3499 44
imp 229 3500
imp 213 3501
imp 198 3502
all 3503
all 3504
all 3505
imp 3506 44
imp 192 3507
imp 3508 44
imp 3509 44
imp 165 3510
imp 3511 44
imp 3512 44
all 3513
imp 3514 44
imp 3515 44
all 3516
imp 3517 44
imp 139 3518
v n43
* 3520 392
+ 3521 398
+ 388 3522
+ 3523 17
* 3520 397
+ 405 3525
+ 404 3526
+ 3527 57
= 3524 3528
imp 3529 431
imp 3530 44
imp 3531 44
imp 250 3532
imp 3533 44
imp 3534 44
imp 248 3535
imp 3536 44
imp 3537 44
imp 239 3538
imp 3539 44
imp 3540 44
all 3541
imp 3542 44
imp 3543 44
all 3544
imp 3545 44
imp 3546 44
all 3547
imp 3548 44
imp 3549 44
all 3550
imp 3551 44
imp 3552 44
all 3553
imp 3554 44
imp 3555 44
all 3556
imp 3557 44
imp 3558 44
all 3559
imp 3560 44
imp 3561 44
all 3562
imp 3563 44
imp 229 3564
imp 213 3565
imp 383 3566
all 3567
all 3568
all 3569
imp 3570 44
imp 378 3571
imp 3572 44
imp 3573 44
imp 165 3574
imp 3575 44
imp 3576 44
all 3577
imp 3578 44
imp 3579 44
all 3580
imp 3581 44
imp 3582 497
all 3583
all 3584
all 3585
all 3586
imp 362 3587
imp 357 3588
imp 3589 44
imp 3519 3590
imp 3591 44
imp 3592 518
imp 138 3593
imp 3456 3594
imp 113 3595
imp 109 3596
imp 3447 3597
all 3598
all 3599
all 3600
all 3601
all 3602
all 3603
all 3604
all 3605
all 3606
all 3607
mp 536 1624 1624
spec 535 1843 3609
spec 3608 379 3610
spec 3445 1476 3611
spec 3283 1261 3612
spec 3081 102 3613
spec 2878 103 3614
spec 2663 135 3615
spec 2519 136 3616
spec 2373 57 3617
spec 2273 17 3618
spec 2145 5 3619
spec 2009 1 3620
mp 1861 3621 1624
mp 1859 3622 1624
mp 105 3623 1624
mp 1858 3624 1624
mp 138 3625 1624
mp 713 3626 1624
mp 1835 3627 1624
mp 517 1829 3628
intro 3629
mp 731 1624 1624
intro 3631
intro 3632
mp 733 1624 3633
intro 3634
dne 3635
mp 731 3630 3636
intro 3637
mp 730 1624 1624
intro 3639
intro 3640
mp 733 1624 3641
intro 3642
dne 3643
mp 730 3638 3644
intro 3645
mp 734 1624 1624
intro 3647
intro 3648
mp 736 1624 3649
intro 3650
dne 3651
mp 734 3646 3652
intro 3653
mp 729 1624 1624
intro 3655
intro 3656
mp 736 1624 3657
intro 3658
dne 3659
mp 729 3654 3660
intro 3661
mp 737 1624 1624
intro 3663
intro 3664
mp 739 1624 3665
intro 3666
dne 3667
mp 737 3662 3668
intro 3669
mp 728 1624 1624
intro 3671
intro 3672
mp 739 1624 3673
intro 3674
dne 3675
mp 728 3670 3676
intro 3677
mp 727 1624 1624
mp 740 3678 3679
mp 1666 1624 3680
intro 3681
= 1662 1661
imp 3683 44
all 3684
imp 3685 44
+ 1843 379
+ 3687 1
= 3688 3687
imp 3689 44
all 3690
imp 3691 44
= 3688 5
imp 3693 44
all 3694
imp 3695 44
imp 3696 3696
imp 3692 3697
+ 1862 1843
+ 3699 1
= 3700 17
imp 3701 44
all 3702
imp 3703 44
= 3700 5
imp 3705 44
all 3706
imp 3707 44
imp 53 3708
imp 3704 3709
all 3710
spec 70 1655 1624
spec 3711 1655 3712
spec 3698 1632 3713
= 1655 1655
= 1661 1
imp 3716 3696
spec 55 1655 1624
spec 3717 1655 3718
refl 1655
law 3720
mp 3715 3719 3721
mp 3686 3714 3722
+ 169 1
= 3724 558
imp 3725 44
all 3726
imp 3727 44
= 1662 169
imp 3729 44
all 3730
imp 3731 44
= 3688 233
imp 3733 44
all 3734
imp 3735 44
+ 233 1
= 3737 5
imp 3738 44
all 3739
imp 3740 44
imp 3741 3696
imp 3736 3742
spec 3711 240 3712
spec 3743 1632 3744
= 1694 1261
imp 3746 44
all 3747
imp 3748 44
+ 87 1476
s 3750
+ 3751 1
= 3752 379
imp 3753 44
all 3754
imp 3755 44
+ 87 379
s 3757
+ 3758 1
= 3759 1843
imp 3760 44
all 3761
imp 3762 44
+ 1938 1
= 3764 1476
imp 3765 44
all 3766
imp 3767 44
+ 87 136
s 3769
+ 3770 1
= 3771 135
imp 3772 44
all 3773
imp 3774 44
imp 3775 3736
imp 1992 3776
imp 1888 3777
imp 3768 3778
imp 3763 3779
imp 1886 3780
imp 1868 3781
imp 1866 3782
imp 1864 3783
+ 87 1843
s 3785
+ 3786 1
= 3787 1862
imp 3788 44
all 3789
imp 3790 44
+ 87 135
s 3792
+ 3793 1
= 3794 111
imp 3795 44
all 3796
imp 3797 44
= 3700 166
imp 3799 44
all 3800
imp 3801 44
imp 3798 3802
imp 2125 3803
imp 113 3804
imp 1835 3805
imp 3791 3806
imp 2027 3807
imp 1859 3808
imp 1861 3809
imp 2012 3810
all 3811
+ 87 1862
s 3813
+ 3814 1
= 3815 2010
imp 3816 44
all 3817
imp 3818 44
= 553 110
imp 3820 44
all 3821
imp 3822 44
+ 2010 1862
+ 3824 1
+ 110 57
= 3825 3826
imp 3827 44
all 3828
imp 3829 44
imp 3823 3830
imp 2254 3831
imp 2165 3832
imp 1998 3833
imp 3819 3834
imp 2163 3835
imp 1866 3836
imp 1864 3837
imp 2148 3838
all 3839
all 3840
+ 87 2010
s 3842
+ 3843 1
= 3844 2146
imp 3845 44
all 3846
imp 3847 44
+ 2146 2010
+ 3849 1
= 3850 169
imp 3851 44
all 3852
imp 3853 44
imp 557 3854
imp 2357 3855
imp 109 3856
imp 2131 3857
imp 3848 3858
imp 2290 3859
imp 1861 3860
imp 2012 3861
imp 2275 3862
all 3863
all 3864
all 3865
+ 87 2146
s 3867
+ 3868 1
= 3869 259
imp 3870 44
all 3871
imp 3872 44
+ 259 2146
+ 3874 1
= 3875 169
imp 3876 44
all 3877
imp 3878 44
imp 557 3879
imp 2502 3880
imp 2392 3881
imp 2260 3882
imp 3873 3883
imp 2390 3884
imp 1864 3885
imp 2148 3886
imp 2375 3887
all 3888
all 3889
all 3890
all 3891
+ 87 259
s 3893
+ 3894 1
= 3895 257
imp 3896 44
all 3897
imp 3898 44
+ 257 259
+ 3900 1
= 3901 169
imp 3902 44
all 3903
imp 3904 44
imp 557 3905
imp 2645 3906
imp 138 3907
imp 2363 3908
imp 3899 3909
imp 2536 3910
imp 2012 3911
imp 2275 3912
imp 2521 3913
all 3914
all 3915
all 3916
all 3917
all 3918
+ 87 257
s 3920
+ 3921 1
= 3922 253
imp 3923 44
all 3924
imp 3925 44
= 546 259
imp 3927 44
all 3928
imp 3929 44
+ 253 257
+ 3931 1
= 3932 169
imp 3933 44
all 3934
imp 3935 44
imp 557 3936
imp 2859 3937
imp 138 3938
imp 3930 3939
imp 3926 3940
imp 2685 3941
imp 2667 3942
imp 2375 3943
imp 2665 3944
all 3945
all 3946
all 3947
all 3948
all 3949
all 3950
+ 87 253
s 3952
+ 3953 1
= 3954 251
imp 3955 44
all 3956
imp 3957 44
+ 251 253
+ 3959 1
= 3960 169
imp 3961 44
all 3962
imp 3963 44
imp 557 3964
imp 3061 3965
imp 138 3966
imp 550 3967
imp 3958 3968
imp 2895 3969
imp 113 3970
imp 2521 3971
imp 2880 3972
all 3973
all 3974
all 3975
all 3976
all 3977
all 3978
all 3979
= 540 263
imp 3981 44
all 3982
imp 3983 44
+ 263 106
+ 3985 1
= 3986 169
imp 3987 44
all 3988
imp 3989 44
imp 557 3990
imp 3264 3991
imp 138 3992
imp 550 3993
imp 3984 3994
imp 3098 3995
imp 113 3996
imp 3085 3997
imp 3083 3998
all 3999
all 4000
all 4001
all 4002
all 4003
all 4004
all 4005
all 4006
imp 3430 564
imp 138 4008
imp 550 4009
imp 544 4010
imp 3294 4011
imp 113 4012
imp 109 4013
imp 3285 4014
all 4015
all 4016
all 4017
all 4018
all 4019
all 4020
all 4021
all 4022
all 4023
imp 3592 564
imp 138 4025
imp 550 4026
imp 544 4027
imp 3456 4028
imp 113 4029
imp 109 4030
imp 3447 4031
all 4032
all 4033
all 4034
all 4035
all 4036
all 4037
all 4038
all 4039
all 4040
all 4041
mp 584 1624 1624
spec 583 1843 4043
spec 4042 379 4044
spec 4024 1476 4045
spec 4007 1261 4046
spec 3980 102 4047
spec 3951 103 4048
spec 3919 135 4049
spec 3892 136 4050
spec 3866 57 4051
spec 3841 17 4052
spec 3812 5 4053
spec 3784 1 4054
mp 1861 4055 1624
mp 1859 4056 1624
mp 105 4057 1624
mp 1858 4058 1624
mp 3756 4059 1624
mp 3749 4060 1624
mp 138 4061 1624
mp 713 4062 1624
mp 557 4063 1624
mp 3732 3745 4064
= 240 1632
= 169 1
imp 4067 3741
spec 55 240 1624
spec 4068 1632 4069
+ 1 57
= 4071 558
= 1 136
= 1 103
refl 106
law 4075
subst 4074 106 57 1624 4076
refl 57
law 4078
subst 4073 57 106 4077 4079
= 1672 558
= 1 57
subst 1818 107 17 1624 1820
refl 17
law 4084
subst 4082 17 107 4083 4085
refl 1632
law 4087
subst 4081 107 17 4086 4088
subst 4072 106 57 4080 4089
mp 4066 4070 4090
mp 3728 4065 4091
mp 1666 3723 4092
intro 4093
= 540 136
imp 4095 44
all 4096
imp 4097 44
= 553 539
imp 4099 44
all 4100
imp 4101 44
+ 87 103
s 4103
= 3771 4104
imp 4105 44
all 4106
imp 4107 44
+ 4104 1
= 4109 5
imp 4110 44
all 4111
imp 4112 44
= 3771 5
imp 4114 44
all 4115
imp 4116 44
imp 4113 4117
imp 4108 4118
= 3794 17
imp 4120 44
all 4121
imp 4122 44
= 3794 5
imp 4124 44
all 4125
imp 4126 44
imp 53 4127
imp 4123 4128
all 4129
+ 87 107
s 4131
+ 87 17
s 4133
spec 70 4134 1624
spec 4130 4132 4135
spec 4119 57 4136
= 4134 4132
= 552 1
imp 4139 4117
spec 55 4134 1624
spec 4140 4132 4141
s 358
= 4143 539
refl 4132
law 4145
subst 4144 107 17 4086 4146
mp 4138 4142 4147
mp 4102 4137 4148
= 1672 136
imp 4150 44
all 4151
imp 4152 44
= 4109 102
imp 4154 44
all 4155
imp 4156 44
imp 1687 4113
imp 4157 4158
+ 87 102
s 4160
+ 4161 1
= 4162 17
imp 4163 44
all 4164
imp 4165 44
= 4162 5
imp 4167 44
all 4168
imp 4169 44
imp 53 4170
imp 4166 4171
all 4172
spec 70 4132 1624
spec 4173 106 4174
spec 4159 57 4175
mp 544 4176 1624
spec 1757 57 1758
mp 714 4178 1624
mp 4153 4177 4179
mp 4098 4149 4180
mp 557 4094 4181
intro 4182
mp 717 1624 1624
intro 4184
intro 4185
mp 719 1624 4186
intro 4187
dne 4188
mp 717 4183 4189
intro 4190
mp 716 1624 1624
intro 4192
intro 4193
mp 719 1624 4194
intro 4195
dne 4196
mp 716 4191 4197
intro 4198
mp 720 1624 1624
intro 4200
intro 4201
mp 722 1624 4202
intro 4203
dne 4204
mp 720 4199 4205
intro 4206
mp 715 1624 1624
intro 4208
intro 4209
mp 722 1624 4210
intro 4211
dne 4212
mp 715 4207 4213
intro 4214
mp 723 1624 1624
intro 4216
intro 4217
mp 725 1624 4218
intro 4219
dne 4220
mp 723 4215 4221
intro 4222
mp 714 1624 1624
intro 4224
intro 4225
mp 725 1624 4226
intro 4227
dne 4228
mp 714 4223 4229
intro 4230
mp 726 4231 1624
mp 1666 1624 4232
intro 4233
mp 727 3682 4234
intro 4235
dne 4236
intro 4237
mp 741 1624 1624
intro 4239
intro 4240
mp 743 1624 4241
intro 4242
dne 4243
mp 741 4238 4244
intro 4245
mp 713 1624 1624
intro 4247
intro 4248
mp 743 1624 4249
intro 4250
dne 4251
mp 713 4246 4252
intro 4253
mp 744 1624 1624
intro 4255
intro 4256
mp 746 1624 4257
intro 4258
dne 4259
mp 744 4254 4260
intro 4261
mp 138 1624 1624
intro 4263
intro 4264
mp 746 1624 4265
intro 4266
dne 4267
mp 138 4262 4268
intro 4269
mp 747 4270 1624
mp 1666 1624 4271
intro 4272
gen 4273
mp 749 1624 4274
intro 4275
dne 4276
mp 1660 1624 4277
intro 4278
gen 4279
mp 752 1624 4280
intro 4281
dne 4282
mp 1654 1624 4283
intro 4284
gen 4285
mp 755 1624 4286
intro 4287
dne 4288
mp 1647 1624 4289
intro 4290
gen 4291
mp 758 1624 4292
intro 4293
dne 4294
mp 1641 1624 4295
intro 4296
gen 4297
mp 761 1624 4298
intro 4299
dne 4300
mp 1637 1624 4301
intro 4302
gen 4303
mp 764 1631 4304
intro 4305
dne 4306
intro 4307
+ 87 110
s 4309
+ 4310 1
= 4311 107
imp 4312 44
all 4313
imp 4314 44
= 90 106
imp 4316 44
all 4317
imp 4318 44
= 7 106
imp 4320 44
all 4321
imp 4322 44
imp 4319 4323
spec 100 110 1624
spec 4324 111 4325
mp 4315 4326 1624
mp 550 4308 4327
intro 4328
intro 4329
intro 4330
intro 4331
intro 4332
intro 4333
intro 4334
intro 4335
intro 4336
intro 4337
intro 4338
gen 4339
gen 4340
gen 4341
gen 4342
gen 4343
gen 4344
gen 4345
gen 4346
gen 4347
gen 4348
intro 4349
intro 4350
intro 4351
intro 1624
mp 585 4352 4353
intro 4354
mp 537 4355 4353
intro 4356
= 7 89
imp 4358 44
all 4359
imp 4360 44
= 73 4134
imp 4362 44
all 4363
imp 4364 44
+ 4134 1
= 4366 5
imp 4367 44
all 4368
imp 4369 44
= 73 5
imp 4371 44
all 4372
imp 4373 44
imp 4370 4374
imp 4365 4375
= 194 17
imp 4377 44
all 4378
imp 4379 44
= 194 5
imp 4381 44
all 4382
imp 4383 44
imp 53 4384
imp 4380 4385
all 4386
s 1
spec 70 4388 1624
spec 4387 4143 4389
spec 4376 5 4390
= 8 88
imp 4392 44
all 4393
imp 4394 44
spec 79 1 1624
spec 78 358 4396
+ 1 87
= 4398 358
spec 4393 87 1624
spec 15 1 1624
spec 14 87 4401
mp 4399 4400 4402
intro 4403
mp 4395 4397 4404
mp 4361 4391 4405
mp 94 4406 1624
intro 4407
gen 4408
gen 4409
mp 101 4357 4410
intro 4411
= 4388 0
nz 1
law 4414
+ 5 4388
+ 5 0
= 4416 4417
+ 1 6
+ 1 0
= 4419 4420
= 6 0
imp 4421 4422
+ 1 72
= 4424 13
= 72 5
imp 4425 4426
all 4427
spec 41 4388 1624
spec 4428 0 4429
spec 4423 5 4430
+ 17 6
= 4432 1
+ 72 5
= 4434 1
+ 17 0
= 1 4436
add0 5
law 4438
refl 4417
law 4440
subst 4437 4417 5 4439 4441
subst 4435 5 4417 4442 1624
+ 87 13
= 1 4434
+ 88 1
+ 4133 5
= 4447 1
+ 87 8
+ 87 18
= 4450 358
= 25 37
spec 15 5 1624
spec 4452 1 4453
refl 4449
law 4455
subst 4451 8 13 4454 4456
+ 4133 1
+ 87 25
= 4458 4459
= 4446 4449
all 4461
spec 23 87 1624
spec 4462 5 4463
spec 4460 1 4464
subst 4448 4449 4444 4457 4465
= 4434 13
= 72 1
+ 5 87
spec 4452 87 4453
+ 17 87
= 1 4471
= 4471 1
s 4417
s 4436
= 4475 4388
refl 4474
law 4477
subst 4476 4417 5 4439 4478
addS 5 0
law 4480
subst 4473 4474 6 4479 4481
refl 4469
law 4483
subst 4472 4469 6 4482 4484
subst 4468 4469 88 4470 4485
refl 7
law 4487
subst 4467 6 88 4486 4488
subst 4435 4446 4444 4466 4489
subst 4445 7 4444 4490 4488
+ 5 358
+ 17 88
= 4493 1
+ 17 358
= 4495 4459
+ 57 8
+ 5 58
= 4497 4498
all 4499
spec 29 5 1624
spec 4500 87 4501
spec 4496 1 4502
subst 4494 4449 4444 4457 4503
= 4432 25
= 6 1
= 1 4469
= 4469 1
s 4420
= 4474 4388
add0 1
law 4511
refl 4509
law 4513
subst 4510 4420 1 4512 4514
addS 1 0
law 4516
subst 4508 4509 4388 4515 4517
refl 4398
law 4519
subst 4507 4398 4388 4518 4520
subst 4506 4398 358 4402 4521
refl 4416
law 4523
subst 4505 4388 358 4522 4524
subst 4433 4492 4444 4504 4525
subst 4433 4444 7 4491 4526
subst 4433 7 4417 4443 4527
mp 4418 4431 4528
mp 4413 4415 4529
mp 44 1624 4530
intro 4531
gen 4532
mp 83 1624 4533
intro 4534
dne 4535
intro 4536
gen 4537
mp 86 4412 4538
intro 4539
= 194 72
imp 4541 44
all 4542
imp 4543 44
spec 4542 1 1624
+ 193 5
= 4546 4388
= 1 17
+ 57 5
= 1 4549
refl 25
law 4551
subst 4550 25 5 1624 4552
refl 5
law 4554
subst 4548 5 25 4553 4555
= 4546 1
+ 87 37
s 25
s 4549
= 1 4560
= 4560 1
+ 37 87
+ 5 57
+ 4564 87
= 4565 1
+ 1 4133
= 4492 4449
spec 29 1 1624
spec 28 87 4569
spec 4568 17 4570
+ 1 4471
+ 57 87
+ 5 4573
= 4574 8
= 58 4071
spec 15 17 1624
spec 4576 87 4577
refl 4572
law 4579
subst 4575 4471 4133 4578 4580
+ 4564 1
= 4582 4498
spec 23 1 1624
spec 22 17 4584
spec 4583 87 4585
subst 4566 4572 4567 4581 4586
subst 4566 4567 4558 4571 4587
s 37
= 1 4565
+ 37 0
s 4591
+ 4564 0
s 4593
= 4594 4388
add0 37
law 4596
refl 4592
law 4598
subst 4595 4591 37 4597 4599
addS 37 0
law 4601
subst 4566 4592 4589 4600 4602
refl 4563
law 4604
subst 4590 4563 4589 4603 4605
= 4560 4388
spec 4576 1 4577
refl 4559
law 4609
subst 4607 25 37 4608 4610
subst 4562 4589 4563 4606 4611
subst 4562 4563 4558 4588 4612
subst 4561 4559 4558 4613 4610
+ 551 5
= 4615 1
+ 87 4549
= 4617 358
refl 4459
law 4619
subst 4618 25 37 4608 4620
+ 551 1
+ 87 58
= 4622 4623
spec 4462 17 4463
spec 4624 1 4625
subst 4616 4459 4558 4621 4626
= 4546 13
= 193 1
= 1 4573
= 4573 1
+ 57 0
s 4632
= 4633 4388
add0 17
law 4635
refl 4475
law 4637
subst 4634 4436 17 4636 4638
addS 17 0
law 4640
subst 4631 4475 72 4639 4641
refl 4471
law 4643
subst 4630 4471 72 4642 4644
subst 4629 4471 4133 4578 4645
refl 73
law 4647
subst 4628 72 4133 4646 4648
subst 4557 4458 4558 4627 4649
subst 4557 4558 4559 4614 4650
subst 4547 25 5 4556 4651
mp 74 4545 4652
intro 4653
mp 4544 1624 4654
intro 4655
gen 4656
mp 52 1624 4657
intro 4658
dne 4659
intro 4660
gen 4661
gen 4662
mp 80 4540 4663
intro 4664
= 1734 17
imp 4666 44
all 4667
imp 4668 44
= 1774 57
imp 4670 44
all 4671
imp 4672 44
+ 136 8
= 4674 17
spec 4671 8 1624
+ 135 18
= 4677 1
+ 136 5
= 1 4679
refl 58
law 4681
subst 4680 58 17 1624 4682
subst 4082 17 58 4683 4085
= 4677 13
+ 135 17
= 1 4686
refl 4679
law 4688
subst 4687 4679 57 1624 4689
subst 4073 57 4679 4690 4079
+ 5 136
+ 1 4692
+ 4679 1
+ 4686 5
= 1 4695
= 4695 1
+ 4692 1
+ 17 135
+ 4699 5
= 4700 1
+ 1 136
+ 5 4702
spec 4500 1 4501
spec 27 136 4704
+ 5 1734
+ 135 5
+ 17 4707
= 4708 25
+ 1 135
= 1774 4710
spec 15 136 1624
spec 4711 1 4712
refl 4706
law 4714
subst 4709 1734 4702 4713 4715
+ 4699 1
+ 17 1774
= 4717 4718
+ 4549 1
= 4720 4497
all 4721
spec 23 5 1624
spec 4722 136 4723
spec 4719 1 4724
subst 4701 4706 4703 4716 4725
subst 4701 4703 4693 4705 4726
= 4695 13
spec 4711 5 4712
refl 4694
law 4730
subst 4728 4679 4692 4729 4731
subst 4697 4698 4693 4727 4732
subst 4696 4694 4693 4733 4731
+ 136 13
+ 5 17
+ 135 4736
= 4737 1
+ 1 4679
+ 5 4686
= 4740 8
refl 4739
law 4742
subst 4741 4679 4692 4729 4743
+ 135 8
+ 5 1774
= 4745 4746
+ 111 8
+ 111 1
+ 5 4749
= 4748 4750
all 4751
spec 29 136 1624
spec 4752 1 4753
spec 4747 5 4754
subst 4738 4739 4693 4744 4755
= 4677 1774
refl 4674
law 4758
subst 4757 8 13 4454 4759
subst 4678 4735 4693 4756 4760
subst 4678 4693 4694 4734 4761
subst 4685 4679 57 4691 4762
subst 4678 58 17 4684 4763
mp 4675 4676 4764
intro 4765
mp 4673 1624 4766
intro 4767
gen 4768
mp 61 1624 4769
intro 4770
dne 4771
mp 4669 1624 4772
intro 4773
gen 4774
mp 61 1624 4775
intro 4776
dne 4777
intro 4778
intro 4779
gen 4780
gen 4781
gen 4782
mp 71 4665 4783
intro 4784
= 4417 1
spec 51 0 1624
= 4436 1
subst 4788 5 1 1624 4439
mp 4786 4787 4789
intro 4790
intro 4791
gen 4792
gen 4793
mp 56 4785 4794
intro 4795
= 4398 4388
spec 45 87 1624
= 1 6
refl 4388
law 4800
subst 4799 4388 358 4522 4801
subst 4508 358 4388 4802 4402
mp 4797 4798 4803
intro 4804
gen 4805
mp 48 4796 4806
intro 4807
= 58 25
= 57 17
imp 4809 4810
= 1734 8
imp 4812 488
all 4813
spec 35 17 1624
spec 4814 5 4815
spec 4811 1 4816
= 4549 1
= 4564 1
spec 14 5 4401
subst 4819 13 8 4820 1624
subst 4818 37 8 4821 4608
mp 31 4817 4822
intro 4823
gen 4824
gen 4825
gen 4826
mp 42 4808 4827
intro 4828
+ 17 4388
= 4830 4416
imp 4831 32
imp 33 4832
all 4833
= 4417 4420
imp 4835 49
ind 33
= 17 1
subst 4788 4420 1 4512 1624
subst 4838 4417 1 4839 4442
intro 4840
mp 4836 4837 4841
= 4559 9
inj 25 8
law 4844
+ 57 6
= 4846 1
addS 5 1
law 4848
subst 4847 4416 9 4849 1624
= 1 4846
addS 17 1
law 4852
refl 4830
law 4854
subst 4851 4830 4559 4853 4855
subst 4562 4830 9 4850 4856
mp 4843 4845 4857
mp 31 1624 4858
intro 4859
intro 4860
gen 4861
mp 4834 4842 4862
gen 4863
gen 4864
mp 36 4829 4865
intro 4866
+ 57 18
= 4868 1
+ 240 5
= 4870 1
+ 4736 1
+ 17 57
+ 4873 1
+ 17 58
= 4874 4875
spec 4722 17 4723
spec 4876 1 4877
= 4870 13
spec 4576 5 4577
refl 19
law 4881
subst 4879 18 4736 4880 4882
subst 4871 4872 26 4878 4883
= 1 4870
+ 240 1
+ 57 25
= 4886 4887
= 4694 4674
all 4889
spec 23 17 1624
spec 4890 5 4891
spec 4888 1 4892
subst 4885 19 20 4893 4882
subst 4869 19 26 4884 4894
gen 4895
gen 4896
gen 4897
mp 30 4867 4898
intro 4899
+ 18 4388
+ 17 4416
= 4901 4902
imp 21 4903
all 4904
+ 8 0
+ 5 4420
= 4906 4907
ind 21
+ 18 0
= 4910 1
= 18 25
= 1 4417
refl 4420
law 4914
subst 4913 4420 1 4512 4915
refl 8
law 4917
subst 4912 1 4420 4916 4918
add0 8
law 4920
subst 4911 8 4907 4919 4921
mp 4908 4909 4922
+ 240 6
= 4924 1
s 19
s 4870
= 4927 1
s 20
s 4868
= 4930 1
+ 17 9
s 18
+ 57 4933
= 4934 58
= 1 4432
subst 4936 4416 9 4849 4524
refl 4932
law 4938
subst 4935 9 4416 4937 4939
= 1 4934
addS 17 8
law 4942
subst 4941 4932 4929 4943 4939
subst 4931 4932 4902 4940 4944
= 4927 4388
refl 4926
law 4947
subst 4946 19 20 1624 4948
subst 4928 4929 4902 4945 4949
addS 18 1
law 4951
subst 4925 4926 4902 4950 4952
intro 4953
gen 4954
mp 4905 4923 4955
gen 4956
gen 4957
mp 24 4900 4958
intro 4959
+ 4388 5
= 4416 4961
imp 14 4962
all 4963
= 4420 2
ind 14
+ 0 5
= 1 4967
spec 3 1 1624
refl 2
law 4970
subst 4968 2 1 4969 4971
subst 4786 1 2 4972 4512
mp 4965 4966 4973
= 4933 1
s 13
+ 6 17
= 1 4977
spec 11 1 1624
spec 10 5 4979
refl 4961
law 4981
subst 4978 4961 4976 4980 4982
= 4933 4388
refl 9
law 4985
subst 4984 8 13 1624 4986
subst 4975 4976 4961 4983 4987
subst 4433 9 4961 4988 4849
intro 4989
gen 4990
mp 4964 4974 4991
gen 4992
mp 16 4960 4993
intro 4994
+ 6 4388
s 4416
= 4996 4997
imp 10 4998
all 4999
+ 4388 0
= 5001 4509
ind 10
+ 6 0
= 5004 1
= 6 4388
subst 5006 1 4420 4916 4801
add0 4388
law 5008
subst 5005 4388 4509 5007 5009
mp 5002 5003 5010
+ 72 6
= 5012 1
s 7
s 4434
= 5015 1
s 9
s 4933
= 5018 4388
refl 5017
law 5020
subst 5019 9 4416 4937 5021
= 5015 4388
refl 5014
law 5024
subst 5023 7 9 1624 5025
subst 5016 5017 4997 5022 5026
addS 6 1
law 5028
subst 5013 5014 4997 5027 5029
intro 5030
gen 5031
mp 5000 5011 5032
gen 5033
mp 12 4995 5034
intro 5035
+ 0 4388
= 5037 4388
imp 3 5038
all 5039
= 143 0
ind 3
add0 0
law 5043
mp 5041 5042 5044
+ 0 6
= 5046 1
s 2
s 4967
= 5049 4388
refl 5048
law 5051
subst 5050 2 1 1624 5052
addS 0 1
law 5054
subst 5047 5048 4388 5053 5055
intro 5056
gen 5057
mp 5040 5045 5058
mp 4 5036 5059"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n12 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n12) = n2) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n5) + n12) = n4) → False)) → False) → (((n6 * n7) = 0) → (((((n7 = 0) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n14) = (Nat.succ ((Nat.succ n6) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n6) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, ((((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) → ((((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → (((((n21 * n22) = 0) → ((((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) → (((((n23 * n24) = 0) → ((((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n7) → False)) → False) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n7) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 = n12) → ((((n9 = n13) → ((((n10 = n15) → ((n11 = n14) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ ((Nat.succ 0) + n9)) + n12) = n8) → False)) → False) → ((∀ n12 : Nat, ((((n2 + n3) + n12) = (n8 + n9)) → False)) → False)))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((n6 * n7) = 0) → (((((n7 = 0) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n14) = (Nat.succ ((Nat.succ n6) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n6) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, ((((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) → ((((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → (((((n21 * n22) = 0) → ((((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) → (((((n23 * n24) = 0) → ((((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n7) → False)) → False) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n7) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 = n12) → ((((n9 = n13) → ((((n10 = n15) → ((n11 = n14) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n3) + n12) = n2) → False)) → False) → ((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n8) → False)) → False)))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((((n14 * n15) = 0) → (((((((n15 = 0) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) + n22) = (Nat.succ ((Nat.succ n14) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n14) * n21))) + ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16)))) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n22) + n25) = n14) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n25 : Nat, ((n20 = ((n25 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n25 : Nat, ((n20 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n24)) → False)) → False) → False)) → False) → ((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((n23 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → ((((n24 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) → (((((n29 * n30) = 0) → ((((((((n25 * n2) + (n26 * n3)) + ((n0 * ((n27 * n4) + (n28 * n5))) + (n1 * ((n28 * n4) + (n27 * n5))))) + n30) = ((((n26 * n2) + (n25 * n3)) + ((n1 * ((n27 * n4) + (n28 * n5))) + (n0 * ((n28 * n4) + (n27 * n5))))) + n29)) → (((((n31 * n32) = 0) → ((((((n25 * n4) + (n26 * n5)) + ((n27 * n2) + (n28 * n3))) + n32) = ((((n26 * n4) + (n25 * n5)) + ((n28 * n2) + (n27 * n3))) + n31)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n14 = 0) → (((∀ n20 : Nat, ((((Nat.succ 0) + n20) = n15) → False)) → False) → (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) + n26) = (Nat.succ ((Nat.succ n15) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20)))) → False)) → False) → False)) → False) → ((∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n26) + n29) = n15) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n29 : Nat, ((n24 = ((n29 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n29 : Nat, ((n24 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + n28)) → False)) → False) → False)) → False) → ((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, (((∀ n35 : Nat, (((∀ n36 : Nat, ((((n27 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) → ((((n28 = ((((((n33 + n34) * (n33 + n34)) + n33) + (((n35 + n36) * (n35 + n36)) + n35)) * ((((n33 + n34) * (n33 + n34)) + n33) + (((n35 + n36) * (n35 + n36)) + n35))) + (((n33 + n34) * (n33 + n34)) + n33))) → (((((n33 * n34) = 0) → ((((((((n29 * n2) + (n30 * n3)) + ((n0 * ((n31 * n4) + (n32 * n5))) + (n1 * ((n32 * n4) + (n31 * n5))))) + n34) = ((((n30 * n2) + (n29 * n3)) + ((n1 * ((n31 * n4) + (n32 * n5))) + (n0 * ((n32 * n4) + (n31 * n5))))) + n33)) → (((((n35 * n36) = 0) → ((((((n29 * n4) + (n30 * n5)) + ((n31 * n2) + (n32 * n3))) + n36) = ((((n30 * n4) + (n29 * n5)) + ((n32 * n2) + (n31 * n3))) + n35)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n16 = n20) → ((((n17 = n21) → ((((n18 = n23) → ((n19 = n22) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → ((((((n10 = n16) → ((((n11 = n17) → ((((n12 = n18) → ((n13 = n19) → False)) → False) → False)) → False) → False)) → False) → False) → (((n10 = n17) → ((((n11 = n16) → ((((n12 = n19) → ((n13 = n18) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → ((∀ n10 : Nat, ((((n2 + n3) + n10) = (n6 + n7)) → False)) → False)))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n12) = n2)) → ((∃ n12 : Nat, (((Nat.succ n5) + n12) = n4)) → (((n6 * n7) = 0) → ((((n7 = 0) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n14 : Nat, (((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n14) = (Nat.succ ((Nat.succ n6) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))))) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n6)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)))) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, ((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) ∧ ((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ (((n21 * n22) = 0) ∧ ((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) ∧ (((n23 * n24) = 0) ∧ (((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n7)) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n7)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27))))))))))))))))))))))))) → ((n8 = n12) ∧ ((n9 = n13) ∧ ((n10 = n15) ∧ (n11 = n14)))))))))))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ 0) + n9)) + n12) = n8)) → (∃ n12 : Nat, (((n2 + n3) + n12) = (n8 + n9)))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((n6 * n7) = 0) → ((((n7 = 0) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n14 : Nat, (((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n14) = (Nat.succ ((Nat.succ n6) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))))) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n6)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)))) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, ((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) ∧ ((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ (((n21 * n22) = 0) ∧ ((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) ∧ (((n23 * n24) = 0) ∧ (((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n7)) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n7)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27))))))))))))))))))))))))) → ((n8 = n12) ∧ ((n9 = n13) ∧ ((n10 = n15) ∧ (n11 = n14)))))))))))) → ((∃ n12 : Nat, (((Nat.succ n3) + n12) = n2)) → (∃ n12 : Nat, (((Nat.succ n9) + n12) = n8))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) → ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n14 * n15) = 0) ∧ ((((n15 = 0) → (∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n22 : Nat, (((Nat.succ ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) + n22) = (Nat.succ ((Nat.succ n14) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n14) * n21))) + ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16)))))) ∧ (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n22) + n25) = n14)) → (((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n25 : Nat, (n20 = ((n25 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n25 : Nat, (n20 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n24)))) → (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((n23 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ ((n24 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) ∧ (((n29 * n30) = 0) ∧ ((((((n25 * n2) + (n26 * n3)) + ((n0 * ((n27 * n4) + (n28 * n5))) + (n1 * ((n28 * n4) + (n27 * n5))))) + n30) = ((((n26 * n2) + (n25 * n3)) + ((n1 * ((n27 * n4) + (n28 * n5))) + (n0 * ((n28 * n4) + (n27 * n5))))) + n29)) ∧ (((n31 * n32) = 0) ∧ (((((n25 * n4) + (n26 * n5)) + ((n27 * n2) + (n28 * n3))) + n32) = ((((n26 * n4) + (n25 * n5)) + ((n28 * n2) + (n27 * n3))) + n31)))))))))))))))))))))))))) ∧ ((n14 = 0) → ((∃ n20 : Nat, (((Nat.succ 0) + n20) = n15)) → (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n26 : Nat, (((Nat.succ ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) + n26) = (Nat.succ ((Nat.succ n15) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20)))))) ∧ (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n26) + n29) = n15)) → (((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n29 : Nat, (n24 = ((n29 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n29 : Nat, (n24 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + n28)))) → (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, (∃ n35 : Nat, (∃ n36 : Nat, ((n27 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) ∧ ((n28 = ((((((n33 + n34) * (n33 + n34)) + n33) + (((n35 + n36) * (n35 + n36)) + n35)) * ((((n33 + n34) * (n33 + n34)) + n33) + (((n35 + n36) * (n35 + n36)) + n35))) + (((n33 + n34) * (n33 + n34)) + n33))) ∧ (((n33 * n34) = 0) ∧ ((((((n29 * n2) + (n30 * n3)) + ((n0 * ((n31 * n4) + (n32 * n5))) + (n1 * ((n32 * n4) + (n31 * n5))))) + n34) = ((((n30 * n2) + (n29 * n3)) + ((n1 * ((n31 * n4) + (n32 * n5))) + (n0 * ((n32 * n4) + (n31 * n5))))) + n33)) ∧ (((n35 * n36) = 0) ∧ (((((n29 * n4) + (n30 * n5)) + ((n31 * n2) + (n32 * n3))) + n36) = ((((n30 * n4) + (n29 * n5)) + ((n32 * n2) + (n31 * n3))) + n35))))))))))))))))))))))))) → ((n16 = n20) ∧ ((n17 = n21) ∧ ((n18 = n23) ∧ (n19 = n22)))))))))))) ∧ ((((n10 = n16) ∧ ((n11 = n17) ∧ ((n12 = n18) ∧ (n13 = n19)))) → False) → ((n10 = n17) ∧ ((n11 = n16) ∧ ((n12 = n19) ∧ (n13 = n18)))))))))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) → (∃ n10 : Nat, (((n2 + n3) + n10) = (n6 + n7)))))))))))))))))))))))))) :=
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
