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
s 1
v n0
+ 2 3
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 11
* 3 3
* 5 13
+ 14 1
= 12 15
+ 1 3
= 17 11
imp 18 7
all 19
imp 20 7
imp 16 21
imp 10 22
all 23
all 24
all 25
imp 16 7
imp 21 27
imp 28 7
v n4
* 30 13
+ 31 1
= 12 32
imp 33 7
imp 21 34
imp 35 7
imp 36 7
all 37
imp 38 7
v n3
+ 40 3
= 41 11
imp 42 7
all 43
imp 44 7
imp 39 45
all 46
* 11 0
= 48 0
* 3 0
= 50 0
* 0 0
+ 12 52
+ 13 52
* 0 54
* 0 3
+ 56 50
* 5 57
+ 55 58
+ 53 59
+ 60 0
* 0 11
+ 62 48
* 5 54
* 0 57
+ 64 65
+ 63 66
+ 67 1
= 61 68
+ 1 0
s 70
+ 71 3
= 72 5
imp 73 7
all 74
imp 75 7
* 40 5
= 77 0
* 11 3
= 79 0
* 40 40
* 5 5
+ 81 82
+ 12 13
* 0 84
v n6
* 3 11
+ 87 79
* 86 88
+ 85 89
+ 83 90
+ 91 0
* 5 40
+ 93 77
* 86 84
* 0 88
+ 95 96
+ 94 97
+ 98 1
= 92 99
+ 1 40
s 101
+ 102 3
= 103 30
imp 104 7
all 105
imp 106 7
+ 86 0
+ 108 3
+ 30 40
= 109 110
imp 111 7
all 112
imp 113 7
imp 107 114
imp 100 115
imp 80 116
imp 78 117
all 118
all 119
all 120
all 121
imp 122 7
imp 21 123
imp 124 7
imp 125 7
imp 76 126
imp 127 7
imp 128 7
imp 69 129
imp 130 7
imp 131 7
imp 51 132
imp 133 7
imp 134 7
imp 49 135
imp 136 7
imp 47 137
imp 29 138
imp 10 139
all 140
all 141
all 142
imp 26 143"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
s 17
+ 117 1
= 118 6
imp 119 89
all 120
imp 121 89
imp 98 122
all 123
all 124
= 7 5
imp 126 89
all 127
imp 128 89
imp 129 89
all 130
= 118 5
imp 132 89
all 133
imp 134 89
imp 94 89
imp 135 136
all 137
all 138
= 1 0
imp 140 89
s 1
= 5 142
imp 143 89
all 144
imp 145 89
imp 141 146
all 147
imp 98 89
= 8 17
imp 150 89
all 151
imp 152 89
imp 149 153
all 154
all 155
= 8 0
imp 157 140
all 158
all 159
* 17 142
* 5 142
= 161 162
imp 163 37
imp 107 164
all 165
all 166
all 167
all 164
all 169
all 170
v n5
+ 172 17
v n4
+ 174 102
= 173 175
= 103 18
+ 172 1
+ 174 5
= 178 179
imp 177 180
imp 176 181
all 182
all 183
all 184
all 185
all 186
all 187
v n7
+ 189 174
v n6
+ 191 172
= 190 192
+ 189 102
+ 174 1
+ 194 195
+ 191 17
+ 172 5
+ 197 198
= 196 199
imp 177 200
imp 193 201
all 202
all 203
all 204
all 205
all 206
all 207
all 208
all 209
+ 5 17
+ 1 102
= 211 212
imp 177 213
all 214
all 215
all 216
all 217
= 59 0
* 5 5
* 1 1
+ 220 221
+ 222 0
+ 64 59
* 8 8
+ 224 225
= 223 226
imp 219 227
all 228
all 229
= 18 103
imp 177 231
all 232
all 233
all 234
all 235
* 172 5
* 174 1
+ 237 238
* 102 1
+ 69 240
+ 239 241
* 174 5
* 172 1
+ 243 244
* 102 5
+ 246 70
+ 245 247
= 242 248
imp 176 249
all 250
all 251
all 252
all 253
all 254
all 255
* 189 102
* 191 17
+ 257 258
+ 259 245
* 191 102
* 189 17
+ 261 262
+ 263 239
= 260 264
imp 177 265
imp 193 266
all 267
all 268
all 269
all 270
all 271
all 272
all 273
all 274
* 102 17
= 276 0
* 102 102
* 17 17
+ 278 279
* 174 222
* 172 224
+ 281 282
+ 280 283
+ 284 0
* 17 102
+ 286 276
* 172 222
* 174 224
+ 288 289
+ 287 290
+ 291 51
= 285 292
+ 102 17
* 294 294
* 174 225
+ 295 296
* 172 225
+ 51 298
= 297 299
imp 293 300
imp 219 301
imp 277 302
all 303
all 304
all 305
all 306
all 307
all 308
+ 51 5
s 310
+ 311 1
= 312 17
imp 313 89
all 314
imp 315 89
= 7 17
imp 317 89
all 318
imp 319 89
imp 316 320
all 321
all 322
= 5 0
imp 141 324
imp 219 325
all 326
all 327
imp 320 140
imp 219 329
all 330
all 331
s 51
+ 333 1
= 334 18
imp 335 89
all 336
imp 337 89
imp 316 338
imp 219 339
all 340
all 341
= 334 17
imp 343 89
all 344
imp 345 89
* 17 221
+ 347 51
= 220 348
+ 51 1
= 350 5
imp 351 89
all 352
imp 353 89
imp 349 354
imp 346 355
all 356
all 357
all 358
imp 359 359
imp 349 89
imp 354 361
imp 362 89
* 0 0
+ 220 364
+ 221 364
* 0 366
* 1 0
+ 48 368
* 17 369
+ 367 370
+ 365 371
+ 372 0
* 0 5
* 5 0
+ 374 375
* 17 366
* 0 369
+ 377 378
+ 376 379
+ 380 51
= 373 381
= 368 0
+ 51 0
s 384
+ 385 1
= 386 17
imp 387 89
all 388
imp 389 89
* 0 222
* 191 224
+ 391 392
+ 280 393
+ 394 0
* 191 222
* 0 224
+ 396 397
+ 287 398
+ 399 51
= 395 400
+ 51 102
s 402
+ 403 1
= 404 174
imp 405 89
all 406
imp 407 89
+ 191 0
+ 409 1
= 410 175
imp 411 89
all 412
imp 413 89
imp 408 414
imp 401 415
imp 219 416
imp 277 417
all 418
all 419
all 420
all 421
imp 422 89
imp 354 423
imp 424 89
imp 425 89
imp 390 426
imp 427 89
imp 428 89
imp 382 429
imp 430 89
imp 431 89
imp 383 432
imp 433 89
= 375 0
hyp
mul0 5
law 437
mp 435 436 438
mul0 1
law 440
mp 383 436 441
mp 382 436 436
= 386 333
imp 444 89
all 445
imp 446 89
= 334 5
imp 448 89
all 449
imp 450 89
= 386 5
imp 452 89
all 453
imp 454 89
imp 451 455
imp 447 456
imp 98 455
imp 390 458
all 459
spec 115 385 436
spec 460 333 461
spec 457 5 462
= 385 333
= 385 1
imp 465 455
spec 100 385 436
spec 466 333 467
+ 51 51
= 1 333
= 1 469
= 469 1
= 385 142
add0 51
law 474
refl 385
law 476
subst 473 384 51 475 477
addS 51 0
law 479
subst 472 385 333 478 480
refl 469
law 482
subst 471 469 333 481 483
refl 333
law 485
subst 470 333 469 484 486
subst 465 333 469 484 478
subst 465 469 333 487 488
mp 464 468 489
mp 447 463 490
= 25 17
imp 492 89
all 493
imp 494 89
= 334 102
imp 496 89
all 497
imp 498 89
imp 111 451
imp 499 500
imp 98 451
imp 346 502
all 503
spec 115 333 436
spec 504 5 505
spec 501 5 506
mp 346 507 436
= 5 5
= 17 1
imp 510 111
spec 100 5 436
spec 511 5 512
refl 5
law 514
mp 509 513 515
mp 495 508 516
mp 346 491 517
mp 390 436 518
= 350 51
imp 520 89
all 521
imp 522 89
imp 354 354
imp 523 524
= 350 17
imp 526 89
all 527
imp 528 89
imp 98 354
imp 529 530
all 531
spec 115 51 436
spec 532 51 533
spec 525 1 534
= 51 51
= 51 1
imp 537 354
spec 100 51 436
spec 538 51 539
refl 51
law 541
mp 536 540 542
mp 523 535 543
= 8 5
imp 545 89
all 546
imp 547 89
spec 532 1 533
spec 531 1 549
mp 354 550 436
= 1 1
spec 100 1 436
spec 99 1 553
refl 1
law 555
mp 552 554 556
mp 548 551 557
mp 354 544 558
mp 354 436 559
* 0 225
+ 295 561
* 191 225
+ 51 563
= 562 564
= 334 175
imp 566 89
all 567
imp 568 89
+ 563 51
= 295 570
+ 191 1
= 572 175
imp 573 89
all 574
imp 575 89
= 410 191
imp 577 89
all 578
imp 579 89
+ 189 0
+ 581 1
= 582 189
imp 583 89
all 584
imp 585 89
+ 189 1
= 587 5
imp 588 89
all 589
imp 590 89
= 582 5
imp 592 89
all 593
imp 594 89
imp 591 595
imp 586 596
v n8
+ 598 0
+ 599 1
= 600 17
imp 601 89
all 602
imp 603 89
= 600 5
imp 605 89
all 606
imp 607 89
imp 98 608
imp 604 609
all 610
+ 172 0
spec 115 612 436
spec 611 172 613
spec 597 294 614
= 612 172
= 409 1
imp 617 595
spec 100 612 436
spec 618 172 619
add0 172
law 621
mp 616 620 622
mp 580 615 623
+ 175 1
= 625 175
imp 626 89
all 627
imp 628 89
+ 172 174
= 587 630
imp 631 89
all 632
imp 633 89
+ 630 1
= 635 5
imp 636 89
all 637
imp 638 89
imp 639 591
imp 634 640
+ 598 1
= 642 17
imp 643 89
all 644
imp 645 89
= 642 5
imp 647 89
all 648
imp 649 89
imp 98 650
imp 646 651
all 652
spec 115 172 436
spec 653 294 654
spec 641 294 655
* 175 175
* 189 221
+ 658 51
= 657 659
imp 660 89
imp 354 661
imp 662 89
imp 663 89
all 664
imp 665 89
* 598 221
+ 667 51
= 220 668
imp 669 89
imp 354 670
imp 671 89
imp 672 89
all 673
imp 674 89
imp 675 591
spec 676 294 436
= 350 18
imp 678 89
all 679
imp 680 89
imp 571 89
imp 681 682
imp 683 89
spec 664 8 436
= 334 630
imp 686 89
all 687
imp 688 89
imp 660 354
imp 689 690
imp 669 354
imp 346 692
all 693
mp 359 436 436
spec 358 191 695
spec 694 294 696
spec 691 8 697
mp 569 698 436
mp 571 699 436
mp 681 436 700
mp 571 701 436
intro 702
mp 684 685 703
intro 704
mp 666 677 705
mp 576 656 706
= 294 294
= 175 1
imp 709 639
spec 100 294 436
spec 710 294 711
refl 294
law 713
mp 708 712 714
mp 629 707 715
mp 576 624 716
intro 717
= 657 1
* 18 18
* 0 720
+ 657 721
= 722 1
* 189 720
+ 51 724
= 725 1
* 1 191
* 1 727
* 5 191
* 1 729
* 5 729
+ 730 731
+ 730 732
+ 728 733
+ 51 734
+ 724 51
= 1 736
= 736 1
+ 734 51
* 5 189
* 5 740
* 17 189
* 5 742
* 17 742
+ 743 744
+ 743 745
+ 741 746
+ 747 51
= 748 1
+ 51 733
+ 728 750
+ 741 350
+ 741 1
+ 51 753
= 752 754
* 17 598
* 17 756
+ 757 8
+ 757 1
+ 5 759
= 758 760
all 761
spec 34 728 436
spec 762 51 763
spec 755 733 764
+ 733 51
+ 728 766
+ 746 51
+ 741 768
= 769 753
= 768 1
+ 51 732
+ 730 772
+ 743 350
+ 743 1
+ 51 775
= 774 776
* 102 598
* 17 778
+ 779 8
+ 779 1
+ 5 781
= 780 782
all 783
spec 34 730 436
spec 784 51 785
spec 777 732 786
+ 732 51
+ 730 788
+ 745 51
+ 743 790
= 791 775
= 790 1
+ 51 731
+ 730 794
spec 777 731 786
+ 731 51
+ 730 797
+ 744 51
+ 743 799
= 800 775
+ 744 1
+ 1 744
= 802 803
spec 15 731 436
spec 804 51 805
refl 798
law 807
subst 801 797 794 806 808
+ 745 1
+ 743 802
= 810 811
+ 779 5
+ 813 1
= 814 780
all 815
spec 23 730 436
spec 816 731 817
spec 812 51 818
subst 793 798 795 809 819
subst 793 795 772 796 820
refl 789
law 822
subst 792 788 772 821 823
+ 746 1
+ 743 810
= 825 826
spec 816 732 817
spec 827 51 828
subst 771 789 773 824 829
subst 771 773 750 787 830
refl 767
law 832
subst 770 766 750 831 833
+ 747 1
+ 741 825
= 835 836
+ 757 5
+ 838 1
= 839 758
all 840
spec 23 728 436
spec 841 733 842
spec 837 51 843
subst 749 767 751 834 844
subst 749 751 735 765 845
+ 1 51
= 736 847
= 724 1
+ 64 220
+ 64 850
+ 221 851
* 191 852
* 5 17
+ 854 279
+ 854 855
+ 220 856
* 189 857
= 858 1
* 191 221
* 191 851
+ 860 861
* 189 220
* 189 856
+ 863 864
= 865 1
+ 728 861
+ 741 864
= 868 753
= 864 1
* 191 64
* 191 850
+ 871 872
* 189 854
* 189 855
+ 874 875
= 876 1
+ 730 872
+ 743 875
= 879 775
= 875 1
* 191 220
+ 871 882
* 189 279
+ 874 884
= 885 1
+ 730 882
+ 743 884
= 888 775
= 884 1
* 191 5
* 5 891
* 17 262
= 893 70
* 189 1
* 1 189
= 895 896
spec 66 191 436
spec 897 5 898
refl 892
law 900
subst 894 891 729 899 901
* 729 5
* 742 1
* 17 895
= 904 905
* 246 1
* 102 59
= 907 908
all 909
spec 86 5 436
spec 910 191 911
spec 906 5 912
* 891 5
* 262 17
* 1 17
= 915 916
refl 914
law 918
subst 917 891 729 899 919
= 1 915
* 262 1
* 189 70
= 922 923
* 598 5
* 925 1
* 598 59
= 926 927
all 928
spec 86 191 436
spec 929 5 930
spec 924 5 931
subst 921 914 882 932 919
subst 890 914 903 920 933
subst 890 903 892 913 934
subst 890 892 731 902 935
refl 887
law 937
subst 889 882 731 936 938
+ 1 884
= 885 940
= 874 1
* 1 891
* 5 262
= 944 59
refl 943
law 946
subst 945 891 729 899 947
* 727 5
* 740 1
* 5 895
= 950 951
spec 86 1 436
spec 85 191 953
spec 952 5 954
* 191 1
* 956 5
* 189 5
* 958 17
= 959 916
spec 897 1 898
refl 957
law 962
subst 960 956 727 961 963
= 1 959
* 958 1
* 189 59
= 966 967
spec 929 1 930
spec 968 5 969
subst 965 957 871 970 963
subst 942 957 949 964 971
subst 942 949 943 955 972
subst 942 943 730 948 973
refl 883
law 975
subst 941 871 730 974 976
subst 886 887 732 939 977
+ 854 1
* 189 979
+ 874 895
= 980 981
* 598 8
* 598 1
+ 925 984
= 983 985
all 986
spec 74 191 436
spec 987 64 988
spec 982 220 989
subst 881 883 732 978 990
refl 878
law 992
subst 880 872 732 991 993
+ 1 875
= 876 995
refl 873
law 997
subst 996 871 730 974 998
subst 877 878 733 994 999
spec 982 850 989
subst 870 873 733 1000 1001
refl 867
law 1003
subst 869 861 733 1002 1004
+ 1 864
= 865 1006
= 863 1
* 1 956
* 5 958
= 1010 59
refl 1009
law 1012
subst 1011 956 727 961 1013
* 727 1
spec 952 1 954
* 956 1
* 958 5
= 1018 64
refl 1017
law 1020
subst 1019 956 727 961 1021
= 1 1018
spec 968 1 969
subst 1023 1017 860 1024 1021
subst 1008 1017 1015 1022 1025
subst 1008 1015 1009 1016 1026
subst 1008 1009 728 1014 1027
refl 862
law 1029
subst 1007 860 728 1028 1030
subst 866 867 734 1005 1031
+ 220 1
* 189 1033
+ 863 895
= 1034 1035
spec 987 221 988
spec 1036 851 1037
subst 859 862 734 1032 1038
= 724 895
= 720 1
* 13 13
* 211 211
= 1043 1
+ 221 64
+ 1045 850
+ 220 854
+ 1047 1
+ 220 979
= 1048 1049
+ 279 5
+ 1051 1
+ 279 8
= 1052 1053
all 1054
spec 23 221 436
spec 1055 64 1056
spec 1050 850 1057
* 1 13
* 5 13
+ 1059 1060
* 5 211
* 17 211
+ 1062 1063
= 1064 1
+ 1045 1060
+ 1047 1063
= 1067 1048
= 1063 1
+ 59 220
+ 69 279
+ 1 279
= 1071 1072
= 70 916
spec 66 5 436
spec 1074 1 1075
refl 1070
law 1077
subst 1073 59 64 1076 1078
* 102 8
+ 246 240
= 1080 1081
all 1082
spec 74 5 436
spec 1083 1 1084
spec 72 5 1085
subst 1069 1070 850 1079 1086
refl 1066
law 1088
subst 1068 1060 850 1087 1089
+ 1 1063
= 1064 1091
* 5 8
+ 220 59
= 1093 1094
spec 74 1 436
spec 73 1 1096
spec 1095 5 1097
refl 1061
law 1099
subst 1092 1059 1045 1098 1100
subst 1065 1066 1046 1090 1101
* 211 1
+ 59 70
= 1103 1104
spec 80 1 436
spec 79 5 1106
spec 1105 13 1107
subst 1044 1061 1046 1102 1108
subst 1044 1046 852 1058 1109
* 13 8
* 211 18
= 1112 1103
= 25 42
spec 15 5 436
spec 1114 1 1115
refl 1111
law 1117
subst 1113 8 13 1116 1118
* 1 18
= 720 1120
refl 225
law 1122
subst 1121 8 13 1116 1123
subst 1041 1111 1042 1119 1124
subst 1041 1042 852 1110 1125
refl 563
law 1127
subst 1040 225 852 1126 1128
subst 849 853 734 1039 1129
refl 570
law 1131
subst 848 563 734 1130 1132
subst 738 739 735 846 1133
subst 737 570 735 1134 1132
= 725 350
refl 564
law 1137
subst 1136 563 734 1130 1138
subst 726 735 570 1135 1139
subst 723 564 570 1140 436
+ 286 278
+ 286 1142
+ 279 1143
= 1 722
+ 1144 0
add0 1144
law 1147
+ 1144 561
* 102 174
* 174 174
+ 1150 1151
+ 1150 1152
+ 278 1153
+ 1154 721
+ 1154 1
= 1155 1156
= 721 1
* 0 852
spec 49 852 436
= 721 48
refl 561
law 1162
subst 1161 225 852 1126 1163
subst 1158 1159 0 1160 1164
refl 1149
law 1166
subst 1157 561 0 1165 1167
+ 1 721
= 722 1169
+ 17 102
* 1171 1171
+ 102 174
* 1173 1173
= 1174 1
+ 279 286
+ 1176 1142
+ 278 1150
+ 1178 1
+ 1150 1
+ 278 1180
= 1179 1181
+ 1151 5
+ 1183 1
+ 1151 8
= 1184 1185
all 1186
spec 23 279 436
spec 1187 286 1188
spec 1182 1142 1189
* 17 1171
* 102 1171
+ 1191 1192
* 102 1173
* 174 1173
+ 1194 1195
= 1196 1
+ 1176 1192
+ 1178 1195
= 1199 1179
= 1195 1
+ 276 278
* 174 102
+ 1203 1151
+ 1 1151
= 1204 1205
* 1 174
= 238 1207
spec 66 102 436
spec 1208 17 1209
refl 1202
law 1211
subst 1206 276 286 1210 1212
* 174 103
+ 1203 238
= 1214 1215
* 172 8
+ 237 244
= 1217 1218
all 1219
spec 74 102 436
spec 1220 17 1221
spec 1216 102 1222
subst 1201 1202 1142 1213 1223
refl 1198
law 1225
subst 1200 1192 1142 1224 1226
+ 1 1195
= 1196 1228
* 102 103
+ 278 240
= 1230 1231
* 174 8
+ 243 238
= 1233 1234
all 1235
spec 74 17 436
spec 1236 17 1237
spec 1232 102 1238
refl 1193
law 1240
subst 1229 1191 1176 1239 1241
subst 1197 1198 1177 1227 1242
* 1173 1
+ 240 238
= 1244 1245
* 179 1
+ 238 59
= 1247 1248
all 1249
spec 80 17 436
spec 1250 102 1251
spec 1246 1171 1252
subst 1175 1193 1177 1243 1253
subst 1175 1177 1144 1190 1254
* 1171 294
* 1173 175
= 1257 1244
+ 1 174
= 195 1259
spec 15 102 436
spec 1260 17 1261
refl 1256
law 1263
subst 1258 294 1171 1262 1264
* 1 175
= 657 1266
refl 295
law 1268
subst 1267 294 1171 1262 1269
subst 719 1256 1172 1265 1270
subst 719 1172 1144 1255 1271
refl 562
law 1273
subst 1170 295 1144 1272 1274
subst 723 1149 1146 1168 1275
subst 723 1146 1144 1148 1276
subst 1145 562 1144 1277 1274
subst 719 1144 562 1278 1272
subst 719 562 570 1141 1279
mp 571 718 1280
intro 1281
= 238 0
= 312 172
imp 1284 89
all 1285
imp 1286 89
= 334 198
imp 1288 89
all 1289
imp 1290 89
imp 1287 1291
imp 1283 1292
spec 341 102 436
spec 1293 17 1294
mp 277 1295 436
mp 408 1296 436
mp 569 1282 1297
intro 1298
= 1203 0
= 70 0
+ 1151 278
+ 279 221
* 0 1303
+ 916 70
* 189 1305
+ 1304 1306
+ 1302 1307
+ 1308 0
+ 1150 1203
* 189 1303
* 0 1305
+ 1311 1312
+ 1310 1313
+ 1314 51
= 1309 1315
* 25 25
* 0 1317
+ 657 1318
* 189 1317
+ 51 1320
= 1319 1321
imp 1316 1322
imp 1301 1323
imp 1300 1324
* 172 174
= 1326 0
* 172 172
+ 1328 1151
* 598 224
+ 391 1330
+ 1329 1331
+ 1332 0
* 174 172
+ 1334 1326
* 598 222
+ 1336 397
+ 1335 1337
+ 1338 51
= 1333 1339
* 630 630
+ 1341 561
* 598 225
+ 51 1343
= 1342 1344
imp 1340 1345
imp 219 1346
imp 1327 1347
all 1348
= 258 0
* 191 191
+ 1351 279
v n9
* 1353 224
+ 391 1354
+ 1352 1355
+ 1356 0
* 17 191
+ 1358 258
* 1353 222
+ 1360 397
+ 1359 1361
+ 1362 51
= 1357 1363
* 197 197
+ 1365 561
* 1353 225
+ 51 1367
= 1366 1368
imp 1364 1369
imp 219 1370
imp 1350 1371
all 1372
all 1373
v n10
* 1375 224
+ 391 1376
+ 280 1377
+ 1378 0
* 1375 222
+ 1380 397
+ 287 1381
+ 1382 51
= 1379 1383
* 1375 225
+ 51 1385
= 562 1386
imp 1384 1387
imp 219 1388
imp 277 1389
all 1390
all 1391
all 1392
v n11
* 1394 224
+ 281 1395
+ 280 1396
+ 1397 0
* 1394 222
+ 1399 289
+ 287 1400
+ 1401 51
= 1398 1402
* 1394 225
+ 51 1404
= 297 1405
imp 1403 1406
imp 219 1407
imp 277 1408
all 1409
all 1410
all 1411
all 1412
spec 308 191 436
spec 1413 0 1414
spec 1393 102 1415
spec 1374 17 1416
spec 1349 5 1417
spec 1325 1 1418
mp 277 1419 436
mp 219 1420 436
mp 401 1421 436
mp 565 1299 1422
intro 1423
intro 1424
intro 1425
intro 1426
gen 1427
gen 1428
gen 1429
gen 1430
mp 422 560 1431
intro 1432
mp 425 519 1433
intro 1434
mp 428 443 1435
intro 1436
mp 431 442 1437
intro 1438
mp 434 439 1439
intro 1440
intro 1441
+ 279 364
* 0 365
* 102 376
+ 1444 1445
+ 1443 1446
+ 1447 0
= 1448 1
= 279 1
* 102 220
+ 1451 51
= 1452 1
* 1 916
+ 51 1454
* 0 17
* 17 0
+ 1456 1457
* 102 365
* 0 376
+ 1459 1460
+ 1458 1461
+ 1462 51
= 1 1463
= 1463 1
+ 1454 51
* 5 102
* 5 1467
+ 1468 1
+ 1 1468
= 1469 1470
spec 15 1454 436
spec 1471 51 1472
= 1463 847
= 1462 1
+ 0 1454
spec 3 1454 436
+ 0 379
+ 0 1461
= 1479 2
= 1461 1
+ 1454 0
add0 1454
law 1483
+ 1454 378
+ 1468 1460
= 1486 1469
= 1460 1
mul0 0
law 1489
= 1460 48
= 376 1
+ 0 0
add0 0
law 1494
+ 0 368
+ 0 375
= 1497 2
refl 1496
law 1499
subst 1498 368 0 441 1500
+ 1 375
= 376 1502
spec 49 1 436
refl 369
law 1505
subst 1503 48 0 1504 1506
subst 1492 1496 1493 1501 1507
subst 1492 1493 0 1495 1508
refl 378
law 1510
subst 1491 369 0 1509 1511
subst 1488 364 0 1490 1512
refl 1485
law 1514
subst 1487 378 0 1513 1515
+ 1 1460
= 1461 1517
= 1459 1
= 1451 1
* 1 70
* 5 246
= 1522 59
* 1 102
= 240 1524
spec 66 17 436
spec 1525 1 1526
refl 1521
law 1528
subst 1523 70 916 1527 1529
* 916 1
* 1467 1
* 5 240
= 1532 1533
spec 85 17 953
spec 1534 1 1535
* 70 1
* 246 5
= 1538 64
refl 1537
law 1540
subst 1539 70 916 1527 1541
= 1 1538
* 243 1
* 174 59
= 1544 1545
all 1546
spec 86 17 436
spec 1547 1 1548
spec 909 1 1549
subst 1543 1537 347 1550 1541
subst 1520 1537 1531 1542 1551
subst 1520 1531 1521 1536 1552
subst 1520 1521 1454 1530 1553
= 1459 240
= 365 1
+ 221 0
add0 221
law 1558
= 365 1033
refl 366
law 1561
subst 1560 364 0 1490 1562
subst 1556 1557 221 1559 1563
refl 377
law 1565
subst 1555 366 221 1564 1566
subst 1519 347 1454 1554 1567
refl 379
law 1569
subst 1518 377 1454 1568 1570
subst 1481 1485 1482 1516 1571
subst 1481 1482 1454 1484 1572
refl 1478
law 1574
subst 1480 379 1454 1573 1575
+ 1 1461
= 1462 1577
= 1458 1
+ 0 1457
= 1580 2
refl 1497
law 1582
subst 1581 375 0 438 1583
+ 1 1457
= 1458 1585
spec 49 5 436
refl 376
law 1588
subst 1586 374 0 1587 1589
subst 1579 1497 1493 1584 1590
subst 1579 1493 0 1495 1591
refl 380
law 1593
subst 1578 376 0 1592 1594
subst 1475 1478 1476 1576 1595
subst 1475 1476 1454 1477 1596
refl 381
law 1598
subst 1474 380 1454 1597 1599
subst 1465 1466 1455 1473 1600
subst 1464 381 1455 1601 1599
= 1452 847
refl 348
law 1604
subst 1603 347 1454 1554 1605
subst 1453 1466 1455 1473 1606
subst 1453 1455 381 1602 1607
subst 1450 348 381 1608 436
+ 220 0
add0 220
law 1611
+ 1 0
= 1448 1613
= 1447 1
+ 220 371
+ 279 1446
+ 279 1
= 1617 1618
= 1446 1
+ 0 370
+ 0 1445
= 1622 2
= 1445 1
mul0 17
law 1625
= 1445 240
refl 370
law 1628
subst 1627 369 0 1509 1629
subst 1624 1457 0 1626 1630
refl 1621
law 1632
subst 1623 370 0 1631 1633
+ 1 1445
= 1446 1635
= 1444 1
* 0 221
spec 49 221 436
= 1444 48
refl 367
law 1641
subst 1640 366 221 1564 1642
subst 1637 1638 0 1639 1643
refl 371
law 1645
subst 1636 367 0 1644 1646
subst 1620 1621 1493 1634 1647
subst 1620 1493 0 1495 1648
refl 1616
law 1650
subst 1619 371 0 1649 1651
+ 1 1446
= 1447 1653
= 1443 1
= 1443 1618
refl 365
law 1657
subst 1656 364 0 1490 1658
subst 1655 1610 220 1612 1659
refl 372
law 1661
subst 1654 365 220 1660 1662
subst 1615 1616 1610 1652 1663
subst 1615 1610 220 1612 1664
refl 373
law 1666
subst 1614 372 220 1665 1667
subst 1449 1610 220 1612 1668
subst 1449 220 381 1609 1669
mp 382 1442 1670
intro 1671
mp 349 436 436
intro 1673
intro 1674
mp 362 436 1675
intro 1676
dne 1677
mp 349 1672 1678
intro 1679
mp 354 436 436
intro 1681
intro 1682
mp 362 436 1683
intro 1684
dne 1685
mp 354 1680 1686
intro 1687
mp 363 1688 436
intro 1689
intro 1690
intro 1691
gen 1692
gen 1693
gen 1694
intro 1695
intro 1696
intro 436
mp 360 1697 1698
intro 1699
= 312 18
imp 1701 89
all 1702
imp 1703 89
= 334 311
imp 1705 89
all 1706
imp 1707 89
+ 51 17
s 1709
= 334 1710
imp 1711 89
all 1712
imp 1713 89
+ 1710 1
= 1715 5
imp 1716 89
all 1717
imp 1718 89
imp 1719 451
imp 1714 1720
s 350
spec 504 1722 505
spec 1721 8 1723
= 333 1722
= 333 1
imp 1726 451
spec 100 333 436
spec 1727 1722 1728
= 1 5
subst 1730 1 0 436 556
= 1 385
subst 1732 385 469 488 477
subst 1726 469 385 1733 484
subst 1725 0 1 1731 1734
mp 1725 1729 1735
mp 1708 1724 1736
= 25 18
imp 1738 89
all 1739
imp 1740 89
= 1715 102
imp 1742 89
all 1743
imp 1744 89
imp 111 1719
imp 1745 1746
= 404 17
imp 1748 89
all 1749
imp 1750 89
= 404 5
imp 1752 89
all 1753
imp 1754 89
imp 98 1755
imp 1751 1756
all 1757
spec 115 1722 436
spec 1758 5 1759
spec 1747 8 1760
mp 316 1761 436
= 5 8
spec 511 8 512
= 17 25
+ 17 0
= 1 1766
+ 5 0
add0 5
law 1769
refl 1768
law 1771
subst 1767 1768 5 1770 1772
subst 1765 0 1 1731 1773
mp 1763 1764 1774
mp 1741 1762 1775
mp 1704 1737 1776
intro 1777
= 7 102
imp 1779 89
all 1780
imp 1781 89
imp 1782 140
imp 1301 1783
spec 331 5 436
spec 1784 1 1785
mp 219 1786 436
mp 320 1787 436
mp 140 1778 1788
intro 1789
= 312 102
imp 1791 89
all 1792
imp 1793 89
imp 1794 1782
spec 322 5 436
spec 1795 1 1796
mp 316 1797 436
mp 320 1790 1798
intro 1799
intro 1800
gen 1801
gen 1802
mp 342 1700 1803
intro 1804
imp 324 89
= 64 0
spec 327 1 436
spec 326 5 1808
= 854 1
= 1 69
refl 59
law 1812
subst 1811 59 64 1076 1813
subst 1810 59 0 436 1814
mp 1807 1809 1815
= 0 5
= 0 1
imp 1818 89
imp 354 1819
spec 138 0 436
spec 1820 5 1821
= 350 6
imp 1823 89
all 1824
imp 1825 89
= 350 117
imp 1827 89
all 1828
imp 1829 89
imp 135 354
imp 1830 1831
spec 532 142 533
spec 1832 5 1833
imp 92 1826
spec 124 0 436
spec 1835 1 1836
spec 92 1 436
mp 92 1837 1838
mp 1826 1834 1839
mp 320 1840 436
mp 529 1822 1841
= 1 17
subst 1843 5 0 436 515
mp 1817 1842 1844
intro 1845
mp 1806 1816 1846
intro 1847
intro 1848
gen 1849
gen 1850
mp 332 1805 1851
intro 1852
spec 147 1 436
mp 141 1854 436
= 17 0
* 0 142
= 161 1857
* 102 142
= 1859 1857
= 102 0
imp 1860 1861
* 174 142
= 1863 162
= 174 5
imp 1864 1865
all 1866
spec 170 17 436
spec 1867 0 1868
spec 1862 1 1869
mp 1858 1870 436
intro 1871
* 102 6
= 1873 1
= 276 1
* 0 6
= 1 1876
spec 49 142 436
refl 1857
law 1879
subst 1877 1857 0 1878 1880
subst 1875 0 1857 1881 436
= 1873 240
subst 1843 5 142 436 515
refl 161
law 1885
subst 1883 142 5 1884 1886
subst 1874 69 1857 1882 1887
mp 1858 1872 1888
mp 1856 436 1889
intro 1890
gen 1891
mp 145 1855 1892
intro 1893
dne 1894
intro 1895
intro 1896
gen 1897
gen 1898
mp 328 1853 1899
intro 1900
= 7 311
imp 1902 89
all 1903
imp 1904 89
= 118 1710
imp 1906 89
all 1907
imp 1908 89
imp 1719 135
imp 1909 1910
s 102
+ 1912 1
= 1913 17
imp 1914 89
all 1915
imp 1916 89
= 1913 5
imp 1918 89
all 1919
imp 1920 89
imp 98 1921
imp 1917 1922
all 1923
spec 115 142 436
spec 1924 1722 1925
spec 1911 5 1926
= 8 310
imp 1928 89
all 1929
imp 1930 89
spec 124 1 436
spec 123 350 1932
= 847 350
spec 1929 51 436
spec 15 1 436
spec 14 51 1936
mp 1934 1935 1937
intro 1938
mp 1931 1933 1939
mp 1905 1927 1940
mp 316 1941 436
intro 1942
gen 1943
gen 1944
mp 323 1901 1945
intro 1946
* 172 720
+ 657 1948
= 1949 1
* 172 0
+ 296 1951
+ 295 1952
+ 1953 0
* 191 0
+ 1948 1955
+ 657 1956
+ 1957 0
= 1958 1
* 174 0
+ 298 1960
+ 0 1961
+ 1962 51
* 191 720
+ 1964 1951
+ 0 1965
+ 1966 51
= 1967 1
* 1 172
* 1 1969
* 5 172
* 1 1971
* 5 1971
+ 1972 1973
+ 1972 1974
+ 1970 1975
+ 51 1976
+ 51 1964
= 1 1978
= 1978 350
= 1964 1
* 172 852
* 191 857
= 1983 1
* 172 221
* 172 851
+ 1985 1986
* 191 856
+ 882 1988
= 1989 1
+ 1970 1986
+ 731 1988
+ 731 1
= 1992 1993
= 1988 1
* 172 64
* 172 850
+ 1996 1997
* 191 854
* 191 855
+ 1999 2000
= 2001 1
+ 1972 1997
* 5 1358
+ 2004 2000
+ 2004 1
= 2005 2006
= 2000 1
* 172 220
+ 1996 2009
* 191 279
+ 1999 2011
= 2012 1
+ 1972 2009
+ 2004 2011
= 2015 2006
= 2011 1
* 5 237
* 17 258
= 2019 70
= 956 727
spec 66 172 436
spec 2021 5 2022
refl 2018
law 2024
subst 2020 237 1971 2023 2025
* 1971 5
* 1358 1
* 17 956
= 2028 2029
spec 910 172 911
spec 2030 5 2031
* 237 5
* 258 17
= 2034 916
refl 2033
law 2036
subst 2035 237 1971 2023 2037
= 1 2034
* 258 1
* 191 70
= 2040 2041
all 968
spec 86 172 436
spec 2043 5 2044
spec 2042 5 2045
subst 2039 2033 2009 2046 2037
subst 2017 2033 2027 2038 2047
subst 2017 2027 2018 2032 2048
subst 2017 2018 1973 2026 2049
refl 2014
law 2051
subst 2016 2009 1973 2050 2052
+ 1 2011
= 2012 2054
= 1999 1
* 1 237
* 5 258
= 2058 59
refl 2057
law 2060
subst 2059 237 1971 2023 2061
* 1969 5
* 729 1
* 5 956
= 2064 2065
spec 85 172 953
spec 2066 5 2067
* 244 5
* 891 17
= 2070 916
spec 2021 1 2022
refl 2069
law 2073
subst 2071 244 1969 2072 2074
= 1 2070
* 891 1
* 191 59
= 2077 2078
spec 2043 1 2044
spec 2079 5 2080
subst 2076 2069 1996 2081 2074
subst 2056 2069 2063 2075 2082
subst 2056 2063 2057 2068 2083
subst 2056 2057 1972 2062 2084
refl 2010
law 2086
subst 2055 1996 1972 2085 2087
subst 2013 2014 1974 2053 2088
* 191 979
+ 1999 956
= 2090 2091
* 189 8
+ 958 895
= 2093 2094
all 2095
spec 74 172 436
spec 2096 64 2097
spec 2092 220 2098
subst 2008 2010 1974 2089 2099
refl 2003
law 2101
subst 2007 1997 1974 2100 2102
+ 1 2000
= 2001 2104
refl 1998
law 2106
subst 2105 1996 1972 2085 2107
subst 2002 2003 1975 2103 2108
spec 2092 850 2098
subst 1995 1998 1975 2109 2110
refl 1991
law 2112
subst 1994 1986 1975 2111 2113
+ 1 1988
= 1989 2115
= 882 1
* 1 244
= 892 59
refl 2118
law 2120
subst 2119 244 1969 2072 2121
* 1969 1
spec 2066 1 2067
* 244 1
= 914 64
refl 2125
law 2127
subst 2126 244 1969 2072 2128
= 1 914
spec 2079 1 2080
subst 2130 2125 1985 2131 2128
subst 2117 2125 2123 2129 2132
subst 2117 2123 2118 2124 2133
subst 2117 2118 1970 2122 2134
refl 1987
law 2136
subst 2116 1985 1970 2135 2137
subst 1990 1991 1976 2114 2138
* 191 1033
+ 882 956
= 2140 2141
spec 2096 221 2097
spec 2142 851 2143
subst 1984 1987 1976 2139 2144
= 1964 956
refl 298
law 2147
subst 2146 225 852 1126 2148
subst 1981 1982 1976 2145 2149
refl 299
law 2151
subst 1980 298 1976 2150 2152
subst 1979 299 1977 2153 2152
+ 1976 51
* 17 1358
+ 2004 2156
+ 2004 2157
+ 731 2158
+ 2159 51
= 2160 1
+ 51 1975
+ 1970 2162
+ 731 350
+ 51 1993
= 2164 2165
+ 744 8
+ 5 802
= 2167 2168
all 2169
spec 34 1970 436
spec 2170 51 2171
spec 2166 1975 2172
+ 1975 51
+ 1970 2174
+ 2158 51
+ 731 2176
= 2177 1993
= 2176 1
+ 51 1974
+ 1972 2180
+ 2004 350
+ 51 2006
= 2182 2183
* 102 189
* 17 2185
+ 2186 8
+ 2186 1
+ 5 2188
= 2187 2189
all 2190
spec 34 1972 436
spec 2191 51 2192
spec 2184 1974 2193
+ 1974 51
+ 1972 2195
+ 2157 51
+ 2004 2197
= 2198 2006
= 2197 1
+ 51 1973
+ 1972 2201
spec 2184 1973 2193
+ 1973 51
+ 1972 2204
+ 2156 51
+ 2004 2206
= 2207 2006
+ 2156 1
+ 1 2156
= 2209 2210
spec 15 1973 436
spec 2211 51 2212
refl 2205
law 2214
subst 2208 2204 2201 2213 2215
+ 2157 1
+ 2004 2209
= 2217 2218
+ 2186 5
+ 2220 1
= 2221 2187
all 2222
spec 23 1972 436
spec 2223 1973 2224
spec 2219 51 2225
subst 2200 2205 2202 2216 2226
subst 2200 2202 2180 2203 2227
refl 2196
law 2229
subst 2199 2195 2180 2228 2230
+ 2158 1
+ 2004 2217
= 2232 2233
spec 2223 1974 2224
spec 2234 51 2235
subst 2179 2196 2181 2231 2236
subst 2179 2181 2162 2194 2237
refl 2175
law 2239
subst 2178 2174 2162 2238 2240
+ 2159 1
+ 731 2232
= 2242 2243
+ 744 5
+ 2245 1
= 2246 2167
all 2247
spec 23 1970 436
spec 2248 1975 2249
spec 2244 51 2250
subst 2161 2175 2163 2241 2251
subst 2161 2163 1977 2173 2252
= 1967 847
= 1966 1
+ 0 1976
spec 3 1976 436
= 1966 2
= 1965 1
+ 1976 0
add0 1976
law 2261
+ 1976 1960
+ 2159 1951
= 2264 2242
mul0 174
law 2266
refl 2263
law 2268
subst 2265 1960 0 2267 2269
+ 1 1951
= 1965 2271
refl 1961
law 2273
subst 2272 298 1976 2150 2274
subst 2259 2263 2260 2270 2275
subst 2259 2260 1976 2262 2276
refl 1962
law 2278
subst 2258 1961 1976 2277 2279
subst 2255 2256 1976 2257 2280
refl 1963
law 2282
subst 2254 1962 1976 2281 2283
subst 1968 2155 1977 2253 2284
subst 1968 1977 299 2154 2285
+ 1953 291
+ 1962 284
= 2287 2288
+ 279 220
* 191 2290
+ 854 69
* 172 2292
+ 2291 2293
+ 1310 2294
+ 1957 2295
* 172 2290
* 191 2292
+ 2297 2298
+ 1302 2299
+ 1966 2300
= 2296 2301
+ 2300 1
+ 2295 51
= 2303 2304
+ 1957 1
= 2306 1967
imp 2305 2307
imp 2302 2308
* 191 295
* 189 0
+ 2310 2311
+ 1341 2312
* 189 280
* 191 287
+ 2314 2315
+ 1335 2316
+ 2313 2317
* 189 295
+ 2319 1955
+ 0 2320
* 191 280
* 189 287
+ 2322 2323
+ 1329 2324
+ 2321 2325
= 2318 2326
+ 2325 1
+ 2317 5
= 2328 2329
+ 2313 1
+ 2321 5
= 2331 2332
imp 2330 2333
imp 2327 2334
all 2335
* 192 192
* 189 657
* 598 0
+ 2338 2339
+ 2337 2340
+ 2341 17
* 598 657
+ 2343 2311
+ 0 2344
+ 1351 1328
* 189 1302
* 598 1310
+ 2347 2348
+ 2346 2349
+ 2345 2350
= 2342 2351
+ 2350 1
= 2353 18
+ 2341 1
+ 2345 5
= 2355 2356
imp 2354 2357
imp 2352 2358
all 2359
all 2360
+ 189 191
* 2362 2362
* 598 1341
* 1353 0
+ 2364 2365
+ 2363 2366
+ 2367 17
* 1353 1341
+ 2369 2339
+ 0 2370
+ 2371 102
= 2368 2372
+ 2367 1
+ 2371 5
= 2374 2375
imp 177 2376
imp 2373 2377
all 2378
all 2379
all 2380
+ 598 189
* 2382 2382
* 1353 2337
* 1375 0
+ 2384 2385
+ 2383 2386
+ 2387 17
= 2388 175
+ 2387 1
= 2390 179
imp 177 2391
imp 2389 2392
all 2393
all 2394
all 2395
all 2396
spec 187 1953 436
spec 2397 1962 2398
spec 2381 284 2399
spec 2361 291 2400
spec 2336 51 2401
spec 2309 0 2402
+ 1952 290
+ 1961 283
= 2404 2405
+ 295 287
+ 0 280
= 2407 2408
+ 657 1310
+ 0 1302
= 2410 2411
+ 1956 1
+ 1965 2299
= 2413 2414
+ 1310 1
+ 1957 2416
= 2417 2301
imp 2415 2418
imp 2412 2419
+ 1341 1335
+ 0 1329
= 2421 2422
+ 2312 1
+ 2320 5
= 2424 2425
+ 1335 1
+ 2313 2427
+ 1329 5
+ 2321 2429
= 2428 2430
imp 2426 2431
imp 2423 2432
all 2433
* 172 191
* 191 172
+ 2435 2436
+ 2337 2437
+ 0 2346
= 2438 2439
+ 2340 1
= 2441 18
+ 2437 1
+ 2341 2443
+ 0 17
+ 2346 5
+ 2445 2446
= 2444 2447
imp 2442 2448
imp 2440 2449
all 2450
all 2451
* 191 189
* 189 191
+ 2453 2454
+ 2363 2455
* 189 189
+ 2457 1351
+ 0 2458
= 2456 2459
+ 2363 102
+ 2455 1
+ 2461 2462
+ 2458 5
+ 2445 2464
= 2463 2465
imp 177 2466
imp 2460 2467
all 2468
all 2469
all 2470
+ 2383 174
* 598 598
+ 2473 2457
+ 0 2474
= 2472 2475
+ 2383 102
+ 2477 195
+ 2474 5
+ 2445 2479
= 2478 2480
imp 177 2481
imp 2476 2482
all 2483
all 2484
all 2485
all 2486
+ 1353 598
* 2488 2488
+ 2489 174
+ 0 172
= 2490 2491
+ 2489 102
+ 2493 195
+ 2445 198
= 2494 2495
imp 177 2496
imp 2492 2497
all 2498
all 2499
all 2500
all 2501
all 2502
+ 1375 1353
* 2504 2504
+ 2505 174
= 2506 192
+ 2505 102
+ 2508 195
= 2509 199
imp 177 2510
imp 2507 2511
all 2512
all 2513
all 2514
all 2515
all 2516
all 2517
spec 209 295 436
spec 2518 0 2519
spec 2503 280 2520
spec 2487 287 2521
spec 2471 1952 2522
spec 2452 1961 2523
spec 2434 283 2524
spec 2420 290 2525
+ 280 0
+ 287 295
= 2527 2528
+ 1302 1
+ 1310 657
= 2530 2531
+ 1 1302
= 2410 2533
imp 2532 2534
+ 1329 1
+ 1335 5
= 2536 2537
+ 5 1335
+ 1 1329
= 2539 2540
imp 2538 2541
all 2542
+ 2346 1
= 2544 18
+ 1 2346
= 211 2546
imp 2545 2547
all 2548
all 2549
spec 217 280 436
spec 2550 287 2551
spec 2543 295 2552
spec 2535 0 2553
+ 1151 221
+ 2555 0
+ 1207 238
* 195 195
+ 2557 2558
= 2556 2559
imp 1283 2560
spec 229 102 436
spec 2561 17 2562
mp 277 2563 436
mp 2529 2554 2564
mp 2409 2526 2565
= 2405 2404
+ 1965 1
+ 1956 2294
= 2568 2569
= 2569 2568
imp 2570 2571
+ 2320 1
+ 2312 5
= 2573 2574
= 2574 2573
imp 2575 2576
all 2577
+ 2344 1
= 2579 18
= 18 2579
imp 2580 2581
all 2582
all 2583
spec 235 1961 436
spec 2584 1952 2585
spec 2578 290 2586
spec 2572 283 2587
+ 225 224
+ 0 222
= 2589 2590
+ 174 172
= 630 2592
+ 172 191
= 192 2594
+ 720 1
+ 0 2290
= 2596 2597
+ 2297 956
+ 1965 2599
+ 2291 244
+ 1956 2601
= 2600 2602
imp 2598 2603
imp 2595 2604
+ 191 189
= 2362 2606
+ 295 1
+ 0 5
= 2608 2609
+ 891 895
+ 2320 2611
+ 958 956
+ 2312 2613
= 2612 2614
imp 2610 2615
imp 2607 2616
all 2617
+ 189 598
= 2382 2619
+ 657 1
= 2621 18
+ 2343 262
+ 958 984
+ 2623 2624
* 598 17
+ 2338 2626
+ 925 895
+ 2627 2628
= 2625 2629
imp 2622 2630
imp 2620 2631
all 2632
all 2633
+ 598 1353
= 2488 2635
* 1353 102
+ 2637 2626
* 1353 1
+ 925 2639
+ 2638 2640
* 598 102
* 1353 17
+ 2642 2643
* 1353 5
+ 2645 984
+ 2644 2646
= 2641 2647
imp 177 2648
imp 2636 2649
all 2650
all 2651
all 2652
+ 1375 174
+ 1353 1375
= 2654 2655
* 1375 102
+ 2657 2643
* 1375 1
+ 243 2659
+ 2658 2660
* 1375 17
+ 2637 2662
* 1375 5
+ 2664 238
+ 2663 2665
= 2661 2666
imp 177 2667
imp 2656 2668
all 2669
all 2670
all 2671
all 2672
+ 1394 174
+ 1375 172
= 2674 2675
* 1394 102
+ 2677 2662
+ 2678 245
* 1394 17
+ 2657 2680
+ 2681 239
= 2679 2682
imp 177 2683
imp 2676 2684
all 2685
all 2686
all 2687
all 2688
all 2689
v n12
+ 2691 174
= 2692 192
* 2691 102
+ 2694 258
+ 2695 245
* 2691 17
+ 261 2697
+ 2698 239
= 2696 2699
imp 177 2700
imp 2693 2701
all 2702
all 2703
all 2704
all 2705
all 2706
all 2707
spec 274 172 436
spec 2708 174 2709
spec 2690 172 2710
spec 2673 174 2711
spec 2653 225 2712
spec 2634 0 2713
spec 2618 222 2714
spec 2605 224 2715
+ 1 191
= 572 2717
spec 15 172 436
spec 2718 174 2719
mp 2593 2716 2720
+ 2290 1
+ 2292 720
= 2722 2723
+ 720 2292
+ 1 2290
= 2725 2726
imp 2724 2727
+ 280 1
+ 287 5
= 2729 2730
+ 5 287
+ 1 280
= 2732 2733
imp 2731 2734
all 2735
= 2530 18
= 211 2533
imp 2737 2738
all 2739
all 2740
spec 217 222 436
spec 2741 224 2742
spec 2736 225 2743
spec 2728 0 2744
+ 1303 0
+ 1305 1317
= 2746 2747
imp 1301 2748
spec 229 5 436
spec 2749 1 2750
mp 219 2751 436
mp 227 2745 2752
mp 2591 2721 2753
mp 2567 2588 2754
mp 2406 2566 2755
mp 2289 2403 2756
mp 293 2757 436
subst 1959 1963 299 2286 2758
* 1 1207
* 5 174
* 1 2761
* 5 2761
+ 2763 1144
+ 2762 2764
+ 2762 2765
+ 2760 2766
= 1 1958
+ 2767 0
add0 2767
law 2770
= 1958 1613
= 1957 1
+ 2762 2763
+ 2762 2774
+ 2760 2775
+ 1144 2776
* 17 172
* 5 2778
* 17 2778
+ 2779 2780
+ 2779 2781
+ 1973 2782
+ 1154 2783
= 2784 1
+ 2763 1143
+ 2762 2786
+ 2762 2787
+ 2760 2788
+ 279 2789
+ 2780 1153
+ 2779 2791
+ 2779 2792
+ 1973 2793
+ 278 2794
= 2795 1
+ 279 2788
+ 2760 2797
+ 278 2793
+ 1973 2799
+ 1973 1
= 2800 2801
= 2799 1
+ 279 2787
+ 2762 2804
+ 278 2792
+ 2779 2806
+ 2779 1
= 2807 2808
= 2806 1
+ 279 2786
+ 2762 2811
+ 278 2791
+ 2779 2813
= 2814 2808
+ 2780 1
+ 278 2816
+ 278 1
+ 2780 2818
= 2817 2819
+ 1151 1
+ 5 2821
= 1185 2822
all 2823
spec 34 279 436
spec 2824 2763 2825
spec 2820 1143 2826
refl 2812
law 2828
subst 2815 2811 2764 2827 2829
+ 278 2808
+ 2779 2818
= 2831 2832
spec 2824 2762 2825
spec 2833 2786 2834
subst 2810 2812 2765 2830 2835
refl 2805
law 2837
subst 2809 2804 2765 2836 2838
spec 2833 2787 2834
subst 2803 2805 2766 2839 2840
refl 2798
law 2842
subst 2802 2797 2766 2841 2843
+ 278 2801
+ 1973 2818
= 2845 2846
spec 2824 2760 2825
spec 2847 2788 2848
subst 2796 2798 2767 2844 2849
+ 1143 2776
+ 279 2851
+ 1153 2783
+ 278 2853
= 2854 2818
= 2853 1
+ 2763 1142
+ 2762 2857
+ 2762 2858
+ 2760 2859
+ 286 2860
+ 2780 1152
+ 2779 2862
+ 2779 2863
+ 1973 2864
+ 1150 2865
= 2866 1
+ 286 2859
+ 2760 2868
+ 1150 2864
+ 1973 2870
= 2871 2801
= 2870 1
+ 286 2858
+ 2762 2874
+ 1150 2863
+ 2779 2876
= 2877 2808
= 2876 1
+ 286 2857
+ 2762 2880
+ 1150 2862
+ 2779 2882
= 2883 2808
+ 1150 2816
+ 2780 1180
= 2885 2886
+ 1334 8
+ 1334 1
+ 5 2889
= 2888 2890
all 2891
spec 34 286 436
spec 2892 2763 2893
spec 2887 1142 2894
refl 2881
law 2896
subst 2884 2880 2786 2895 2897
+ 1150 2808
+ 2779 1180
= 2899 2900
spec 2892 2762 2893
spec 2901 2857 2902
subst 2879 2881 2787 2898 2903
refl 2875
law 2905
subst 2878 2874 2787 2904 2906
spec 2901 2858 2902
subst 2873 2875 2788 2907 2908
refl 2869
law 2910
subst 2872 2868 2788 2909 2911
+ 1150 2801
+ 1973 1180
= 2913 2914
spec 2892 2760 2893
spec 2915 2859 2916
subst 2867 2869 2789 2912 2917
+ 1142 2776
+ 286 2919
+ 1152 2783
+ 1150 2921
= 2922 1180
= 2921 1
+ 2763 278
+ 2762 2925
+ 2762 2926
+ 2760 2927
+ 286 2928
+ 2780 1151
+ 2779 2930
+ 2779 2931
+ 1973 2932
+ 1150 2933
= 2934 1
+ 286 2927
+ 2760 2936
+ 1150 2932
+ 1973 2938
= 2939 2801
= 2938 1
+ 286 2926
+ 2762 2942
+ 1150 2931
+ 2779 2944
= 2945 2808
= 2944 1
+ 286 2925
+ 2762 2948
+ 1150 2930
+ 2779 2950
= 2951 2808
spec 2887 278 2894
refl 2949
law 2954
subst 2952 2948 2857 2953 2955
spec 2901 2925 2902
subst 2947 2949 2858 2956 2957
refl 2943
law 2959
subst 2946 2942 2858 2958 2960
spec 2901 2926 2902
subst 2941 2943 2859 2961 2962
refl 2937
law 2964
subst 2940 2936 2859 2963 2965
spec 2915 2927 2916
subst 2935 2937 2860 2966 2967
+ 278 2776
+ 286 2969
+ 1151 2783
+ 1150 2971
= 2972 1180
= 2971 1
+ 278 2775
+ 2760 2975
+ 1151 2782
+ 1973 2977
= 2978 2801
= 2977 1
+ 278 2774
+ 2762 2981
+ 1151 2781
+ 2779 2983
= 2984 2808
= 2983 1
+ 278 2763
+ 2762 2987
+ 1151 2780
+ 2779 2989
= 2990 2808
= 2821 1205
spec 15 278 436
spec 2992 2763 2993
refl 2988
law 2995
subst 2991 2987 2925 2994 2996
+ 1151 2808
+ 2779 2821
= 2998 2999
+ 1328 8
+ 1328 1
+ 5 3002
= 3001 3003
all 3004
spec 34 278 436
spec 3005 2762 3006
spec 3000 2763 3007
subst 2986 2988 2926 2997 3008
refl 2982
law 3010
subst 2985 2981 2926 3009 3011
spec 3000 2774 3007
subst 2980 2982 2927 3012 3013
refl 2976
law 3015
subst 2979 2975 2927 3014 3016
+ 1151 2801
+ 1973 2821
= 3018 3019
spec 3005 2760 3006
spec 3020 2775 3021
subst 2974 2976 2928 3017 3022
refl 2970
law 3024
subst 2973 2969 2928 3023 3025
+ 1152 1
+ 1150 2821
= 3027 3028
+ 1334 5
+ 3030 1
= 3031 2888
all 3032
spec 23 286 436
spec 3033 278 3034
spec 3029 2776 3035
subst 2924 2970 2929 3026 3036
subst 2924 2929 2860 2968 3037
refl 2920
law 3039
subst 2923 2919 2860 3038 3040
+ 1153 1
+ 1150 3027
= 3042 3043
spec 3033 1142 3034
spec 3044 2776 3045
subst 2856 2920 2861 3041 3046
subst 2856 2861 2789 2918 3047
refl 2852
law 3049
subst 2855 2851 2789 3048 3050
+ 278 3042
= 1156 3052
spec 1187 1143 1188
spec 3053 2776 3054
subst 2785 2852 2790 3051 3055
subst 2785 2790 2767 2850 3056
+ 1144 1952
+ 1154 1956
= 3059 1156
= 1956 1
+ 2776 0
add0 2776
law 3063
+ 2776 1951
+ 2783 1955
+ 2783 1
= 3066 3067
mul0 172
law 3069
refl 3065
law 3071
subst 3068 1951 0 3070 3072
+ 1 1955
= 1956 3074
= 1948 1
* 174 852
* 172 857
= 3078 1
* 174 221
* 174 851
+ 3080 3081
* 172 856
+ 2009 3083
= 3084 1
+ 2760 3081
+ 1973 3083
= 3087 2801
= 3083 1
* 174 64
* 174 850
+ 3090 3091
* 172 854
* 172 855
+ 3093 3094
= 3095 1
+ 2762 3091
+ 2779 3094
= 3098 2808
= 3094 1
* 174 220
+ 3090 3101
* 172 279
+ 3093 3103
= 3104 1
+ 2762 3101
+ 2779 3103
= 3107 2808
= 3103 1
* 5 243
* 172 17
* 17 3111
= 3112 70
= 244 1969
spec 66 174 436
spec 3114 5 3115
refl 3110
law 3117
subst 3113 243 2761 3116 3118
* 2761 5
* 2778 1
* 17 244
= 3121 3122
spec 910 174 911
spec 3123 5 3124
* 243 5
* 3111 17
= 3127 916
refl 3126
law 3129
subst 3128 243 2761 3116 3130
= 1 3127
* 3111 1
* 172 70
= 3133 3134
all 2079
spec 86 174 436
spec 3136 5 3137
spec 3135 5 3138
subst 3132 3126 3101 3139 3130
subst 3109 3126 3120 3131 3140
subst 3109 3120 3110 3125 3141
subst 3109 3110 2763 3119 3142
refl 3106
law 3144
subst 3108 3101 2763 3143 3145
+ 1 3103
= 3104 3147
= 3093 1
* 1 243
* 5 3111
= 3151 59
refl 3150
law 3153
subst 3152 243 2761 3116 3154
* 1207 5
* 1971 1
* 5 244
= 3157 3158
spec 85 174 953
spec 3159 5 3160
* 238 5
* 237 17
= 3163 916
spec 3114 1 3115
refl 3162
law 3166
subst 3164 238 1207 3165 3167
= 1 3163
* 237 1
* 172 59
= 3170 3171
spec 3136 1 3137
spec 3172 5 3173
subst 3169 3162 3090 3174 3167
subst 3149 3162 3156 3168 3175
subst 3149 3156 3150 3161 3176
subst 3149 3150 2762 3155 3177
refl 3102
law 3179
subst 3148 3090 2762 3178 3180
subst 3105 3106 2774 3146 3181
* 172 979
+ 3093 244
= 3183 3184
* 191 8
+ 891 956
= 3186 3187
all 3188
spec 74 174 436
spec 3189 64 3190
spec 3185 220 3191
subst 3100 3102 2774 3182 3192
refl 3097
law 3194
subst 3099 3091 2774 3193 3195
+ 1 3094
= 3095 3197
refl 3092
law 3199
subst 3198 3090 2762 3178 3200
subst 3096 3097 2775 3196 3201
spec 3185 850 3191
subst 3089 3092 2775 3202 3203
refl 3086
law 3205
subst 3088 3081 2775 3204 3206
+ 1 3083
= 3084 3208
= 2009 1
* 1 238
= 2018 59
refl 3211
law 3213
subst 3212 238 1207 3165 3214
* 1207 1
spec 3159 1 3160
* 238 1
= 2033 64
refl 3218
law 3220
subst 3219 238 1207 3165 3221
= 1 2033
spec 3172 1 3173
subst 3223 3218 3080 3224 3221
subst 3210 3218 3216 3222 3225
subst 3210 3216 3211 3217 3226
subst 3210 3211 2760 3215 3227
refl 3082
law 3229
subst 3209 3080 2760 3228 3230
subst 3085 3086 2776 3207 3231
* 172 1033
+ 2009 244
= 3233 3234
spec 3189 221 3190
spec 3235 851 3236
subst 3079 3082 2776 3232 3237
= 1948 244
refl 296
law 3240
subst 3239 225 852 1126 3241
subst 3076 3077 2776 3238 3242
refl 1952
law 3244
subst 3075 296 2776 3243 3245
subst 3061 3065 3062 3073 3246
subst 3061 3062 2776 3064 3247
refl 3058
law 3249
subst 3060 1952 2776 3248 3250
+ 1 1956
= 1957 3252
refl 1953
law 3254
subst 3253 295 1144 1272 3255
subst 2773 3058 2777 3251 3256
subst 2773 2777 2767 3057 3257
refl 1954
law 3259
subst 2772 1953 2767 3258 3260
subst 1959 2769 2767 2771 3261
subst 2768 1954 2767 3262 3260
+ 1144 296
+ 1154 1948
= 3265 1156
refl 3264
law 3267
subst 3266 296 2776 3243 3268
+ 1 1948
= 1949 3270
refl 297
law 3272
subst 3271 295 1144 1272 3273
subst 1950 3264 2777 3269 3274
subst 1950 2777 2767 3057 3275
subst 1950 2767 1954 3263 3276
subst 1950 1954 299 2759 3277
intro 3278
intro 3279
intro 3280
gen 3281
gen 3282
gen 3283
gen 3284
gen 3285
gen 3286
mp 309 1947 3287
intro 3288
* 172 102
* 174 17
+ 3290 3291
+ 3292 245
+ 1203 3111
+ 3294 239
= 3293 3295
+ 259 3294
+ 263 3292
= 3297 3298
* 598 174
+ 3300 257
+ 1326 261
+ 3301 3302
* 189 174
+ 3304 2642
* 191 174
+ 3306 3290
+ 3305 3307
= 3303 3308
+ 3307 1
+ 258 237
+ 3302 3311
= 3310 3312
+ 3301 1
+ 3305 3311
= 3314 3315
imp 3313 3316
imp 3309 3317
* 1353 172
+ 3319 3300
+ 2436 3304
+ 3320 3321
* 598 172
* 1353 174
+ 3323 3324
* 189 172
+ 3326 3306
+ 3325 3327
= 3322 3328
+ 3327 1
+ 3321 5
= 3330 3331
+ 3320 1
+ 3325 5
= 3333 3334
imp 3332 3335
imp 3329 3336
all 3337
* 1375 191
+ 3339 3319
+ 3340 17
* 1353 191
* 1375 172
+ 3342 3343
* 598 191
+ 3345 3326
+ 3344 3346
= 3341 3347
+ 3346 1
= 3349 18
+ 3340 1
+ 3344 5
= 3351 3352
imp 3350 3353
imp 3348 3354
all 3355
all 3356
* 1394 189
+ 3358 3339
+ 3359 17
* 1375 189
* 1394 191
+ 3361 3362
+ 3363 102
= 3360 3364
+ 3359 1
+ 3363 5
= 3366 3367
imp 177 3368
imp 3365 3369
all 3370
all 3371
all 3372
* 2691 598
+ 3374 3358
+ 3375 17
= 3376 175
+ 3375 1
= 3378 179
imp 177 3379
imp 3377 3380
all 3381
all 3382
all 3383
all 3384
spec 187 259 436
spec 3385 263 3386
spec 3373 3292 3387
spec 3357 3294 3388
spec 3338 239 3389
spec 3318 245 3390
+ 598 172
= 3392 2362
+ 3300 895
+ 1326 956
+ 3394 3395
+ 3304 984
+ 3306 244
+ 3397 3398
= 3396 3399
imp 3393 3400
+ 1353 191
= 3402 2382
+ 2646 2611
+ 2640 2613
= 3404 3405
imp 3403 3406
all 3407
+ 1375 17
= 3409 2488
+ 2664 2639
+ 69 984
+ 3411 3412
+ 2645 2659
+ 925 70
+ 3414 3415
= 3413 3416
imp 3410 3417
all 3418
all 3419
+ 1394 17
+ 1375 102
= 3421 3422
* 1394 5
+ 3424 2659
+ 3425 241
* 1394 1
+ 2664 3427
+ 3428 247
= 3426 3429
imp 3423 3430
all 3431
all 3432
all 3433
+ 2691 17
= 3435 175
* 2691 5
+ 3437 238
+ 3438 241
* 2691 1
+ 243 3440
+ 3441 247
= 3439 3442
imp 3436 3443
all 3444
all 3445
all 3446
all 3447
spec 255 189 436
spec 3448 191 3449
spec 3434 172 3450
spec 3420 174 3451
spec 3408 102 3452
spec 3401 17 3453
mp 193 3454 436
mp 3299 3391 3455
* 102 172
* 17 174
+ 3457 3458
+ 3459 245
+ 2778 1150
+ 3461 239
= 3460 3462
+ 3292 3461
+ 3294 3459
= 3464 3465
* 102 191
+ 3467 1334
+ 3307 3468
* 174 191
+ 3470 3457
+ 3302 3471
= 3469 3472
+ 3471 1
+ 3468 3311
= 3474 3475
imp 3476 3313
imp 3473 3477
* 174 189
+ 3479 2435
+ 3327 3480
* 172 189
+ 3482 3470
+ 3321 3483
= 3481 3484
+ 3483 1
+ 3480 5
= 3486 3487
imp 3488 3332
imp 3485 3489
all 3490
+ 3346 17
+ 2454 3323
* 191 598
+ 3494 3482
+ 3493 3495
= 3492 3496
+ 3495 1
= 3498 18
+ 3493 5
= 3349 3500
imp 3499 3501
imp 3497 3502
all 3503
all 3504
* 1353 189
+ 3506 3345
+ 3507 17
* 598 189
+ 3509 3342
+ 3510 102
= 3508 3511
+ 3507 1
+ 3510 5
= 3513 3514
imp 177 3515
imp 3512 3516
all 3517
all 3518
all 3519
* 1375 598
+ 3521 3506
+ 3522 17
= 3523 175
+ 3522 1
= 3525 179
imp 177 3526
imp 3524 3527
all 3528
all 3529
all 3530
all 3531
spec 187 3292 436
spec 3532 3294 3533
spec 3520 3459 3534
spec 3505 3461 3535
spec 3491 239 3536
spec 3478 245 3537
= 3469 1
+ 1150 3457
+ 2778 3540
+ 3458 3541
= 1 3472
= 3472 1
+ 3458 3457
+ 3461 3545
+ 3457 3470
+ 3468 3547
= 3548 1
+ 3458 3540
+ 2778 3550
+ 3457 1
+ 3467 3552
+ 3467 1
+ 3457 3554
= 3553 3555
+ 3479 8
+ 3479 1
+ 5 3558
= 3557 3559
all 3560
spec 34 2778 436
spec 3561 3458 3562
spec 3556 3540 3563
+ 1150 3545
+ 2778 3565
+ 1334 3547
+ 3467 3567
= 3568 3554
+ 1334 3552
+ 3457 2889
= 3570 3571
+ 2435 8
+ 2435 1
+ 5 3574
= 3573 3575
all 3576
spec 34 1150 436
spec 3577 3458 3578
spec 3572 3457 3579
refl 3566
law 3581
subst 3569 3565 3550 3580 3582
+ 3468 1
+ 3467 2889
= 3584 3585
+ 3479 5
+ 3587 1
= 3588 3557
all 3589
spec 23 2778 436
spec 3590 1150 3591
spec 3586 3545 3592
subst 3549 3566 3551 3583 3593
subst 3549 3551 3542 3564 3594
+ 3461 3459
+ 3468 3471
= 3597 3584
+ 3470 1
+ 1 3470
= 3599 3600
spec 15 3457 436
spec 3601 3458 3602
refl 3596
law 3604
subst 3598 3459 3545 3603 3605
+ 1 3471
= 3472 3607
= 3302 1
+ 1150 2778
+ 1 1334
= 2889 3611
spec 15 1150 436
spec 3612 2778 3613
+ 1150 3111
+ 1334 261
= 3616 2889
spec 2021 17 2022
refl 3615
law 3619
subst 3617 3111 2778 3618 3620
+ 1 261
= 3302 3622
spec 3114 102 3115
refl 3294
law 3625
subst 3623 1203 1150 3624 3626
subst 3609 3615 3610 3621 3627
subst 3609 3610 3461 3614 3628
refl 3465
law 3630
subst 3608 3294 3461 3629 3631
subst 3544 3596 3546 3606 3632
subst 3544 3546 3542 3595 3633
subst 3543 3465 3542 3634 3631
+ 3545 3461
+ 3547 3468
= 3637 1
+ 3457 3461
+ 3458 3639
+ 3470 3468
+ 3457 3641
= 3642 3552
= 3641 1
+ 3457 1150
+ 2778 3645
+ 3470 1334
+ 3467 3647
= 3648 3554
spec 3601 1150 3602
refl 3646
law 3651
subst 3649 3645 3540 3650 3652
+ 3470 3554
+ 3467 3599
= 3654 3655
+ 3482 8
+ 3482 1
+ 5 3658
= 3657 3659
all 3660
spec 34 3457 436
spec 3661 2778 3662
spec 3656 1150 3663
subst 3644 3646 3541 3653 3664
refl 3640
law 3666
subst 3643 3639 3541 3665 3667
+ 3547 1
+ 3457 3599
= 3669 3670
+ 3470 5
+ 3672 1
+ 3470 8
= 3673 3674
all 3675
spec 23 3458 436
spec 3676 3457 3677
spec 3671 3461 3678
subst 3638 3640 3542 3668 3679
+ 1 3468
= 3469 3681
= 3307 1
+ 3457 3291
+ 3470 3290
= 3685 3599
spec 3114 17 3115
refl 3684
law 3688
subst 3686 3291 3458 3687 3689
+ 1 3290
= 3307 3691
spec 2021 102 2022
refl 3292
law 3694
subst 3692 3290 3457 3693 3695
subst 3683 3684 3459 3690 3696
subst 3683 3459 3545 3603 3697
refl 3464
law 3699
subst 3682 3292 3545 3698 3700
subst 3539 3636 3542 3680 3701
subst 3539 3542 3465 3635 3702
mp 3466 3538 3703
+ 1971 1207
+ 3705 245
+ 1969 2761
+ 3707 239
= 3706 3708
+ 3459 3707
+ 3461 3705
= 3710 3711
+ 729 2778
+ 3471 3713
+ 1358 1971
+ 3468 3715
= 3714 3716
+ 3715 1
+ 3713 3311
= 3718 3719
imp 3720 3476
imp 3717 3721
+ 742 3467
+ 3483 3723
+ 2185 1358
+ 3480 3725
= 3724 3726
+ 3725 1
+ 3723 5
= 3728 3729
imp 3730 3488
imp 3727 3731
all 3732
+ 3495 17
* 172 598
+ 3735 2453
* 174 598
+ 3737 2185
+ 3736 3738
= 3734 3739
+ 3738 1
= 3741 18
+ 3736 5
= 3498 3743
imp 3742 3744
imp 3740 3745
all 3746
all 3747
* 189 1353
+ 3749 3494
+ 3750 17
* 191 1353
* 189 598
+ 3752 3753
+ 3754 102
= 3751 3755
+ 3750 1
+ 3754 5
= 3757 3758
imp 177 3759
imp 3756 3760
all 3761
all 3762
all 3763
* 598 1375
+ 3765 3749
+ 3766 17
= 3767 175
+ 3766 1
= 3769 179
imp 177 3770
imp 3768 3771
all 3772
all 3773
all 3774
all 3775
spec 187 3459 436
spec 3776 3461 3777
spec 3764 3705 3778
spec 3748 3707 3779
spec 3733 239 3780
spec 3722 245 3781
= 179 294
+ 3470 240
+ 729 70
+ 3784 3785
+ 3467 238
+ 1358 59
+ 3787 3788
= 3786 3789
imp 3783 3790
= 197 630
+ 891 244
+ 69 238
+ 3793 3794
+ 237 956
+ 243 70
+ 3796 3797
= 3795 3798
imp 3792 3799
all 3800
all 3801
+ 189 17
+ 191 102
= 3803 3804
+ 2613 241
+ 2611 247
= 3806 3807
imp 3805 3808
all 3809
all 3810
all 3811
+ 598 17
= 3813 175
+ 925 238
+ 3815 241
+ 243 984
+ 3817 247
= 3816 3818
imp 3814 3819
all 3820
all 3821
all 3822
all 3823
spec 255 102 436
spec 3824 17 3825
spec 3812 5 3826
spec 3802 1 3827
spec 251 172 3828
spec 3791 174 3829
mp 177 3830 436
mp 3712 3782 3831
+ 3111 891
+ 3715 3833
= 3834 1
+ 2761 1971
+ 1969 3836
+ 1207 3837
= 1 3719
= 3719 1
+ 1207 1971
+ 3707 3841
+ 1971 1358
+ 3713 3843
= 3844 1
+ 1207 3836
+ 1969 3846
+ 1971 1
+ 729 3848
+ 729 1
+ 1971 3850
= 3849 3851
+ 742 8
+ 742 1
+ 5 3854
= 3853 3855
all 3856
spec 34 1969 436
spec 3857 1207 3858
spec 3852 3836 3859
+ 2761 3841
+ 1969 3861
+ 2778 3843
+ 729 3863
= 3864 3850
+ 2778 3848
+ 2778 1
+ 1971 3867
= 3866 3868
+ 3467 8
+ 5 3554
= 3870 3871
all 3872
spec 34 2761 436
spec 3873 1207 3874
spec 3869 1971 3875
refl 3862
law 3877
subst 3865 3861 3846 3876 3878
+ 3713 1
+ 729 3867
= 3880 3881
+ 742 5
+ 3883 1
= 3884 3853
all 3885
spec 23 1969 436
spec 3886 2761 3887
spec 3882 3841 3888
subst 3845 3862 3847 3879 3889
subst 3845 3847 3838 3860 3890
= 3719 3880
= 3311 1
+ 1358 1
+ 1 1358
= 3894 3895
spec 15 1971 436
spec 3896 1207 3897
+ 1971 238
+ 1358 237
= 3900 3894
refl 3899
law 3902
subst 3901 238 1207 3165 3903
+ 1 237
= 3311 3905
refl 239
law 3907
subst 3906 237 1971 2023 3908
subst 3893 3899 3705 3904 3909
subst 3893 3705 3841 3898 3910
refl 3708
law 3912
subst 3892 239 3841 3911 3913
subst 3840 3842 3838 3891 3914
subst 3839 3708 3838 3915 3913
+ 3841 3707
+ 3843 3713
= 3918 1
+ 1971 3707
+ 1207 3920
+ 1358 3713
+ 1971 3922
= 3923 3848
= 3922 1
+ 1971 2761
+ 1969 3926
+ 1358 2778
+ 729 3928
= 3929 3850
spec 3896 2761 3897
refl 3927
law 3932
subst 3930 3926 3836 3931 3933
+ 1358 3850
+ 729 3894
= 3935 3936
+ 2185 8
+ 2185 1
+ 5 3939
= 3938 3940
all 3941
spec 34 1971 436
spec 3942 1969 3943
spec 3937 2761 3944
subst 3925 3927 3837 3934 3945
refl 3921
law 3947
subst 3924 3920 3837 3946 3948
+ 3843 1
+ 1971 3894
= 3950 3951
+ 1358 5
+ 3953 1
+ 1358 8
= 3954 3955
all 3956
spec 23 1207 436
spec 3957 1971 3958
spec 3952 3707 3959
subst 3919 3921 3838 3949 3960
+ 3841 245
+ 3843 3833
= 3963 3950
= 3833 1
+ 2761 1969
+ 1 2778
= 3867 3967
spec 15 2761 436
spec 3968 1969 3969
+ 2761 244
+ 2778 891
= 3972 3867
refl 3971
law 3974
subst 3973 244 1969 2072 3975
+ 1 891
= 3833 3977
refl 245
law 3979
subst 3978 243 2761 3116 3980
subst 3965 3971 3966 3976 3981
subst 3965 3966 3707 3970 3982
refl 3962
law 3984
subst 3964 245 3707 3983 3985
+ 1 3833
= 3834 3987
refl 3706
law 3989
subst 3988 3705 3841 3898 3990
subst 3835 3962 3917 3986 3991
subst 3835 3917 3838 3961 3992
subst 3835 3838 3708 3916 3993
mp 3709 3832 3994
mp 3463 3704 3995
mp 3296 3456 3996
intro 3997
intro 3998
gen 3999
gen 4000
gen 4001
gen 4002
gen 4003
gen 4004
gen 4005
gen 4006
mp 275 3289 4007
intro 4008
+ 276 243
+ 3311 4010
= 4011 1
* 173 5
* 175 1
+ 4013 4014
* 3804 17
* 630 5
+ 4016 4017
= 4018 1
* 175 5
+ 4020 4014
* 630 17
+ 4022 4017
= 4023 1
* 173 1
+ 4020 4025
* 3804 5
+ 4022 4027
= 4028 1
+ 1467 2761
+ 1969 4030
+ 916 4031
+ 3291 246
+ 3833 4033
= 1 4034
= 4034 1
+ 916 1467
+ 3707 4037
+ 1467 3458
+ 3713 4039
= 4040 1
+ 916 4030
+ 1969 4042
+ 1467 1
+ 729 4044
+ 1467 3850
= 4045 4046
spec 3857 916 3858
spec 4047 4030 4048
+ 2761 4037
+ 1969 4050
+ 2778 4039
+ 729 4052
= 4053 3850
= 4052 1
+ 2761 1467
+ 916 4056
+ 2778 3458
+ 1467 4058
= 4059 4044
spec 3968 1467 3969
refl 4057
law 4062
subst 4060 4056 4030 4061 4063
+ 2778 4044
+ 1467 3867
= 4065 4066
spec 3873 916 3874
spec 4067 1467 4068
subst 4055 4057 4042 4064 4069
refl 4051
law 4071
subst 4054 4050 4042 4070 4072
spec 3882 4037 3888
subst 4041 4051 4043 4073 4074
subst 4041 4043 4032 4049 4075
+ 3707 247
+ 3713 4033
= 4078 3880
= 4033 1
+ 1467 916
+ 3458 1
+ 1 3458
= 4082 4083
spec 15 1467 436
spec 4084 916 4085
+ 1467 70
+ 3458 246
= 4088 4082
refl 4087
law 4090
subst 4089 70 916 1527 4091
+ 1 246
= 4033 4093
spec 1208 5 1209
refl 247
law 4096
subst 4094 246 1467 4095 4097
subst 4080 4087 4081 4092 4098
subst 4080 4081 4037 4086 4099
refl 4077
law 4101
subst 4079 247 4037 4100 4102
+ 1 4033
= 4034 4104
refl 248
law 4106
subst 4105 245 3707 3983 4107
subst 4036 4077 4038 4103 4108
subst 4036 4038 4032 4076 4109
subst 4035 248 4032 4110 4107
+ 916 1969
+ 4030 4112
+ 3458 2778
+ 1467 729
+ 4114 4115
= 4116 1
+ 916 3707
+ 1467 4118
+ 1467 3713
+ 3458 4120
= 4121 1
+ 1467 3707
+ 916 4123
+ 3458 3713
+ 1467 4125
= 4126 4044
+ 3458 3850
+ 729 4082
= 4128 4129
+ 3457 8
+ 5 3552
= 4131 4132
all 4133
spec 34 1467 436
spec 4134 1969 4135
spec 4130 2761 4136
refl 4124
law 4138
subst 4127 4123 4031 4137 4139
+ 3458 4044
+ 1467 4082
= 4141 4142
spec 4134 916 4135
spec 4143 3707 4144
subst 4122 4124 4032 4140 4145
+ 2761 4112
+ 1467 4147
+ 2778 4115
+ 3458 4149
= 4150 4082
= 4149 1
+ 916 3966
+ 2778 729
+ 1467 4154
= 4155 4044
refl 4153
law 4157
subst 4156 3966 3707 3970 4158
spec 4067 1969 4068
subst 4152 4153 4118 4159 4160
refl 4148
law 4162
subst 4151 4147 4118 4161 4163
+ 4114 1
+ 3458 3867
= 4165 4166
+ 3457 5
+ 4168 1
= 4169 4131
all 4170
spec 23 1467 436
spec 4171 2761 4172
spec 4167 4112 4173
subst 4117 4148 4119 4164 4174
subst 4117 4119 4032 4146 4175
+ 4030 4025
+ 4114 4027
= 4178 4165
= 4027 1
+ 17 172
* 4181 1
+ 102 191
* 4183 5
= 4184 1
+ 70 244
+ 246 891
= 4187 1
+ 916 244
+ 1467 891
= 4190 4044
refl 4189
law 4192
subst 4191 244 1969 2072 4193
= 4187 3977
refl 4186
law 4196
subst 4195 70 916 1527 4197
subst 4188 4189 4112 4194 4198
* 4183 1
+ 240 956
= 4200 4201
spec 1250 172 1251
spec 4202 1 4203
subst 4185 4186 4112 4199 4204
= 4027 64
spec 2718 17 2719
refl 4025
law 4208
subst 4206 173 4181 4207 4209
subst 4180 4182 4112 4205 4210
refl 4177
law 4212
subst 4179 4025 4112 4211 4213
+ 1 4027
= 4028 4215
= 4022 1
* 1173 5
* 2592 17
= 4219 1
+ 246 243
+ 3291 3111
= 4222 1
+ 1467 243
+ 3458 3111
= 4225 4082
refl 4224
law 4227
subst 4226 243 2761 3116 4228
+ 1 3111
= 4222 4230
refl 4221
law 4232
subst 4231 246 1467 4095 4233
subst 4223 4224 4030 4229 4234
* 2592 1
+ 238 244
= 4236 4237
* 198 1
+ 244 59
= 4239 4240
all 4241
spec 80 102 436
spec 4242 174 4243
spec 4238 5 4244
subst 4220 4221 4030 4235 4245
= 4022 916
+ 1 172
= 178 4248
spec 15 174 436
spec 4249 102 4250
refl 4020
law 4252
subst 4247 175 1173 4251 4253
subst 4217 4218 4030 4246 4254
refl 4026
law 4256
subst 4216 4020 4030 4255 4257
subst 4029 4177 4113 4214 4258
subst 4029 4113 4032 4176 4259
subst 4029 4032 248 4111 4260
+ 4022 64
= 4023 4262
= 1 3804
refl 173
law 4265
subst 4264 173 175 436 4266
refl 4021
law 4268
subst 4263 175 173 4267 4269
subst 4024 4026 248 4261 4270
+ 916 4017
= 4018 4272
refl 4015
law 4274
subst 4273 173 175 436 4275
subst 4019 4021 248 4271 4276
+ 854 1971
+ 1207 4278
+ 1524 4279
= 1 4018
+ 1524 1207
+ 4278 4282
+ 286 1358
+ 4284 3836
= 4285 1
+ 1524 3841
+ 854 4287
+ 2761 3843
+ 286 4289
= 4290 1
+ 854 3841
+ 1524 4292
+ 286 3843
+ 2761 4294
+ 2761 1
= 4295 4296
+ 286 3848
+ 286 1
+ 1971 4299
= 4298 4300
+ 1150 8
+ 5 1180
= 4302 4303
all 4304
spec 34 854 436
spec 4305 1207 4306
spec 4301 1971 4307
refl 4293
law 4309
subst 4297 4292 4279 4308 4310
+ 286 4296
+ 2761 4299
= 4312 4313
spec 4305 1524 4306
spec 4314 3841 4315
subst 4291 4293 4280 4311 4316
+ 1971 4282
+ 854 4318
+ 1358 3836
+ 286 4320
= 4321 4299
= 4320 1
+ 1524 3705
+ 2761 3715
= 4325 4296
refl 4324
law 4327
subst 4326 3705 3841 3898 4328
+ 1358 4296
+ 2761 3894
= 4330 4331
spec 3942 1524 3943
spec 4332 1207 4333
subst 4323 4324 4287 4329 4334
refl 4319
law 4336
subst 4322 4318 4287 4335 4337
+ 4284 1
+ 286 3894
= 4339 4340
+ 1150 5
+ 4342 1
= 4343 4302
all 4344
spec 23 854 436
spec 4345 1971 4346
spec 4341 4282 4347
subst 4286 4319 4288 4338 4348
subst 4286 4288 4280 4317 4349
+ 4278 4014
+ 4284 4017
= 4352 4339
= 4017 1
* 2592 5
= 4355 1
+ 243 237
= 4357 1
+ 1524 238
+ 2761 237
= 4360 4296
refl 4359
law 4362
subst 4361 238 1207 3165 4363
= 4357 3905
spec 1208 1 1209
refl 1245
law 4367
subst 4365 240 1524 4366 4368
subst 4358 4359 4282 4364 4369
spec 4238 1 4244
subst 4356 1245 4282 4370 4371
= 4017 64
refl 4014
law 4374
subst 4373 175 1173 4251 4375
subst 4354 1244 4282 4372 4376
refl 4351
law 4378
subst 4353 4014 4282 4377 4379
+ 1 4017
= 4018 4381
= 4016 1
* 4181 5
* 4183 17
= 4385 1
+ 69 237
+ 276 258
= 4388 1
+ 854 237
+ 286 258
= 4391 4299
refl 4390
law 4393
subst 4392 237 1971 2023 4394
+ 1 258
= 4388 4396
spec 1525 5 1526
refl 4387
law 4399
subst 4397 69 854 4398 4400
subst 4389 4390 4278 4395 4401
spec 4202 5 4203
subst 4386 4387 4278 4402 4403
= 4016 916
refl 4013
law 4406
subst 4405 173 4181 4207 4407
subst 4383 4384 4278 4404 4408
subst 4382 4013 4278 4409 4275
subst 4019 4351 4283 4380 4410
subst 4019 4283 4280 4350 4411
subst 4281 4015 4280 4412 4275
+ 1524 854
+ 3841 4414
+ 2761 286
+ 3843 4416
= 4417 1
+ 1524 4278
+ 1207 4419
+ 1971 4296
+ 2761 3848
= 4421 4422
+ 5 3894
= 3955 4424
all 4425
spec 34 1207 436
spec 4426 1524 4427
spec 4423 4278 4428
+ 1971 4414
+ 1207 4430
+ 1358 4416
+ 1971 4432
= 4433 3848
= 4432 1
+ 1971 854
+ 1524 4436
+ 1358 286
+ 2761 4438
= 4439 4296
spec 3896 854 3897
refl 4437
law 4442
subst 4440 4436 4278 4441 4443
spec 4332 854 4333
subst 4435 4437 4419 4444 4445
refl 4431
law 4447
subst 4434 4430 4419 4446 4448
spec 3952 4414 3959
subst 4418 4431 4420 4449 4450
subst 4418 4420 4280 4429 4451
+ 3841 241
+ 3843 4010
= 4454 3950
= 4010 1
+ 854 1524
+ 1 286
= 4299 4458
spec 15 854 436
spec 4459 1524 4460
+ 854 240
+ 286 243
= 4463 4299
refl 4462
law 4465
subst 4464 240 1524 4366 4466
+ 1 243
= 4010 4468
refl 241
law 4470
subst 4469 69 854 4398 4471
subst 4456 4462 4457 4467 4472
subst 4456 4457 4414 4461 4473
refl 4453
law 4475
subst 4455 241 4414 4474 4476
+ 1 4010
= 4011 4478
refl 242
law 4480
subst 4479 239 3841 3911 4481
subst 4012 4453 4415 4477 4482
subst 4012 4415 4280 4452 4483
subst 4012 4280 4015 4413 4484
subst 4012 4015 248 4277 4485
intro 4486
gen 4487
gen 4488
gen 4489
gen 4490
gen 4491
gen 4492
mp 256 4009 4493
intro 4494
= 294 1
refl 103
law 4497
= 1 179
subst 4499 103 18 436 4498
subst 4496 103 103 4498 4500
refl 18
law 4502
subst 4496 18 103 4501 4503
intro 4504
gen 4505
gen 4506
gen 4507
gen 4508
mp 236 4495 4509
intro 4510
+ 2290 0
= 4512 1
= 2290 1
s 333
s 4515
* 4516 59
+ 222 4517
* 4516 69
+ 2290 4519
= 4520 1
+ 64 851
+ 64 4522
+ 221 4523
= 1 2723
= 2723 1
+ 64 64
+ 4527 852
+ 854 854
+ 4529 857
= 4530 1
+ 221 4522
+ 64 4532
+ 854 1033
= 4534 1049
+ 286 8
+ 5 4299
= 4536 4537
all 4538
spec 34 64 436
spec 4539 221 4540
spec 4535 4522 4541
+ 64 852
+ 64 4543
+ 854 857
+ 854 4545
= 4546 979
spec 4535 851 4541
refl 4544
law 4549
subst 4547 4543 4532 4548 4550
+ 4529 1
+ 854 979
= 4552 4553
+ 286 5
+ 4555 1
= 4556 4536
all 4557
spec 23 64 436
spec 4558 64 4559
spec 4554 852 4560
subst 4531 4544 4533 4551 4561
subst 4531 4533 4524 4542 4562
+ 4527 225
+ 4529 720
= 4565 4552
refl 4564
law 4567
subst 4566 225 852 1126 4568
+ 1 720
= 2723 4570
= 2292 979
refl 224
law 4573
subst 4572 59 64 1076 4574
refl 226
law 4576
subst 4571 224 4527 4575 4577
subst 4526 4564 4528 4569 4578
subst 4526 4528 4524 4563 4579
subst 4525 226 4524 4580 4577
+ 221 220
+ 64 4527
+ 64 4583
+ 4582 4584
+ 220 279
+ 854 4529
+ 854 4587
+ 4586 4588
= 4589 1
+ 220 4584
+ 221 4591
+ 279 4588
+ 220 4593
= 4594 1033
= 4593 1
+ 220 4583
+ 64 4597
+ 279 4587
+ 854 4599
= 4600 979
= 4599 1
+ 220 4527
+ 64 4603
+ 279 4529
+ 854 4605
= 4606 979
= 4605 1
+ 220 64
+ 64 4609
+ 279 854
+ 854 4611
= 4612 979
= 1618 1072
spec 15 220 436
spec 4614 64 4615
refl 4610
law 4617
subst 4613 4609 850 4616 4618
+ 279 979
+ 854 1618
= 4620 4621
+ 278 8
+ 5 2818
= 4623 4624
all 4625
spec 34 220 436
spec 4626 64 4627
spec 4622 64 4628
subst 4608 4610 851 4619 4629
refl 4604
law 4631
subst 4607 4603 851 4630 4632
spec 4622 4527 4628
subst 4602 4604 4522 4633 4634
refl 4598
law 4636
subst 4601 4597 4522 4635 4637
spec 4622 4583 4628
subst 4596 4598 4523 4638 4639
refl 4592
law 4641
subst 4595 4591 4523 4640 4642
+ 4586 1
+ 220 1618
= 4644 4645
spec 1055 220 1056
spec 4646 4584 4647
subst 4590 4592 4524 4643 4648
+ 4582 4517
+ 4586 4519
= 4651 4644
= 4519 1
+ 51 469
+ 51 4654
* 4655 64
* 4655 854
= 4657 1
* 51 64
* 4654 64
+ 4659 4660
* 51 854
* 4654 854
+ 4662 4663
= 4664 1
+ 64 4660
+ 854 4663
= 4667 979
= 4663 1
* 469 64
+ 4659 4670
* 469 854
+ 4662 4672
= 4673 1
+ 64 4670
+ 854 4672
= 4676 979
= 4672 1
+ 4659 4659
+ 4662 4662
= 4680 1
+ 64 4659
+ 854 4662
= 4683 979
spec 56 64 436
refl 4682
law 4686
subst 4684 4659 64 4685 4687
+ 1 4662
= 4680 4689
refl 4679
law 4691
subst 4690 4659 64 4685 4692
subst 4681 4682 4527 4688 4693
* 469 1
+ 55 55
= 4695 4696
* 310 1
+ 55 59
= 4698 4699
all 4700
spec 80 51 436
spec 4701 51 4702
spec 4697 64 4703
subst 4678 4679 4527 4694 4704
refl 4675
law 4706
subst 4677 4670 4527 4705 4707
+ 1 4672
= 4673 4709
refl 4671
law 4711
subst 4710 4659 64 4685 4712
subst 4674 4675 4583 4708 4713
* 4654 1
+ 55 4695
= 4715 4716
spec 4701 469 4702
spec 4717 64 4718
subst 4669 4671 4583 4714 4719
refl 4666
law 4721
subst 4668 4660 4583 4720 4722
+ 1 4663
= 4664 4724
refl 4661
law 4726
subst 4725 4659 64 4685 4727
subst 4665 4666 4584 4723 4728
* 4655 1
+ 55 4715
= 4730 4731
spec 4701 4654 4702
spec 4732 64 4733
subst 4658 4661 4584 4729 4734
* 4655 59
* 4655 69
= 4737 4730
refl 4736
law 4739
subst 4738 59 64 1076 4740
* 1 69
= 4519 4742
= 4516 1
+ 4654 51
= 4745 1
+ 469 51
+ 51 4747
= 4748 350
+ 469 1
+ 51 350
= 4750 4751
+ 310 1
+ 51 8
= 4753 4754
all 4755
spec 23 51 436
spec 4756 51 4757
spec 4752 51 4758
refl 4748
law 4760
subst 4749 4747 4654 4759 4761
+ 4654 1
+ 51 4750
= 4763 4764
spec 4756 469 4757
spec 4765 51 4766
subst 4746 4748 4655 4762 4767
s 4654
= 1 4745
+ 4654 0
s 4771
= 4772 142
add0 4654
law 4774
refl 4772
law 4776
subst 4773 4771 4654 4775 4777
addS 4654 0
law 4779
subst 4746 4772 4769 4778 4780
refl 4745
law 4782
subst 4770 4745 4769 4781 4783
= 4516 142
= 4515 1
s 469
= 1 4747
= 4747 1
+ 469 0
s 4790
= 4791 142
add0 469
law 4793
refl 4791
law 4795
subst 4792 4790 469 4794 4796
addS 469 0
law 4798
subst 4789 4791 4787 4797 4799
refl 4747
law 4801
subst 4788 4747 4787 4800 4802
= 4515 142
refl 4515
law 4805
subst 4804 333 469 484 4806
subst 4786 4787 4747 4803 4807
subst 4786 4747 4654 4759 4808
refl 4516
law 4810
subst 4785 4515 4654 4809 4811
subst 4744 4769 4745 4784 4812
subst 4744 4745 4655 4768 4813
refl 4517
law 4815
subst 4743 4516 4655 4814 4816
subst 4653 4736 4656 4741 4817
subst 4653 4656 4584 4735 4818
refl 4650
law 4820
subst 4652 4517 4584 4819 4821
+ 1 4519
= 4520 4823
spec 4614 221 4615
refl 4518
law 4826
subst 4824 222 4582 4825 4827
subst 4521 4650 4585 4822 4828
subst 4521 4585 4524 4649 4829
subst 4521 4524 226 4581 4830
* 4516 1
+ 2290 4832
= 2290 4833
subst 1811 59 0 436 1813
* 4516 0
+ 222 4836
+ 2290 4836
= 1 4838
= 4838 1
+ 4582 0
add0 4582
law 4842
+ 4582 4836
+ 4586 4836
= 4845 4644
= 4836 1
* 4655 0
mul0 4655
law 4849
= 4836 368
refl 4836
law 4852
subst 4851 4516 4655 4814 4853
subst 4847 4848 0 4850 4854
refl 4844
law 4856
subst 4846 4836 0 4855 4857
+ 1 4836
= 4838 4859
refl 4837
law 4861
subst 4860 222 4582 4825 4862
subst 4840 4844 4841 4858 4863
subst 4840 4841 4582 4843 4864
subst 4839 4837 4582 4865 4862
subst 4514 4582 4837 4866 4825
subst 4834 0 59 4835 4867
subst 4514 4518 226 4831 4868
= 1 2290
refl 222
law 4871
subst 4870 222 4582 4825 4872
= 4512 1613
refl 223
law 4875
subst 4874 222 4582 4825 4876
subst 4513 4841 4582 4843 4877
subst 4513 4582 222 4873 4878
subst 4513 222 226 4869 4879
intro 4880
gen 4881
gen 4882
mp 230 4511 4883
intro 4884
= 1171 1
spec 1260 1 1261
subst 4496 103 212 4887 4500
= 1 294
= 103 212
spec 15 17 436
spec 4890 5 4891
subst 4889 18 211 4892 4503
subst 4886 18 212 4888 4893
intro 4894
gen 4895
gen 4896
gen 4897
gen 4898
mp 218 4885 4899
intro 4900
+ 598 174
+ 4902 198
= 4903 1
+ 190 103
+ 3392 179
= 4906 1
+ 192 103
+ 2362 179
= 4909 1
+ 192 18
+ 2362 294
= 4912 1
+ 17 2594
+ 5 4914
+ 194 197
= 1 4916
= 4916 1
+ 17 191
+ 5 172
+ 4919 4920
+ 102 189
+ 4922 4919
= 4923 1
+ 5 2594
+ 17 4925
+ 102 25
+ 17 103
= 4927 4928
+ 174 8
+ 5 195
= 4930 4931
all 4932
spec 34 17 436
spec 4933 5 4934
spec 4929 2594 4935
+ 191 4920
+ 17 4937
+ 189 4919
+ 102 4939
= 4940 103
= 4939 1
+ 5 192
+ 17 2362
= 4944 25
+ 1 189
= 587 4946
spec 15 191 436
spec 4947 172 4948
refl 4943
law 4950
subst 4945 192 2594 4949 4951
+ 189 25
+ 17 587
= 4953 4954
+ 598 8
+ 5 642
= 4956 4957
all 4958
spec 34 191 436
spec 4959 5 4960
spec 4955 172 4961
subst 4942 4943 4925 4952 4962
refl 4938
law 4964
subst 4941 4937 4925 4963 4965
+ 4922 1
+ 102 587
= 4967 4968
+ 179 1
= 4970 4930
all 4971
spec 23 17 436
spec 4972 191 4973
spec 4969 4920 4974
subst 4924 4938 4926 4966 4975
subst 4924 4926 4915 4936 4976
+ 4919 198
+ 4922 197
= 4979 4967
spec 2718 5 2719
refl 4978
law 4982
subst 4980 198 4920 4981 4983
+ 1 197
= 4916 4985
spec 4947 17 4948
refl 199
law 4988
subst 4986 197 4919 4987 4989
subst 4918 4978 4921 4984 4990
subst 4918 4921 4915 4977 4991
subst 4917 199 4915 4992 4989
+ 2594 211
+ 2606 1171
= 4995 1
+ 5 4919
+ 172 4997
+ 17 4922
+ 191 4999
= 5000 1
+ 172 4919
+ 5 5002
+ 191 4922
+ 17 5004
= 5005 25
+ 191 103
+ 102 572
= 5007 5008
+ 189 8
+ 5 587
= 5010 5011
all 5012
spec 34 172 436
spec 5013 17 5014
spec 5009 191 5015
refl 5003
law 5017
subst 5006 5002 4914 5016 5018
+ 191 25
+ 17 572
= 5020 5021
spec 5013 5 5014
spec 5022 4919 5023
subst 5001 5003 4915 5019 5024
+ 191 211
+ 172 5026
+ 189 1171
+ 191 5028
= 5029 572
= 5028 1
+ 5 197
+ 17 194
= 5033 25
refl 5032
law 5035
subst 5034 197 4919 4987 5036
spec 4955 17 4961
subst 5031 5032 4997 5037 5038
refl 5027
law 5040
subst 5030 5026 4997 5039 5041
+ 2606 1
+ 191 587
= 5043 5044
+ 189 5
+ 5046 1
= 5047 5010
all 5048
spec 23 172 436
spec 5049 191 5050
spec 5045 211 5051
subst 4996 5027 4998 5042 5052
subst 4996 4998 4915 5025 5053
+ 2594 18
+ 2606 294
= 5056 5043
refl 5055
law 5058
subst 5057 18 211 4892 5059
+ 1 294
= 4912 5061
refl 4911
law 5063
subst 5062 192 2594 4949 5064
subst 4913 5055 4994 5060 5065
subst 4913 4994 4915 5054 5066
subst 4913 4915 199 4993 5067
+ 2362 1
= 5069 4912
subst 5070 18 103 4500 5064
subst 4910 4911 199 5068 5071
+ 1 179
= 5073 4909
= 1 3392
refl 190
law 5076
subst 5075 190 192 436 5077
refl 4908
law 5079
subst 5074 192 190 5078 5080
subst 4907 4908 199 5072 5081
+ 174 189
+ 102 5083
+ 1 5084
= 1 4906
+ 5083 212
+ 172 598
+ 5 174
+ 5088 5089
= 5090 1
+ 1 4922
+ 174 5092
+ 174 598
+ 5 5094
+ 172 5095
= 5096 1
+ 174 4922
+ 1 5098
+ 172 5094
+ 5 5100
= 5101 8
+ 172 195
+ 174 178
= 5103 5104
+ 191 8
+ 5 572
= 5106 5107
all 5108
spec 34 174 436
spec 5109 102 5110
spec 5105 189 5111
refl 5099
law 5113
subst 5102 5098 5084 5112 5114
+ 172 8
+ 5 178
= 5116 5117
spec 5109 1 5110
spec 5118 4922 5119
subst 5097 5099 5085 5115 5120
+ 189 212
+ 174 5122
+ 598 5089
+ 172 5124
= 5125 178
= 5124 1
+ 1 194
+ 5 4902
= 5129 8
+ 1 598
= 642 5131
spec 15 189 436
spec 5132 102 5133
refl 5128
law 5135
subst 5130 194 4922 5134 5136
+ 1353 8
+ 1353 1
+ 5 5139
= 5138 5140
all 5141
spec 34 189 436
spec 5142 1 5143
spec 4958 102 5144
subst 5127 5128 5092 5137 5145
refl 5123
law 5147
subst 5126 5122 5092 5146 5148
+ 5088 1
+ 172 642
= 5150 5151
+ 191 5
+ 5153 1
= 5154 5106
all 5155
spec 23 174 436
spec 5156 189 5157
spec 5152 212 5158
subst 5091 5123 5093 5149 5159
subst 5091 5093 5085 5121 5160
+ 5083 103
+ 5088 179
= 5163 5150
refl 5162
law 5165
subst 5164 103 212 4887 5166
= 4906 5073
spec 5132 174 5133
refl 4905
law 5170
subst 5168 190 5083 5169 5171
subst 4907 5162 5087 5167 5172
subst 4907 5087 5085 5161 5173
subst 5086 4905 5085 5174 5171
+ 4922 1259
+ 5094 4920
= 5177 1
+ 1 5083
+ 102 5179
all 5118
spec 34 102 436
spec 5181 1 5182
spec 4932 5083 5183
+ 189 1259
+ 102 5185
+ 598 4920
+ 174 5187
= 5188 195
= 5187 1
+ 1 190
+ 5 3392
= 5192 8
refl 5191
law 5194
subst 5193 190 5083 5169 5195
spec 4958 174 5144
subst 5190 5191 5179 5196 5197
refl 5186
law 5199
subst 5189 5185 5179 5198 5200
+ 5094 1
+ 174 642
= 5202 5203
+ 198 1
= 5205 5116
all 5206
spec 23 102 436
spec 5207 189 5208
spec 5204 1259 5209
subst 5178 5186 5180 5201 5210
subst 5178 5180 5085 5184 5211
+ 4922 195
+ 5094 198
= 5214 5202
spec 4249 1 4250
refl 5213
law 5217
subst 5215 195 1259 5216 5218
+ 1 198
= 4903 5220
refl 196
law 5222
subst 5221 194 4922 5134 5223
subst 4904 5213 5176 5219 5224
subst 4904 5176 5085 5212 5225
subst 4904 5085 4905 5175 5226
subst 4904 4905 199 5082 5227
intro 5228
intro 5229
gen 5230
gen 5231
gen 5232
gen 5233
gen 5234
gen 5235
gen 5236
gen 5237
mp 210 4901 5238
intro 5239
+ 178 294
+ 179 294
= 5241 5242
+ 173 1
= 5154 5244
= 5153 173
imp 5245 5246
+ 3803 1
= 5248 8
= 3803 5
imp 5249 5250
all 5251
spec 40 178 436
spec 5252 179 5253
spec 5247 294 5254
mp 5243 5255 436
intro 5256
+ 5153 175
= 5258 1
+ 173 103
+ 3804 179
= 5261 1
+ 175 18
+ 630 294
= 5264 1
+ 17 1173
+ 5 5266
+ 173 175
= 1 5268
= 5268 1
+ 5089 1171
+ 4181 1173
= 5272 1
+ 174 1171
+ 5 5274
+ 172 1173
+ 17 5276
= 5277 25
= 5276 1
+ 17 175
+ 102 630
= 5281 103
refl 5280
law 5283
subst 5282 175 1173 4251 5284
+ 172 103
+ 102 178
= 5286 5287
spec 5109 17 5110
spec 5288 102 5289
subst 5279 5280 5266 5285 5290
refl 5275
law 5292
subst 5278 5274 5266 5291 5293
+ 4181 1
+ 17 178
= 5295 5296
+ 102 5
+ 5298 1
+ 102 8
= 5299 5300
all 5301
spec 23 5 436
spec 5302 174 5303
spec 5297 1171 5304
subst 5273 5275 5267 5294 5305
+ 5089 294
+ 4181 175
= 5308 5295
refl 5307
law 5310
subst 5309 294 1171 1262 5311
+ 1 175
= 5268 5313
spec 4249 5 4250
refl 5242
law 5316
subst 5314 179 5089 5315 5317
subst 5270 5307 5271 5312 5318
subst 5270 5271 5267 5306 5319
subst 5269 5242 5267 5320 5317
+ 1173 211
+ 2592 1171
= 5323 1
+ 17 174
+ 5 5325
+ 102 5326
+ 102 172
+ 17 5328
+ 174 5329
= 5330 1
+ 102 5325
+ 5 5332
+ 174 5328
+ 17 5334
= 5335 25
+ 174 103
+ 102 195
= 5337 5338
spec 5181 17 5182
spec 5339 174 5340
refl 5333
law 5342
subst 5336 5332 5266 5341 5343
+ 174 25
+ 17 195
= 5345 5346
spec 5181 5 5182
spec 5347 5325 5348
subst 5331 5333 5267 5344 5349
+ 174 211
+ 102 5351
+ 172 1171
+ 174 5353
= 5354 195
= 5353 1
+ 174 17
+ 5 5357
+ 172 102
+ 17 5359
= 5360 25
spec 4249 17 4250
refl 5358
law 5363
subst 5361 5357 5325 5362 5364
+ 172 25
= 5366 5296
spec 5109 5 5110
spec 5367 17 5368
subst 5356 5358 5326 5365 5369
refl 5352
law 5371
subst 5355 5351 5326 5370 5372
+ 2592 1
= 5374 5104
spec 5207 174 5208
spec 5375 211 5376
subst 5324 5352 5327 5373 5377
subst 5324 5327 5267 5350 5378
+ 1173 18
+ 2592 294
= 5381 5374
refl 5380
law 5383
subst 5382 18 211 4892 5384
= 5264 5061
refl 5263
law 5387
subst 5386 175 1173 4251 5388
subst 5265 5380 5322 5385 5389
subst 5265 5322 5267 5379 5390
subst 5265 5267 5242 5321 5391
= 5073 5264
= 635 5264
subst 5394 18 103 4500 5388
subst 5393 175 173 4267 5395
subst 5262 5263 5242 5392 5396
+ 1 5329
= 1 5261
+ 4181 212
+ 4183 5089
= 5401 1
+ 1 5328
+ 17 5403
+ 5 103
= 5300 5405
spec 4933 1 4934
spec 5406 5328 5407
+ 172 212
+ 17 5409
+ 191 5089
+ 102 5411
= 5412 103
= 5411 1
+ 1 5359
+ 191 174
+ 5 5416
= 5417 8
spec 2718 102 2719
refl 5415
law 5420
subst 5418 5359 5328 5419 5421
spec 5013 1 5014
spec 5108 102 5423
subst 5414 5415 5403 5422 5424
refl 5410
law 5426
subst 5413 5409 5403 5425 5427
+ 4183 1
= 5429 5008
spec 4972 172 4973
spec 5430 212 5431
subst 5402 5410 5404 5428 5432
subst 5402 5404 5398 5408 5433
+ 4181 103
+ 4183 179
= 5436 5429
refl 5435
law 5438
subst 5437 103 212 4887 5439
= 5261 5073
refl 5260
law 5442
subst 5441 173 4181 4207 5443
subst 5262 5435 5400 5440 5444
subst 5262 5400 5398 5434 5445
subst 5399 5260 5398 5446 5443
+ 4248 1171
+ 5 191
+ 5449 1173
= 5450 1
+ 1 5353
+ 191 1173
+ 5 5453
= 5454 8
= 5453 1
+ 102 5416
= 5457 103
refl 5360
law 5459
subst 5458 5359 5328 5419 5460
spec 5009 102 5015
subst 5456 5360 5329 5461 5462
refl 5452
law 5464
subst 5455 5353 5329 5463 5465
+ 5449 1
= 5467 5107
spec 23 1 436
spec 22 172 5469
spec 5468 1171 5470
subst 5451 5452 5398 5466 5471
+ 4248 294
+ 5449 175
= 5474 5467
refl 5473
law 5476
subst 5475 294 1171 1262 5477
= 5258 5313
spec 2718 1 2719
refl 5241
law 5481
subst 5479 178 4248 5480 5482
subst 5259 5473 5448 5478 5483
subst 5259 5448 5398 5472 5484
subst 5259 5398 5260 5447 5485
subst 5259 5260 5242 5397 5486
mp 5243 5257 5487
intro 5488
intro 5489
gen 5490
gen 5491
gen 5492
gen 5493
gen 5494
gen 5495
mp 188 5240 5496
intro 5497
imp 107 89
= 162 161
= 25 102
imp 5501 89
all 5502
imp 5503 89
= 103 174
imp 5505 89
all 5506
imp 5507 89
= 161 1859
= 17 102
imp 5509 5510
imp 5508 5511
= 195 17
imp 5513 89
all 5514
imp 5515 89
= 1859 162
= 102 5
imp 5517 5518
imp 5516 5519
all 5520
spec 167 5 436
spec 5521 17 5522
spec 5512 1 5523
= 195 5
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
= 8 174
imp 5530 89
all 5531
imp 5532 89
imp 5529 5533
spec 155 17 436
spec 5534 5 5535
mp 5499 5536 436
mp 5504 5524 5537
= 1 1873
subst 5539 161 162 436 1886
mp 5500 5538 5540
subst 1843 5 17 5541 515
mp 37 436 5542
intro 5543
= 195 102
imp 5545 89
all 5546
imp 5547 89
= 1859 161
= 102 17
imp 5549 5550
imp 5548 5551
= 178 17
imp 5553 89
all 5554
imp 5555 89
imp 5556 1866
all 5557
spec 167 17 436
spec 5558 5 5559
spec 5552 1 5560
mp 107 5561 436
mp 163 5562 436
mp 37 436 5563
intro 5564
mp 5499 5544 5565
intro 5566
dne 5567
intro 5568
gen 5569
gen 5570
gen 5571
mp 171 5498 5572
intro 5573
* 1 6
= 5575 0
= 174 1
= 174 195
+ 174 0
= 1 5579
+ 102 0
add0 102
law 5582
refl 5581
law 5584
subst 5580 5581 102 5583 5585
subst 5578 0 1 1731 5586
subst 5577 103 17 436 5587
intro 5588
+ 64 1
= 5590 0
= 979 0
imp 5592 140
spec 159 64 436
spec 5593 1 5594
+ 854 5
= 5596 1
* 5 117
= 1 5598
mulS 1 5
law 5600
refl 5575
law 5602
subst 5599 5575 5590 5601 5603
subst 5597 5575 0 436 5604
mp 5591 5595 5605
mp 140 5589 5606
intro 5607
+ 1873 5575
+ 1873 0
= 5609 5610
+ 1 5598
= 5612 1613
= 5598 0
imp 5613 5614
* 17 1912
+ 1 5616
= 5617 13
= 5616 5
imp 5618 5619
all 5620
spec 46 5575 436
spec 5621 0 5622
spec 5615 1873 5623
* 174 117
+ 5625 5598
= 5626 1
* 103 6
* 179 117
= 5629 1
* 17 6
* 102 117
= 5632 1
+ 5625 0
= 1 5634
add0 1873
law 5636
refl 5610
law 5638
subst 5635 5610 1873 5637 5639
= 1 5625
refl 1873
law 5642
subst 5641 1873 5631 436 5643
subst 5633 1873 5610 5640 5644
* 1 117
= 5629 5646
refl 5628
law 5648
subst 5647 103 17 436 5649
subst 5630 5631 5610 5645 5650
+ 1467 102
+ 64 5652
+ 1 5653
= 1 5629
* 212 310
* 5089 1709
= 5657 1
+ 1 64
+ 5659 5652
+ 5 854
+ 5661 1
+ 5 979
= 5662 5663
spec 22 64 5469
spec 5664 5652 5665
* 1 310
* 102 310
+ 5667 5668
* 5 1709
* 174 1709
+ 5670 5671
= 5672 1
+ 5659 5668
+ 5661 5671
= 5675 5662
= 5671 1
+ 102 1467
spec 1260 1467 1261
* 102 51
+ 5680 246
* 174 51
+ 5682 3291
= 5683 1
+ 102 246
+ 174 3291
= 5686 195
refl 5685
law 5688
subst 5687 246 1467 4095 5689
+ 1 3291
= 5683 5691
spec 53 102 436
refl 5681
law 5694
subst 5692 5680 102 5693 5695
subst 5684 5685 5678 5690 5696
* 174 350
+ 5682 238
= 5698 5699
spec 1220 51 1221
spec 5700 5 5701
subst 5677 5681 5678 5697 5702
subst 5677 5678 5652 5679 5703
refl 5674
law 5705
subst 5676 5668 5652 5704 5706
+ 1 5671
= 5672 5708
= 5670 1
+ 52 64
* 5 51
+ 5712 854
+ 1 854
= 5713 5714
spec 53 1 436
refl 5711
law 5717
subst 5715 52 1 5716 5718
* 5 350
+ 5712 59
= 5720 5721
spec 73 51 1096
spec 5722 5 5723
subst 5710 5711 5659 5719 5724
refl 5669
law 5726
subst 5709 5667 5659 5725 5727
subst 5673 5674 5660 5707 5728
* 5089 1
+ 59 238
= 5730 5731
spec 79 102 1106
spec 5732 310 5733
subst 5658 5669 5660 5729 5734
subst 5658 5660 5654 5666 5735
* 212 6
* 5089 117
= 5738 5730
= 117 1
+ 5 51
spec 1114 51 1115
+ 17 51
= 1 5743
= 5743 1
s 1768
s 1766
= 5747 142
refl 5746
law 5749
subst 5748 1768 5 1770 5750
addS 5 0
law 5752
subst 5745 5746 6 5751 5753
refl 5741
law 5755
subst 5744 5741 6 5754 5756
subst 5740 5741 310 5742 5757
refl 5737
law 5759
subst 5739 6 310 5758 5760
subst 5647 103 212 4887 5649
subst 5630 5737 5656 5761 5762
subst 5630 5656 5654 5736 5763
subst 5655 5628 5654 5764 5649
+ 5652 5659
+ 3458 174
+ 5767 5661
= 5768 1
+ 64 102
+ 1 5770
+ 1467 5771
+ 854 174
+ 5 5773
+ 3458 5774
= 5775 1
+ 1467 5770
+ 1 5777
+ 3458 5773
+ 5 5779
= 5780 8
+ 3458 979
+ 854 4082
= 5782 5783
spec 4134 64 4135
spec 5784 102 5785
refl 5778
law 5787
subst 5781 5777 5653 5786 5788
+ 3458 8
+ 5 4082
= 5790 5791
spec 4134 1 4135
spec 5792 5770 5793
subst 5776 5778 5654 5789 5794
+ 102 5659
+ 1467 5796
+ 174 5661
+ 3458 5798
= 5799 4082
= 5798 1
+ 102 64
+ 1 5802
+ 174 854
+ 5 5804
= 5805 8
spec 1260 64 1261
refl 5803
law 5808
subst 5806 5802 5770 5807 5809
spec 4932 64 5183
subst 5801 5803 5771 5810 5811
refl 5797
law 5813
subst 5800 5796 5771 5812 5814
+ 5767 1
+ 3458 195
= 5816 5817
spec 4171 102 4172
spec 5818 5659 5819
subst 5769 5797 5772 5815 5820
subst 5769 5772 5654 5795 5821
+ 5652 5575
+ 5767 5598
= 5824 5816
= 5598 1
= 5598 59
subst 5827 6 310 5758 5603
subst 5826 5667 5659 5725 5828
refl 5823
law 5830
subst 5825 5575 5659 5829 5831
= 5626 5612
= 5625 1
= 5625 238
subst 5835 6 310 5758 5643
subst 5834 5668 5652 5704 5836
refl 5609
law 5838
subst 5833 1873 5652 5837 5839
subst 5627 5823 5766 5832 5840
subst 5627 5766 5654 5822 5841
subst 5627 5654 5628 5765 5842
subst 5627 5628 5610 5651 5843
mp 5611 5624 5844
mp 5576 5608 5845
mp 5550 436 5846
intro 5847
gen 5848
mp 106 436 5849
intro 5850
dne 5851
intro 5852
intro 5853
gen 5854
gen 5855
gen 5856
mp 168 5574 5857
intro 5858
+ 5 142
= 5860 0
= 142 0
imp 5861 5862
imp 158 5863
all 5864
= 1613 0
= 0 0
imp 5866 5867
ind 158
refl 0
law 5870
intro 5871
mp 5868 5869 5872
= 9 0
nz 8
law 5875
s 18
= 5877 1
+ 17 6
= 1 5879
addS 5 1
law 5881
refl 5860
law 5883
subst 5880 5860 9 5882 5884
subst 5878 5860 0 436 5885
mp 5874 5876 5886
intro 5887
dne 5888
intro 5889
intro 5890
gen 5891
mp 5865 5873 5892
gen 5893
mp 160 5859 5894
intro 5895
imp 135 89
= 8 117
imp 5898 89
all 5899
imp 5900 89
imp 5897 5901
all 5902
imp 155 5903
all 5904
imp 92 89
imp 157 89
all 5907
imp 5908 89
imp 5906 5909
all 5910
ind 155
mp 92 436 1838
intro 5913
dne 5914
intro 5915
gen 5916
mp 5911 5912 5917
= 25 1912
imp 5919 89
all 5920
imp 5921 89
s 174
= 8 5923
imp 5924 89
all 5925
imp 5926 89
= 8 102
imp 5928 89
all 5929
imp 5930 89
spec 123 17 1932
imp 111 89
spec 5534 1 436
+ 5923 1
= 5935 5
imp 5936 89
all 5937
imp 5938 89
= 5935 6
imp 5940 89
all 5941
imp 5942 89
imp 5528 5943
spec 124 17 436
spec 5944 1 5945
mp 111 5946 436
subst 5939 142 5 1884 5947
mp 1917 436 5948
intro 5949
mp 5933 5934 5950
mp 5931 5932 5951
subst 5927 142 5 1884 5952
mp 5922 436 5953
intro 5954
gen 5955
mp 145 1855 5956
intro 5957
dne 5958
mp 5901 436 5959
intro 5960
= 8 1912
imp 5962 89
all 5963
imp 5964 89
spec 92 6 436
subst 5965 0 1 1731 5966
mp 5901 436 5967
intro 5968
mp 141 5961 5969
intro 5970
dne 5971
intro 5972
gen 5973
intro 5974
gen 5975
mp 5905 5918 5976
mp 156 5896 5977
intro 5978
imp 5862 89
= 6 142
imp 5981 89
all 5982
imp 5983 89
imp 5980 5984
imp 147 5985
all 5986
imp 5867 89
= 0 142
imp 5989 89
all 5990
imp 5991 89
imp 5988 5992
ind 147
mp 5867 436 5871
intro 5995
dne 5996
intro 5997
mp 5993 5994 5998
= 142 142
spec 5982 1 436
refl 142
law 6002
mp 6000 6001 6003
intro 6004
intro 6005
intro 6006
gen 6007
mp 5987 5999 6008
mp 148 5979 6009
intro 6010
= 118 17
imp 6012 89
all 6013
imp 6014 89
spec 130 5 436
= 5935 17
imp 6017 89
all 6018
imp 6019 89
imp 98 5939
imp 6020 6021
all 6022
spec 115 6 436
spec 6023 1 6024
spec 1923 5 6025
mp 135 6026 436
spec 99 5 553
subst 1843 5 1 436 515
mp 1730 6028 6029
mp 153 6027 6030
mp 6015 6016 6031
intro 6032
intro 6033
gen 6034
gen 6035
mp 139 6011 6036
intro 6037
nz 1
law 6039
= 5860 1768
+ 1 6
= 6042 1613
= 6 0
imp 6043 6044
+ 1 117
= 6046 13
= 117 5
imp 6047 6048
all 6049
spec 46 142 436
spec 6050 0 6051
spec 6045 5 6052
= 5879 1
+ 117 5
= 6055 1
subst 6056 5 1768 1773 436
+ 51 13
= 1 6055
+ 1709 5
= 6060 1
+ 51 18
= 6062 350
refl 4754
law 6064
subst 6063 8 13 1116 6065
+ 1709 1
+ 51 25
= 6067 6068
spec 4756 5 4757
spec 6069 1 6070
subst 6061 4754 6058 6066 6071
= 6055 13
refl 7
law 6074
subst 6073 6 310 5758 6075
subst 6056 4753 6058 6072 6076
subst 6059 7 6058 6077 6075
+ 5 350
+ 17 310
= 6080 1
+ 17 350
= 6082 6068
all 5406
spec 34 5 436
spec 6084 51 6085
spec 6083 1 6086
subst 6081 4754 6058 6066 6087
= 5879 25
= 6 1
= 1 5741
= 5741 1
s 1613
= 5746 142
add0 1
law 6095
refl 6093
law 6097
subst 6094 1613 1 6096 6098
addS 1 0
law 6100
subst 6092 6093 142 6099 6101
refl 847
law 6103
subst 6091 847 142 6102 6104
subst 6090 847 350 1937 6105
subst 6089 142 350 6106 5884
subst 6054 6079 6058 6088 6107
subst 6054 6058 7 6078 6108
subst 6054 7 1768 6057 6109
mp 6041 6053 6110
mp 5862 6040 6111
mp 89 436 6112
intro 6113
gen 6114
mp 128 436 6115
intro 6116
dne 6117
intro 6118
gen 6119
mp 131 6038 6120
intro 6121
= 1913 117
imp 6123 89
all 6124
imp 6125 89
spec 6124 1 436
+ 1912 5
= 6128 142
= 1 5298
refl 25
law 6131
subst 6130 25 5 436 6132
subst 1843 5 25 6133 515
= 6128 1
+ 51 42
s 25
s 5298
= 1 6138
= 6138 1
+ 42 51
+ 5 102
+ 6142 51
= 6143 1
+ 1 1709
= 6079 4754
spec 34 1 436
spec 33 51 6147
spec 6146 17 6148
+ 1 5743
+ 102 51
+ 5 6151
= 6152 8
spec 4890 51 4891
refl 6150
law 6155
subst 6153 5743 1709 6154 6156
+ 6142 1
= 6158 5405
spec 22 17 5469
spec 6159 51 6160
subst 6144 6150 6145 6157 6161
subst 6144 6145 6136 6149 6162
s 42
= 1 6143
+ 42 0
s 6166
+ 6142 0
s 6168
= 6169 142
add0 42
law 6171
refl 6167
law 6173
subst 6170 6166 42 6172 6174
addS 42 0
law 6176
subst 6144 6167 6164 6175 6177
refl 6141
law 6179
subst 6165 6141 6164 6178 6180
= 6138 142
spec 4890 1 4891
refl 6137
law 6184
subst 6182 25 42 6183 6185
subst 6140 6164 6141 6181 6186
subst 6140 6141 6136 6163 6187
subst 6139 6137 6136 6188 6185
+ 402 5
= 6190 1
+ 51 5298
= 6192 350
refl 6068
law 6194
subst 6193 25 42 6183 6195
+ 402 1
+ 51 103
= 6197 6198
spec 4756 17 4757
spec 6199 1 6200
subst 6191 6068 6136 6196 6201
= 6128 13
= 1912 1
= 1 6151
= 6151 1
s 5581
= 6207 142
add0 17
law 6209
refl 5747
law 6211
subst 6208 1766 17 6210 6212
addS 17 0
law 6214
subst 6206 5747 117 6213 6215
refl 5743
law 6217
subst 6205 5743 117 6216 6218
subst 6204 5743 1709 6154 6219
refl 118
law 6221
subst 6203 117 1709 6220 6222
subst 6135 6067 6136 6202 6223
subst 6135 6136 6137 6189 6224
subst 6129 25 5 6134 6225
mp 119 6127 6226
intro 6227
mp 6126 436 6228
intro 6229
gen 6230
mp 97 436 6231
intro 6232
dne 6233
intro 6234
gen 6235
gen 6236
mp 125 6122 6237
intro 6238
= 178 102
imp 6240 89
all 6241
imp 6242 89
= 4930 17
spec 6241 8 436
+ 172 18
= 6246 1
= 1 102
subst 4499 103 17 436 4498
refl 17
law 6250
subst 6248 17 103 6249 6251
= 6246 13
= 1 174
= 1 173
refl 179
law 6256
subst 6255 179 102 436 6257
refl 102
law 6259
subst 6254 102 179 6258 6260
+ 1 5089
+ 173 5
= 1 6263
= 6263 1
+ 5089 1
+ 4181 5
= 6267 1
+ 5 1259
spec 6084 1 6085
spec 32 174 6270
+ 17 198
= 6272 25
refl 4931
law 6274
subst 6273 195 1259 5216 6275
spec 5297 1 5304
subst 6268 4931 6269 6276 6277
subst 6268 6269 6262 6271 6278
= 6263 13
refl 4970
law 6281
subst 6280 179 5089 5315 6282
subst 6265 6266 6262 6279 6283
subst 6264 4970 6262 6284 6282
+ 174 13
+ 172 211
= 6287 1
+ 5 173
= 6289 8
refl 5073
law 6291
subst 6290 179 5089 5315 6292
spec 5118 5 5119
subst 6288 5073 6262 6293 6294
= 6246 178
refl 4930
law 6297
subst 6296 8 13 1116 6298
subst 6247 6286 6262 6295 6299
subst 6247 6262 4970 6285 6300
subst 6253 179 102 6261 6301
subst 6247 103 17 6252 6302
mp 6244 6245 6303
intro 6304
mp 6243 436 6305
intro 6306
gen 6307
mp 106 436 6308
intro 6309
dne 6310
mp 5516 436 6311
intro 6312
gen 6313
mp 106 436 6314
intro 6315
dne 6316
intro 6317
intro 6318
gen 6319
gen 6320
gen 6321
mp 116 6239 6322
intro 6323
= 1768 1
spec 96 0 436
= 1766 1
subst 6327 5 1 436 1770
mp 6325 6326 6328
intro 6329
intro 6330
gen 6331
gen 6332
mp 101 6324 6333
intro 6334
spec 90 1 436
spec 3 1 436
mp 3 6336 6337
intro 6338
gen 6339
mp 93 6335 6340
intro 6341
* 69 142
* 17 162
= 6343 6344
imp 84 6345
all 6346
* 59 0
* 5 368
= 6348 6349
ind 84
* 69 0
= 6352 1
= 1457 70
= 1 375
refl 368
law 6356
subst 6355 368 0 441 6357
refl 375
law 6359
subst 6354 0 368 6358 6360
= 1 1457
subst 6362 375 0 438 6360
subst 1818 375 6349 6361 6363
mul0 59
law 6365
subst 6353 0 6349 6364 6366
mp 6350 6351 6367
* 276 6
= 6369 1
+ 82 69
* 276 5
+ 6372 276
= 6373 1
+ 83 69
* 102 69
+ 6376 276
= 6377 1
+ 59 5
* 17 6379
+ 69 17
* 102 6381
= 6382 240
= 1 5631
mulS 5 1
law 6385
refl 162
law 6387
subst 6384 162 6379 6386 6388
refl 6380
law 6390
subst 6383 6379 162 6389 6391
= 1 6382
+ 69 1
* 102 6394
+ 6376 240
= 6395 6396
spec 1236 59 1237
spec 6397 5 6398
subst 6393 6380 6375 6399 6391
subst 6378 6380 6344 6392 6400
+ 1 276
= 6373 6402
refl 6371
law 6404
subst 6403 82 83 436 6405
subst 6374 6375 6344 6401 6406
mulS 69 1
law 6408
subst 6370 6371 6344 6407 6409
intro 6410
gen 6411
mp 6347 6368 6412
gen 6413
gen 6414
mp 87 6342 6415
intro 6416
* 294 5
= 6418 1
* 5 294
= 6420 1
+ 916 64
+ 1467 854
= 6423 1
+ 70 64
+ 246 854
+ 246 1
= 6426 6427
spec 66 1 436
spec 65 5 6429
refl 6425
law 6431
subst 6428 64 59 6430 6432
= 6423 5714
spec 65 17 6429
refl 6422
law 6436
subst 6434 916 70 6435 6437
subst 6424 6425 77 6433 6438
* 5 103
+ 1467 59
= 6440 6441
spec 73 17 1096
spec 6442 5 6443
subst 6421 6422 77 6439 6444
* 294 1
* 1 294
= 6446 6447
spec 66 18 436
spec 6448 1 6449
subst 6419 1120 77 6445 6450
gen 6451
gen 6452
gen 6453
mp 81 6417 6454
intro 6455
* 17 5860
+ 69 161
= 6457 6458
imp 72 6459
all 6460
* 5 1613
+ 59 375
= 6462 6463
ind 72
* 17 1768
= 6466 1
= 69 1
+ 59 0
+ 69 0
= 6470 6394
refl 6469
law 6472
subst 6471 0 375 6363 6473
= 1 6470
add0 59
law 6476
subst 6475 6469 59 6477 6473
subst 6468 6469 6463 6474 6478
= 6466 70
refl 6462
law 6481
subst 6480 1613 1 6096 6482
subst 6467 59 6463 6479 6483
mp 6464 6465 6484
* 102 5879
= 6486 1
* 17 9
* 102 5877
= 6489 1
+ 68 17
* 102 18
+ 6492 102
= 6493 1
+ 71 17
+ 276 246
+ 6496 102
= 6497 1
+ 70 17
+ 69 6499
+ 246 102
+ 276 6501
+ 276 1
= 6502 6503
mulS 17 1
law 6505
subst 5539 161 6499 6506 1886
refl 6500
law 6508
subst 6504 6499 161 6507 6509
+ 6496 1
+ 276 6427
= 6511 6512
+ 1203 5
+ 6514 1
+ 1203 8
= 6515 6516
all 6517
spec 23 69 436
spec 6518 70 6519
spec 6513 17 6520
subst 6498 6500 6458 6510 6521
= 6493 212
refl 6491
law 6524
subst 6523 68 71 436 6525
subst 6494 6495 6458 6522 6526
mulS 17 8
law 6528
subst 6490 6491 6458 6527 6529
= 6486 240
refl 6457
law 6532
subst 6531 5860 9 5882 6533
subst 6487 6488 6458 6530 6534
intro 6535
gen 6536
mp 6461 6485 6537
gen 6538
gen 6539
mp 75 6456 6540
intro 6541
* 142 5
= 162 6543
imp 65 6544
all 6545
= 368 48
ind 65
= 375 1
= 1 374
refl 48
law 6551
subst 6550 48 0 1504 6552
subst 6549 0 48 6553 441
mp 6547 6548 6554
= 5631 1
= 6381 1
+ 64 5
* 6 17
= 1 6559
spec 62 1 436
spec 61 5 6561
refl 6543
law 6563
subst 6560 6543 6558 6562 6564
= 6381 42
refl 6379
law 6567
subst 6566 59 64 436 6568
subst 6557 6558 6543 6565 6569
subst 6556 6379 6543 6570 6386
intro 6571
gen 6572
mp 6546 6555 6573
gen 6574
mp 67 6542 6575
intro 6576
* 6 142
+ 162 142
= 6578 6579
imp 61 6580
all 6581
* 142 0
+ 368 0
= 6583 6584
ind 61
* 6 0
= 6587 1
+ 375 0
= 1 6589
add0 368
law 6591
refl 6584
law 6593
subst 6590 6584 368 6592 6594
subst 1818 368 6584 6595 6358
mul0 142
law 6597
subst 6588 0 6584 6596 6598
mp 6585 6586 6599
* 117 6
= 6601 1
+ 58 6
* 117 5
+ 6604 117
= 6605 1
+ 60 6
+ 69 5
+ 6608 117
= 6609 1
+ 60 5
s 6611
+ 6608 17
s 6613
= 6614 1
+ 6379 1
s 6616
+ 6381 5
s 6618
= 6619 1
+ 6379 142
+ 6381 6
= 6622 6042
refl 6621
law 6624
subst 6623 6379 162 6389 6625
= 1 6622
addS 6379 1
law 6628
subst 6627 6621 6617 6629 6625
subst 6620 6621 6579 6626 6630
= 6614 142
+ 6608 1
+ 6394 5
= 6633 6634
+ 276 5
+ 6636 1
+ 6503 5
= 6637 6638
all 6639
spec 29 59 436
spec 6640 1 6641
spec 6635 5 6642
refl 6612
law 6644
subst 6632 6611 6616 6643 6645
subst 6615 6617 6579 6631 6646
addS 60 5
law 6648
subst 6610 6612 6579 6647 6649
= 6605 6046
refl 6603
law 6652
subst 6651 58 60 436 6653
subst 6606 6607 6579 6650 6654
mulS 6 1
law 6656
subst 6602 6603 6579 6655 6657
intro 6658
gen 6659
mp 6582 6600 6660
gen 6661
mp 63 6577 6662
intro 6663
* 51 142
= 6665 142
imp 56 6666
all 6667
* 51 0
= 6669 0
ind 56
mul0 51
law 6672
mp 6670 6671 6673
* 51 6
= 6675 1
+ 55 51
* 51 5
+ 6678 51
= 6679 1
+ 55 0
s 6681
+ 6678 0
s 6683
= 6684 1
s 55
s 6678
= 6687 142
refl 6686
law 6689
subst 6688 55 1 436 6690
= 6684 142
add0 55
law 6693
refl 6682
law 6695
subst 6692 6681 55 6694 6696
subst 6685 6686 142 6691 6697
addS 55 0
law 6699
subst 6680 6682 142 6698 6700
mulS 51 1
law 6702
subst 6676 6677 142 6701 6703
intro 6704
gen 6705
mp 6668 6674 6706
mp 57 6664 6707
intro 6708
= 5712 1
+ 368 1
+ 375 5
= 6712 1
= 6712 13
refl 6711
law 6715
subst 6714 368 0 441 6716
subst 6713 2 1 6337 6717
mulS 1 0
law 6719
subst 6710 6711 1 6718 6720
gen 6721
mp 54 6709 6722
intro 6723
= 1857 0
imp 49 6725
all 6726
= 364 0
ind 49
mp 6728 6729 1490
= 1876 1
+ 48 0
+ 374 0
= 6733 1
add0 48
law 6735
subst 6734 48 0 436 6736
mulS 0 1
law 6738
subst 6731 6732 0 6737 6739
intro 6740
gen 6741
mp 6727 6730 6742
mp 50 6724 6743
intro 6744
= 103 25
imp 6746 5550
= 195 8
imp 6748 1865
all 6749
spec 40 17 436
spec 6750 5 6751
spec 6747 1 6752
= 5298 1
= 6142 1
spec 14 5 1936
subst 6755 13 8 6756 436
subst 6754 42 8 6757 6183
mp 36 6753 6758
intro 6759
gen 6760
gen 6761
gen 6762
mp 47 6745 6763
intro 6764
+ 17 142
= 6766 5860
imp 6767 37
imp 38 6768
all 6769
= 1768 1613
imp 6771 94
ind 38
subst 6327 1613 1 6096 436
subst 510 1768 1 6774 1773
intro 6775
mp 6772 6773 6776
= 6137 9
inj 25 8
law 6779
+ 102 6
= 6781 1
subst 6782 5860 9 5882 436
= 1 6781
addS 17 1
law 6785
refl 6766
law 6787
subst 6784 6766 6137 6786 6788
subst 6140 6766 9 6783 6789
mp 6778 6780 6790
mp 36 436 6791
intro 6792
intro 6793
gen 6794
mp 6770 6777 6795
gen 6796
gen 6797
mp 41 6765 6798
intro 6799
+ 102 18
= 6801 1
+ 294 5
= 6803 1
+ 211 1
+ 1171 1
= 6806 4928
spec 5302 17 5303
spec 6807 1 6808
= 6803 13
refl 19
law 6811
subst 6810 18 211 4892 6812
subst 6804 6805 31 6809 6813
= 1 6803
+ 294 1
= 6816 4927
spec 4972 5 4973
spec 6817 1 6818
subst 6815 19 20 6819 6812
subst 6802 19 31 6814 6820
gen 6821
gen 6822
gen 6823
mp 35 6800 6824
intro 6825
+ 17 13
+ 5298 17
= 1 6828
spec 4972 1 4973
spec 5301 5 6830
refl 26
law 6832
subst 6829 26 6827 6831 6833
= 6801 103
refl 20
law 6836
subst 6835 8 13 1116 6837
subst 6802 6827 26 6834 6838
subst 6804 20 26 6839 6819
gen 6840
gen 6841
gen 6842
mp 30 6826 6843
intro 6844
+ 18 142
+ 17 5860
= 6846 6847
imp 21 6848
all 6849
+ 8 0
+ 5 1613
= 6851 6852
ind 21
+ 18 0
= 6855 1
= 18 25
= 1 1768
refl 1613
law 6859
subst 6858 1613 1 6096 6860
refl 8
law 6862
subst 6857 1 1613 6861 6863
add0 8
law 6865
subst 6856 8 6852 6864 6866
mp 6853 6854 6867
+ 294 6
= 6869 1
s 19
s 6803
= 6872 1
s 20
s 6801
= 6875 1
+ 17 9
+ 102 5877
= 6878 103
refl 6877
law 6880
subst 6879 9 5860 5885 6881
= 1 6878
addS 17 8
law 6884
subst 6883 6877 6874 6885 6881
subst 6876 6877 6847 6882 6886
= 6872 142
refl 6871
law 6889
subst 6888 19 20 436 6890
subst 6873 6874 6847 6887 6891
addS 18 1
law 6893
subst 6870 6871 6847 6892 6894
intro 6895
gen 6896
mp 6850 6868 6897
gen 6898
gen 6899
mp 24 6845 6900
intro 6901
+ 142 5
= 5860 6903
imp 14 6904
all 6905
= 1613 2
ind 14
= 1 2609
refl 2
law 6910
subst 6909 2 1 6337 6911
subst 6325 1 2 6912 6096
mp 6907 6908 6913
s 13
+ 6 17
= 1 6916
spec 11 1 436
spec 10 5 6918
refl 6903
law 6920
subst 6917 6903 6915 6919 6921
= 5877 142
refl 9
law 6924
subst 6923 8 13 436 6925
subst 5878 6915 6903 6922 6926
subst 6054 9 6903 6927 5882
intro 6928
gen 6929
mp 6906 6914 6930
gen 6931
mp 16 6902 6932
intro 6933
+ 6 142
s 5860
= 6935 6936
imp 10 6937
all 6938
+ 142 0
= 6940 6093
ind 10
+ 6 0
= 6943 1
subst 5981 1 1613 6861 6003
add0 142
law 6946
subst 6944 142 6093 6945 6947
mp 6941 6942 6948
+ 117 6
= 6950 1
s 7
s 6055
= 6953 1
s 9
s 5877
= 6956 142
refl 6955
law 6958
subst 6957 9 5860 5885 6959
= 6953 142
refl 6952
law 6962
subst 6961 7 9 436 6963
subst 6954 6955 6936 6960 6964
addS 6 1
law 6966
subst 6951 6952 6936 6965 6967
intro 6968
gen 6969
mp 6939 6949 6970
gen 6971
mp 12 6934 6972
intro 6973
+ 0 142
= 6975 142
imp 3 6976
all 6977
= 1493 0
ind 3
mp 6979 6980 1495
+ 0 6
= 6982 1
s 2
s 2609
= 6985 142
refl 6984
law 6987
subst 6986 2 1 436 6988
addS 0 1
law 6990
subst 6983 6984 142 6989 6991
intro 6992
gen 6993
mp 6978 6981 6994
mp 4 6974 6995"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → (((n3 * n3) = ((n0 * (n4 * n4)) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False))) → ((((n1 * 0) = 0) → (((((n2 * 0) = 0) → ((((((((n1 * n1) + (0 * 0)) + ((0 * ((n2 * n2) + (0 * 0))) + (n0 * ((0 * n2) + (n2 * 0))))) + 0) = ((((0 * n1) + (n1 * 0)) + ((n0 * ((n2 * n2) + (0 * 0))) + (0 * ((0 * n2) + (n2 * 0))))) + (Nat.succ 0))) → (((((∀ n3 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n3 * n4) = 0) → (((n5 * n6) = 0) → ((((((n3 * n3) + (n4 * n4)) + ((0 * ((n5 * n5) + (n6 * n6))) + (n0 * ((n6 * n5) + (n5 * n6))))) + 0) = ((((n4 * n3) + (n3 * n4)) + ((n0 * ((n5 * n5) + (n6 * n6))) + (0 * ((n6 * n5) + (n5 * n6))))) + (Nat.succ 0))) → (((∀ n7 : Nat, ((((Nat.succ ((Nat.succ 0) + n4)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, ((((n1 + 0) + n7) = (n3 + n4)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → (((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0)))) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) ∧ ((n3 * n3) = ((n0 * (n4 * n4)) + (Nat.succ 0))))) → (∃ n4 : Nat, ((n1 + n4) = n3)))) → (((n1 * 0) = 0) ∧ (((n2 * 0) = 0) ∧ ((((((n1 * n1) + (0 * 0)) + ((0 * ((n2 * n2) + (0 * 0))) + (n0 * ((0 * n2) + (n2 * 0))))) + 0) = ((((0 * n1) + (n1 * 0)) + ((n0 * ((n2 * n2) + (0 * 0))) + (0 * ((0 * n2) + (n2 * 0))))) + (Nat.succ 0))) ∧ ((∃ n3 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n3) = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n3 * n4) = 0) → (((n5 * n6) = 0) → ((((((n3 * n3) + (n4 * n4)) + ((0 * ((n5 * n5) + (n6 * n6))) + (n0 * ((n6 * n5) + (n5 * n6))))) + 0) = ((((n4 * n3) + (n3 * n4)) + ((n0 * ((n5 * n5) + (n6 * n6))) + (0 * ((n6 * n5) + (n5 * n6))))) + (Nat.succ 0))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ 0) + n4)) + n7) = n3)) → (∃ n7 : Nat, (((n1 + 0) + n7) = (n3 + n4))))))))))))))))))))))) :=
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
