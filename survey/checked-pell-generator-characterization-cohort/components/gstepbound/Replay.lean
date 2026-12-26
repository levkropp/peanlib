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
* 254 14
s 705
= 46 706
imp 707 18
all 708
imp 709 18
* 12 706
+ 711 44
= 22 712
imp 713 18
all 714
imp 715 18
imp 716 18
imp 710 717
imp 718 18
= 60 271
imp 720 18
all 721
imp 722 18
imp 723 346
all 724
all 725
all 726
imp 727 18
imp 719 728
imp 729 18
imp 730 18
imp 31 731
imp 732 18
imp 733 18
all 734
imp 735 18
imp 736 18
all 737
imp 738 18
imp 739 18
all 740
imp 741 18
imp 742 18
all 743
imp 744 18
imp 745 18
all 746
imp 747 18
imp 748 18
all 749
imp 750 18
all 751
all 752
all 753
all 754
all 755
all 756
all 757
= 101 38
= 32 22
= 33 14
= 37 12
imp 762 18
imp 761 763
imp 764 18
imp 765 18
imp 760 766
imp 767 18
imp 768 18
imp 759 769
imp 770 18
imp 485 771
imp 601 772
all 773
all 774
all 775
all 776
all 777
all 778
all 779
all 780
all 781
all 782
all 783
all 784
all 785
all 786
all 787
imp 687 650
imp 601 789
all 790
all 791
all 792
all 793
all 794
all 795
all 796
all 797
all 798
all 799
all 800
all 801
all 802
all 803
all 804
imp 805 18
imp 788 806
imp 807 18
imp 808 18
imp 758 809
imp 810 18
imp 811 18
imp 704 812
imp 813 18
imp 814 18
imp 567 815
imp 816 18
imp 817 18
imp 253 818
imp 819 18
* 38 38
* 22 22
+ 821 822
* 14 14
* 12 12
+ 824 825
* 37 826
* 12 14
+ 828 154
* 33 829
+ 827 830
+ 823 831
+ 832 0
* 22 38
+ 834 123
* 33 826
* 37 829
+ 836 837
+ 835 838
+ 839 1
= 833 840
* 100 826
* 271 829
+ 842 843
+ 823 844
+ 845 0
* 271 826
* 100 829
+ 847 848
+ 835 849
+ 850 1
= 846 851
imp 852 18
imp 155 853
imp 854 18
imp 855 18
imp 124 856
imp 857 18
imp 739 858
all 859
all 860
all 861
all 862
all 863
imp 841 864
imp 155 865
imp 124 866
imp 514 867
all 868
all 869
all 870
all 871
all 872
all 873
= 60 37
imp 875 18
all 876
imp 877 18
imp 739 878
all 879
all 880
all 881
all 882
all 883
imp 878 884
imp 841 885
imp 155 886
imp 124 887
imp 514 888
all 889
all 890
all 891
all 892
all 893
all 894
* 271 100
= 896 0
* 112 101
= 898 0
* 32 33
= 900 0
* 112 112
* 101 101
+ 902 903
* 32 32
* 33 33
+ 905 906
* 100 907
* 33 32
+ 909 900
* 271 910
+ 908 911
+ 904 912
+ 913 0
* 101 112
+ 915 898
* 271 907
* 100 910
+ 917 918
+ 916 919
+ 920 1
= 914 921
+ 1 112
s 923
+ 924 12
= 925 100
imp 926 18
all 927
imp 928 18
s 32
+ 930 12
= 931 101
imp 932 18
all 933
imp 934 18
= 116 22
imp 936 18
all 937
imp 938 18
imp 739 939
imp 935 940
imp 929 941
imp 922 942
imp 901 943
imp 899 944
imp 897 945
all 946
all 947
all 948
all 949
all 950
all 951
all 952
all 953
all 954
all 955
all 956
* 380 496
= 958 0
* 488 363
= 960 0
* 488 488
* 363 363
+ 962 963
* 271 271
* 100 100
+ 965 966
* 496 967
* 100 271
+ 969 896
* 380 970
+ 968 971
+ 964 972
+ 973 0
* 363 488
+ 975 960
* 380 967
* 496 970
+ 977 978
+ 976 979
+ 980 1
= 974 981
+ 1 488
s 983
+ 984 12
= 985 496
imp 986 18
all 987
imp 988 18
+ 272 12
= 990 363
imp 991 18
all 992
imp 993 18
+ 496 488
+ 995 12
= 996 39
imp 997 18
all 998
imp 999 18
imp 687 1000
imp 601 1001
imp 994 1002
imp 989 1003
imp 982 1004
imp 897 1005
imp 961 1006
imp 959 1007
all 1008
all 1009
all 1010
all 1011
all 1012
all 1013
all 1014
all 1015
all 1016
all 1017
all 1018
all 1019
all 1020
all 1021
all 1022
imp 957 1023
imp 895 1024
imp 874 1025
imp 820 1026"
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
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 160 5
imp 174 89
all 175
imp 176 89
imp 104 89
imp 177 178
all 179
all 180
= 1 0
imp 182 89
s 1
= 5 184
imp 185 89
all 186
imp 187 89
imp 183 188
all 189
imp 108 89
= 8 17
imp 192 89
all 193
imp 194 89
imp 191 195
all 196
all 197
imp 178 177
imp 108 199
all 200
all 201
imp 195 104
imp 108 203
all 204
all 205
= 8 0
imp 207 182
all 208
all 209
* 17 184
* 5 184
= 211 212
imp 213 37
imp 117 214
all 215
all 216
all 217
all 214
all 219
all 220
v n5
* 222 127
= 223 0
* 112 17
= 225 0
= 59 0
* 112 112
* 17 17
+ 228 229
* 5 5
* 1 1
+ 231 232
* 127 233
+ 64 59
* 222 235
+ 234 236
+ 230 237
+ 238 0
* 17 112
+ 240 225
* 222 233
* 127 235
+ 242 243
+ 241 244
+ 245 51
= 239 246
+ 51 0
* 248 248
+ 249 51
+ 0 0
* 251 251
+ 252 0
+ 250 253
* 254 254
+ 255 250
s 256
+ 257 1
* 51 5
s 259
= 258 260
imp 261 89
all 262
imp 263 89
* 1 260
+ 265 256
= 17 266
imp 267 89
all 268
imp 269 89
imp 270 89
imp 264 271
imp 272 89
v n6
+ 274 222
* 275 275
+ 276 274
+ 127 112
* 278 278
+ 279 127
+ 277 280
* 281 281
+ 282 277
s 283
+ 284 1
v n7
s 286
* 287 5
s 288
= 285 289
imp 290 89
all 291
imp 292 89
* 1 289
+ 294 283
= 17 295
imp 296 89
all 297
imp 298 89
imp 299 89
imp 293 300
imp 301 89
s 112
+ 303 1
v n10
= 304 305
imp 306 89
all 307
imp 308 89
* 303 127
s 310
= 160 311
imp 312 89
all 313
imp 314 89
* 1 311
+ 316 17
= 222 317
imp 318 89
all 319
imp 320 89
imp 321 89
imp 315 322
imp 323 89
s 303
* 325 127
s 326
= 7 327
imp 328 89
all 329
imp 330 89
* 1 327
+ 332 5
= 222 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 331 338
imp 339 89
v n9
+ 286 274
* 342 342
+ 343 286
+ 222 127
* 345 345
+ 346 222
+ 344 347
* 348 348
+ 349 344
= 341 350
v n8
+ 112 17
* 353 353
+ 354 112
* 8 8
+ 356 5
+ 355 357
* 358 358
+ 359 355
= 352 360
v n21
* 286 362
v n20
* 274 364
+ 363 365
v n23
v n19
* 222 368
v n18
* 127 370
+ 369 371
* 367 372
v n22
* 127 368
* 222 370
+ 375 376
* 374 377
+ 373 378
+ 366 379
+ 380 17
* 274 362
* 286 364
+ 382 383
* 374 372
* 367 377
+ 385 386
+ 384 387
+ 388 112
= 381 389
* 286 368
* 274 370
+ 391 392
* 222 362
* 127 364
+ 394 395
+ 393 396
+ 397 1
* 274 368
* 286 370
+ 399 400
* 127 362
* 222 364
+ 402 403
+ 401 404
+ 405 5
= 398 406
imp 407 89
imp 227 408
imp 409 89
imp 410 89
imp 390 411
imp 412 89
imp 413 89
imp 226 414
imp 415 89
imp 416 89
imp 361 417
imp 418 89
imp 419 89
imp 351 420
imp 421 89
imp 422 89
all 423
imp 424 89
imp 425 89
all 426
imp 427 89
imp 428 89
all 429
imp 430 89
imp 431 89
all 432
imp 433 89
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 443 89
all 444
imp 445 89
imp 340 446
imp 324 447
imp 309 448
all 449
all 450
all 451
imp 452 89
imp 302 453
imp 454 89
imp 455 89
imp 273 456
imp 457 89
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
* 341 233
* 305 235
+ 465 466
+ 230 467
+ 468 0
* 305 233
* 341 235
+ 470 471
+ 241 472
+ 473 51
= 469 474
imp 475 89
imp 227 476
imp 477 89
imp 478 89
imp 226 479
imp 480 89
imp 464 481
all 482
all 483
all 484
all 485
all 486
imp 247 487
imp 227 488
imp 226 489
imp 224 490
all 491
all 492
all 493
all 494
all 495
all 496
imp 497 497
= 285 260
imp 499 89
all 500
imp 501 89
+ 265 283
= 17 503
imp 504 89
all 505
imp 506 89
imp 507 89
imp 502 508
imp 509 89
= 304 0
imp 511 89
all 512
imp 513 89
+ 383 399
v n17
* 127 516
+ 376 517
* 374 518
* 222 516
+ 371 520
* 362 521
+ 519 522
+ 515 523
+ 524 17
+ 365 391
* 362 518
* 374 521
+ 527 528
+ 526 529
+ 530 112
= 525 531
* 274 516
+ 400 533
+ 403 375
+ 534 535
+ 536 1
* 286 516
+ 392 538
+ 395 369
+ 539 540
+ 541 5
= 537 542
imp 543 89
imp 227 544
imp 545 89
imp 546 89
imp 532 547
imp 548 89
imp 549 89
imp 226 550
imp 551 89
imp 552 89
imp 361 553
imp 554 89
imp 555 89
imp 351 556
imp 557 89
imp 558 89
all 559
imp 560 89
imp 561 89
all 562
imp 563 89
imp 564 89
all 565
imp 566 89
imp 567 89
all 568
imp 569 89
imp 570 89
all 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 576 89
all 577
imp 578 89
imp 579 89
all 580
imp 581 89
imp 340 582
imp 324 583
imp 514 584
all 585
all 586
all 587
imp 588 89
imp 510 589
imp 590 89
imp 591 89
imp 273 592
imp 593 89
imp 594 89
all 595
imp 596 89
imp 597 89
all 598
imp 599 89
= 51 112
= 0 17
= 0 5
= 0 1
imp 604 89
imp 603 605
imp 606 89
imp 607 89
imp 602 608
imp 609 89
imp 610 89
imp 601 611
imp 612 89
imp 600 613
all 614
all 615
all 616
all 617
all 618
all 619
all 620
all 621
all 622
all 623
s 287
* 625 5
s 626
= 285 627
imp 628 89
all 629
imp 630 89
* 1 627
+ 632 283
= 17 633
imp 634 89
all 635
imp 636 89
imp 637 89
imp 631 638
imp 639 89
s 305
= 304 641
imp 642 89
all 643
imp 644 89
imp 645 448
all 646
all 647
all 648
imp 649 89
imp 640 650
imp 651 89
imp 652 89
imp 273 653
imp 654 89
imp 655 89
all 656
imp 657 89
imp 658 89
all 659
imp 660 89
v n11
s 662
* 663 5
s 664
= 285 665
imp 666 89
all 667
imp 668 89
* 1 665
+ 670 283
= 17 671
imp 672 89
all 673
imp 674 89
imp 675 89
imp 669 676
imp 677 89
v n14
= 304 679
imp 680 89
all 681
imp 682 89
v n25
* 286 684
v n24
* 274 686
+ 685 687
v n27
* 222 367
* 127 374
+ 690 691
* 689 692
v n26
* 127 367
* 222 374
+ 695 696
* 694 697
+ 693 698
+ 688 699
+ 700 17
* 274 684
* 286 686
+ 702 703
* 694 692
* 689 697
+ 705 706
+ 704 707
+ 708 112
= 701 709
* 286 367
* 274 374
+ 711 712
* 222 684
* 127 686
+ 714 715
+ 713 716
+ 717 1
* 274 367
* 286 374
+ 719 720
* 127 684
* 222 686
+ 722 723
+ 721 724
+ 725 5
= 718 726
imp 727 89
imp 227 728
imp 729 89
imp 730 89
imp 710 731
imp 732 89
imp 733 89
imp 226 734
imp 735 89
imp 736 89
imp 361 737
imp 738 89
imp 739 89
imp 351 740
imp 741 89
imp 742 89
all 743
imp 744 89
imp 745 89
all 746
imp 747 89
imp 748 89
all 749
imp 750 89
imp 751 89
all 752
imp 753 89
imp 754 89
all 755
imp 756 89
imp 757 89
all 758
imp 759 89
imp 760 89
all 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 340 766
imp 324 767
imp 683 768
all 769
all 770
all 771
imp 772 89
imp 678 773
imp 774 89
imp 775 89
imp 273 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
* 286 274
= 785 0
v n12
* 112 787
* 17 662
+ 788 789
* 5 305
* 1 341
+ 791 792
* 679 793
v n13
* 1 305
* 5 341
+ 796 797
* 795 798
+ 794 799
+ 790 800
+ 801 274
* 17 787
* 112 662
+ 803 804
* 795 793
* 679 798
+ 806 807
+ 805 808
+ 809 286
= 802 810
* 112 305
* 17 341
+ 812 813
* 5 787
* 1 662
+ 815 816
+ 814 817
+ 818 127
* 17 305
* 112 341
+ 820 821
* 1 787
* 5 662
+ 823 824
+ 822 825
+ 826 222
= 819 827
imp 828 89
imp 224 829
imp 830 89
imp 831 89
imp 811 832
imp 833 89
imp 834 89
imp 786 835
imp 836 89
imp 837 89
imp 784 838
imp 839 89
imp 840 89
all 841
imp 842 89
imp 843 89
all 844
imp 845 89
imp 846 89
all 847
imp 848 89
imp 849 89
all 850
imp 851 89
imp 661 852
all 853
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
+ 305 341
* 865 865
+ 866 305
+ 352 286
* 868 868
+ 869 352
+ 867 870
* 871 871
+ 872 867
s 873
+ 874 1
= 875 665
imp 876 89
all 877
imp 878 89
+ 670 873
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 879 885
imp 886 89
imp 887 773
imp 888 89
imp 889 89
imp 273 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
* 286 787
* 274 662
+ 899 900
* 222 305
* 127 341
+ 902 903
* 679 904
* 127 305
* 222 341
+ 906 907
* 795 908
+ 905 909
+ 901 910
+ 911 17
* 274 787
* 286 662
+ 913 914
* 795 904
* 679 908
+ 916 917
+ 915 918
+ 919 112
= 912 920
* 286 305
* 274 341
+ 922 923
* 222 787
* 127 662
+ 925 926
+ 924 927
+ 928 1
* 274 305
* 286 341
+ 930 931
* 127 787
* 222 662
+ 933 934
+ 932 935
+ 936 5
= 929 937
imp 938 89
imp 227 939
imp 940 89
imp 941 89
imp 921 942
imp 943 89
imp 944 89
imp 226 945
imp 946 89
s 663
* 948 5
s 949
= 285 950
imp 951 89
all 952
imp 953 89
* 1 950
+ 955 283
= 17 956
imp 957 89
all 958
imp 959 89
imp 960 89
imp 954 961
imp 962 89
s 679
= 304 964
imp 965 89
all 966
imp 967 89
imp 968 768
all 969
all 970
all 971
imp 972 89
imp 963 973
imp 974 89
imp 975 89
imp 273 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 947 984
imp 898 985
all 986
all 987
all 988
all 989
all 990
all 991
all 992
all 993
all 994
all 995
all 996
all 997
all 998
all 999
all 1000
imp 464 89
all 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
all 1013
all 1014
all 1015
all 1016
all 1017
all 1018
all 1019
= 286 112
= 274 17
= 222 5
= 127 1
imp 1024 89
imp 1023 1025
imp 1026 89
imp 1027 89
imp 1022 1028
imp 1029 89
imp 1030 89
imp 1021 1031
imp 1032 89
imp 784 1033
imp 898 1034
all 1035
all 1036
all 1037
all 1038
all 1039
all 1040
all 1041
all 1042
all 1043
all 1044
all 1045
all 1046
all 1047
all 1048
all 1049
imp 984 947
imp 898 1051
all 1052
all 1053
all 1054
all 1055
all 1056
all 1057
all 1058
all 1059
all 1060
all 1061
all 1062
all 1063
all 1064
all 1065
all 1066
imp 1067 89
imp 1050 1068
imp 1069 89
imp 1070 89
imp 1020 1071
imp 1072 89
imp 1073 89
imp 1001 1074
imp 1075 89
imp 1076 89
imp 864 1077
imp 1078 89
imp 1079 89
imp 624 1080
imp 1081 89
imp 1082 1067
+ 222 17
= 1084 278
= 113 18
+ 222 1
+ 127 5
= 1087 1088
imp 1086 1089
imp 1085 1090
all 1091
all 1092
all 1093
all 1094
all 1095
all 1096
+ 286 127
= 1098 275
+ 286 112
+ 1100 128
+ 274 17
+ 222 5
+ 1102 1103
= 1101 1104
imp 1086 1105
imp 1099 1106
all 1107
all 1108
all 1109
all 1110
all 1111
all 1112
all 1113
all 1114
+ 5 17
+ 1 112
= 1116 1117
imp 1086 1118
all 1119
all 1120
all 1121
all 1122
+ 233 0
+ 235 356
= 1124 1125
imp 227 1126
all 1127
all 1128
= 18 113
imp 1086 1130
all 1131
all 1132
all 1133
all 1134
* 222 5
* 127 1
+ 1136 1137
* 112 1
+ 69 1139
+ 1138 1140
* 127 5
* 222 1
+ 1142 1143
+ 148 70
+ 1144 1145
= 1141 1146
imp 1085 1147
all 1148
all 1149
all 1150
all 1151
all 1152
all 1153
* 286 112
* 274 17
+ 1155 1156
+ 1157 1144
* 274 112
* 286 17
+ 1159 1160
+ 1161 1138
= 1158 1162
imp 1086 1163
imp 1099 1164
all 1165
all 1166
all 1167
all 1168
all 1169
all 1170
all 1171
all 1172
* 127 356
+ 354 1174
* 222 356
+ 51 1176
= 1175 1177
imp 247 1178
imp 227 1179
imp 226 1180
all 1181
all 1182
all 1183
all 1184
all 1185
all 1186
+ 51 5
s 1188
+ 1189 1
= 1190 17
imp 1191 89
all 1192
imp 1193 89
= 7 17
imp 1195 89
all 1196
imp 1197 89
imp 1194 1198
all 1199
all 1200
= 5 0
imp 183 1202
imp 227 1203
all 1204
all 1205
imp 1198 182
imp 227 1207
all 1208
all 1209
s 51
+ 1211 1
= 1212 18
imp 1213 89
all 1214
imp 1215 89
imp 1194 1216
imp 227 1217
all 1218
all 1219
s 127
+ 1221 1
= 1222 112
imp 1223 89
all 1224
imp 1225 89
+ 51 1
= 1227 17
imp 1228 89
all 1229
imp 1230 89
s 146
+ 1232 1
= 1233 148
imp 1234 89
all 1235
imp 1236 89
imp 108 1237
imp 1231 1238
imp 1226 1239
all 1240
all 1241
all 1242
all 1243
= 1227 6
imp 1245 89
all 1246
imp 1247 89
all 1248
= 1212 5
imp 1250 89
all 1251
imp 1252 89
= 1212 231
imp 1254 89
all 1255
imp 1256 89
imp 1253 1257
all 1258
+ 51 112
s 1260
+ 1261 1
= 1262 127
imp 1263 89
all 1264
imp 1265 89
s 222
+ 1267 1
= 1268 274
imp 1269 89
all 1270
imp 1271 89
imp 1266 1272
imp 1178 1273
imp 227 1274
imp 226 1275
imp 224 1276
all 1277
all 1278
all 1279
all 1280
all 1281
all 1282
= 304 127
imp 1284 89
all 1285
imp 1286 89
imp 464 1287
all 1288
all 1289
all 1290
all 1291
all 1292
imp 1287 1293
imp 247 1294
imp 227 1295
imp 226 1296
imp 224 1297
all 1298
all 1299
all 1300
all 1301
all 1302
all 1303
imp 1304 1304
* 305 341
= 1306 0
* 352 286
= 1308 0
* 274 222
= 1310 0
* 352 352
* 286 286
+ 1312 1313
* 274 274
* 222 222
+ 1315 1316
* 341 1317
* 222 274
+ 1319 1310
* 305 1320
+ 1318 1321
+ 1314 1322
+ 1323 0
* 286 352
+ 1325 1308
* 305 1317
* 341 1320
+ 1327 1328
+ 1326 1329
+ 1330 51
= 1324 1331
+ 51 352
s 1333
+ 1334 1
= 1335 341
imp 1336 89
all 1337
imp 1338 89
s 274
+ 1340 1
= 1341 286
imp 1342 89
all 1343
imp 1344 89
imp 464 195
imp 1345 1346
imp 1339 1347
imp 1332 1348
imp 1311 1349
imp 1309 1350
imp 1307 1351
all 1352
all 1353
all 1354
all 1355
all 1356
all 1357
all 1358
all 1359
all 1360
all 1361
all 1362
imp 1363 1363
imp 195 182
imp 227 1365
all 1366
all 1367
+ 1313 1315
* 127 127
+ 1316 1370
* 795 1371
* 127 222
+ 1373 223
* 679 1374
+ 1372 1375
+ 1369 1376
+ 1377 0
* 274 286
+ 1379 785
* 679 1371
* 795 1374
+ 1381 1382
+ 1380 1383
+ 1384 51
= 1378 1385
imp 1386 89
imp 224 1387
imp 1388 89
imp 1389 89
imp 786 1390
imp 1391 89
* 795 233
* 679 235
+ 1393 1394
+ 230 1395
+ 1396 0
* 679 233
* 795 235
+ 1398 1399
+ 241 1400
+ 1401 51
= 1397 1402
imp 1403 89
imp 227 1404
imp 1405 89
imp 1406 89
imp 226 1407
imp 1408 89
+ 964 1
v n15
= 1410 1411
imp 1412 89
all 1413
imp 1414 89
s 787
+ 1416 1
= 1417 795
imp 1418 89
all 1419
imp 1420 89
+ 287 1
= 1422 352
imp 1423 89
all 1424
imp 1425 89
= 1087 274
imp 1427 89
all 1428
imp 1429 89
= 795 0
= 662 0
= 341 0
= 274 0
= 127 0
= 17 0
= 1227 352
imp 1437 89
all 1438
imp 1439 89
* 679 902
+ 899 1441
= 1442 112
+ 795 1
= 1444 278
imp 1445 89
all 1446
imp 1447 89
+ 795 787
+ 1449 1
= 1450 795
imp 1451 89
all 1452
imp 1453 89
+ 679 795
+ 1455 1
= 1456 679
imp 1457 89
all 1458
imp 1459 89
+ 679 1
= 1461 5
imp 1462 89
all 1463
imp 1464 89
= 1456 5
imp 1466 89
all 1467
imp 1468 89
imp 1465 1469
imp 1460 1470
+ 1411 679
+ 1472 1
= 1473 17
imp 1474 89
all 1475
imp 1476 89
= 1473 5
imp 1478 89
all 1479
imp 1480 89
imp 108 1481
imp 1477 1482
all 1483
+ 787 662
hyp
spec 125 1485 1486
spec 1484 787 1487
spec 1471 353 1488
= 1485 787
= 1449 1
imp 1491 1469
spec 110 1485 1486
spec 1492 787 1493
= 1444 795
= 1 787
refl 662
law 1497
subst 1496 662 0 1486 1498
add0 787
law 1500
subst 1495 0 662 1499 1501
mp 1490 1494 1502
mp 1454 1489 1503
= 128 278
imp 1505 89
all 1506
imp 1507 89
= 1444 127
imp 1509 89
all 1510
imp 1511 89
= 1461 222
imp 1513 89
all 1514
imp 1515 89
= 1087 5
imp 1517 89
all 1518
imp 1519 89
imp 1520 1465
imp 1516 1521
+ 1411 1
= 1523 17
imp 1524 89
all 1525
imp 1526 89
= 1523 5
imp 1528 89
all 1529
imp 1530 89
imp 108 1531
imp 1527 1532
all 1533
spec 125 787 1486
spec 1534 112 1535
spec 1522 353 1536
* 352 795
+ 1538 1
= 1539 127
imp 1540 89
all 1541
imp 1542 89
= 1444 1538
imp 1544 89
all 1545
imp 1546 89
* 341 679
= 1461 1548
imp 1549 89
all 1550
imp 1551 89
+ 1548 1
= 1553 5
imp 1554 89
all 1555
imp 1556 89
imp 1557 1465
imp 1552 1558
spec 1534 899 1535
spec 1559 112 1560
* 51 795
+ 1562 1
= 1563 1538
imp 1564 89
all 1565
imp 1566 89
= 1444 1562
imp 1568 89
all 1569
imp 1570 89
* 51 679
= 1461 1572
imp 1573 89
all 1574
imp 1575 89
+ 1572 1
= 1577 5
imp 1578 89
all 1579
imp 1580 89
imp 1581 1465
imp 1576 1582
* 51 787
spec 1534 1584 1535
spec 1583 899 1585
= 787 1584
= 795 1
imp 1588 1465
spec 110 787 1486
spec 1589 1584 1590
= 1 1562
spec 56 787 1486
refl 1584
law 1594
subst 1592 1584 787 1593 1595
mp 1587 1591 1596
mp 1571 1586 1597
= 1539 1538
imp 1599 89
all 1600
imp 1601 89
= 1577 1548
imp 1603 89
all 1604
imp 1605 89
imp 1557 1581
imp 1606 1607
* 51 1411
+ 1609 1
= 1610 17
imp 1611 89
all 1612
imp 1613 89
= 1610 5
imp 1615 89
all 1616
imp 1617 89
imp 108 1618
imp 1614 1619
all 1620
spec 125 1584 1486
spec 1621 899 1622
spec 1608 899 1623
imp 1495 89
all 1625
imp 1626 89
= 1227 341
imp 1628 89
all 1629
imp 1630 89
* 341 5
= 1577 1632
imp 1633 89
all 1634
imp 1635 89
imp 1465 1636
imp 1631 1637
= 1227 305
imp 1639 89
all 1640
imp 1641 89
* 51 17
+ 1643 1
* 305 5
= 1644 1645
imp 1646 89
all 1647
imp 1648 89
imp 108 1649
imp 1642 1650
all 1651
= 1227 112
imp 1653 89
all 1654
imp 1655 89
= 1644 148
imp 1657 89
all 1658
imp 1659 89
imp 108 1660
imp 1656 1661
all 1662
all 1663
spec 157 51 1486
spec 1664 286 1665
spec 1652 787 1666
spec 1638 787 1667
mp 1440 1668 1486
spec 92 787 1486
mp 1627 1669 1670
mp 1567 1624 1671
= 899 899
= 1538 1
imp 1674 1557
spec 110 899 1486
spec 1675 899 1676
refl 899
law 1678
mp 1673 1677 1679
mp 1602 1672 1680
mp 1567 1598 1681
mp 1547 1561 1682
spec 1541 1441 1486
mp 1443 1684 1486
intro 1685
mp 1543 1683 1686
mp 1512 1537 1687
= 112 353
imp 1024 1520
spec 110 112 1486
spec 1690 353 1691
= 127 128
= 1 112
refl 17
law 1695
subst 1694 17 0 1486 1696
+ 127 0
= 1 1698
+ 112 0
add0 112
law 1701
refl 1700
law 1703
subst 1699 1700 112 1702 1704
subst 1693 0 17 1697 1705
mp 1689 1692 1706
mp 1508 1688 1707
mp 1448 1504 1708
intro 1709
* 1411 900
+ 1538 1711
= 1712 1
+ 1538 899
+ 900 902
* 1411 1715
+ 934 930
* 679 1717
+ 1716 1718
+ 1714 1719
+ 1720 112
= 1721 1
* 286 795
* 352 787
+ 1723 1724
* 1 1715
* 1411 1717
+ 1726 1727
+ 1725 1728
+ 1729 127
= 1730 127
= 1 679
refl 795
law 1733
subst 1732 795 0 1486 1734
* 352 1
+ 1723 1736
* 0 1715
+ 1738 1727
+ 1737 1739
+ 1740 127
= 1741 127
* 352 0
+ 1723 1743
+ 900 1143
* 0 1745
* 274 1
+ 934 1747
* 1411 1748
+ 1746 1749
+ 1744 1750
+ 1751 127
= 1752 127
= 1 305
refl 341
law 1755
subst 1754 341 0 1486 1756
* 1 795
+ 1758 1743
* 222 0
+ 900 1760
* 0 1761
* 274 0
+ 934 1763
* 1411 1764
+ 1762 1765
+ 1759 1766
+ 1767 127
= 1768 127
= 1 286
refl 274
law 1771
subst 1770 274 0 1486 1772
* 0 795
+ 1774 1743
* 1 0
+ 900 1776
* 0 1777
+ 816 1763
* 1411 1779
+ 1778 1780
+ 1775 1781
+ 1782 127
= 1783 127
= 1 222
refl 127
law 1786
subst 1785 127 0 1486 1787
* 0 0
+ 900 1789
* 0 1790
* 0 662
+ 1792 1763
* 1411 1793
+ 1791 1794
+ 1775 1795
+ 1796 127
= 1797 1
+ 0 112
spec 3 112 1486
+ 1 127
= 1797 1801
* 0 787
* 286 0
+ 1803 1804
+ 902 1789
* 0 1806
* 0 305
+ 1808 1760
* 679 1809
+ 1807 1810
+ 1805 1811
= 1796 1
add0 0
law 1814
+ 0 1811
+ 0 1795
= 1817 2
= 1795 1
+ 0 1810
+ 0 1794
= 1821 2
= 1794 1
* 679 0
mul0 679
law 1825
* 1411 1
= 1794 1827
= 1793 1
+ 0 1760
+ 0 1763
= 1831 2
mul0 222
law 1833
refl 1830
law 1835
subst 1832 1760 0 1834 1836
+ 1 1763
= 1793 1838
spec 49 305 1486
refl 1809
law 1841
subst 1839 1808 0 1840 1842
subst 1829 1830 251 1837 1843
subst 1829 251 0 1815 1844
refl 1810
law 1846
subst 1828 1809 0 1845 1847
subst 1823 1824 0 1826 1848
refl 1820
law 1850
subst 1822 1810 0 1849 1851
+ 1 1794
= 1795 1853
= 1791 1
* 0 902
spec 49 902 1486
= 1791 48
= 1790 1
+ 902 0
add0 902
law 1861
+ 900 1
= 1790 1863
mul0 0
law 1865
refl 1806
law 1867
subst 1864 1789 0 1866 1868
subst 1859 1860 902 1862 1869
refl 1807
law 1871
subst 1858 1806 902 1870 1872
subst 1855 1856 0 1857 1873
refl 1811
law 1875
subst 1854 1807 0 1874 1876
subst 1819 1820 251 1852 1877
subst 1819 251 0 1815 1878
refl 1816
law 1880
subst 1818 1811 0 1879 1881
+ 1 1795
= 1796 1883
= 1775 1
+ 0 1804
+ 0 1743
= 1887 2
mul0 286
law 1889
refl 1886
law 1891
subst 1888 1804 0 1890 1892
+ 1 1743
= 1775 1894
spec 49 787 1486
refl 1805
law 1897
subst 1895 1803 0 1896 1898
subst 1885 1886 251 1893 1899
subst 1885 251 0 1815 1900
refl 1812
law 1902
subst 1884 1805 0 1901 1903
subst 1813 1816 251 1882 1904
subst 1813 251 0 1815 1905
+ 1812 112
refl 1907
law 1908
subst 1802 1812 0 1906 1909
subst 1798 1799 112 1800 1910
subst 1784 0 127 1788 1911
subst 1769 0 274 1773 1912
subst 1753 0 341 1757 1913
subst 1742 0 662 1499 1914
subst 1731 0 795 1735 1915
subst 1722 920 112 1916 1486
+ 1720 1
= 1712 1918
* 1 1717
+ 1716 1920
+ 1714 1921
+ 1922 0
= 1712 1923
* 286 1
+ 1538 1925
* 0 1717
+ 1716 1927
+ 1926 1928
+ 1929 0
= 1712 1930
+ 1538 1804
* 1411 1745
* 0 1748
+ 1933 1934
+ 1932 1935
+ 1936 0
= 1712 1937
+ 1538 1776
* 1411 1761
* 0 1764
+ 1940 1941
+ 1939 1942
+ 1943 0
= 1712 1944
+ 1538 1789
* 1411 1777
* 0 1779
+ 1947 1948
+ 1946 1949
+ 1950 0
= 1712 1951
* 305 679
* 222 1953
+ 1954 899
+ 899 1789
* 679 1806
* 0 1809
+ 1957 1958
+ 1956 1959
+ 1960 0
* 1411 1790
* 0 1793
+ 1962 1963
+ 1946 1964
+ 1965 0
= 1 1966
= 1966 1
+ 1955 0
add0 1955
law 1970
+ 1 0
= 1966 1972
= 1965 1
+ 899 1954
+ 1 1538
= 1539 1976
spec 15 899 1486
spec 1977 1954 1978
+ 899 1959
+ 1538 1964
= 1981 1539
= 1964 1
+ 1954 0
add0 1954
law 1985
+ 1954 1958
* 662 1411
* 274 1988
+ 1989 1963
+ 1989 1
= 1990 1991
= 1963 1
= 1963 48
refl 1958
law 1995
subst 1994 1809 0 1845 1996
subst 1993 1789 0 1866 1997
refl 1987
law 1999
subst 1992 1958 0 1998 2000
+ 1 1963
= 1964 2002
= 1962 1
= 1711 1
* 679 305
* 222 2006
* 1411 662
* 274 2008
= 2009 1747
* 1 1411
= 1827 2011
spec 66 679 1486
spec 2012 305 2013
refl 2007
law 2015
subst 2010 2006 1953 2014 2016
* 222 679
* 2018 305
* 274 1411
* 2020 1
* 274 1827
= 2021 2022
* 286 5
* 2024 1
* 286 59
= 2025 2026
all 2027
spec 86 222 1486
spec 2028 679 2029
spec 2023 305 2030
* 679 222
* 2032 305
* 1411 274
* 2034 662
= 2035 816
spec 2012 222 2013
refl 2033
law 2038
subst 2036 2032 2018 2037 2039
= 1 2035
* 2034 1
* 1411 1747
= 2042 2043
v n16
* 2045 5
* 2046 1
* 2045 59
= 2047 2048
all 2049
spec 86 679 1486
spec 2050 222 2051
spec 2044 305 2052
subst 2041 2033 1441 2053 2039
subst 2005 2033 2019 2040 2054
subst 2005 2019 2007 2031 2055
subst 2005 2007 1954 2017 2056
= 1962 1827
refl 1957
law 2059
subst 2058 1806 902 1870 2060
subst 2004 1441 1954 2057 2061
refl 1959
law 2063
subst 2003 1957 1954 2062 2064
subst 1983 1987 1984 2001 2065
subst 1983 1984 1954 1986 2066
refl 1980
law 2068
subst 1982 1959 1954 2067 2069
+ 1 1964
= 1965 2071
= 1946 1
+ 899 0
add0 899
law 2075
= 1946 1539
refl 1956
law 2078
subst 2077 1789 0 1866 2079
subst 2073 2074 899 2076 2080
refl 1960
law 2082
subst 2072 1956 899 2081 2083
subst 1974 1980 1975 2070 2084
subst 1974 1975 1955 1979 2085
refl 1961
law 2087
subst 1973 1960 1955 2086 2088
subst 1968 1969 1955 1971 2089
subst 1967 1961 1955 2090 2088
= 1712 1539
refl 1442
law 2093
subst 2092 1441 1954 2057 2094
subst 1713 1975 1955 1979 2095
subst 1713 1955 1961 2091 2096
subst 1952 0 127 1788 2097
subst 1945 0 274 1773 2098
subst 1938 0 341 1757 2099
subst 1931 0 662 1499 2100
subst 1924 0 795 1735 2101
subst 1919 0 17 1697 2102
subst 1713 912 112 1917 2103
mp 1443 1710 2104
intro 2105
= 1227 287
imp 2107 89
all 2108
imp 2109 89
s 352
= 1227 2111
imp 2112 89
all 2113
imp 2114 89
+ 2111 1
= 2116 5
imp 2117 89
all 2118
imp 2119 89
= 1227 5
imp 2121 89
all 2122
imp 2123 89
imp 2120 2124
imp 2115 2125
imp 108 2124
imp 1231 2127
all 2128
spec 125 51 1486
spec 2129 1340 2130
spec 2126 286 2131
= 2 286
imp 2133 89
all 2134
imp 2135 89
imp 97 1248
spec 166 0 1486
spec 2137 274 2138
spec 97 274 1486
mp 2136 2139 2140
mp 2110 2132 2141
mp 1426 2142 1486
mp 1440 2106 2143
intro 2144
= 1137 0
= 7 222
imp 2147 89
all 2148
imp 2149 89
imp 2150 182
imp 2146 2151
spec 1209 112 1486
spec 2152 17 2153
mp 226 2154 1486
mp 1287 2155 1486
mp 1436 2145 2156
intro 2157
= 1747 0
= 8 286
imp 2160 89
all 2161
imp 2162 89
imp 2163 182
imp 2159 2164
spec 1367 222 1486
spec 2165 127 2166
mp 224 2167 1486
mp 1430 2168 1486
mp 1435 2158 2169
intro 2170
= 1736 0
= 7 341
imp 2173 89
all 2174
imp 2175 89
imp 2176 182
imp 2172 2177
spec 1209 286 1486
spec 2178 274 2179
mp 786 2180 1486
mp 1426 2181 1486
mp 1434 2171 2182
intro 2183
+ 641 1
= 2185 662
imp 2186 89
all 2187
imp 2188 89
* 662 1
= 2190 0
= 7 787
imp 2192 89
all 2193
imp 2194 89
imp 2195 182
imp 2191 2196
spec 1209 305 1486
spec 2197 341 2198
mp 1307 2199 1486
mp 2189 2200 1486
mp 1433 2184 2201
intro 2202
* 787 662
= 2204 0
* 795 1
= 2206 0
= 7 679
imp 2208 89
all 2209
imp 2210 89
imp 2211 182
imp 2207 2212
spec 1209 787 1486
spec 2213 662 2214
mp 2205 2215 1486
mp 1421 2216 1486
mp 1432 2203 2217
intro 2218
* 679 795
= 2220 0
= 1827 0
= 7 2045
imp 2223 89
all 2224
imp 2225 89
imp 2226 182
imp 2222 2227
spec 1209 679 1486
spec 2228 795 2229
mp 2221 2230 1486
mp 1415 2231 1486
mp 1431 2219 2232
intro 2233
+ 222 112
* 2235 2235
+ 2236 222
+ 344 2237
* 2238 2238
+ 2239 344
s 2240
+ 2241 1
s 1416
* 2243 5
s 2244
= 2242 2245
imp 2246 89
all 2247
imp 2248 89
* 1 2245
+ 2250 2240
= 17 2251
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
imp 2249 2256
imp 2257 89
s 1411
= 304 2259
imp 2260 89
all 2261
imp 2262 89
* 286 694
+ 2264 702
v n28
+ 723 695
* 2266 2267
+ 715 690
* 689 2269
+ 2268 2270
+ 2265 2271
+ 2272 17
* 274 694
+ 2274 685
* 689 2267
* 2266 2269
+ 2276 2277
+ 2275 2278
+ 2279 112
= 2273 2280
+ 703 719
* 222 694
+ 2283 722
+ 2282 2284
+ 2285 1
+ 687 711
* 127 694
+ 2288 714
+ 2287 2289
+ 2290 5
= 2286 2291
imp 2292 89
imp 227 2293
imp 2294 89
imp 2295 89
imp 2281 2296
imp 2297 89
imp 2298 89
imp 226 2299
imp 2300 89
imp 2301 89
imp 361 2302
imp 2303 89
imp 2304 89
imp 351 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 340 2331
imp 324 2332
imp 2263 2333
all 2334
all 2335
all 2336
imp 2337 89
imp 2258 2338
imp 2339 89
imp 2340 89
imp 273 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
= 1222 222
imp 2350 89
all 2351
imp 2352 89
imp 2349 2353
+ 870 280
* 2355 2355
+ 2356 870
s 2357
+ 2358 1
s 795
s 2360
* 2361 5
s 2362
= 2359 2363
imp 2364 89
all 2365
imp 2366 89
* 1 2363
+ 2368 2357
= 17 2369
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
imp 2367 2374
imp 2375 89
s 2045
= 304 2377
imp 2378 89
all 2379
imp 2380 89
* 286 689
+ 2382 2274
v n29
* 2384 716
* 2266 724
+ 2385 2386
+ 2383 2387
+ 2388 17
* 274 689
+ 2390 2264
* 2266 716
* 2384 724
+ 2392 2393
+ 2391 2394
+ 2395 112
= 2389 2396
* 222 689
+ 2398 2288
+ 688 2399
+ 2400 1
* 127 689
+ 2402 2283
+ 704 2403
+ 2404 5
= 2401 2405
imp 2406 89
imp 227 2407
imp 2408 89
imp 2409 89
imp 2397 2410
imp 2411 89
imp 2412 89
imp 226 2413
imp 2414 89
imp 2415 89
imp 361 2416
imp 2417 89
imp 2418 89
imp 351 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 340 2445
imp 324 2446
imp 2381 2447
all 2448
all 2449
all 2450
imp 2451 89
imp 2376 2452
imp 2453 89
imp 2454 89
imp 273 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 1272
all 2464
+ 341 222
* 2466 2466
+ 2467 341
+ 2468 280
* 2469 2469
+ 2470 2468
s 2471
+ 2472 1
s 964
* 2474 5
s 2475
= 2473 2476
imp 2477 89
all 2478
imp 2479 89
* 1 2476
+ 2481 2471
= 17 2482
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 2480 2487
imp 2488 89
s 516
= 304 2490
imp 2491 89
all 2492
imp 2493 89
* 286 2266
+ 2495 2390
v n30
* 2497 2284
* 2384 2289
+ 2498 2499
+ 2496 2500
+ 2501 17
* 274 2266
+ 2503 2382
* 2384 2284
* 2497 2289
+ 2505 2506
+ 2504 2507
+ 2508 112
= 2502 2509
* 222 2266
+ 2511 2402
+ 2265 2512
+ 2513 1
* 127 2266
+ 2515 2398
+ 2275 2516
+ 2517 5
= 2514 2518
imp 2519 89
imp 227 2520
imp 2521 89
imp 2522 89
imp 2510 2523
imp 2524 89
imp 2525 89
imp 226 2526
imp 2527 89
imp 2528 89
imp 361 2529
imp 2530 89
imp 2531 89
imp 351 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 340 2558
imp 324 2559
imp 2494 2560
all 2561
all 2562
all 2563
imp 2564 89
imp 2489 2565
imp 2566 89
imp 2567 89
imp 273 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
= 304 286
imp 2577 89
all 2578
imp 2579 89
imp 2576 2580
all 2581
all 2582
s 2259
* 2584 5
s 2585
= 285 2586
imp 2587 89
all 2588
imp 2589 89
* 1 2586
+ 2591 283
= 17 2592
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
imp 2590 2597
imp 2598 89
s 370
= 304 2600
imp 2601 89
all 2602
imp 2603 89
* 286 2384
+ 2605 2503
v n31
* 2607 2399
* 2497 2403
+ 2608 2609
+ 2606 2610
+ 2611 17
* 274 2384
+ 2613 2495
* 2497 2399
* 2607 2403
+ 2615 2616
+ 2614 2617
+ 2618 112
= 2612 2619
* 222 2384
+ 2621 2515
+ 2383 2622
+ 2623 1
* 127 2384
+ 2625 2511
+ 2391 2626
+ 2627 5
= 2624 2628
imp 2629 89
imp 227 2630
imp 2631 89
imp 2632 89
imp 2620 2633
imp 2634 89
imp 2635 89
imp 226 2636
imp 2637 89
imp 2638 89
imp 361 2639
imp 2640 89
imp 2641 89
imp 351 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 340 2668
imp 324 2669
imp 2604 2670
all 2671
all 2672
all 2673
imp 2674 89
imp 2599 2675
imp 2676 89
imp 2677 89
imp 273 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 1287
all 2687
all 2688
all 2689
* 286 2497
+ 2691 2613
v n32
* 2693 2512
* 2607 2516
+ 2694 2695
+ 2692 2696
+ 2697 17
* 274 2497
+ 2699 2605
* 2607 2512
* 2693 2516
+ 2701 2702
+ 2700 2703
+ 2704 112
= 2698 2705
* 222 2497
+ 2707 2625
+ 2496 2708
+ 2709 1
* 127 2497
+ 2711 2621
+ 2504 2712
+ 2713 5
= 2710 2714
imp 2715 89
imp 227 2716
imp 2717 89
imp 2718 89
imp 2706 2719
imp 2720 89
imp 2721 89
imp 226 2722
imp 2723 89
imp 2724 89
imp 361 2725
imp 2726 89
imp 2727 89
imp 351 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 340 2754
imp 324 2755
imp 309 2756
all 2757
all 2758
all 2759
imp 2760 89
imp 302 2761
imp 2762 89
imp 2763 89
imp 273 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 1287
all 2773
all 2774
all 2775
all 2776
* 787 787
* 662 662
+ 2778 2779
* 305 305
* 341 341
+ 2781 2782
* 795 2783
* 341 305
+ 2785 1306
* 679 2786
+ 2784 2787
+ 2780 2788
+ 2789 0
* 662 787
+ 2791 2204
* 679 2783
* 795 2786
+ 2793 2794
+ 2792 2795
+ 2796 51
= 2790 2797
* 1411 679
= 2799 0
* 795 787
= 2801 0
* 795 795
+ 2803 2778
+ 2779 232
* 679 2805
+ 816 2190
* 1411 2807
+ 2806 2808
+ 2804 2809
+ 2810 0
* 787 795
+ 2812 2801
* 1411 2805
* 679 2807
+ 2814 2815
+ 2813 2816
+ 2817 51
= 2811 2818
+ 2360 1
= 2820 679
imp 2821 89
all 2822
imp 2823 89
* 286 2607
+ 2825 2699
v n33
+ 2621 371
* 2827 2828
+ 2625 376
* 2693 2830
+ 2829 2831
+ 2826 2832
+ 2833 17
* 274 2607
+ 2835 2691
* 2693 2828
* 2827 2830
+ 2837 2838
+ 2836 2839
+ 2840 112
= 2834 2841
+ 2605 392
* 222 2607
+ 2844 2711
+ 2843 2845
+ 2846 1
+ 2613 400
* 127 2607
+ 2849 2707
+ 2848 2850
+ 2851 5
= 2847 2852
imp 2853 89
imp 227 2854
imp 2855 89
imp 2856 89
imp 2842 2857
imp 2858 89
imp 2859 89
imp 226 2860
imp 2861 89
imp 2862 89
imp 361 2863
imp 2864 89
imp 2865 89
imp 351 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 340 2892
imp 324 2893
imp 309 2894
all 2895
all 2896
all 2897
imp 2898 89
imp 302 2899
imp 2900 89
imp 2901 89
imp 273 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 1287
all 2911
all 2912
all 2913
all 2914
all 2915
imp 2824 2916
imp 2819 2917
imp 2191 2918
imp 2802 2919
imp 2800 2920
* 2045 1411
= 2922 0
* 679 679
+ 2924 2803
* 1411 233
* 2045 235
+ 2926 2927
+ 2925 2928
+ 2929 0
* 795 679
+ 2931 2220
* 2045 233
* 1411 235
+ 2933 2934
+ 2932 2935
+ 2936 51
= 2930 2937
* 286 2693
+ 2939 2835
v n34
* 2941 372
* 2827 377
+ 2942 2943
+ 2940 2944
+ 2945 17
* 274 2693
+ 2947 2825
* 2827 372
* 2941 377
+ 2949 2950
+ 2948 2951
+ 2952 112
= 2946 2953
* 222 2693
+ 2955 2849
+ 393 2956
+ 2957 1
* 127 2693
+ 2959 2844
+ 401 2960
+ 2961 5
= 2958 2962
imp 2963 89
imp 227 2964
imp 2965 89
imp 2966 89
imp 2954 2967
imp 2968 89
imp 2969 89
imp 226 2970
imp 2971 89
imp 2972 89
imp 361 2973
imp 2974 89
imp 2975 89
imp 351 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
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
imp 340 3002
imp 324 3003
imp 309 3004
all 3005
all 3006
all 3007
imp 3008 89
imp 302 3009
imp 3010 89
imp 3011 89
imp 273 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 3020 1287
all 3021
all 3022
all 3023
all 3024
all 3025
imp 1415 3026
imp 2938 3027
imp 227 3028
imp 2221 3029
imp 2923 3030
all 3031
* 516 2045
= 3033 0
* 1411 17
= 3035 0
* 1411 1411
+ 3037 229
* 516 235
+ 2933 3039
+ 3038 3040
+ 3041 0
* 17 1411
+ 3043 3035
* 516 233
+ 3045 2927
+ 3044 3046
+ 3047 51
= 3042 3048
= 304 2045
imp 3050 89
all 3051
imp 3052 89
* 286 2827
+ 3054 365
v n35
* 3056 372
+ 3057 2950
+ 3055 3058
+ 3059 17
* 274 2827
+ 3061 383
* 3056 377
+ 2942 3063
+ 3062 3064
+ 3065 112
= 3060 3066
* 222 2827
+ 3068 395
+ 393 3069
+ 3070 1
* 127 2827
+ 3072 403
+ 401 3073
+ 3074 5
= 3071 3075
imp 3076 89
imp 227 3077
imp 3078 89
imp 3079 89
imp 3067 3080
imp 3081 89
imp 3082 89
imp 226 3083
imp 3084 89
imp 3085 89
imp 361 3086
imp 3087 89
imp 3088 89
imp 351 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 340 3115
imp 324 3116
imp 309 3117
all 3118
all 3119
all 3120
imp 3121 89
imp 302 3122
imp 3123 89
imp 3124 89
imp 273 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 1287
all 3134
all 3135
all 3136
all 3137
all 3138
imp 3053 3139
imp 3049 3140
imp 227 3141
imp 3036 3142
imp 3034 3143
all 3144
all 3145
* 370 516
= 3147 0
* 370 235
+ 3045 3149
+ 230 3150
+ 3151 0
* 370 233
+ 3153 3039
+ 241 3154
+ 3155 51
= 3152 3156
v n36
* 3158 372
+ 3159 3063
+ 366 3160
+ 3161 17
* 3158 377
+ 3057 3163
+ 384 3164
+ 3165 112
= 3162 3166
imp 3167 411
imp 3168 89
imp 3169 89
imp 226 3170
imp 3171 89
imp 3172 89
imp 361 3173
imp 3174 89
imp 3175 89
imp 351 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 340 3202
imp 324 3203
imp 309 3204
all 3205
all 3206
all 3207
imp 3208 89
imp 302 3209
imp 3210 89
imp 3211 89
imp 273 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 1287
all 3221
all 3222
all 3223
all 3224
all 3225
imp 1287 3226
imp 3157 3227
imp 227 3228
imp 226 3229
imp 3148 3230
all 3231
all 3232
all 3233
* 368 127
= 3235 0
* 368 235
+ 234 3237
+ 230 3238
+ 3239 0
* 368 233
+ 3241 243
+ 241 3242
+ 3243 51
= 3240 3244
v n37
* 3246 372
+ 3247 378
+ 366 3248
+ 3249 17
* 3246 377
+ 385 3251
+ 384 3252
+ 3253 112
= 3250 3254
imp 3255 411
imp 3256 89
imp 3257 89
imp 226 3258
imp 3259 89
imp 3260 89
imp 361 3261
imp 3262 89
imp 3263 89
imp 351 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 340 3290
imp 324 3291
imp 309 3292
all 3293
all 3294
all 3295
imp 3296 89
imp 302 3297
imp 3298 89
imp 3299 89
imp 273 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 1287
all 3309
all 3310
all 3311
all 3312
all 3313
imp 1287 3314
imp 3245 3315
imp 227 3316
imp 226 3317
imp 3236 3318
all 3319
all 3320
all 3321
all 3322
mp 1304 1486 1486
spec 1303 679 3324
spec 3323 795 3325
spec 3234 787 3326
spec 3146 662 3327
spec 3032 305 3328
spec 2921 341 3329
mp 2221 3330 1486
mp 2205 3331 1486
mp 1307 3332 1486
mp 2798 3333 1486
mp 1421 3334 1486
spec 2777 2111 3335
spec 2690 112 3336
spec 2583 17 3337
spec 2465 5 3338
spec 2354 1 3339
mp 984 3340 1486
mp 1287 2234 3341
intro 3342
+ 51 787
s 3344
+ 3345 1
= 3346 795
imp 3347 89
all 3348
imp 3349 89
* 662 305
= 3351 0
+ 2779 2781
* 679 3353
* 305 662
+ 3355 3351
* 1411 3356
+ 3354 3357
+ 2804 3358
+ 3359 0
* 1411 3353
* 679 3356
+ 3361 3362
+ 2813 3363
+ 3364 51
= 3360 3365
+ 51 795
s 3367
+ 3368 1
= 3369 679
imp 3370 89
all 3371
imp 3372 89
+ 663 1
= 3374 787
imp 3375 89
all 3376
imp 3377 89
+ 662 305
* 3379 3379
+ 3380 662
+ 341 112
* 3382 3382
+ 3383 341
+ 3381 3384
* 3385 3385
+ 3386 3381
s 3387
+ 3388 1
* 1416 5
s 3390
= 3389 3391
imp 3392 89
all 3393
imp 3394 89
* 1 3391
+ 3396 3387
= 17 3397
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
imp 3395 3402
imp 3403 89
= 304 1411
imp 3405 89
all 3406
imp 3407 89
imp 3408 2333
all 3409
all 3410
all 3411
imp 3412 89
imp 3404 3413
imp 3414 89
imp 3415 89
imp 273 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 2163
imp 3378 3425
imp 3373 3426
imp 3366 3427
imp 3352 3428
imp 2802 3429
imp 2800 3430
* 1411 2780
* 2045 2792
+ 3432 3433
+ 2925 3434
+ 3435 0
* 2045 2780
* 1411 2792
+ 3437 3438
+ 2932 3439
+ 3440 51
= 3436 3441
+ 51 679
s 3443
+ 3444 1
= 3445 1411
imp 3446 89
all 3447
imp 3448 89
* 1485 1485
+ 3450 787
+ 3451 280
* 3452 3452
+ 3453 3451
s 3454
+ 3455 1
* 2360 5
s 3457
= 3456 3458
imp 3459 89
all 3460
imp 3461 89
* 1 3458
+ 3463 3454
= 17 3464
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 3462 3469
imp 3470 89
imp 3053 2447
all 3472
all 3473
all 3474
imp 3475 89
imp 3471 3476
imp 3477 89
imp 3478 89
imp 273 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 195
imp 1421 3488
imp 3449 3489
imp 3442 3490
imp 2205 3491
imp 2221 3492
imp 2923 3493
all 3494
+ 3037 2924
* 2045 2804
* 516 2813
+ 3497 3498
+ 3496 3499
+ 3500 0
* 679 1411
+ 3502 2799
* 516 2804
* 2045 2813
+ 3504 3505
+ 3503 3506
+ 3507 51
= 3501 3508
+ 51 1411
s 3510
+ 3511 1
= 3512 2045
imp 3513 89
all 3514
imp 3515 89
+ 795 222
* 3517 3517
+ 3518 795
+ 3519 280
* 3520 3520
+ 3521 3519
s 3522
+ 3523 1
* 964 5
s 3525
= 3524 3526
imp 3527 89
all 3528
imp 3529 89
* 1 3526
+ 3531 3522
= 17 3532
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
imp 3530 3537
imp 3538 89
= 304 516
imp 3540 89
all 3541
imp 3542 89
imp 3543 2560
all 3544
all 3545
all 3546
imp 3547 89
imp 3539 3548
imp 3549 89
imp 3550 89
imp 273 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 195
imp 2824 3560
imp 3516 3561
imp 3509 3562
imp 2802 3563
imp 2800 3564
imp 3034 3565
all 3566
all 3567
* 2045 2045
+ 3569 3037
* 516 2925
* 370 2932
+ 3571 3572
+ 3570 3573
+ 3574 0
* 1411 2045
+ 3576 2922
* 370 2925
* 516 2932
+ 3578 3579
+ 3577 3580
+ 3581 51
= 3575 3582
+ 51 2045
s 3584
+ 3585 1
= 3586 516
imp 3587 89
all 3588
imp 3589 89
* 2259 5
s 3591
= 285 3592
imp 3593 89
all 3594
imp 3595 89
* 1 3592
+ 3597 283
= 17 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3596 3603
imp 3604 89
= 304 370
imp 3606 89
all 3607
imp 3608 89
imp 3609 2670
all 3610
all 3611
all 3612
imp 3613 89
imp 3605 3614
imp 3615 89
imp 3616 89
imp 273 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 195
imp 1415 3626
imp 3590 3627
imp 3583 3628
imp 2221 3629
imp 2923 3630
imp 3148 3631
all 3632
all 3633
all 3634
* 368 370
= 3636 0
* 516 516
+ 3638 3569
* 370 3496
* 368 3503
+ 3640 3641
+ 3639 3642
+ 3643 0
* 2045 516
+ 3645 3033
* 368 3496
* 370 3503
+ 3647 3648
+ 3646 3649
+ 3650 51
= 3644 3651
+ 51 516
s 3653
+ 3654 1
= 3655 370
imp 3656 89
all 3657
imp 3658 89
+ 2259 1
= 3660 2045
imp 3661 89
all 3662
imp 3663 89
imp 2772 195
imp 3664 3665
imp 3659 3666
imp 3652 3667
imp 2800 3668
imp 3034 3669
imp 3637 3670
all 3671
all 3672
all 3673
all 3674
* 364 368
= 3676 0
* 2045 222
= 3678 0
* 370 370
+ 3680 3638
+ 3569 1316
* 368 3682
* 222 2045
+ 3684 3678
* 364 3685
+ 3683 3686
+ 3681 3687
+ 3688 0
* 516 370
+ 3690 3147
* 364 3682
* 368 3685
+ 3692 3693
+ 3691 3694
+ 3695 51
= 3689 3696
+ 51 370
s 3698
+ 3699 1
= 3700 368
imp 3701 89
all 3702
imp 3703 89
= 1341 516
imp 3705 89
all 3706
imp 3707 89
imp 2910 195
imp 3708 3709
imp 3704 3710
imp 3697 3711
imp 3679 3712
imp 3148 3713
imp 3677 3714
all 3715
all 3716
all 3717
all 3718
all 3719
* 362 364
= 3721 0
* 368 368
+ 3723 3680
* 364 1317
* 362 1320
+ 3725 3726
+ 3724 3727
+ 3728 0
* 370 368
+ 3730 3636
* 362 1317
* 364 1320
+ 3732 3733
+ 3731 3734
+ 3735 51
= 3729 3736
+ 51 368
s 3738
+ 3739 1
= 3740 364
imp 3741 89
all 3742
imp 3743 89
imp 3020 195
imp 1345 3745
imp 3744 3746
imp 3737 3747
imp 1311 3748
imp 3637 3749
imp 3722 3750
all 3751
all 3752
all 3753
all 3754
all 3755
all 3756
* 374 362
= 3758 0
* 364 286
= 3760 0
* 364 364
+ 3762 1313
* 374 1320
+ 3732 3764
+ 3763 3765
+ 3766 0
+ 383 3760
* 374 1317
+ 3769 3726
+ 3768 3770
+ 3771 51
= 3767 3772
= 1335 362
imp 3774 89
all 3775
imp 3776 89
imp 3133 195
imp 1345 3778
imp 3777 3779
imp 3773 3780
imp 1311 3781
imp 3761 3782
imp 3759 3783
all 3784
all 3785
all 3786
all 3787
all 3788
all 3789
all 3790
* 367 374
= 3792 0
* 367 1320
+ 3769 3794
+ 1314 3795
+ 3796 0
* 367 1317
+ 3798 3764
+ 1326 3799
+ 3800 51
= 3797 3801
imp 3220 195
imp 1345 3803
imp 1339 3804
imp 3802 3805
imp 1311 3806
imp 1309 3807
imp 3793 3808
all 3809
all 3810
all 3811
all 3812
all 3813
all 3814
all 3815
all 3816
* 686 341
= 3818 0
* 686 1320
+ 1318 3820
+ 1314 3821
+ 3822 0
* 686 1317
+ 3824 1328
+ 1326 3825
+ 3826 51
= 3823 3827
imp 3308 195
imp 1345 3829
imp 1339 3830
imp 3828 3831
imp 1311 3832
imp 1309 3833
imp 3819 3834
all 3835
all 3836
all 3837
all 3838
all 3839
all 3840
all 3841
all 3842
all 3843
mp 1363 1486 1486
spec 1362 679 3845
spec 3844 795 3846
spec 3817 787 3847
spec 3791 662 3848
spec 3757 305 3849
spec 3720 341 3850
spec 3675 352 3851
spec 3635 286 3852
spec 3568 274 3853
spec 3495 222 3854
spec 3431 127 3855
mp 2221 3856 1486
mp 2205 3857 1486
mp 1307 3858 1486
mp 2798 3859 1486
mp 3350 3860 1486
mp 2189 3861 1486
mp 898 3862 1486
mp 1430 3343 3863
intro 3864
= 2116 341
imp 3866 89
all 3867
imp 3868 89
imp 3424 3869
s 341
+ 3871 1
= 3872 305
imp 3873 89
all 3874
imp 3875 89
imp 3487 3876
all 3877
= 304 662
imp 3879 89
all 3880
imp 3881 89
imp 3559 3882
all 3883
all 3884
imp 3625 1287
all 3886
all 3887
all 3888
spec 2777 352 3335
spec 3889 286 3890
spec 3885 274 3891
spec 3878 222 3892
spec 3870 127 3893
mp 898 3894 1486
mp 1426 3865 3895
intro 3896
= 1190 679
imp 3898 89
all 3899
imp 3900 89
imp 3901 2211
spec 1200 787 1486
spec 3902 662 3903
mp 3350 3904 1486
mp 1421 3897 3905
intro 3906
* 795 866
+ 3450 3908
* 679 866
+ 51 3910
= 3909 3911
* 1449 1449
+ 662 1
* 3914 3914
* 679 3915
+ 3913 3916
* 1411 3915
+ 51 3918
= 3917 3919
imp 3373 3664
imp 3920 3921
imp 2191 3922
imp 2802 3923
imp 2800 3924
* 1455 1455
* 1411 356
+ 3926 3927
* 2045 356
+ 51 3929
= 3928 3930
+ 2377 1
= 3932 516
imp 3933 89
all 3934
imp 3935 89
imp 3449 3936
imp 3931 3937
imp 227 3938
imp 2221 3939
imp 2923 3940
all 3941
+ 1411 17
* 3943 3943
+ 3944 3929
* 516 356
+ 51 3946
= 3945 3947
= 1262 2045
imp 3949 89
all 3950
imp 3951 89
+ 2490 1
= 3953 370
imp 3954 89
all 3955
imp 3956 89
imp 3952 3957
imp 3948 3958
imp 227 3959
imp 3036 3960
imp 3034 3961
all 3962
all 3963
+ 354 3946
* 370 356
+ 51 3966
= 3965 3967
+ 2600 1
= 3969 368
imp 3970 89
all 3971
imp 3972 89
imp 1266 3973
imp 3968 3974
imp 227 3975
imp 226 3976
imp 3148 3977
all 3978
all 3979
all 3980
* 368 356
+ 51 3982
= 1175 3983
= 1268 364
imp 3985 89
all 3986
imp 3987 89
imp 1266 3988
imp 3984 3989
imp 227 3990
imp 226 3991
imp 3236 3992
all 3993
all 3994
all 3995
all 3996
spec 1282 679 1486
spec 3997 795 3998
spec 3981 787 3999
spec 3964 662 4000
spec 3942 305 4001
spec 3925 341 4002
mp 2221 4003 1486
mp 2205 4004 1486
mp 1307 4005 1486
mp 3912 4006 1486
mp 3350 4007 1486
intro 4008
imp 2819 3920
imp 2191 4010
imp 2802 4011
imp 2938 3931
imp 227 4013
imp 2221 4014
all 4015
imp 3049 3948
imp 227 4017
imp 3036 4018
all 4019
all 4020
imp 3157 3968
imp 227 4022
imp 226 4023
all 4024
all 4025
all 4026
imp 3245 3984
imp 227 4028
imp 226 4029
all 4030
all 4031
all 4032
all 4033
spec 1186 679 1486
spec 4034 795 4035
spec 4027 787 4036
spec 4021 662 4037
spec 4016 305 4038
spec 4012 341 4039
mp 2205 4040 1486
mp 1307 4041 1486
mp 2798 4042 1486
mp 3912 4009 4043
mp 1415 3907 4044
intro 4045
mp 938 1486 1486
intro 4047
intro 4048
mp 940 1486 4049
intro 4050
dne 4051
mp 938 4046 4052
intro 4053
mp 227 1486 1486
intro 4055
intro 4056
mp 940 1486 4057
intro 4058
dne 4059
mp 227 4054 4060
intro 4061
mp 941 1486 1486
intro 4063
intro 4064
mp 943 1486 4065
intro 4066
dne 4067
mp 941 4062 4068
intro 4069
mp 921 1486 1486
intro 4071
intro 4072
mp 943 1486 4073
intro 4074
dne 4075
mp 921 4070 4076
intro 4077
mp 944 1486 1486
intro 4079
intro 4080
mp 946 1486 4081
intro 4082
dne 4083
mp 944 4078 4084
intro 4085
mp 226 1486 1486
intro 4087
intro 4088
mp 946 1486 4089
intro 4090
dne 4091
mp 226 4086 4092
intro 4093
+ 341 352
* 4095 4095
+ 4096 341
+ 3381 4097
* 4098 4098
+ 4099 3381
s 4100
+ 4101 1
= 4102 3391
imp 4103 89
all 4104
imp 4105 89
+ 3396 4100
= 17 4107
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
imp 4106 4112
imp 4113 89
imp 4114 3413
imp 4115 89
imp 4116 89
imp 273 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
* 127 112
= 4126 0
* 679 1715
+ 4128 1727
+ 1725 4129
+ 4130 127
= 1721 4131
= 70 0
* 352 662
+ 4134 922
* 274 795
+ 4136 925
+ 4135 4137
+ 4138 1
* 352 305
+ 914 4140
* 222 795
+ 4142 913
+ 4141 4143
+ 4144 17
= 4139 4145
imp 4146 89
imp 4133 4147
imp 4148 89
imp 4149 89
imp 4132 4150
imp 4151 89
imp 4152 89
imp 4127 4153
imp 4154 89
imp 2349 4155
imp 4125 4156
+ 3451 867
* 4158 4158
+ 4159 3451
s 4160
+ 4161 1
= 4162 3458
imp 4163 89
all 4164
imp 4165 89
+ 3463 4160
= 17 4167
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
imp 4166 4172
imp 4173 89
imp 4174 3476
imp 4175 89
imp 4176 89
imp 273 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
+ 1548 1538
* 2045 901
* 1411 915
+ 4187 4188
+ 4186 4189
+ 4190 127
* 352 679
* 341 795
+ 4192 4193
* 1411 901
* 2045 915
+ 4195 4196
+ 4194 4197
+ 4198 222
= 4191 4199
* 341 787
+ 4201 4134
* 286 679
+ 4203 4136
+ 4202 4204
+ 4205 1
* 341 662
+ 1724 4207
* 274 679
+ 4209 1723
+ 4208 4210
+ 4211 5
= 4206 4212
imp 4213 89
imp 227 4214
imp 4215 89
imp 4216 89
imp 4200 4217
imp 4218 89
imp 4219 89
imp 224 4220
imp 4221 89
imp 2463 4222
imp 4185 4223
all 4224
+ 3913 795
+ 4226 3381
* 4227 4227
+ 4228 4226
s 4229
+ 4230 1
= 4231 3526
imp 4232 89
all 4233
imp 4234 89
+ 3531 4229
= 17 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
imp 4235 4241
imp 4242 89
imp 4243 3548
imp 4244 89
imp 4245 89
imp 273 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
= 1156 0
* 305 1411
+ 4256 1548
* 516 1714
* 2045 1725
+ 4258 4259
+ 4257 4260
+ 4261 17
* 341 1411
+ 4263 1953
* 2045 1714
* 516 1725
+ 4265 4266
+ 4264 4267
+ 4268 274
= 4262 4269
* 305 795
+ 4271 4201
* 352 1411
+ 4273 4203
+ 4272 4274
+ 4275 1
* 305 787
+ 4193 4277
* 286 1411
+ 4279 4192
+ 4278 4280
+ 4281 5
= 4276 4282
imp 4283 89
imp 227 4284
imp 4285 89
imp 4286 89
imp 4270 4287
imp 4288 89
imp 4289 89
imp 4255 4290
imp 4291 89
imp 2576 4292
imp 4254 4293
all 4294
all 4295
+ 3926 679
+ 4297 3451
* 4298 4298
+ 4299 4297
s 4300
+ 4301 1
= 4302 3592
imp 4303 89
all 4304
imp 4305 89
+ 3597 4300
= 17 4307
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
imp 4306 4312
imp 4313 89
imp 4314 3614
imp 4315 89
imp 4316 89
imp 273 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
* 662 2045
+ 4326 4256
* 370 4186
* 516 4194
+ 4328 4329
+ 4327 4330
+ 4331 17
* 305 2045
+ 4333 1988
* 516 4186
* 370 4194
+ 4335 4336
+ 4334 4337
+ 4338 112
= 4332 4339
* 662 679
+ 4341 4271
* 341 2045
+ 4343 4273
+ 4342 4344
+ 4345 1
* 662 795
+ 1953 4347
* 352 2045
+ 4349 4263
+ 4348 4350
+ 4351 5
= 4346 4352
imp 4353 89
imp 227 4354
imp 4355 89
imp 4356 89
imp 4340 4357
imp 4358 89
imp 4359 89
imp 226 4360
imp 4361 89
imp 2686 4362
imp 4325 4363
all 4364
all 4365
all 4366
* 1472 1472
+ 4368 1411
+ 795 286
* 4370 4370
+ 4371 795
+ 4369 4372
* 4373 4373
+ 4374 4369
s 4375
+ 4376 1
* 2377 5
s 4378
= 4377 4379
imp 4380 89
all 4381
imp 4382 89
* 1 4379
+ 4384 4375
= 17 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 4383 4390
imp 4391 89
= 304 368
imp 4393 89
all 4394
imp 4395 89
imp 4396 2756
all 4397
all 4398
all 4399
imp 4400 89
imp 4392 4401
imp 4402 89
imp 4403 89
imp 273 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
s 2377
* 4413 5
s 4414
= 285 4415
imp 4416 89
all 4417
imp 4418 89
* 1 4415
+ 4420 283
= 17 4421
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
imp 4419 4426
imp 4427 89
s 368
= 304 4429
imp 4430 89
all 4431
imp 4432 89
imp 4433 2756
all 4434
all 4435
all 4436
imp 4437 89
imp 4428 4438
imp 4439 89
imp 4440 89
imp 273 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
* 787 516
+ 4450 4326
* 127 679
+ 4256 4452
* 368 4453
* 127 1411
+ 4455 1953
* 370 4456
+ 4454 4457
+ 4451 4458
+ 4459 17
* 662 516
* 787 2045
+ 4461 4462
* 370 4453
* 368 4456
+ 4464 4465
+ 4463 4466
+ 4467 112
= 4460 4468
* 787 1411
+ 4470 4341
* 305 516
* 127 2045
+ 4472 4473
+ 4471 4474
+ 4475 1
* 787 679
+ 1988 4477
+ 517 4333
+ 4478 4479
+ 4480 5
= 4476 4481
imp 4482 89
imp 227 4483
imp 4484 89
imp 4485 89
imp 4469 4486
imp 4487 89
imp 4488 89
imp 226 4489
imp 4490 89
imp 4449 4491
imp 4412 4492
all 4493
all 4494
all 4495
all 4496
+ 2045 1411
* 4498 4498
+ 4499 2045
+ 4500 870
* 4501 4501
+ 4502 4500
s 4503
+ 4504 1
* 2490 5
s 4506
= 4505 4507
imp 4508 89
all 4509
imp 4510 89
* 1 4507
+ 4512 4503
= 17 4513
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
imp 4511 4518
imp 4519 89
= 304 364
imp 4521 89
all 4522
imp 4523 89
* 2827 2622
* 2693 2626
+ 4525 4526
+ 2826 4527
+ 4528 17
* 2693 2622
* 2827 2626
+ 4530 4531
+ 2836 4532
+ 4533 112
= 4529 4534
+ 2606 2845
+ 4536 1
+ 2614 2850
+ 4538 5
= 4537 4539
imp 4540 89
imp 227 4541
imp 4542 89
imp 4543 89
imp 4535 4544
imp 4545 89
imp 4546 89
imp 226 4547
imp 4548 89
imp 4549 89
imp 361 4550
imp 4551 89
imp 4552 89
imp 351 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 340 4579
imp 324 4580
imp 4524 4581
all 4582
all 4583
all 4584
imp 4585 89
imp 4520 4586
imp 4587 89
imp 4588 89
imp 273 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
s 2490
* 4598 5
s 4599
= 285 4600
imp 4601 89
all 4602
imp 4603 89
* 1 4600
+ 4605 283
= 17 4606
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
imp 4604 4611
imp 4612 89
s 364
= 304 4614
imp 4615 89
all 4616
imp 4617 89
imp 4618 4581
all 4619
all 4620
all 4621
imp 4622 89
imp 4613 4623
imp 4624 89
imp 4625 89
imp 273 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
* 795 370
+ 4635 4450
+ 3684 4455
* 364 4637
* 222 1411
+ 4473 4639
* 368 4640
+ 4638 4641
+ 4636 4642
+ 4643 17
* 787 370
* 795 516
+ 4645 4646
* 368 4637
* 364 4640
+ 4648 4649
+ 4647 4650
+ 4651 112
= 4644 4652
* 795 2045
+ 4654 4470
+ 4655 518
+ 4656 1
* 795 1411
+ 4462 4658
+ 4659 521
+ 4660 5
= 4657 4661
imp 4662 89
imp 227 4663
imp 4664 89
imp 4665 89
imp 4653 4666
imp 4667 89
imp 4668 89
imp 226 4669
imp 4670 89
imp 4634 4671
imp 4597 4672
all 4673
all 4674
all 4675
all 4676
all 4677
+ 516 341
* 4679 4679
+ 4680 516
+ 4681 870
* 4682 4682
+ 4683 4681
s 4684
+ 4685 1
* 2600 5
s 4687
= 4686 4688
imp 4689 89
all 4690
imp 4691 89
* 1 4688
+ 4693 4684
= 17 4694
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
imp 4692 4699
imp 4700 89
= 304 362
imp 4702 89
all 4703
imp 4704 89
* 2941 2708
* 2827 2712
+ 4706 4707
+ 2940 4708
+ 4709 17
* 2827 2708
* 2941 2712
+ 4711 4712
+ 2948 4713
+ 4714 112
= 4710 4715
+ 2692 2956
+ 4717 1
+ 2700 2960
+ 4719 5
= 4718 4720
imp 4721 89
imp 227 4722
imp 4723 89
imp 4724 89
imp 4716 4725
imp 4726 89
imp 4727 89
imp 226 4728
imp 4729 89
imp 4730 89
imp 361 4731
imp 4732 89
imp 4733 89
imp 351 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 340 4760
imp 324 4761
imp 4705 4762
all 4763
all 4764
all 4765
imp 4766 89
imp 4701 4767
imp 4768 89
imp 4769 89
imp 273 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
s 2600
* 4779 5
s 4780
= 285 4781
imp 4782 89
all 4783
imp 4784 89
* 1 4781
+ 4786 283
= 17 4787
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
imp 4785 4792
imp 4793 89
s 362
= 304 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 4762
all 4800
all 4801
all 4802
imp 4803 89
imp 4794 4804
imp 4805 89
imp 4806 89
imp 273 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
* 679 368
+ 4816 392
+ 520 4473
* 362 4818
+ 517 3684
* 364 4820
+ 4819 4821
+ 4817 4822
+ 4823 17
* 679 370
+ 399 4825
* 364 4818
* 362 4820
+ 4827 4828
+ 4826 4829
+ 4830 112
= 4824 4831
* 679 516
* 274 2045
+ 4833 4834
+ 4835 372
+ 4836 1
* 679 2045
+ 533 4838
+ 4839 377
+ 4840 5
= 4837 4841
imp 4842 89
imp 227 4843
imp 4844 89
imp 4845 89
imp 4832 4846
imp 4847 89
imp 4848 89
imp 226 4849
imp 4850 89
imp 4815 4851
imp 4778 4852
all 4853
all 4854
all 4855
all 4856
all 4857
all 4858
* 4429 5
s 4860
= 875 4861
imp 4862 89
all 4863
imp 4864 89
* 1 4861
+ 4866 873
= 17 4867
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 4865 4872
imp 4873 89
= 304 374
imp 4875 89
all 4876
imp 4877 89
+ 3054 2947
* 3056 2845
* 2941 2850
+ 4880 4881
+ 4879 4882
+ 4883 17
+ 3061 2939
* 2941 2845
* 3056 2850
+ 4886 4887
+ 4885 4888
+ 4889 112
= 4884 4890
+ 3068 2959
+ 2826 4892
+ 4893 1
+ 3072 2955
+ 2836 4895
+ 4896 5
= 4894 4897
imp 4898 89
imp 227 4899
imp 4900 89
imp 4901 89
imp 4891 4902
imp 4903 89
imp 4904 89
imp 226 4905
imp 4906 89
imp 4907 89
imp 361 4908
imp 4909 89
imp 4910 89
imp 351 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 340 4937
imp 324 4938
imp 4878 4939
all 4940
all 4941
all 4942
imp 4943 89
imp 4874 4944
imp 4945 89
imp 4946 89
imp 273 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
s 4429
* 4956 5
s 4957
= 285 4958
imp 4959 89
all 4960
imp 4961 89
* 1 4958
+ 4963 283
= 17 4964
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 4962 4969
imp 4970 89
s 374
= 304 4972
imp 4973 89
all 4974
imp 4975 89
imp 4976 4939
all 4977
all 4978
all 4979
imp 4980 89
imp 4971 4981
imp 4982 89
imp 4983 89
imp 273 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 552
imp 4955 4993
all 4994
all 4995
all 4996
all 4997
all 4998
all 4999
all 5000
* 286 2941
+ 5002 3061
* 3158 2956
* 3056 2960
+ 5004 5005
+ 5003 5006
+ 5007 17
* 274 2941
+ 5009 3054
* 3056 2956
* 3158 2960
+ 5011 5012
+ 5010 5013
+ 5014 112
= 5008 5015
* 222 2941
+ 5017 3072
+ 2940 5018
+ 5019 1
* 127 2941
+ 5021 3068
+ 2948 5022
+ 5023 5
= 5020 5024
imp 5025 89
imp 227 5026
imp 5027 89
imp 5028 89
imp 5016 5029
imp 5030 89
imp 5031 89
imp 226 5032
imp 5033 89
imp 5034 89
imp 361 5035
imp 5036 89
imp 5037 89
imp 351 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 340 5064
imp 324 5065
imp 683 5066
all 5067
all 5068
all 5069
imp 5070 89
imp 887 5071
imp 5072 89
imp 5073 89
imp 273 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 968 5066
all 5083
all 5084
all 5085
imp 5086 89
imp 963 5087
imp 5088 89
imp 5089 89
imp 273 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 416
imp 5082 5099
all 5100
all 5101
all 5102
all 5103
all 5104
all 5105
all 5106
all 5107
* 286 3056
+ 5109 5009
+ 3068 691
* 3246 5111
+ 3072 696
* 3158 5113
+ 5112 5114
+ 5110 5115
+ 5116 17
* 274 3056
+ 5118 5002
* 3158 5111
* 3246 5113
+ 5120 5121
+ 5119 5122
+ 5123 112
= 5117 5124
+ 3054 712
* 222 3056
+ 5127 5021
+ 5126 5128
+ 5129 1
+ 3061 720
* 127 3056
+ 5132 5017
+ 5131 5133
+ 5134 5
= 5130 5135
imp 5136 89
imp 227 5137
imp 5138 89
imp 5139 89
imp 5125 5140
imp 5141 89
imp 5142 89
imp 226 5143
imp 5144 89
imp 5145 89
imp 361 5146
imp 5147 89
imp 5148 89
imp 351 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 340 5175
imp 324 5176
imp 683 5177
all 5178
all 5179
all 5180
imp 5181 89
imp 887 5182
imp 5183 89
imp 5184 89
imp 273 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 968 5177
all 5194
all 5195
all 5196
imp 5197 89
imp 963 5198
imp 5199 89
imp 5200 89
imp 273 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
+ 720 382
+ 403 903
* 686 5211
+ 395 907
* 367 5213
+ 5212 5214
+ 5210 5215
+ 5216 17
+ 712 363
* 367 5211
* 686 5213
+ 5219 5220
+ 5218 5221
+ 5222 112
= 5217 5223
+ 383 923
+ 696 402
+ 5225 5226
+ 5227 1
+ 365 931
+ 691 394
+ 5229 5230
+ 5231 5
= 5228 5232
imp 5233 89
imp 227 5234
imp 5235 89
imp 5236 89
imp 5224 5237
imp 5238 89
imp 5239 89
imp 226 5240
imp 5241 89
imp 5209 5242
imp 5193 5243
all 5244
all 5245
all 5246
all 5247
all 5248
all 5249
all 5250
all 5251
all 5252
* 286 3158
+ 5254 5118
v n38
* 5256 692
* 3246 697
+ 5257 5258
+ 5255 5259
+ 5260 17
* 274 3158
+ 5262 5109
* 3246 692
* 5256 697
+ 5264 5265
+ 5263 5266
+ 5267 112
= 5261 5268
* 222 3158
+ 5270 5132
+ 713 5271
+ 5272 1
* 127 3158
+ 5274 5127
+ 721 5275
+ 5276 5
= 5273 5277
imp 5278 89
imp 227 5279
imp 5280 89
imp 5281 89
imp 5269 5282
imp 5283 89
imp 5284 89
imp 226 5285
imp 5286 89
imp 5287 89
imp 361 5288
imp 5289 89
imp 5290 89
imp 351 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 340 5317
imp 324 5318
imp 683 5319
all 5320
all 5321
all 5322
imp 5323 89
imp 887 5324
imp 5325 89
imp 5326 89
imp 273 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 968 5319
all 5336
all 5337
all 5338
imp 5339 89
imp 963 5340
imp 5341 89
imp 5342 89
imp 273 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
* 684 904
* 686 908
+ 5352 5353
+ 713 5354
+ 5355 17
* 686 904
* 684 908
+ 5357 5358
+ 721 5359
+ 5360 112
= 5356 5361
+ 924 692
+ 5363 1
+ 932 697
+ 5365 5
= 5364 5366
imp 5367 89
imp 227 5368
imp 5369 89
imp 5370 89
imp 5362 5371
imp 5372 89
imp 5373 89
imp 226 5374
imp 5375 89
imp 5351 5376
imp 5335 5377
all 5378
all 5379
all 5380
all 5381
all 5382
all 5383
all 5384
all 5385
all 5386
all 5387
* 286 3246
+ 5389 687
v n39
* 5391 692
+ 5392 5265
+ 5390 5393
+ 5394 17
* 274 3246
+ 5396 703
* 5391 697
+ 5257 5398
+ 5397 5399
+ 5400 112
= 5395 5401
* 222 3246
+ 5403 715
+ 713 5404
+ 5405 1
* 127 3246
+ 5407 723
+ 721 5408
+ 5409 5
= 5406 5410
imp 5411 89
imp 227 5412
imp 5413 89
imp 5414 89
imp 5402 5415
imp 5416 89
imp 5417 89
imp 226 5418
imp 5419 89
imp 5420 89
imp 361 5421
imp 5422 89
imp 5423 89
imp 351 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 340 5450
imp 324 5451
imp 683 5452
all 5453
all 5454
all 5455
imp 5456 89
imp 887 5457
imp 5458 89
imp 5459 89
imp 273 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 968 5452
all 5469
all 5470
all 5471
imp 5472 89
imp 963 5473
imp 5474 89
imp 5475 89
imp 273 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
+ 703 900
* 694 904
+ 5486 5358
+ 5485 5487
+ 5488 17
+ 687 914
* 694 908
+ 5352 5491
+ 5490 5492
+ 5493 112
= 5489 5494
+ 723 926
+ 924 5496
+ 5497 1
+ 715 934
+ 932 5499
+ 5500 5
= 5498 5501
imp 5502 89
imp 227 5503
imp 5504 89
imp 5505 89
imp 5495 5506
imp 5507 89
imp 5508 89
imp 226 5509
imp 5510 89
imp 5484 5511
imp 5468 5512
all 5513
all 5514
all 5515
all 5516
all 5517
all 5518
all 5519
all 5520
all 5521
all 5522
all 5523
v n40
* 5525 692
+ 5526 5398
+ 688 5527
+ 5528 17
* 5525 697
+ 5392 5530
+ 704 5531
+ 5532 112
= 5529 5533
imp 5534 731
imp 5535 89
imp 5536 89
imp 226 5537
imp 5538 89
imp 5539 89
imp 361 5540
imp 5541 89
imp 5542 89
imp 351 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 340 5569
imp 324 5570
imp 683 5571
all 5572
all 5573
all 5574
imp 5575 89
imp 887 5576
imp 5577 89
imp 5578 89
imp 273 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 968 5571
all 5588
all 5589
all 5590
imp 5591 89
imp 963 5592
imp 5593 89
imp 5594 89
imp 273 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
* 689 904
+ 5604 5491
+ 901 5605
+ 5606 17
* 689 908
+ 5486 5608
+ 915 5609
+ 5610 112
= 5607 5611
imp 5612 942
imp 5613 89
imp 5614 89
imp 226 5615
imp 5616 89
imp 5603 5617
imp 5587 5618
all 5619
all 5620
all 5621
all 5622
all 5623
all 5624
all 5625
all 5626
all 5627
all 5628
all 5629
all 5630
v n41
* 5632 692
+ 5633 698
+ 688 5634
+ 5635 17
* 5632 697
+ 705 5637
+ 704 5638
+ 5639 112
= 5636 5640
imp 5641 731
imp 5642 89
imp 5643 89
imp 226 5644
imp 5645 89
imp 5646 89
imp 361 5647
imp 5648 89
imp 5649 89
imp 351 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 340 5676
imp 324 5677
imp 683 5678
all 5679
all 5680
all 5681
imp 5682 89
imp 887 5683
imp 5684 89
imp 5685 89
imp 273 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 968 5678
all 5695
all 5696
all 5697
imp 5698 89
imp 963 5699
imp 5700 89
imp 5701 89
imp 273 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
* 2266 904
+ 5711 909
+ 901 5712
+ 5713 17
* 2266 908
+ 916 5715
+ 915 5716
+ 5717 112
= 5714 5718
imp 5719 942
imp 5720 89
imp 5721 89
imp 226 5722
imp 5723 89
imp 5710 5724
imp 5694 5725
all 5726
all 5727
all 5728
all 5729
all 5730
all 5731
all 5732
all 5733
all 5734
all 5735
all 5736
all 5737
all 5738
mp 1082 1486 1486
spec 1066 679 5740
spec 5739 795 5741
spec 5631 787 5742
spec 5524 662 5743
spec 5388 305 5744
spec 5253 341 5745
spec 5108 352 5746
spec 5001 286 5747
spec 4859 274 5748
spec 4678 222 5749
spec 4497 127 5750
spec 4367 112 5751
spec 4296 17 5752
spec 4225 5 5753
spec 4157 1 5754
mp 898 5755 1486
mp 984 5756 1486
mp 947 4094 5757
intro 5758
mp 1403 1486 1486
intro 5760
intro 5761
mp 1405 1486 5762
intro 5763
dne 5764
mp 1403 5759 5765
intro 5766
mp 1405 1486 4057
intro 5768
dne 5769
mp 227 5767 5770
intro 5771
mp 1406 1486 1486
intro 5773
intro 5774
mp 1408 1486 5775
intro 5776
dne 5777
mp 1406 5772 5778
intro 5779
mp 1408 1486 4089
intro 5781
dne 5782
mp 226 5780 5783
intro 5784
+ 1370 228
+ 229 232
* 679 5787
* 1 17
+ 5789 70
* 1411 5790
+ 5788 5791
+ 5786 5792
+ 5793 0
* 112 127
+ 5795 4126
* 1411 5787
* 679 5790
+ 5797 5798
+ 5796 5799
+ 5800 51
= 5794 5801
imp 5802 89
imp 4133 5803
imp 5804 89
imp 5805 89
imp 4127 5806
imp 5807 89
imp 2349 5808
+ 1371 2928
+ 5810 0
+ 1374 2935
+ 5812 51
= 5811 5813
imp 5814 89
imp 227 5815
imp 5816 89
imp 5817 89
imp 224 5818
imp 5819 89
imp 2463 5820
all 5821
+ 1315 229
+ 5823 3040
+ 5824 0
* 17 274
+ 5826 1156
+ 5827 3046
+ 5828 51
= 5825 5829
imp 5830 89
imp 227 5831
imp 5832 89
imp 5833 89
imp 4255 5834
imp 5835 89
imp 2576 5836
all 5837
all 5838
imp 3157 89
imp 227 5840
imp 5841 89
imp 5842 89
imp 226 5843
imp 5844 89
imp 2686 5845
all 5846
all 5847
all 5848
+ 3153 3237
+ 230 5850
+ 5851 0
+ 3241 3149
+ 241 5853
+ 5854 51
= 5852 5855
imp 5856 89
imp 227 5857
imp 5858 89
imp 5859 89
imp 226 5860
imp 5861 89
imp 2772 5862
all 5863
all 5864
all 5865
all 5866
* 364 235
+ 3241 5868
+ 230 5869
+ 5870 0
* 364 233
+ 5872 3237
+ 241 5873
+ 5874 51
= 5871 5875
imp 5876 89
imp 227 5877
imp 5878 89
imp 5879 89
imp 226 5880
imp 5881 89
imp 2910 5882
all 5883
all 5884
all 5885
all 5886
all 5887
imp 2819 5888
imp 2191 5889
imp 2802 5890
imp 2800 5891
* 362 235
+ 5872 5893
+ 230 5894
+ 5895 0
* 362 233
+ 5897 5868
+ 241 5898
+ 5899 51
= 5896 5900
imp 5901 89
imp 227 5902
imp 5903 89
imp 5904 89
imp 226 5905
imp 5906 89
imp 3020 5907
all 5908
all 5909
all 5910
all 5911
all 5912
imp 2938 5913
imp 227 5914
imp 2221 5915
imp 2923 5916
all 5917
* 374 235
+ 5897 5919
+ 230 5920
+ 5921 0
* 374 233
+ 5923 5893
+ 241 5924
+ 5925 51
= 5922 5926
imp 5927 89
imp 227 5928
imp 5929 89
imp 5930 89
imp 226 5931
imp 5932 89
imp 3133 5933
all 5934
all 5935
all 5936
all 5937
all 5938
imp 3049 5939
imp 227 5940
imp 3036 5941
imp 3034 5942
all 5943
all 5944
* 367 235
+ 5923 5946
+ 230 5947
+ 5948 0
* 367 233
+ 5950 5919
+ 241 5951
+ 5952 51
= 5949 5953
imp 5954 89
imp 227 5955
imp 5956 89
imp 5957 89
imp 226 5958
imp 5959 89
imp 3220 5960
all 5961
all 5962
all 5963
all 5964
all 5965
imp 3157 5966
imp 227 5967
imp 226 5968
imp 3148 5969
all 5970
all 5971
all 5972
* 686 235
+ 465 5974
+ 230 5975
+ 5976 0
* 686 233
+ 5978 471
+ 241 5979
+ 5980 51
= 5977 5981
imp 5982 89
imp 227 5983
imp 5984 89
imp 5985 89
imp 226 5986
imp 5987 89
imp 3308 5988
all 5989
all 5990
all 5991
all 5992
all 5993
imp 3245 5994
imp 227 5995
imp 226 5996
imp 3236 5997
all 5998
all 5999
all 6000
all 6001
mp 497 1486 1486
spec 496 679 6003
spec 6002 795 6004
spec 5973 787 6005
spec 5945 662 6006
spec 5918 305 6007
spec 5892 341 6008
mp 2221 6009 1486
mp 2205 6010 1486
mp 1307 6011 1486
mp 2798 6012 1486
spec 5867 2111 6013
spec 5849 112 6014
spec 5839 17 6015
spec 5822 5 6016
spec 5809 1 6017
mp 984 6018 1486
mp 1409 5785 6019
intro 6020
mp 1386 1486 1486
intro 6022
intro 6023
mp 1388 1486 6024
intro 6025
dne 6026
mp 1386 6021 6027
intro 6028
mp 224 1486 1486
intro 6030
intro 6031
mp 1388 1486 6032
intro 6033
dne 6034
mp 224 6029 6035
intro 6036
mp 1389 1486 1486
intro 6038
intro 6039
mp 1391 1486 6040
intro 6041
dne 6042
mp 1389 6037 6043
intro 6044
mp 786 1486 1486
intro 6046
intro 6047
mp 1391 1486 6048
intro 6049
dne 6050
mp 786 6045 6051
intro 6052
+ 1315 232
* 679 6054
* 1 274
+ 6056 1747
* 1411 6057
+ 6055 6058
+ 1314 6059
+ 6060 0
* 1411 6054
* 679 6057
+ 6062 6063
+ 1326 6064
+ 6065 51
= 6061 6066
imp 6067 89
imp 2159 6068
imp 6069 89
imp 6070 89
imp 1309 6071
imp 6072 89
imp 3424 6073
* 341 352
= 6075 0
+ 2782 1312
+ 6077 2928
+ 6078 0
* 352 341
+ 6080 6075
+ 6081 2935
+ 6082 51
= 6079 6083
imp 6084 89
imp 227 6085
imp 6086 89
imp 6087 89
imp 6076 6088
imp 6089 89
imp 3487 6090
all 6091
* 305 17
= 6093 0
+ 2781 229
+ 6095 3040
+ 6096 0
+ 820 6093
+ 6098 3046
+ 6099 51
= 6097 6100
imp 6101 89
imp 227 6102
imp 6103 89
imp 6104 89
imp 6094 6105
imp 6106 89
imp 3559 6107
all 6108
all 6109
imp 3625 5845
all 6111
all 6112
all 6113
spec 5867 352 6013
spec 6114 286 6115
spec 6110 274 6116
spec 6092 222 6117
spec 6074 127 6118
mp 898 6119 1486
mp 1392 6053 6120
intro 6121
intro 6122
intro 6123
intro 6124
intro 6125
intro 6126
intro 6127
intro 6128
gen 6129
gen 6130
gen 6131
gen 6132
gen 6133
gen 6134
gen 6135
gen 6136
gen 6137
gen 6138
gen 6139
gen 6140
gen 6141
gen 6142
gen 6143
intro 6144
intro 6145
intro 6146
intro 6147
intro 6148
= 1227 0
imp 6150 89
all 6151
imp 6152 89
spec 172 0 1486
imp 207 89
all 6155
imp 6156 89
spec 2129 1 2130
spec 2128 0 6158
imp 605 2124
imp 97 6160
spec 201 0 1486
spec 6161 1 6162
spec 97 1 1486
mp 97 6163 6164
refl 0
law 6166
subst 182 0 1 1486 6167
mp 182 1486 6168
intro 6169
mp 605 6165 6170
mp 2124 6159 6171
spec 110 1 1486
spec 109 0 6173
spec 205 1 1486
spec 204 0 6175
subst 108 5 0 1486 1486
mp 6157 6176 6177
mp 97 6178 6164
mp 182 6174 6179
mp 6157 6172 6180
mp 6153 6154 6181
intro 6182
dne 6183
intro 6184
imp 183 1436
imp 4133 6186
spec 1205 5 1486
spec 6187 1 6188
mp 227 6189 1486
mp 183 6190 1486
mp 1202 6185 6191
mp 182 1486 6192
intro 6193
mp 182 1486 1486
intro 6195
mp 183 6194 6196
intro 6197
dne 6198
intro 6199
intro 6200
gen 6201
gen 6202
mp 1368 6149 6203
intro 6204
intro 1486
mp 1364 6205 6206
intro 6207
mp 1305 6208 6206
intro 6209
= 1212 278
imp 6211 89
all 6212
imp 6213 89
= 222 0
imp 6215 89
= 7 286
imp 6217 89
all 6218
imp 6219 89
= 0 222
imp 6221 89
= 2 274
imp 6223 89
all 6224
imp 6225 89
spec 6161 222 6162
spec 97 222 1486
mp 6226 6227 6228
subst 182 0 222 1486 6167
mp 6215 1486 6230
intro 6231
mp 6222 6229 6232
subst 6220 0 127 1788 6233
intro 6234
= 1373 0
= 1143 0
imp 183 6215
imp 6237 6238
spec 1205 127 1486
spec 6239 222 6240
= 1319 1
= 1 1310
= 1747 6056
spec 66 222 1486
spec 6244 127 6245
refl 223
law 6247
subst 6243 223 1373 6246 6248
subst 6242 223 0 1486 6249
mp 6236 6241 6250
mp 6216 6251 1486
mp 1435 6235 6252
intro 6253
= 1175 51
= 1212 51
imp 6256 89
all 6257
imp 6258 89
spec 172 51 1486
+ 279 1
= 6261 51
imp 6262 89
all 6263
imp 6264 89
= 1212 279
imp 6266 89
all 6267
imp 6268 89
= 1212 346
imp 6270 89
all 6271
imp 6272 89
+ 346 1
= 6274 5
imp 6275 89
all 6276
imp 6277 89
imp 6278 1253
imp 6273 6279
= 1212 17
imp 6281 89
all 6282
imp 6283 89
imp 108 1253
imp 6284 6285
all 6286
spec 125 1211 1486
spec 6287 354 6288
spec 6280 51 6289
spec 1258 353 1486
mp 6214 6291 1486
mp 6269 6290 6292
= 6261 279
imp 6294 89
all 6295
imp 6296 89
= 6274 346
imp 6298 89
all 6299
imp 6300 89
imp 6278 6278
imp 6301 6302
+ 276 1
= 6304 17
imp 6305 89
all 6306
imp 6307 89
= 6304 5
imp 6309 89
all 6310
imp 6311 89
imp 108 6312
imp 6308 6313
all 6314
spec 125 354 1486
spec 6315 354 6316
spec 6303 51 6317
= 354 354
= 279 1
imp 6320 6278
spec 110 354 1486
spec 6321 354 6322
refl 354
law 6324
mp 6319 6323 6325
mp 6297 6318 6326
* 18 18
* 222 6328
+ 279 6329
+ 6330 1
= 6331 51
imp 6332 89
all 6333
imp 6334 89
= 6261 6330
imp 6336 89
all 6337
imp 6338 89
* 274 354
+ 346 6340
= 6274 6341
imp 6342 89
all 6343
imp 6344 89
+ 6341 1
= 6346 5
imp 6347 89
all 6348
imp 6349 89
imp 6350 6278
imp 6345 6351
spec 6315 1175 6316
spec 6352 51 6353
= 1175 1175
spec 6337 1174 1486
refl 1175
law 6357
mp 6355 6356 6358
intro 6359
mp 6339 6354 6360
= 6330 1
imp 6362 6350
spec 110 1175 1486
spec 6363 51 6364
mp 6255 6365 1486
mp 6335 6361 6366
mp 6265 6327 6367
mp 6265 6293 6368
mp 6259 6260 6369
intro 6370
dne 6371
intro 6372
* 1 6328
+ 51 6374
= 6375 51
= 1 274
refl 222
law 6378
subst 6377 222 0 1486 6379
* 0 6328
+ 51 6381
= 6382 1
add0 51
law 6384
= 6382 1227
* 0 356
= 6381 1
+ 64 231
+ 64 6389
+ 232 6390
* 0 6391
spec 49 6391 1486
= 6381 48
= 6328 1
* 13 13
* 1116 1116
= 6397 1
+ 232 64
+ 6399 6389
* 5 17
+ 231 6401
+ 6402 1
+ 6401 1
+ 231 6404
= 6403 6405
+ 229 5
+ 6407 1
+ 229 8
= 6408 6409
all 6410
spec 23 232 1486
spec 6411 64 6412
spec 6406 6389 6413
* 1 13
* 5 13
+ 6415 6416
* 5 1116
* 17 1116
+ 6418 6419
= 6420 1
+ 6399 6416
+ 6402 6419
= 6423 6403
= 6419 1
+ 59 231
+ 69 229
+ 1 229
= 6427 6428
= 70 5789
spec 66 5 1486
spec 6430 1 6431
refl 6426
law 6433
subst 6429 59 64 6432 6434
* 112 8
+ 148 1139
= 6436 6437
all 6438
spec 74 5 1486
spec 6439 1 6440
spec 72 5 6441
subst 6425 6426 6389 6435 6442
refl 6422
law 6444
subst 6424 6416 6389 6443 6445
+ 1 6419
= 6420 6447
* 5 8
+ 231 59
= 6449 6450
spec 74 1 1486
spec 73 1 6452
spec 6451 5 6453
refl 6417
law 6455
subst 6448 6415 6399 6454 6456
subst 6421 6422 6400 6446 6457
* 1116 1
+ 59 70
= 6459 6460
spec 80 1 1486
spec 79 5 6462
spec 6461 13 6463
subst 6398 6417 6400 6458 6464
subst 6398 6400 6391 6414 6465
* 13 8
* 1116 18
= 6468 6459
= 25 42
spec 15 5 1486
spec 6470 1 6471
refl 6467
law 6473
subst 6469 8 13 6472 6474
* 1 18
= 6328 6476
refl 356
law 6478
subst 6477 8 13 6472 6479
subst 6395 6467 6396 6475 6480
subst 6395 6396 6391 6466 6481
refl 6387
law 6483
subst 6394 356 6391 6482 6484
subst 6388 6392 0 6393 6485
+ 51 6387
refl 6487
law 6488
subst 6386 6387 0 6486 6489
subst 6383 248 51 6385 6490
subst 6376 0 222 6380 6491
subst 6362 1177 51 6492 1486
mp 6255 6373 6493
intro 6494
mp 6216 6254 6495
intro 6496
= 1190 222
imp 6498 89
all 6499
imp 6500 89
= 1212 1103
imp 6502 89
all 6503
imp 6504 89
imp 6501 6505
imp 2146 6506
spec 1219 112 1486
spec 6507 17 6508
mp 226 6509 1486
mp 1266 6510 1486
mp 6214 6497 6511
intro 6512
intro 6513
intro 6514
intro 6515
intro 6516
gen 6517
gen 6518
gen 6519
gen 6520
gen 6521
gen 6522
mp 1283 6210 6523
intro 6524
* 51 51
s 6526
+ 6527 1
= 6528 231
imp 6529 89
all 6530
imp 6531 89
= 1212 6527
imp 6533 89
all 6534
imp 6535 89
= 6528 5
imp 6537 89
all 6538
imp 6539 89
imp 6540 1253
imp 6536 6541
spec 6287 6527 6288
spec 6542 232 6543
= 1211 6527
= 1211 1
imp 6546 1253
spec 110 1211 1486
spec 6547 6527 6548
+ 51 51
= 1 6527
= 6527 1
= 1 6550
= 6550 1
s 248
= 6555 184
refl 6555
law 6557
subst 6556 248 51 6385 6558
addS 51 0
law 6560
subst 6554 6555 1211 6559 6561
refl 6550
law 6563
subst 6553 6550 1211 6562 6564
= 6527 184
spec 56 51 1486
refl 6527
law 6568
subst 6566 6526 51 6567 6569
subst 6552 1211 6550 6565 6570
subst 6551 6527 6550 6571 6569
subst 6546 6550 6527 6572 6565
mp 6545 6549 6573
mp 6536 6544 6574
+ 231 1
= 6576 231
imp 6577 89
all 6578
imp 6579 89
= 6528 229
imp 6581 89
all 6582
imp 6583 89
+ 229 1
= 6585 5
imp 6586 89
all 6587
imp 6588 89
imp 6589 6540
imp 6584 6590
= 6528 17
imp 6592 89
all 6593
imp 6594 89
imp 108 6540
imp 6595 6596
all 6597
spec 125 6527 1486
spec 6598 232 6599
spec 6591 232 6600
= 1227 51
imp 6602 89
all 6603
imp 6604 89
= 6528 69
imp 6606 89
all 6607
imp 6608 89
imp 2124 6609
imp 6605 6610
imp 6284 6611
= 1212 112
imp 6613 89
all 6614
imp 6615 89
s 1643
+ 6617 1
= 6618 148
imp 6619 89
all 6620
imp 6621 89
imp 108 6622
imp 1231 6623
imp 6616 6624
all 6625
all 6626
spec 1243 51 1486
spec 6627 1 6628
spec 6626 51 6629
spec 6612 1 6630
mp 1253 6631 1486
spec 1248 0 1486
mp 6605 6632 6633
= 1227 1211
imp 6635 89
all 6636
imp 6637 89
imp 1253 2124
imp 6638 6639
spec 2129 1211 2130
spec 6640 1 6641
spec 102 51 1486
mp 6638 6642 6643
mp 1253 6644 1486
mp 2124 6634 6645
mp 6532 6601 6646
= 232 232
= 231 1
imp 6649 6589
spec 110 232 1486
spec 6650 232 6651
refl 232
law 6653
mp 6648 6652 6654
mp 6580 6647 6655
mp 6532 6575 6656
intro 6657
gen 6658
mp 1259 6525 6659
intro 6660
spec 2137 1 2138
mp 97 6662 6164
gen 6663
mp 1249 6661 6664
intro 6665
* 1221 17
+ 6667 1
= 6668 148
imp 6669 89
all 6670
imp 6671 89
= 1233 6667
imp 6673 89
all 6674
imp 6675 89
* 222 112
s 6677
+ 6678 1
* 1267 112
= 6679 6680
imp 6681 89
all 6682
imp 6683 89
+ 6680 1
= 6685 5
imp 6686 89
all 6687
imp 6688 89
= 6679 5
imp 6690 89
all 6691
imp 6692 89
imp 6689 6693
imp 6684 6694
* 274 127
s 6696
+ 6697 1
= 6698 17
imp 6699 89
all 6700
imp 6701 89
= 6698 5
imp 6703 89
all 6704
imp 6705 89
imp 108 6706
imp 6702 6707
all 6708
* 303 5
s 148
spec 125 6711 1486
spec 6709 6710 6712
spec 6695 70 6713
+ 146 51
+ 6715 1
= 6716 6667
imp 6717 89
all 6718
imp 6719 89
= 1233 6715
imp 6721 89
all 6722
imp 6723 89
+ 6677 51
= 6679 6725
imp 6726 89
all 6727
imp 6728 89
+ 6725 1
= 6730 5
imp 6731 89
all 6732
imp 6733 89
imp 6734 6693
imp 6729 6735
+ 148 51
spec 6709 6737 6712
spec 6736 6710 6738
= 6711 6737
= 1232 1
imp 6741 6693
spec 110 6711 1486
spec 6742 6737 6743
* 5 112
+ 51 6745
= 1 6715
= 6715 1
+ 6745 51
* 17 127
+ 6750 1
+ 1 6750
= 6751 6752
spec 15 6745 1486
spec 6753 51 6754
+ 1 51
= 6715 6756
* 1 127
= 1137 6758
spec 66 112 1486
spec 6759 5 6760
refl 6737
law 6762
subst 6757 148 6745 6761 6763
subst 6748 6749 6746 6755 6764
subst 6747 6737 6746 6765 6763
s 6745
+ 6750 51
= 1 6768
= 6768 1
+ 6745 0
s 6771
+ 6750 0
s 6773
= 6774 184
add0 6745
law 6776
refl 6772
law 6778
subst 6775 6771 6745 6777 6779
addS 6745 0
law 6781
subst 6770 6772 6767 6780 6782
refl 6749
law 6784
subst 6769 6749 6767 6783 6785
= 1232 184
refl 6711
law 6788
subst 6787 148 6745 6761 6789
subst 6741 6767 6749 6786 6790
subst 6741 6749 6746 6755 6791
subst 6741 6746 6737 6766 6792
mp 6740 6744 6793
mp 6724 6739 6794
+ 146 17
+ 6796 1
= 6797 6667
imp 6798 89
all 6799
imp 6800 89
= 6716 6796
imp 6802 89
all 6803
imp 6804 89
+ 6677 112
= 6730 6806
imp 6807 89
all 6808
imp 6809 89
+ 6806 1
= 6811 5
imp 6812 89
all 6813
imp 6814 89
imp 6815 6734
imp 6810 6816
+ 6696 51
+ 6818 1
= 6819 17
imp 6820 89
all 6821
imp 6822 89
= 6819 5
imp 6824 89
all 6825
imp 6826 89
imp 108 6827
imp 6823 6828
all 6829
+ 148 5
spec 125 6737 1486
spec 6830 6831 6832
spec 6817 6710 6833
= 147 146
imp 6835 89
all 6836
imp 6837 89
+ 6677 1
= 6839 6677
imp 6840 89
all 6841
imp 6842 89
+ 6677 5
= 6730 6844
imp 6845 89
all 6846
imp 6847 89
imp 2124 6848
imp 6843 6849
+ 6696 1
= 6851 6696
imp 6852 89
all 6853
imp 6854 89
+ 6696 17
+ 6856 1
+ 6696 5
= 6857 6858
imp 6859 89
all 6860
imp 6861 89
imp 108 6862
imp 6855 6863
all 6864
* 286 222
+ 6866 1
= 6867 112
imp 6868 89
all 6869
imp 6870 89
+ 6866 17
+ 6872 1
= 6873 135
imp 6874 89
all 6875
imp 6876 89
imp 108 6877
imp 6871 6878
all 6879
all 6880
spec 144 148 1486
spec 6881 148 6882
spec 6865 51 6883
spec 6850 5 6884
spec 92 148 1486
mp 6838 6885 6886
mp 1231 6887 1486
mp 6805 6834 6888
= 6831 6710
= 6796 1
imp 6891 6815
spec 110 6831 1486
spec 6892 6710 6893
+ 5 6745
= 1 6667
= 6667 1
* 1260 5
+ 51 127
* 6899 17
= 6900 1
+ 259 148
+ 1643 146
= 6903 1
+ 5 148
+ 17 146
= 6906 25
refl 6905
law 6908
subst 6907 148 6745 6761 6909
+ 1 146
= 6903 6911
spec 56 5 1486
refl 6902
law 6914
subst 6912 259 5 6913 6915
subst 6904 6905 6895 6910 6916
* 6899 1
+ 55 1137
= 6918 6919
* 1188 1
+ 55 59
= 6921 6922
all 6923
spec 80 51 1486
spec 6924 112 6925
spec 6920 5 6926
subst 6901 6902 6895 6917 6927
= 6667 5789
= 1221 1
+ 112 51
= 128 1801
spec 15 112 1486
spec 6932 51 6933
+ 127 51
= 1 6935
= 6935 1
s 1700
s 1698
= 6939 184
refl 6938
law 6941
subst 6940 1700 112 1702 6942
addS 112 0
law 6944
subst 6937 6938 303 6943 6945
refl 6931
law 6947
subst 6936 6931 303 6946 6948
subst 6930 6931 1260 6934 6949
refl 6710
law 6951
subst 6929 303 1260 6950 6952
subst 6897 6898 6895 6928 6953
subst 6896 6710 6895 6954 6952
+ 6745 5
spec 6753 5 6754
= 6796 42
refl 6831
law 6959
subst 6958 148 6745 6761 6960
subst 6891 6956 6895 6957 6961
subst 6891 6895 6710 6955 6962
mp 6890 6894 6963
mp 6801 6889 6964
mp 6720 6795 6965
mp 6676 6714 6966
= 1268 127
imp 6968 89
all 6969
imp 6970 89
= 6685 1142
imp 6972 89
all 6973
imp 6974 89
imp 121 6975
imp 6971 6976
= 1341 222
imp 6978 89
all 6979
imp 6980 89
* 1340 17
+ 6982 1
= 6983 1136
imp 6984 89
all 6985
imp 6986 89
imp 108 6987
imp 6981 6988
all 6989
= 1422 112
imp 6991 89
all 6992
imp 6993 89
* 287 17
+ 6995 1
= 6996 148
imp 6997 89
all 6998
imp 6999 89
imp 108 7000
imp 6994 7001
all 7002
all 7003
spec 157 303 1486
spec 7004 17 7005
spec 6990 5 7006
spec 6977 1 7007
mp 1226 7008 1486
mp 108 7009 1486
mp 6672 6967 7010
intro 7011
intro 7012
intro 7013
gen 7014
gen 7015
gen 7016
gen 7017
mp 1244 6666 7018
intro 7019
= 1190 18
imp 7021 89
all 7022
imp 7023 89
= 1212 1189
imp 7025 89
all 7026
imp 7027 89
+ 51 17
s 7029
= 1212 7030
imp 7031 89
all 7032
imp 7033 89
+ 7030 1
= 7035 5
imp 7036 89
all 7037
imp 7038 89
imp 7039 1253
imp 7034 7040
s 1227
spec 6287 7042 6288
spec 7041 8 7043
= 1211 7042
spec 6547 7042 6548
= 1 5
refl 1
law 7048
subst 7047 1 0 1486 7049
= 1 6555
= 6555 1
subst 7052 1211 6550 6565 6559
subst 7051 6555 6550 7053 6558
subst 6546 6550 6555 7054 6565
subst 7045 0 1 7050 7055
mp 7045 7046 7056
mp 7028 7044 7057
= 25 18
imp 7059 89
all 7060
imp 7061 89
= 7035 112
imp 7063 89
all 7064
imp 7065 89
imp 121 7039
imp 7066 7067
= 1262 17
imp 7069 89
all 7070
imp 7071 89
= 1262 5
imp 7073 89
all 7074
imp 7075 89
imp 108 7076
imp 7072 7077
all 7078
spec 125 7042 1486
spec 7079 5 7080
spec 7068 8 7081
mp 1194 7082 1486
= 5 8
= 17 1
imp 7085 121
spec 110 5 1486
spec 7086 8 7087
= 17 25
+ 17 0
= 1 7090
+ 5 0
add0 5
law 7093
refl 7092
law 7095
subst 7091 7092 5 7094 7096
subst 7089 0 1 7050 7097
mp 7084 7088 7098
mp 7062 7083 7099
mp 7024 7058 7100
intro 7101
= 7 112
imp 7103 89
all 7104
imp 7105 89
imp 7106 182
imp 4133 7107
spec 1209 5 1486
spec 7108 1 7109
mp 227 7110 1486
mp 1198 7111 1486
mp 182 7102 7112
intro 7113
= 1190 112
imp 7115 89
all 7116
imp 7117 89
imp 7118 7106
spec 1200 5 1486
spec 7119 1 7120
mp 1194 7121 1486
mp 1198 7114 7122
intro 7123
intro 7124
gen 7125
gen 7126
mp 1220 7020 7127
intro 7128
imp 1202 89
= 64 0
spec 1205 1 1486
spec 1204 5 7132
= 6401 1
= 1 69
refl 59
law 7136
subst 7135 59 64 6432 7137
subst 7134 59 0 1486 7138
mp 7131 7133 7139
imp 2124 605
spec 180 0 1486
spec 7141 5 7142
= 1227 159
imp 7144 89
all 7145
imp 7146 89
imp 177 2124
imp 7147 7148
spec 2129 184 2130
spec 7149 5 7150
mp 1248 7151 6663
mp 1198 7152 1486
mp 1231 7143 7153
= 1 17
refl 5
law 7156
subst 7155 5 0 1486 7157
mp 603 7154 7158
intro 7159
mp 7130 7140 7160
intro 7161
intro 7162
gen 7163
gen 7164
mp 1210 7129 7165
intro 7166
spec 189 1 1486
mp 183 7168 1486
* 0 184
= 211 7170
* 112 184
= 7172 7170
= 112 0
imp 7173 7174
* 127 184
= 7176 212
= 127 5
imp 7177 7178
all 7179
spec 220 17 1486
spec 7180 0 7181
spec 7175 1 7182
mp 7171 7183 1486
intro 7184
* 112 6
= 7186 1
= 225 1
* 0 6
= 1 7189
spec 49 184 1486
refl 7170
law 7192
subst 7190 7170 0 7191 7193
subst 7188 0 7170 7194 1486
= 7186 1139
subst 7155 5 184 1486 7157
refl 211
law 7198
subst 7196 184 5 7197 7199
subst 7187 69 7170 7195 7200
mp 7171 7185 7201
mp 1436 1486 7202
intro 7203
gen 7204
mp 187 7169 7205
intro 7206
dne 7207
intro 7208
intro 7209
gen 7210
gen 7211
mp 1206 7167 7212
intro 7213
= 7 1189
imp 7215 89
all 7216
imp 7217 89
= 160 7030
imp 7219 89
all 7220
imp 7221 89
imp 7039 177
imp 7222 7223
= 304 17
imp 7225 89
all 7226
imp 7227 89
= 304 5
imp 7229 89
all 7230
imp 7231 89
imp 108 7232
imp 7228 7233
all 7234
spec 125 184 1486
spec 7235 7042 7236
spec 7224 5 7237
= 8 1188
imp 7239 89
all 7240
imp 7241 89
spec 166 1 1486
spec 165 1227 7243
= 6756 1227
spec 7240 51 1486
spec 15 1 1486
spec 14 51 7247
mp 7245 7246 7248
intro 7249
mp 7242 7244 7250
mp 7218 7238 7251
mp 1194 7252 1486
intro 7253
gen 7254
gen 7255
mp 1201 7214 7256
intro 7257
+ 1174 1760
+ 354 7259
+ 7260 0
+ 6329 1763
+ 279 7262
+ 7263 0
= 7264 1
* 127 0
+ 1176 7266
+ 0 7267
+ 7268 51
* 274 6328
+ 7270 1760
+ 0 7271
+ 7272 51
= 7273 1
* 1 222
* 1 7275
* 5 222
* 1 7277
* 5 7277
+ 7278 7279
+ 7278 7280
+ 7276 7281
+ 51 7282
+ 51 7270
= 1 7284
= 7284 1227
= 7270 1
* 222 6391
+ 6401 229
+ 6401 7289
+ 231 7290
* 274 7291
= 7292 1
* 222 232
* 222 6390
+ 7294 7295
* 274 231
* 274 7290
+ 7297 7298
= 7299 1
+ 7276 7295
* 5 274
* 5 7302
+ 7303 7298
+ 7303 1
= 7304 7305
= 7298 1
* 222 64
* 222 6389
+ 7308 7309
* 274 6401
* 274 7289
+ 7311 7312
= 7313 1
+ 7278 7309
* 5 5826
+ 7316 7312
+ 7316 1
= 7317 7318
= 7312 1
* 222 231
+ 7308 7321
* 274 229
+ 7311 7323
= 7324 1
+ 7278 7321
+ 7316 7323
= 7327 7318
= 7323 1
* 5 1136
* 17 1156
= 7331 70
spec 6244 5 6245
refl 7330
law 7334
subst 7332 1136 7277 7333 7335
* 7277 5
* 5826 1
* 17 1747
= 7338 7339
* 148 1
* 112 59
= 7341 7342
all 7343
spec 86 5 1486
spec 7344 222 7345
spec 7340 5 7346
* 1136 5
* 1156 17
= 7349 5789
refl 7348
law 7351
subst 7350 1136 7277 7333 7352
= 1 7349
* 1156 1
* 274 70
= 7355 7356
spec 2028 5 2029
spec 7357 5 7358
subst 7354 7348 7321 7359 7352
subst 7329 7348 7337 7353 7360
subst 7329 7337 7330 7347 7361
subst 7329 7330 7279 7336 7362
refl 7326
law 7364
subst 7328 7321 7279 7363 7365
+ 1 7323
= 7324 7367
= 7311 1
* 1 1136
* 5 1156
= 7371 59
refl 7370
law 7373
subst 7372 1136 7277 7333 7374
* 7275 5
* 7302 1
* 5 1747
= 7377 7378
spec 86 1 1486
spec 85 222 7380
spec 7379 5 7381
* 1143 5
* 274 5
* 7384 17
= 7385 5789
spec 6244 1 6245
refl 7383
law 7388
subst 7386 1143 7275 7387 7389
= 1 7385
* 7384 1
* 274 59
= 7392 7393
spec 2028 1 2029
spec 7394 5 7395
subst 7391 7383 7308 7396 7389
subst 7369 7383 7376 7390 7397
subst 7369 7376 7370 7382 7398
subst 7369 7370 7278 7375 7399
refl 7322
law 7401
subst 7368 7308 7278 7400 7402
subst 7325 7326 7280 7366 7403
* 274 6404
+ 7311 1747
= 7405 7406
* 286 8
+ 2024 1925
= 7408 7409
all 7410
spec 74 222 1486
spec 7411 64 7412
spec 7407 231 7413
subst 7320 7322 7280 7404 7414
refl 7315
law 7416
subst 7319 7309 7280 7415 7417
+ 1 7312
= 7313 7419
refl 7310
law 7421
subst 7420 7308 7278 7400 7422
subst 7314 7315 7281 7418 7423
spec 7407 6389 7413
subst 7307 7310 7281 7424 7425
refl 7301
law 7427
subst 7306 7295 7281 7426 7428
+ 1 7298
= 7299 7430
= 7297 1
* 1 1143
* 5 7384
= 7434 59
refl 7433
law 7436
subst 7435 1143 7275 7387 7437
* 7275 1
spec 7379 1 7381
* 1143 1
* 7384 5
= 7442 64
refl 7441
law 7444
subst 7443 1143 7275 7387 7445
= 1 7442
spec 7394 1 7395
subst 7447 7441 7294 7448 7445
subst 7432 7441 7439 7446 7449
subst 7432 7439 7433 7440 7450
subst 7432 7433 7276 7438 7451
refl 7296
law 7453
subst 7431 7294 7276 7452 7454
subst 7300 7301 7282 7429 7455
* 274 6576
+ 7297 1747
= 7457 7458
spec 7411 232 7412
spec 7459 6390 7460
subst 7293 7296 7282 7456 7461
= 7270 1747
refl 1176
law 7464
subst 7463 356 6391 6482 7465
subst 7287 7288 7282 7462 7466
refl 1177
law 7468
subst 7286 1176 7282 7467 7469
subst 7285 1177 7283 7470 7469
+ 7282 51
* 17 5826
+ 7316 7473
+ 7316 7474
+ 7303 7475
+ 7476 51
= 7477 1
+ 51 7281
+ 7276 7479
+ 7303 1227
+ 51 7305
= 7481 7482
* 17 286
* 17 7484
+ 7485 8
+ 7485 1
+ 5 7487
= 7486 7488
all 7489
spec 34 7276 1486
spec 7490 51 7491
spec 7483 7281 7492
+ 7281 51
+ 7276 7494
+ 7475 51
+ 7303 7496
= 7497 7305
= 7496 1
+ 51 7280
+ 7278 7500
+ 7316 1227
+ 51 7318
= 7502 7503
* 112 286
* 17 7505
+ 7506 8
+ 7506 1
+ 5 7508
= 7507 7509
all 7510
spec 34 7278 1486
spec 7511 51 7512
spec 7504 7280 7513
+ 7280 51
+ 7278 7515
+ 7474 51
+ 7316 7517
= 7518 7318
= 7517 1
+ 51 7279
+ 7278 7521
spec 7504 7279 7513
+ 7279 51
+ 7278 7524
+ 7473 51
+ 7316 7526
= 7527 7318
+ 7473 1
+ 1 7473
= 7529 7530
spec 15 7279 1486
spec 7531 51 7532
refl 7525
law 7534
subst 7528 7524 7521 7533 7535
+ 7474 1
+ 7316 7529
= 7537 7538
+ 7506 5
+ 7540 1
= 7541 7507
all 7542
spec 23 7278 1486
spec 7543 7279 7544
spec 7539 51 7545
subst 7520 7525 7522 7536 7546
subst 7520 7522 7500 7523 7547
refl 7516
law 7549
subst 7519 7515 7500 7548 7550
+ 7475 1
+ 7316 7537
= 7552 7553
spec 7543 7280 7544
spec 7554 51 7555
subst 7499 7516 7501 7551 7556
subst 7499 7501 7479 7514 7557
refl 7495
law 7559
subst 7498 7494 7479 7558 7560
+ 7476 1
+ 7303 7552
= 7562 7563
+ 7485 5
+ 7565 1
= 7566 7486
all 7567
spec 23 7276 1486
spec 7568 7281 7569
spec 7564 51 7570
subst 7478 7495 7480 7561 7571
subst 7478 7480 7283 7493 7572
= 7273 6756
= 7272 1
+ 0 7282
spec 3 7282 1486
= 7272 2
= 7271 1
+ 7282 0
add0 7282
law 7581
+ 7282 7266
+ 7476 1760
= 7584 7562
mul0 127
law 7586
refl 7583
law 7588
subst 7585 7266 0 7587 7589
+ 1 1760
= 7271 7591
refl 7267
law 7593
subst 7592 1176 7282 7467 7594
subst 7579 7583 7580 7590 7595
subst 7579 7580 7282 7582 7596
refl 7268
law 7598
subst 7578 7267 7282 7597 7599
subst 7575 7576 7282 7577 7600
refl 7269
law 7602
subst 7574 7268 7282 7601 7603
subst 7274 7472 7283 7573 7604
subst 7274 7283 1177 7471 7605
+ 7260 245
+ 7268 238
= 7607 7608
+ 229 231
* 274 7610
+ 6401 69
* 222 7612
+ 7611 7613
+ 5796 7614
+ 7263 7615
* 222 7610
* 274 7612
+ 7617 7618
+ 5786 7619
+ 7272 7620
= 7616 7621
+ 7620 1
+ 7615 51
= 7623 7624
+ 7263 1
= 7626 7273
imp 7625 7627
imp 7622 7628
+ 6340 1804
+ 346 7630
* 286 230
* 274 241
+ 7632 7633
+ 1374 7634
+ 7631 7635
* 286 354
+ 7637 1763
+ 0 7638
* 274 230
* 286 241
+ 7640 7641
+ 1371 7642
+ 7639 7643
= 7636 7644
+ 7643 1
+ 7635 5
= 7646 7647
+ 7631 1
+ 7639 5
= 7649 7650
imp 7648 7651
imp 7645 7652
all 7653
* 286 279
+ 7655 1743
+ 276 7656
+ 7657 17
* 352 279
+ 7659 1804
+ 0 7660
* 286 5786
* 352 5796
+ 7662 7663
+ 1317 7664
+ 7661 7665
= 7658 7666
+ 7665 1
= 7668 18
+ 7657 1
+ 7661 5
= 7670 7671
imp 7669 7672
imp 7667 7673
all 7674
all 7675
* 352 346
* 341 0
+ 7677 7678
+ 343 7679
+ 7680 17
* 341 346
+ 7682 1743
+ 0 7683
+ 7684 112
= 7681 7685
+ 7680 1
+ 7684 5
= 7687 7688
imp 1086 7689
imp 7686 7690
all 7691
all 7692
all 7693
* 341 276
* 305 0
+ 7695 7696
+ 869 7697
+ 7698 17
= 7699 278
+ 7698 1
= 7701 1088
imp 1086 7702
imp 7700 7703
all 7704
all 7705
all 7706
all 7707
spec 1096 7260 1486
spec 7708 7268 7709
spec 7694 238 7710
spec 7676 245 7711
spec 7654 51 7712
spec 7629 0 7713
+ 7259 244
+ 7267 237
= 7715 7716
+ 354 241
+ 0 230
= 7718 7719
+ 279 5796
+ 0 5786
= 7721 7722
+ 7262 1
+ 7271 7619
= 7724 7725
+ 5796 1
+ 7263 7727
= 7728 7621
imp 7726 7729
imp 7723 7730
+ 346 1374
+ 0 1371
= 7732 7733
+ 7630 1
+ 7638 5
= 7735 7736
+ 1374 1
+ 7631 7738
+ 1371 5
+ 7639 7740
= 7739 7741
imp 7737 7742
imp 7734 7743
all 7744
+ 276 1320
+ 0 1317
= 7746 7747
+ 7656 1
= 7749 18
+ 1320 1
+ 7657 7751
+ 0 17
+ 1317 5
+ 7753 7754
= 7752 7755
imp 7750 7756
imp 7748 7757
all 7758
all 7759
+ 343 1380
+ 0 1369
= 7761 7762
+ 343 112
+ 1380 1
+ 7764 7765
+ 1369 5
+ 7753 7767
= 7766 7768
imp 1086 7769
imp 7763 7770
all 7771
all 7772
all 7773
+ 869 127
+ 0 1314
= 7775 7776
+ 869 112
+ 7778 128
+ 1314 5
+ 7753 7780
= 7779 7781
imp 1086 7782
imp 7777 7783
all 7784
all 7785
all 7786
all 7787
+ 4096 127
+ 0 222
= 7789 7790
+ 4096 112
+ 7792 128
+ 7753 1103
= 7793 7794
imp 1086 7795
imp 7791 7796
all 7797
all 7798
all 7799
all 7800
all 7801
+ 866 127
= 7803 275
+ 866 112
+ 7805 128
= 7806 1104
imp 1086 7807
imp 7804 7808
all 7809
all 7810
all 7811
all 7812
all 7813
all 7814
spec 1114 354 1486
spec 7815 0 7816
spec 7802 230 7817
spec 7788 241 7818
spec 7774 7259 7819
spec 7760 7267 7820
spec 7745 237 7821
spec 7731 244 7822
+ 230 0
+ 241 354
= 7824 7825
+ 5786 1
+ 5796 279
= 7827 7828
+ 1 5786
= 7721 7830
imp 7829 7831
+ 1371 1
+ 1374 5
= 7833 7834
+ 5 1374
+ 1 1371
= 7836 7837
imp 7835 7838
all 7839
+ 1317 1
= 7841 18
+ 1 1317
= 1116 7843
imp 7842 7844
all 7845
all 7846
spec 1122 230 1486
spec 7847 241 7848
spec 7840 354 7849
spec 7832 0 7850
+ 1370 232
+ 7852 0
+ 6758 1137
* 128 128
+ 7854 7855
= 7853 7856
imp 2146 7857
spec 1128 112 1486
spec 7858 17 7859
mp 226 7860 1486
mp 7826 7851 7861
mp 7720 7823 7862
= 7716 7715
+ 7271 1
+ 7262 7614
= 7865 7866
= 7866 7865
imp 7867 7868
+ 7638 1
+ 7630 5
= 7870 7871
= 7871 7870
imp 7872 7873
all 7874
+ 7660 1
= 7876 18
= 18 7876
imp 7877 7878
all 7879
all 7880
spec 1134 7267 1486
spec 7881 7259 7882
spec 7875 244 7883
spec 7869 237 7884
+ 356 235
+ 0 233
= 7886 7887
+ 127 222
= 345 7889
+ 222 274
= 275 7891
+ 6328 1
+ 0 7610
= 7893 7894
+ 7617 1747
+ 7271 7896
+ 7611 1143
+ 7262 7898
= 7897 7899
imp 7895 7900
imp 7892 7901
+ 274 286
= 342 7903
+ 354 1
+ 0 5
= 7905 7906
+ 7384 1925
+ 7638 7908
+ 2024 1747
+ 7630 7910
= 7909 7911
imp 7907 7912
imp 7904 7913
all 7914
+ 286 352
= 868 7916
= 6261 18
+ 7659 1160
+ 2024 1736
+ 7919 7920
* 352 17
+ 7655 7922
* 352 5
+ 7924 1925
+ 7923 7925
= 7921 7926
imp 7918 7927
imp 7917 7928
all 7929
all 7930
+ 352 341
= 4095 7932
* 341 112
+ 7934 7922
* 341 1
+ 7924 7936
+ 7935 7937
* 352 112
* 341 17
+ 7939 7940
+ 1632 1736
+ 7941 7942
= 7938 7943
imp 1086 7944
imp 7933 7945
all 7946
all 7947
all 7948
+ 305 127
+ 341 305
= 7950 7951
* 305 112
+ 7953 7940
* 305 1
+ 1142 7955
+ 7954 7956
+ 7934 6093
+ 1645 1137
+ 7958 7959
= 7957 7960
imp 1086 7961
imp 7952 7962
all 7963
all 7964
all 7965
all 7966
+ 662 127
+ 305 222
= 7968 7969
* 662 112
+ 7971 6093
+ 7972 1144
* 662 17
+ 7953 7974
+ 7975 1138
= 7973 7976
imp 1086 7977
imp 7970 7978
all 7979
all 7980
all 7981
all 7982
all 7983
+ 787 127
= 7985 275
* 787 112
+ 7987 1156
+ 7988 1144
* 787 17
+ 1159 7990
+ 7991 1138
= 7989 7992
imp 1086 7993
imp 7986 7994
all 7995
all 7996
all 7997
all 7998
all 7999
all 8000
spec 1172 222 1486
spec 8001 127 8002
spec 7984 222 8003
spec 7967 127 8004
spec 7949 356 8005
spec 7931 0 8006
spec 7915 233 8007
spec 7902 235 8008
+ 274 1
+ 1 274
= 8010 8011
spec 15 222 1486
spec 8012 127 8013
mp 7890 8009 8014
+ 7610 1
+ 7612 6328
= 8016 8017
+ 6328 7612
+ 1 7610
= 8019 8020
imp 8018 8021
+ 230 1
+ 241 5
= 8023 8024
+ 5 241
+ 1 230
= 8026 8027
imp 8025 8028
all 8029
= 7827 18
= 1116 7830
imp 8031 8032
all 8033
all 8034
spec 1122 233 1486
spec 8035 235 8036
spec 8030 356 8037
spec 8022 0 8038
+ 5787 0
* 25 25
+ 5790 8041
= 8040 8042
imp 4133 8043
spec 1128 5 1486
spec 8044 1 8045
mp 227 8046 1486
mp 1126 8039 8047
mp 7888 8015 8048
mp 7864 7885 8049
mp 7717 7863 8050
mp 7609 7714 8051
mp 247 8052 1486
subst 7265 7269 1177 7606 8053
* 1 6758
* 5 127
* 1 8056
* 5 8056
+ 240 228
+ 240 8059
+ 229 8060
+ 8058 8061
+ 8057 8062
+ 8057 8063
+ 8055 8064
= 1 7264
+ 8065 0
add0 8065
law 8068
= 7264 1972
= 7263 1
+ 8057 8058
+ 8057 8072
+ 8055 8073
+ 8061 8074
+ 5795 1370
+ 5795 8076
+ 228 8077
* 17 222
* 5 8079
* 17 8079
+ 8080 8081
+ 8080 8082
+ 7279 8083
+ 8078 8084
= 8085 1
+ 8058 8060
+ 8057 8087
+ 8057 8088
+ 8055 8089
+ 229 8090
+ 8081 8077
+ 8080 8092
+ 8080 8093
+ 7279 8094
+ 228 8095
= 8096 1
+ 229 8089
+ 8055 8098
+ 228 8094
+ 7279 8100
+ 7279 1
= 8101 8102
= 8100 1
+ 229 8088
+ 8057 8105
+ 228 8093
+ 8080 8107
+ 8080 1
= 8108 8109
= 8107 1
+ 229 8087
+ 8057 8112
+ 228 8092
+ 8080 8114
= 8115 8109
+ 8081 1
+ 228 8117
+ 228 1
+ 8081 8119
= 8118 8120
+ 1370 8
+ 1370 1
+ 5 8123
= 8122 8124
all 8125
spec 34 229 1486
spec 8126 8058 8127
spec 8121 8060 8128
refl 8113
law 8130
subst 8116 8112 8062 8129 8131
+ 228 8109
+ 8080 8119
= 8133 8134
spec 8126 8057 8127
spec 8135 8087 8136
subst 8111 8113 8063 8132 8137
refl 8106
law 8139
subst 8110 8105 8063 8138 8140
spec 8135 8088 8136
subst 8104 8106 8064 8141 8142
refl 8099
law 8144
subst 8103 8098 8064 8143 8145
+ 228 8102
+ 7279 8119
= 8147 8148
spec 8126 8055 8127
spec 8149 8089 8150
subst 8097 8099 8065 8146 8151
+ 8060 8074
+ 229 8153
+ 8077 8084
+ 228 8155
= 8156 8119
= 8155 1
+ 8058 8059
+ 8057 8159
+ 8057 8160
+ 8055 8161
+ 240 8162
+ 8081 8076
+ 8080 8164
+ 8080 8165
+ 7279 8166
+ 5795 8167
= 8168 1
+ 240 8161
+ 8055 8170
+ 5795 8166
+ 7279 8172
= 8173 8102
= 8172 1
+ 240 8160
+ 8057 8176
+ 5795 8165
+ 8080 8178
= 8179 8109
= 8178 1
+ 240 8159
+ 8057 8182
+ 5795 8164
+ 8080 8184
= 8185 8109
+ 5795 8117
+ 5795 1
+ 8081 8188
= 8187 8189
+ 1373 8
+ 1373 1
+ 5 8192
= 8191 8193
all 8194
spec 34 240 1486
spec 8195 8058 8196
spec 8190 8059 8197
refl 8183
law 8199
subst 8186 8182 8087 8198 8200
+ 5795 8109
+ 8080 8188
= 8202 8203
spec 8195 8057 8196
spec 8204 8159 8205
subst 8181 8183 8088 8201 8206
refl 8177
law 8208
subst 8180 8176 8088 8207 8209
spec 8204 8160 8205
subst 8175 8177 8089 8210 8211
refl 8171
law 8213
subst 8174 8170 8089 8212 8214
+ 5795 8102
+ 7279 8188
= 8216 8217
spec 8195 8055 8196
spec 8218 8161 8219
subst 8169 8171 8090 8215 8220
+ 8059 8074
+ 240 8222
+ 8076 8084
+ 5795 8224
= 8225 8188
= 8224 1
+ 8058 228
+ 8057 8228
+ 8057 8229
+ 8055 8230
+ 240 8231
+ 8081 1370
+ 8080 8233
+ 8080 8234
+ 7279 8235
+ 5795 8236
= 8237 1
+ 240 8230
+ 8055 8239
+ 5795 8235
+ 7279 8241
= 8242 8102
= 8241 1
+ 240 8229
+ 8057 8245
+ 5795 8234
+ 8080 8247
= 8248 8109
= 8247 1
+ 240 8228
+ 8057 8251
+ 5795 8233
+ 8080 8253
= 8254 8109
spec 8190 228 8197
refl 8252
law 8257
subst 8255 8251 8159 8256 8258
spec 8204 8228 8205
subst 8250 8252 8160 8259 8260
refl 8246
law 8262
subst 8249 8245 8160 8261 8263
spec 8204 8229 8205
subst 8244 8246 8161 8264 8265
refl 8240
law 8267
subst 8243 8239 8161 8266 8268
spec 8218 8230 8219
subst 8238 8240 8162 8269 8270
+ 228 8074
+ 240 8272
+ 1370 8084
+ 5795 8274
= 8275 8188
= 8274 1
+ 228 8073
+ 8055 8278
+ 1370 8083
+ 7279 8280
= 8281 8102
= 8280 1
+ 228 8072
+ 8057 8284
+ 1370 8082
+ 8080 8286
= 8287 8109
= 8286 1
+ 228 8058
+ 8057 8290
+ 1370 8081
+ 8080 8292
= 8293 8109
+ 1 1370
= 8123 8295
spec 15 228 1486
spec 8296 8058 8297
refl 8291
law 8299
subst 8294 8290 8228 8298 8300
+ 1370 8109
+ 8080 8123
= 8302 8303
+ 1316 8
+ 1316 1
+ 5 8306
= 8305 8307
all 8308
spec 34 228 1486
spec 8309 8057 8310
spec 8304 8058 8311
subst 8289 8291 8229 8301 8312
refl 8285
law 8314
subst 8288 8284 8229 8313 8315
spec 8304 8072 8311
subst 8283 8285 8230 8316 8317
refl 8279
law 8319
subst 8282 8278 8230 8318 8320
+ 1370 8102
+ 7279 8123
= 8322 8323
spec 8309 8055 8310
spec 8324 8073 8325
subst 8277 8279 8231 8321 8326
refl 8273
law 8328
subst 8276 8272 8231 8327 8329
+ 8076 1
+ 5795 8123
= 8331 8332
+ 1373 5
+ 8334 1
= 8335 8191
all 8336
spec 23 240 1486
spec 8337 228 8338
spec 8333 8074 8339
subst 8227 8273 8232 8330 8340
subst 8227 8232 8162 8271 8341
refl 8223
law 8343
subst 8226 8222 8162 8342 8344
+ 8077 1
+ 5795 8331
= 8346 8347
spec 8337 8059 8338
spec 8348 8074 8349
subst 8158 8223 8163 8345 8350
subst 8158 8163 8090 8221 8351
refl 8154
law 8353
subst 8157 8153 8090 8352 8354
+ 8078 1
+ 228 8346
= 8356 8357
+ 1370 5
+ 8359 1
= 8360 8122
all 8361
spec 23 229 1486
spec 8362 8060 8363
spec 8358 8074 8364
subst 8086 8154 8091 8355 8365
subst 8086 8091 8065 8152 8366
+ 8061 7259
+ 8078 7262
= 8369 8356
= 7262 1
+ 8074 0
add0 8074
law 8373
+ 8074 1760
+ 8084 1763
+ 8084 1
= 8376 8377
refl 8375
law 8379
subst 8378 1760 0 1834 8380
= 7262 1838
= 6329 1
* 127 6391
* 222 7291
= 8385 1
* 127 232
* 127 6390
+ 8387 8388
* 222 7290
+ 7321 8390
= 8391 1
+ 8055 8388
+ 7279 8390
= 8394 8102
= 8390 1
* 127 64
* 127 6389
+ 8397 8398
* 222 6401
* 222 7289
+ 8400 8401
= 8402 1
+ 8057 8398
+ 8080 8401
= 8405 8109
= 8401 1
* 127 231
+ 8397 8408
* 222 229
+ 8400 8410
= 8411 1
+ 8057 8408
+ 8080 8410
= 8414 8109
= 8410 1
* 5 1142
* 222 17
* 17 8418
= 8419 70
= 1143 7275
spec 66 127 1486
spec 8421 5 8422
refl 8417
law 8424
subst 8420 1142 8056 8423 8425
* 8056 5
* 8079 1
* 17 1143
= 8428 8429
spec 7344 127 7345
spec 8430 5 8431
* 1142 5
* 8418 17
= 8434 5789
refl 8433
law 8436
subst 8435 1142 8056 8423 8437
= 1 8434
* 8418 1
* 222 70
= 8440 8441
all 7394
spec 86 127 1486
spec 8443 5 8444
spec 8442 5 8445
subst 8439 8433 8408 8446 8437
subst 8416 8433 8427 8438 8447
subst 8416 8427 8417 8432 8448
subst 8416 8417 8058 8426 8449
refl 8413
law 8451
subst 8415 8408 8058 8450 8452
+ 1 8410
= 8411 8454
= 8400 1
* 1 1142
* 5 8418
= 8458 59
refl 8457
law 8460
subst 8459 1142 8056 8423 8461
* 6758 5
* 7277 1
* 5 1143
= 8464 8465
spec 85 127 7380
spec 8466 5 8467
* 1137 5
* 1136 17
= 8470 5789
spec 8421 1 8422
refl 8469
law 8473
subst 8471 1137 6758 8472 8474
= 1 8470
* 1136 1
* 222 59
= 8477 8478
spec 8443 1 8444
spec 8479 5 8480
subst 8476 8469 8397 8481 8474
subst 8456 8469 8463 8475 8482
subst 8456 8463 8457 8468 8483
subst 8456 8457 8057 8462 8484
refl 8409
law 8486
subst 8455 8397 8057 8485 8487
subst 8412 8413 8072 8453 8488
* 222 6404
+ 8400 1143
= 8490 8491
* 274 8
+ 7384 1747
= 8493 8494
all 8495
spec 74 127 1486
spec 8496 64 8497
spec 8492 231 8498
subst 8407 8409 8072 8489 8499
refl 8404
law 8501
subst 8406 8398 8072 8500 8502
+ 1 8401
= 8402 8504
refl 8399
law 8506
subst 8505 8397 8057 8485 8507
subst 8403 8404 8073 8503 8508
spec 8492 6389 8498
subst 8396 8399 8073 8509 8510
refl 8393
law 8512
subst 8395 8388 8073 8511 8513
+ 1 8390
= 8391 8515
= 7321 1
* 1 1137
= 7330 59
refl 8518
law 8520
subst 8519 1137 6758 8472 8521
* 6758 1
spec 8466 1 8467
* 1137 1
= 7348 64
refl 8525
law 8527
subst 8526 1137 6758 8472 8528
= 1 7348
spec 8479 1 8480
subst 8530 8525 8387 8531 8528
subst 8517 8525 8523 8529 8532
subst 8517 8523 8518 8524 8533
subst 8517 8518 8055 8522 8534
refl 8389
law 8536
subst 8516 8387 8055 8535 8537
subst 8392 8393 8074 8514 8538
* 222 6576
+ 7321 1143
= 8540 8541
spec 8496 232 8497
spec 8542 6390 8543
subst 8386 8389 8074 8539 8544
= 6329 1143
refl 1174
law 8547
subst 8546 356 6391 6482 8548
subst 8383 8384 8074 8545 8549
refl 7259
law 8551
subst 8382 1174 8074 8550 8552
subst 8371 8375 8372 8381 8553
subst 8371 8372 8074 8374 8554
refl 8368
law 8556
subst 8370 7259 8074 8555 8557
+ 1 7262
= 7263 8559
+ 17 112
* 8561 8561
+ 112 127
* 8563 8563
= 8564 1
+ 229 240
+ 8566 8059
+ 228 5795
+ 8568 1
+ 228 8188
= 8569 8570
spec 8362 240 8363
spec 8571 8059 8572
* 17 8561
* 112 8561
+ 8574 8575
* 112 8563
* 127 8563
+ 8577 8578
= 8579 1
+ 8566 8575
+ 8568 8578
= 8582 8569
= 8578 1
+ 225 228
+ 4126 1370
= 8586 8295
spec 6759 17 6760
refl 8585
law 8589
subst 8587 225 240 8588 8590
* 127 113
+ 4126 1137
= 8592 8593
* 222 8
+ 1136 1143
= 8595 8596
all 8597
spec 74 112 1486
spec 8598 17 8599
spec 8594 112 8600
subst 8584 8585 8059 8591 8601
refl 8581
law 8603
subst 8583 8575 8059 8602 8604
+ 1 8578
= 8579 8606
* 112 113
+ 228 1139
= 8608 8609
* 127 8
+ 1142 1137
= 8611 8612
all 8613
spec 74 17 1486
spec 8614 17 8615
spec 8610 112 8616
refl 8576
law 8618
subst 8607 8574 8566 8617 8619
subst 8580 8581 8567 8605 8620
* 8563 1
+ 1139 1137
= 8622 8623
* 1088 1
+ 1137 59
= 8625 8626
all 8627
spec 80 17 1486
spec 8628 112 8629
spec 8624 8561 8630
subst 8565 8576 8567 8621 8631
subst 8565 8567 8061 8573 8632
* 8561 353
* 8563 278
= 8635 8622
spec 6932 17 6933
refl 8634
law 8638
subst 8636 353 8561 8637 8639
* 1 278
= 279 8641
subst 8642 353 8561 8637 6325
subst 6320 8634 8562 8640 8643
subst 6320 8562 8061 8633 8644
refl 7260
law 8646
subst 8560 354 8061 8645 8647
subst 8071 8368 8075 8558 8648
subst 8071 8075 8065 8367 8649
refl 7261
law 8651
subst 8070 7260 8065 8650 8652
subst 7265 8067 8065 8069 8653
subst 8066 7261 8065 8654 8652
+ 8061 1174
+ 8078 6329
= 8657 8356
refl 8656
law 8659
subst 8658 1174 8074 8550 8660
+ 1 6329
= 6330 8662
subst 8663 354 8061 8645 6358
subst 6362 8656 8075 8661 8664
subst 6362 8075 8065 8367 8665
subst 6362 8065 7261 8655 8666
subst 6362 7261 1177 8054 8667
intro 8668
intro 8669
intro 8670
gen 8671
gen 8672
gen 8673
gen 8674
gen 8675
gen 8676
mp 1187 7258 8677
intro 8678
+ 6677 146
+ 8680 1144
+ 4126 8418
+ 8682 1138
= 8681 8683
+ 1157 8682
+ 1161 8680
= 8685 8686
* 352 127
+ 8688 1155
+ 223 1159
+ 8689 8690
* 286 127
+ 8692 7939
+ 6696 6677
+ 8693 8694
= 8691 8695
+ 8694 1
+ 1156 1136
+ 8690 8698
= 8697 8699
+ 8689 1
+ 8693 8698
= 8701 8702
imp 8700 8703
imp 8696 8704
* 341 222
+ 8706 8688
+ 1310 8692
+ 8707 8708
* 352 222
* 341 127
+ 8710 8711
+ 6866 6696
+ 8712 8713
= 8709 8714
+ 8713 1
+ 8708 5
= 8716 8717
+ 8707 1
+ 8712 5
= 8719 8720
imp 8718 8721
imp 8715 8722
all 8723
* 305 274
+ 8725 8706
+ 8726 17
* 341 274
* 305 222
+ 8728 8729
* 352 274
+ 8731 6866
+ 8730 8732
= 8727 8733
+ 8732 1
= 8735 18
+ 8726 1
+ 8730 5
= 8737 8738
imp 8736 8739
imp 8734 8740
all 8741
all 8742
* 662 286
+ 8744 8725
+ 8745 17
* 305 286
* 662 274
+ 8747 8748
+ 8749 112
= 8746 8750
+ 8745 1
+ 8749 5
= 8752 8753
imp 1086 8754
imp 8751 8755
all 8756
all 8757
all 8758
* 787 352
+ 8760 8744
+ 8761 17
= 8762 278
+ 8761 1
= 8764 1088
imp 1086 8765
imp 8763 8766
all 8767
all 8768
all 8769
all 8770
spec 1096 1157 1486
spec 8771 1161 8772
spec 8759 8680 8773
spec 8743 8682 8774
spec 8724 1138 8775
spec 8705 1144 8776
+ 352 222
= 8778 342
+ 8688 1925
+ 223 1747
+ 8780 8781
+ 8692 1736
+ 6696 1143
+ 8783 8784
= 8782 8785
imp 8779 8786
+ 341 274
= 8788 868
+ 7942 7908
+ 7937 7910
= 8790 8791
imp 8789 8792
all 8793
+ 305 17
= 8795 4095
+ 1645 7936
+ 69 1736
+ 8797 8798
+ 1632 7955
+ 7924 70
+ 8800 8801
= 8799 8802
imp 8796 8803
all 8804
all 8805
+ 662 17
+ 305 112
= 8807 8808
* 662 5
+ 8810 7955
+ 8811 1140
+ 1645 2190
+ 8813 1145
= 8812 8814
imp 8809 8815
all 8816
all 8817
all 8818
+ 787 17
= 8820 278
* 787 5
+ 8822 1137
+ 8823 1140
* 787 1
+ 1142 8825
+ 8826 1145
= 8824 8827
imp 8821 8828
all 8829
all 8830
all 8831
all 8832
spec 1153 286 1486
spec 8833 274 8834
spec 8819 222 8835
spec 8806 127 8836
spec 8794 112 8837
spec 8787 17 8838
mp 1099 8839 1486
mp 8687 8777 8840
* 112 222
+ 8842 6750
+ 8843 1144
+ 8079 5795
+ 8845 1138
= 8844 8846
+ 8680 8845
+ 8682 8843
= 8848 8849
* 112 274
+ 8851 1373
+ 8694 8852
* 127 274
+ 8854 8842
+ 8690 8855
= 8853 8856
+ 8855 1
+ 8852 8698
= 8858 8859
imp 8860 8700
imp 8857 8861
* 127 286
+ 8863 1319
+ 8713 8864
* 222 286
+ 8866 8854
+ 8708 8867
= 8865 8868
+ 8867 1
+ 8864 5
= 8870 8871
imp 8872 8718
imp 8869 8873
all 8874
+ 8732 17
+ 785 8710
* 274 352
+ 8878 8866
+ 8877 8879
= 8876 8880
+ 8879 1
= 8882 18
+ 8877 5
= 8735 8884
imp 8883 8885
imp 8881 8886
all 8887
all 8888
* 341 286
+ 8890 8731
+ 8891 17
+ 1308 8728
+ 8893 112
= 8892 8894
+ 8891 1
+ 8893 5
= 8896 8897
imp 1086 8898
imp 8895 8899
all 8900
all 8901
all 8902
* 305 352
+ 8904 8890
+ 8905 17
= 8906 278
+ 8905 1
= 8908 1088
imp 1086 8909
imp 8907 8910
all 8911
all 8912
all 8913
all 8914
spec 1096 8680 1486
spec 8915 8682 8916
spec 8903 8843 8917
spec 8889 8845 8918
spec 8875 1138 8919
spec 8862 1144 8920
= 8853 1
+ 5795 8842
+ 8079 8923
+ 6750 8924
= 1 8856
= 8856 1
+ 6750 8842
+ 8845 8928
+ 8842 8854
+ 8852 8930
= 8931 1
+ 6750 8923
+ 8079 8933
+ 8842 1
+ 8851 8935
+ 8851 1
+ 8842 8937
= 8936 8938
+ 8863 8
+ 8863 1
+ 5 8941
= 8940 8942
all 8943
spec 34 8079 1486
spec 8944 6750 8945
spec 8939 8923 8946
+ 5795 8928
+ 8079 8948
+ 1373 8930
+ 8851 8950
= 8951 8937
+ 1373 8935
+ 8842 8192
= 8953 8954
+ 1319 8
+ 1319 1
+ 5 8957
= 8956 8958
all 8959
spec 34 5795 1486
spec 8960 6750 8961
spec 8955 8842 8962
refl 8949
law 8964
subst 8952 8948 8933 8963 8965
+ 8852 1
+ 8851 8192
= 8967 8968
+ 8863 5
+ 8970 1
= 8971 8940
all 8972
spec 23 8079 1486
spec 8973 5795 8974
spec 8969 8928 8975
subst 8932 8949 8934 8966 8976
subst 8932 8934 8925 8947 8977
+ 8845 8843
+ 8852 8855
= 8980 8967
+ 8854 1
+ 1 8854
= 8982 8983
spec 15 8842 1486
spec 8984 6750 8985
refl 8979
law 8987
subst 8981 8843 8928 8986 8988
+ 1 8855
= 8856 8990
= 8690 1
+ 5795 8079
+ 1 1373
= 8192 8994
spec 15 5795 1486
spec 8995 8079 8996
+ 5795 8418
+ 1373 1159
= 8999 8192
spec 6244 17 6245
refl 8998
law 9002
subst 9000 8418 8079 9001 9003
+ 1 1159
= 8690 9005
spec 8421 112 8422
refl 8682
law 9008
subst 9006 4126 5795 9007 9009
subst 8992 8998 8993 9004 9010
subst 8992 8993 8845 8997 9011
refl 8849
law 9013
subst 8991 8682 8845 9012 9014
subst 8927 8979 8929 8989 9015
subst 8927 8929 8925 8978 9016
subst 8926 8849 8925 9017 9014
+ 8928 8845
+ 8930 8852
= 9020 1
+ 8842 8845
+ 6750 9022
+ 8854 8852
+ 8842 9024
= 9025 8935
= 9024 1
+ 8842 5795
+ 8079 9028
+ 8854 1373
+ 8851 9030
= 9031 8937
spec 8984 5795 8985
refl 9029
law 9034
subst 9032 9028 8923 9033 9035
+ 8854 8937
+ 8851 8982
= 9037 9038
+ 8866 8
+ 8866 1
+ 5 9041
= 9040 9042
all 9043
spec 34 8842 1486
spec 9044 8079 9045
spec 9039 5795 9046
subst 9027 9029 8924 9036 9047
refl 9023
law 9049
subst 9026 9022 8924 9048 9050
+ 8930 1
+ 8842 8982
= 9052 9053
+ 8854 5
+ 9055 1
+ 8854 8
= 9056 9057
all 9058
spec 23 6750 1486
spec 9059 8842 9060
spec 9054 8845 9061
subst 9021 9023 8925 9051 9062
+ 1 8852
= 8853 9064
= 8694 1
+ 8842 146
+ 8854 6677
= 9068 8982
spec 8421 17 8422
refl 9067
law 9071
subst 9069 146 6750 9070 9072
+ 1 6677
= 8694 9074
spec 6244 112 6245
refl 8680
law 9077
subst 9075 6677 8842 9076 9078
subst 9066 9067 8843 9073 9079
subst 9066 8843 8928 8986 9080
refl 8848
law 9082
subst 9065 8680 8928 9081 9083
subst 8922 9019 8925 9063 9084
subst 8922 8925 8849 9018 9085
mp 8850 8921 9086
+ 7277 6758
+ 9088 1144
+ 7275 8056
+ 9090 1138
= 9089 9091
+ 8843 9090
+ 8845 9088
= 9093 9094
+ 7302 8079
+ 8855 9096
+ 5826 7277
+ 8852 9098
= 9097 9099
+ 9098 1
+ 9096 8698
= 9101 9102
imp 9103 8860
imp 9100 9104
+ 7484 8851
+ 8867 9106
+ 7505 5826
+ 8864 9108
= 9107 9109
+ 9108 1
+ 9106 5
= 9111 9112
imp 9113 8872
imp 9110 9114
all 9115
+ 8879 17
* 222 352
+ 9118 1379
* 127 352
+ 9120 7505
+ 9119 9121
= 9117 9122
+ 9121 1
= 9124 18
+ 9119 5
= 8882 9126
imp 9125 9127
imp 9123 9128
all 9129
all 9130
+ 931 8878
+ 9132 17
+ 923 1325
+ 9134 112
= 9133 9135
+ 9132 1
+ 9134 5
= 9137 9138
imp 1086 9139
imp 9136 9140
all 9141
all 9142
all 9143
+ 4140 931
+ 9145 17
= 9146 278
+ 9145 1
= 9148 1088
imp 1086 9149
imp 9147 9150
all 9151
all 9152
all 9153
all 9154
spec 1096 8843 1486
spec 9155 8845 9156
spec 9144 9088 9157
spec 9131 9090 9158
spec 9116 1138 9159
spec 9105 1144 9160
= 1088 353
+ 8854 1139
+ 7302 70
+ 9163 9164
+ 8851 1137
+ 5826 59
+ 9166 9167
= 9165 9168
imp 9162 9169
= 1102 345
+ 7384 1143
+ 69 1137
+ 9172 9173
+ 1136 1747
+ 1142 70
+ 9175 9176
= 9174 9177
imp 9171 9178
all 9179
all 9180
+ 286 17
+ 274 112
= 9182 9183
+ 7910 1140
+ 7908 1145
= 9185 9186
imp 9184 9187
all 9188
all 9189
all 9190
+ 352 17
= 9192 278
+ 7924 1137
+ 9194 1140
+ 1142 1736
+ 9196 1145
= 9195 9197
imp 9193 9198
all 9199
all 9200
all 9201
all 9202
spec 1153 112 1486
spec 9203 17 9204
spec 9191 5 9205
spec 9181 1 9206
spec 1149 222 9207
spec 9170 127 9208
mp 1086 9209 1486
mp 9095 9161 9210
+ 8418 7384
+ 9098 9212
= 9213 1
+ 8056 7277
+ 7275 9215
+ 6758 9216
= 1 9102
= 9102 1
+ 6758 7277
+ 9090 9220
+ 7277 5826
+ 9096 9222
= 9223 1
+ 6758 9215
+ 7275 9225
+ 7277 1
+ 7302 9227
+ 7302 1
+ 7277 9229
= 9228 9230
+ 7484 8
+ 7484 1
+ 5 9233
= 9232 9234
all 9235
spec 34 7275 1486
spec 9236 6758 9237
spec 9231 9215 9238
+ 8056 9220
+ 7275 9240
+ 8079 9222
+ 7302 9242
= 9243 9229
+ 8079 9227
+ 8079 1
+ 7277 9246
= 9245 9247
+ 8851 8
+ 5 8937
= 9249 9250
all 9251
spec 34 8056 1486
spec 9252 6758 9253
spec 9248 7277 9254
refl 9241
law 9256
subst 9244 9240 9225 9255 9257
+ 9096 1
+ 7302 9246
= 9259 9260
+ 7484 5
+ 9262 1
= 9263 9232
all 9264
spec 23 7275 1486
spec 9265 8056 9266
spec 9261 9220 9267
subst 9224 9241 9226 9258 9268
subst 9224 9226 9217 9239 9269
= 9102 9259
= 8698 1
+ 5826 1
+ 1 5826
= 9273 9274
spec 15 7277 1486
spec 9275 6758 9276
+ 7277 1137
+ 5826 1136
= 9279 9273
refl 9278
law 9281
subst 9280 1137 6758 8472 9282
+ 1 1136
= 8698 9284
refl 1138
law 9286
subst 9285 1136 7277 7333 9287
subst 9272 9278 9088 9283 9288
subst 9272 9088 9220 9277 9289
refl 9091
law 9291
subst 9271 1138 9220 9290 9292
subst 9219 9221 9217 9270 9293
subst 9218 9091 9217 9294 9292
+ 9220 9090
+ 9222 9096
= 9297 1
+ 7277 9090
+ 6758 9299
+ 5826 9096
+ 7277 9301
= 9302 9227
= 9301 1
+ 7277 8056
+ 7275 9305
+ 5826 8079
+ 7302 9307
= 9308 9229
spec 9275 8056 9276
refl 9306
law 9311
subst 9309 9305 9215 9310 9312
+ 5826 9229
+ 7302 9273
= 9314 9315
+ 7505 8
+ 7505 1
+ 5 9318
= 9317 9319
all 9320
spec 34 7277 1486
spec 9321 7275 9322
spec 9316 8056 9323
subst 9304 9306 9216 9313 9324
refl 9300
law 9326
subst 9303 9299 9216 9325 9327
+ 9222 1
+ 7277 9273
= 9329 9330
+ 5826 5
+ 9332 1
+ 5826 8
= 9333 9334
all 9335
spec 23 6758 1486
spec 9336 7277 9337
spec 9331 9090 9338
subst 9298 9300 9217 9328 9339
+ 9220 1144
+ 9222 9212
= 9342 9329
= 9212 1
+ 8056 7275
+ 1 8079
= 9246 9346
spec 15 8056 1486
spec 9347 7275 9348
+ 8056 1143
+ 8079 7384
= 9351 9246
refl 9350
law 9353
subst 9352 1143 7275 7387 9354
+ 1 7384
= 9212 9356
refl 1144
law 9358
subst 9357 1142 8056 8423 9359
subst 9344 9350 9345 9355 9360
subst 9344 9345 9090 9349 9361
refl 9341
law 9363
subst 9343 1144 9090 9362 9364
+ 1 9212
= 9213 9366
refl 9089
law 9368
subst 9367 9088 9220 9277 9369
subst 9214 9341 9296 9365 9370
subst 9214 9296 9217 9340 9371
subst 9214 9217 9091 9295 9372
mp 9092 9211 9373
mp 8847 9087 9374
mp 8684 8841 9375
intro 9376
intro 9377
gen 9378
gen 9379
gen 9380
gen 9381
gen 9382
gen 9383
gen 9384
gen 9385
mp 1173 8679 9386
intro 9387
+ 225 1142
+ 8698 9389
= 9390 1
* 1084 5
* 278 1
+ 9392 9393
* 9183 17
* 345 5
+ 9395 9396
= 9397 1
* 278 5
+ 9399 9393
* 345 17
+ 9401 9396
= 9402 1
* 1084 1
+ 9399 9404
* 9183 5
+ 9401 9406
= 9407 1
+ 6745 8056
+ 7275 9409
+ 5789 9410
+ 146 148
+ 9212 9412
= 1 9413
= 9413 1
+ 5789 6745
+ 9090 9416
+ 6745 6750
+ 9096 9418
= 9419 1
+ 5789 9409
+ 7275 9421
+ 6745 1
+ 7302 9423
+ 6745 9229
= 9424 9425
spec 9236 5789 9237
spec 9426 9409 9427
+ 8056 9416
+ 7275 9429
+ 8079 9418
+ 7302 9431
= 9432 9229
= 9431 1
+ 8056 6745
+ 5789 9435
+ 8079 6750
+ 6745 9437
= 9438 9423
spec 9347 6745 9348
refl 9436
law 9441
subst 9439 9435 9409 9440 9442
+ 8079 9423
+ 6745 9246
= 9444 9445
spec 9252 5789 9253
spec 9446 6745 9447
subst 9434 9436 9421 9443 9448
refl 9430
law 9450
subst 9433 9429 9421 9449 9451
spec 9261 9416 9267
subst 9420 9430 9422 9452 9453
subst 9420 9422 9411 9428 9454
+ 9090 1145
+ 9096 9412
= 9457 9259
= 9412 1
+ 6745 5789
spec 6753 5789 6754
+ 6745 70
+ 6750 148
= 9463 6751
* 1 112
= 1139 9465
spec 66 17 1486
spec 9466 1 9467
refl 9462
law 9469
subst 9464 70 5789 9468 9470
+ 1 148
= 9412 9472
refl 1145
law 9474
subst 9473 148 6745 6761 9475
subst 9459 9462 9460 9471 9476
subst 9459 9460 9416 9461 9477
refl 9456
law 9479
subst 9458 1145 9416 9478 9480
+ 1 9412
= 9413 9482
refl 1146
law 9484
subst 9483 1144 9090 9362 9485
subst 9415 9456 9417 9481 9486
subst 9415 9417 9411 9455 9487
subst 9414 1146 9411 9488 9485
+ 5789 7275
+ 9409 9490
+ 6750 8079
+ 6745 7302
+ 9492 9493
= 9494 1
+ 5789 9090
+ 6745 9496
+ 6745 9096
+ 6750 9498
= 9499 1
+ 6745 9090
+ 5789 9501
+ 6750 9096
+ 6745 9503
= 9504 9423
+ 6750 9229
+ 7302 6751
= 9506 9507
+ 8842 8
+ 5 8935
= 9509 9510
all 9511
spec 34 6745 1486
spec 9512 7275 9513
spec 9508 8056 9514
refl 9502
law 9516
subst 9505 9501 9410 9515 9517
+ 6750 9423
+ 6745 6751
= 9519 9520
spec 9512 5789 9513
spec 9521 9090 9522
subst 9500 9502 9411 9518 9523
+ 8056 9490
+ 6745 9525
+ 8079 9493
+ 6750 9527
= 9528 6751
= 9527 1
+ 5789 9345
+ 8079 7302
+ 6745 9532
= 9533 9423
refl 9531
law 9535
subst 9534 9345 9090 9349 9536
spec 9446 7275 9447
subst 9530 9531 9496 9537 9538
refl 9526
law 9540
subst 9529 9525 9496 9539 9541
+ 9492 1
+ 6750 9246
= 9543 9544
+ 8842 5
+ 9546 1
= 9547 9509
all 9548
spec 23 6745 1486
spec 9549 8056 9550
spec 9545 9490 9551
subst 9495 9526 9497 9542 9552
subst 9495 9497 9411 9524 9553
+ 9409 9404
+ 9492 9406
= 9556 9543
= 9406 1
+ 17 222
* 9559 1
+ 112 274
* 9561 5
= 9562 1
+ 70 1143
+ 148 7384
= 9565 1
+ 5789 1143
+ 6745 7384
= 9568 9423
refl 9567
law 9570
subst 9569 1143 7275 7387 9571
= 9565 9356
refl 9564
law 9574
subst 9573 70 5789 9468 9575
subst 9566 9567 9490 9572 9576
* 9561 1
+ 1139 1747
= 9578 9579
spec 8628 222 8629
spec 9580 1 9581
subst 9563 9564 9490 9577 9582
= 9406 64
spec 8012 17 8013
refl 9404
law 9586
subst 9584 1084 9559 9585 9587
subst 9558 9560 9490 9583 9588
refl 9555
law 9590
subst 9557 9404 9490 9589 9591
+ 1 9406
= 9407 9593
= 9401 1
* 8563 5
* 7889 17
= 9597 1
+ 148 1142
+ 146 8418
= 9600 1
+ 6745 1142
+ 6750 8418
= 9603 6751
refl 9602
law 9605
subst 9604 1142 8056 8423 9606
+ 1 8418
= 9600 9608
refl 9599
law 9610
subst 9609 148 6745 6761 9611
subst 9601 9602 9409 9607 9612
* 7889 1
+ 1137 1143
= 9614 9615
* 1103 1
+ 1143 59
= 9617 9618
all 9619
spec 80 112 1486
spec 9620 127 9621
spec 9616 5 9622
subst 9598 9599 9409 9613 9623
= 9401 5789
+ 1 222
= 1087 9626
spec 15 127 1486
spec 9627 112 9628
refl 9399
law 9630
subst 9625 278 8563 9629 9631
subst 9595 9596 9409 9624 9632
refl 9405
law 9634
subst 9594 9399 9409 9633 9635
subst 9408 9555 9491 9592 9636
subst 9408 9491 9411 9554 9637
subst 9408 9411 1146 9489 9638
+ 9401 64
= 9402 9640
= 1 9183
refl 1084
law 9643
subst 9642 1084 278 1486 9644
refl 9400
law 9646
subst 9641 278 1084 9645 9647
subst 9403 9405 1146 9639 9648
+ 5789 9396
= 9397 9650
refl 9394
law 9652
subst 9651 1084 278 1486 9653
subst 9398 9400 1146 9649 9654
+ 6401 7277
+ 6758 9656
+ 9465 9657
= 1 9397
+ 9465 6758
+ 9656 9660
+ 240 5826
+ 9662 9215
= 9663 1
+ 9465 9220
+ 6401 9665
+ 8056 9222
+ 240 9667
= 9668 1
+ 6401 9220
+ 9465 9670
+ 240 9222
+ 8056 9672
+ 8056 1
= 9673 9674
+ 240 9227
+ 240 1
+ 7277 9677
= 9676 9678
+ 5795 8
+ 5 8188
= 9680 9681
all 9682
spec 34 6401 1486
spec 9683 6758 9684
spec 9679 7277 9685
refl 9671
law 9687
subst 9675 9670 9657 9686 9688
+ 240 9674
+ 8056 9677
= 9690 9691
spec 9683 9465 9684
spec 9692 9220 9693
subst 9669 9671 9658 9689 9694
+ 7277 9660
+ 6401 9696
+ 5826 9215
+ 240 9698
= 9699 9677
= 9698 1
+ 9465 9088
+ 8056 9098
= 9703 9674
refl 9702
law 9705
subst 9704 9088 9220 9277 9706
+ 5826 9674
+ 8056 9273
= 9708 9709
spec 9321 9465 9322
spec 9710 6758 9711
subst 9701 9702 9665 9707 9712
refl 9697
law 9714
subst 9700 9696 9665 9713 9715
+ 9662 1
+ 240 9273
= 9717 9718
+ 5795 5
+ 9720 1
= 9721 9680
all 9722
spec 23 6401 1486
spec 9723 7277 9724
spec 9719 9660 9725
subst 9664 9697 9666 9716 9726
subst 9664 9666 9658 9695 9727
+ 9656 9393
+ 9662 9396
= 9730 9717
= 9396 1
* 7889 5
= 9733 1
+ 1142 1136
= 9735 1
+ 9465 1137
+ 8056 1136
= 9738 9674
refl 9737
law 9740
subst 9739 1137 6758 8472 9741
= 9735 9284
spec 6759 1 6760
refl 8623
law 9745
subst 9743 1139 9465 9744 9746
subst 9736 9737 9660 9742 9747
spec 9616 1 9622
subst 9734 8623 9660 9748 9749
= 9396 64
refl 9393
law 9752
subst 9751 278 8563 9629 9753
subst 9732 8622 9660 9750 9754
refl 9729
law 9756
subst 9731 9393 9660 9755 9757
+ 1 9396
= 9397 9759
= 9395 1
* 9559 5
* 9561 17
= 9763 1
+ 69 1136
+ 225 1156
= 9766 1
+ 6401 1136
+ 240 1156
= 9769 9677
refl 9768
law 9771
subst 9770 1136 7277 7333 9772
+ 1 1156
= 9766 9774
spec 9466 5 9467
refl 9765
law 9777
subst 9775 69 6401 9776 9778
subst 9767 9768 9656 9773 9779
spec 9580 5 9581
subst 9764 9765 9656 9780 9781
= 9395 5789
refl 9392
law 9784
subst 9783 1084 9559 9585 9785
subst 9761 9762 9656 9782 9786
subst 9760 9392 9656 9787 9653
subst 9398 9729 9661 9758 9788
subst 9398 9661 9658 9728 9789
subst 9659 9394 9658 9790 9653
+ 9465 6401
+ 9220 9792
+ 8056 240
+ 9222 9794
= 9795 1
+ 9465 9656
+ 6758 9797
+ 7277 9674
+ 8056 9227
= 9799 9800
+ 5 9273
= 9334 9802
all 9803
spec 34 6758 1486
spec 9804 9465 9805
spec 9801 9656 9806
+ 7277 9792
+ 6758 9808
+ 5826 9794
+ 7277 9810
= 9811 9227
= 9810 1
+ 7277 6401
+ 9465 9814
+ 5826 240
+ 8056 9816
= 9817 9674
spec 9275 6401 9276
refl 9815
law 9820
subst 9818 9814 9656 9819 9821
spec 9710 6401 9711
subst 9813 9815 9797 9822 9823
refl 9809
law 9825
subst 9812 9808 9797 9824 9826
spec 9331 9792 9338
subst 9796 9809 9798 9827 9828
subst 9796 9798 9658 9807 9829
+ 9220 1140
+ 9222 9389
= 9832 9329
= 9389 1
+ 6401 9465
+ 1 240
= 9677 9836
spec 15 6401 1486
spec 9837 9465 9838
+ 6401 1139
+ 240 1142
= 9841 9677
refl 9840
law 9843
subst 9842 1139 9465 9744 9844
+ 1 1142
= 9389 9846
refl 1140
law 9848
subst 9847 69 6401 9776 9849
subst 9834 9840 9835 9845 9850
subst 9834 9835 9792 9839 9851
refl 9831
law 9853
subst 9833 1140 9792 9852 9854
+ 1 9389
= 9390 9856
refl 1141
law 9858
subst 9857 1138 9220 9290 9859
subst 9391 9831 9793 9855 9860
subst 9391 9793 9658 9830 9861
subst 9391 9658 9394 9791 9862
subst 9391 9394 1146 9655 9863
intro 9864
gen 9865
gen 9866
gen 9867
gen 9868
gen 9869
gen 9870
mp 1154 9388 9871
intro 9872
= 353 1
refl 113
law 9875
= 1 1088
subst 9877 113 18 1486 9876
subst 9874 113 113 9876 9878
refl 18
law 9880
subst 9874 18 113 9879 9881
intro 9882
gen 9883
gen 9884
gen 9885
gen 9886
mp 1135 9873 9887
intro 9888
+ 7610 0
= 9890 1
= 7610 1
s 1211
s 9893
* 9894 59
+ 233 9895
* 9894 69
+ 7610 9897
= 9898 1
+ 64 6390
+ 64 9900
+ 232 9901
= 1 8017
= 8017 1
+ 64 64
+ 9905 6391
+ 6401 6401
+ 9907 7291
= 9908 1
+ 232 9900
+ 64 9910
+ 6401 6576
= 9912 6405
+ 240 8
+ 5 9677
= 9914 9915
all 9916
spec 34 64 1486
spec 9917 232 9918
spec 9913 9900 9919
+ 64 6391
+ 64 9921
+ 6401 7291
+ 6401 9923
= 9924 6404
spec 9913 6390 9919
refl 9922
law 9927
subst 9925 9921 9910 9926 9928
+ 9907 1
+ 6401 6404
= 9930 9931
+ 240 5
+ 9933 1
= 9934 9914
all 9935
spec 23 64 1486
spec 9936 64 9937
spec 9932 6391 9938
subst 9909 9922 9911 9929 9939
subst 9909 9911 9902 9920 9940
+ 9905 356
+ 9907 6328
= 9943 9930
refl 9942
law 9945
subst 9944 356 6391 6482 9946
+ 1 6328
= 8017 9948
= 7612 6404
refl 235
law 9951
subst 9950 59 64 6432 9952
refl 1125
law 9954
subst 9949 235 9905 9953 9955
subst 9904 9942 9906 9947 9956
subst 9904 9906 9902 9941 9957
subst 9903 1125 9902 9958 9955
+ 232 231
+ 64 9905
+ 64 9961
+ 9960 9962
+ 231 229
+ 6401 9907
+ 6401 9965
+ 9964 9966
= 9967 1
+ 231 9962
+ 232 9969
+ 229 9966
+ 231 9971
= 9972 6576
= 9971 1
+ 231 9961
+ 64 9975
+ 229 9965
+ 6401 9977
= 9978 6404
= 9977 1
+ 231 9905
+ 64 9981
+ 229 9907
+ 6401 9983
= 9984 6404
= 9983 1
+ 231 64
+ 64 9987
+ 229 6401
+ 6401 9989
= 9990 6404
= 6585 6428
spec 15 231 1486
spec 9992 64 9993
refl 9988
law 9995
subst 9991 9987 6389 9994 9996
+ 229 6404
+ 6401 6585
= 9998 9999
+ 228 8
+ 5 8119
= 10001 10002
all 10003
spec 34 231 1486
spec 10004 64 10005
spec 10000 64 10006
subst 9986 9988 6390 9997 10007
refl 9982
law 10009
subst 9985 9981 6390 10008 10010
spec 10000 9905 10006
subst 9980 9982 9900 10011 10012
refl 9976
law 10014
subst 9979 9975 9900 10013 10015
spec 10000 9961 10006
subst 9974 9976 9901 10016 10017
refl 9970
law 10019
subst 9973 9969 9901 10018 10020
+ 9964 1
+ 231 6585
= 10022 10023
spec 6411 231 6412
spec 10024 9962 10025
subst 9968 9970 9902 10021 10026
+ 9960 9895
+ 9964 9897
= 10029 10022
= 9897 1
+ 51 6550
+ 51 10032
* 10033 64
* 10033 6401
= 10035 1
* 51 64
* 10032 64
+ 10037 10038
* 51 6401
* 10032 6401
+ 10040 10041
= 10042 1
+ 64 10038
+ 6401 10041
= 10045 6404
= 10041 1
* 6550 64
+ 10037 10048
* 6550 6401
+ 10040 10050
= 10051 1
+ 64 10048
+ 6401 10050
= 10054 6404
= 10050 1
+ 10037 10037
+ 10040 10040
= 10058 1
+ 64 10037
+ 6401 10040
= 10061 6404
spec 56 64 1486
refl 10060
law 10064
subst 10062 10037 64 10063 10065
+ 1 10040
= 10058 10067
refl 10057
law 10069
subst 10068 10037 64 10063 10070
subst 10059 10060 9905 10066 10071
* 6550 1
+ 55 55
= 10073 10074
spec 6924 51 6925
spec 10075 64 10076
subst 10056 10057 9905 10072 10077
refl 10053
law 10079
subst 10055 10048 9905 10078 10080
+ 1 10050
= 10051 10082
refl 10049
law 10084
subst 10083 10037 64 10063 10085
subst 10052 10053 9961 10081 10086
* 10032 1
+ 55 10073
= 10088 10089
spec 6924 6550 6925
spec 10090 64 10091
subst 10047 10049 9961 10087 10092
refl 10044
law 10094
subst 10046 10038 9961 10093 10095
+ 1 10041
= 10042 10097
refl 10039
law 10099
subst 10098 10037 64 10063 10100
subst 10043 10044 9962 10096 10101
* 10033 1
+ 55 10088
= 10103 10104
spec 6924 10032 6925
spec 10105 64 10106
subst 10036 10039 9962 10102 10107
* 10033 59
* 10033 69
= 10110 10103
refl 10109
law 10112
subst 10111 59 64 6432 10113
* 1 69
= 9897 10115
= 9894 1
+ 10032 51
= 10118 1
+ 6550 51
+ 51 10120
= 10121 1227
+ 6550 1
+ 51 1227
= 10123 10124
+ 1188 1
+ 51 8
= 10126 10127
all 10128
spec 23 51 1486
spec 10129 51 10130
spec 10125 51 10131
refl 10121
law 10133
subst 10122 10120 10032 10132 10134
+ 10032 1
+ 51 10123
= 10136 10137
spec 10129 6550 10130
spec 10138 51 10139
subst 10119 10121 10033 10135 10140
s 10032
= 1 10118
+ 10032 0
s 10144
= 10145 184
add0 10032
law 10147
refl 10145
law 10149
subst 10146 10144 10032 10148 10150
addS 10032 0
law 10152
subst 10119 10145 10142 10151 10153
refl 10118
law 10155
subst 10143 10118 10142 10154 10156
= 9894 184
= 9893 1
s 6550
= 1 10120
= 10120 1
+ 6550 0
s 10163
= 10164 184
add0 6550
law 10166
refl 10164
law 10168
subst 10165 10163 6550 10167 10169
addS 6550 0
law 10171
subst 10162 10164 10160 10170 10172
refl 10120
law 10174
subst 10161 10120 10160 10173 10175
= 9893 184
refl 9893
law 10178
subst 10177 1211 6550 6565 10179
subst 10159 10160 10120 10176 10180
subst 10159 10120 10032 10132 10181
refl 9894
law 10183
subst 10158 9893 10032 10182 10184
subst 10117 10142 10118 10157 10185
subst 10117 10118 10033 10141 10186
refl 9895
law 10188
subst 10116 9894 10033 10187 10189
subst 10031 10109 10034 10114 10190
subst 10031 10034 9962 10108 10191
refl 10028
law 10193
subst 10030 9895 9962 10192 10194
+ 1 9897
= 9898 10196
spec 9992 232 9993
refl 9896
law 10199
subst 10197 233 9960 10198 10200
subst 9899 10028 9963 10195 10201
subst 9899 9963 9902 10027 10202
subst 9899 9902 1125 9959 10203
* 9894 1
+ 7610 10205
= 7610 10206
subst 7135 59 0 1486 7137
* 9894 0
+ 233 10209
+ 7610 10209
= 1 10211
= 10211 1
+ 9960 0
add0 9960
law 10215
+ 9960 10209
+ 9964 10209
= 10218 10022
= 10209 1
* 10033 0
mul0 10033
law 10222
= 10209 1776
refl 10209
law 10225
subst 10224 9894 10033 10187 10226
subst 10220 10221 0 10223 10227
refl 10217
law 10229
subst 10219 10209 0 10228 10230
+ 1 10209
= 10211 10232
refl 10210
law 10234
subst 10233 233 9960 10198 10235
subst 10213 10217 10214 10231 10236
subst 10213 10214 9960 10216 10237
subst 10212 10210 9960 10238 10235
subst 9892 9960 10210 10239 10198
subst 10207 0 59 10208 10240
subst 9892 9896 1125 10204 10241
= 1 7610
refl 233
law 10244
subst 10243 233 9960 10198 10245
= 9890 1972
refl 1124
law 10248
subst 10247 233 9960 10198 10249
subst 9891 10214 9960 10216 10250
subst 9891 9960 233 10246 10251
subst 9891 233 1125 10242 10252
intro 10253
gen 10254
gen 10255
mp 1129 9889 10256
intro 10257
= 8561 1
spec 6932 1 6933
subst 9874 113 1117 10260 9878
= 1 353
= 113 1117
spec 15 17 1486
spec 10263 5 10264
subst 10262 18 1116 10265 9881
subst 10259 18 1117 10261 10266
intro 10267
gen 10268
gen 10269
gen 10270
gen 10271
mp 1123 10258 10272
intro 10273
+ 352 127
+ 10275 1103
= 10276 1
+ 1098 113
+ 8778 1088
= 10279 1
+ 275 113
+ 342 1088
= 10282 1
+ 275 18
+ 342 353
= 10285 1
+ 17 7891
+ 5 10287
+ 1100 1102
= 1 10289
= 10289 1
+ 17 274
+ 5 222
+ 10292 10293
+ 112 286
+ 10295 10292
= 10296 1
+ 5 7891
+ 17 10298
+ 112 25
+ 17 113
= 10300 10301
+ 127 8
+ 5 128
= 10303 10304
all 10305
spec 34 17 1486
spec 10306 5 10307
spec 10302 7891 10308
+ 274 10293
+ 17 10310
+ 286 10292
+ 112 10312
= 10313 113
= 10312 1
+ 5 275
+ 17 342
= 10317 25
+ 286 1
+ 1 286
= 10319 10320
spec 15 274 1486
spec 10321 222 10322
refl 10316
law 10324
subst 10318 275 7891 10323 10325
+ 286 25
+ 17 10319
= 10327 10328
+ 352 8
+ 352 1
+ 5 10331
= 10330 10332
all 10333
spec 34 274 1486
spec 10334 5 10335
spec 10329 222 10336
subst 10315 10316 10298 10326 10337
refl 10311
law 10339
subst 10314 10310 10298 10338 10340
+ 10295 1
+ 112 10319
= 10342 10343
+ 1088 1
= 10345 10303
all 10346
spec 23 17 1486
spec 10347 274 10348
spec 10344 10293 10349
subst 10297 10311 10299 10341 10350
subst 10297 10299 10288 10309 10351
+ 10292 1103
+ 10295 1102
= 10354 10342
spec 8012 5 8013
refl 10353
law 10357
subst 10355 1103 10293 10356 10358
+ 1 1102
= 10289 10360
spec 10321 17 10322
refl 1104
law 10363
subst 10361 1102 10292 10362 10364
subst 10291 10353 10294 10359 10365
subst 10291 10294 10288 10352 10366
subst 10290 1104 10288 10367 10364
+ 7891 1116
+ 7903 8561
= 10370 1
+ 5 10292
+ 222 10372
+ 17 10295
+ 274 10374
= 10375 1
+ 222 10292
+ 5 10377
+ 274 10295
+ 17 10379
= 10380 25
+ 274 113
+ 112 8010
= 10382 10383
+ 286 8
+ 5 10319
= 10385 10386
all 10387
spec 34 222 1486
spec 10388 17 10389
spec 10384 274 10390
refl 10378
law 10392
subst 10381 10377 10287 10391 10393
+ 274 25
+ 17 8010
= 10395 10396
spec 10388 5 10389
spec 10397 10292 10398
subst 10376 10378 10288 10394 10399
+ 274 1116
+ 222 10401
+ 286 8561
+ 274 10403
= 10404 8010
= 10403 1
+ 5 1102
+ 17 1100
= 10408 25
refl 10407
law 10410
subst 10409 1102 10292 10362 10411
spec 10329 17 10336
subst 10406 10407 10372 10412 10413
refl 10402
law 10415
subst 10405 10401 10372 10414 10416
+ 7903 1
+ 274 10319
= 10418 10419
+ 286 5
+ 10421 1
= 10422 10385
all 10423
spec 23 222 1486
spec 10424 274 10425
spec 10420 1116 10426
subst 10371 10402 10373 10417 10427
subst 10371 10373 10288 10400 10428
+ 7891 18
+ 7903 353
= 10431 10418
refl 10430
law 10433
subst 10432 18 1116 10265 10434
+ 1 353
= 10285 10436
refl 10284
law 10438
subst 10437 275 7891 10323 10439
subst 10286 10430 10369 10435 10440
subst 10286 10369 10288 10429 10441
subst 10286 10288 1104 10368 10442
+ 342 1
= 10444 10285
subst 10445 18 113 9878 10439
subst 10283 10284 1104 10443 10446
+ 1 1088
= 10448 10282
= 1 8778
refl 1098
law 10451
subst 10450 1098 275 1486 10452
refl 10281
law 10454
subst 10449 275 1098 10453 10455
subst 10280 10281 1104 10447 10456
+ 127 286
+ 112 10458
+ 1 10459
= 1 10279
+ 10458 1117
+ 222 352
+ 5 127
+ 10463 10464
= 10465 1
+ 1 10295
+ 127 10467
+ 127 352
+ 5 10469
+ 222 10470
= 10471 1
+ 127 10295
+ 1 10473
+ 222 10469
+ 5 10475
= 10476 8
+ 222 128
+ 127 1087
= 10478 10479
+ 274 8
+ 5 8010
= 10481 10482
all 10483
spec 34 127 1486
spec 10484 112 10485
spec 10480 286 10486
refl 10474
law 10488
subst 10477 10473 10459 10487 10489
+ 222 8
+ 5 1087
= 10491 10492
spec 10484 1 10485
spec 10493 10295 10494
subst 10472 10474 10460 10490 10495
+ 286 1117
+ 127 10497
+ 352 10464
+ 222 10499
= 10500 1087
= 10499 1
+ 1 1100
+ 5 10275
= 10504 8
+ 1 352
= 10331 10506
spec 15 286 1486
spec 10507 112 10508
refl 10503
law 10510
subst 10505 1100 10295 10509 10511
+ 341 8
+ 341 1
+ 5 10514
= 10513 10515
all 10516
spec 34 286 1486
spec 10517 1 10518
spec 10333 112 10519
subst 10502 10503 10467 10512 10520
refl 10498
law 10522
subst 10501 10497 10467 10521 10523
+ 10463 1
+ 222 10331
= 10525 10526
+ 274 5
+ 10528 1
= 10529 10481
all 10530
spec 23 127 1486
spec 10531 286 10532
spec 10527 1117 10533
subst 10466 10498 10468 10524 10534
subst 10466 10468 10460 10496 10535
+ 10458 113
+ 10463 1088
= 10538 10525
refl 10537
law 10540
subst 10539 113 1117 10260 10541
= 10279 10448
spec 10507 127 10508
refl 10278
law 10545
subst 10543 1098 10458 10544 10546
subst 10280 10537 10462 10542 10547
subst 10280 10462 10460 10536 10548
subst 10461 10278 10460 10549 10546
+ 10295 1801
+ 10469 10293
= 10552 1
+ 1 10458
+ 112 10554
all 10493
spec 34 112 1486
spec 10556 1 10557
spec 10305 10458 10558
+ 286 1801
+ 112 10560
+ 352 10293
+ 127 10562
= 10563 128
= 10562 1
+ 1 1098
+ 5 8778
= 10567 8
refl 10566
law 10569
subst 10568 1098 10458 10544 10570
spec 10333 127 10519
subst 10565 10566 10554 10571 10572
refl 10561
law 10574
subst 10564 10560 10554 10573 10575
+ 10469 1
+ 127 10331
= 10577 10578
+ 1103 1
= 10580 10491
all 10581
spec 23 112 1486
spec 10582 286 10583
spec 10579 1801 10584
subst 10553 10561 10555 10576 10585
subst 10553 10555 10460 10559 10586
+ 10295 128
+ 10469 1103
= 10589 10577
spec 9627 1 9628
refl 10588
law 10592
subst 10590 128 1801 10591 10593
+ 1 1103
= 10276 10595
refl 1101
law 10597
subst 10596 1100 10295 10509 10598
subst 10277 10588 10551 10594 10599
subst 10277 10551 10460 10587 10600
subst 10277 10460 10278 10550 10601
subst 10277 10278 1104 10457 10602
intro 10603
intro 10604
gen 10605
gen 10606
gen 10607
gen 10608
gen 10609
gen 10610
gen 10611
gen 10612
mp 1115 10274 10613
intro 10614
+ 1087 353
+ 1088 353
= 10616 10617
+ 1084 1
= 10529 10619
= 10528 1084
imp 10620 10621
+ 9182 1
= 10623 8
= 9182 5
imp 10624 10625
all 10626
spec 40 1087 1486
spec 10627 1088 10628
spec 10622 353 10629
mp 10618 10630 1486
intro 10631
+ 10528 278
= 10633 1
+ 1084 113
+ 9183 1088
= 10636 1
+ 278 18
+ 345 353
= 10639 1
+ 17 8563
+ 5 10641
+ 1084 278
= 1 10643
= 10643 1
+ 10464 8561
+ 9559 8563
= 10647 1
+ 127 8561
+ 5 10649
+ 222 8563
+ 17 10651
= 10652 25
= 10651 1
+ 17 278
+ 112 345
= 10656 113
refl 10655
law 10658
subst 10657 278 8563 9629 10659
+ 222 113
+ 112 1087
= 10661 10662
spec 10484 17 10485
spec 10663 112 10664
subst 10654 10655 10641 10660 10665
refl 10650
law 10667
subst 10653 10649 10641 10666 10668
+ 9559 1
+ 17 1087
= 10670 10671
+ 135 1
+ 112 8
= 10673 10674
all 10675
spec 23 5 1486
spec 10676 127 10677
spec 10672 8561 10678
subst 10648 10650 10642 10669 10679
+ 10464 353
+ 9559 278
= 10682 10670
refl 10681
law 10684
subst 10683 353 8561 8637 10685
+ 1 278
= 10643 10687
spec 9627 5 9628
refl 10617
law 10690
subst 10688 1088 10464 10689 10691
subst 10645 10681 10646 10686 10692
subst 10645 10646 10642 10680 10693
subst 10644 10617 10642 10694 10691
+ 8563 1116
+ 7889 8561
= 10697 1
+ 17 127
+ 5 10699
+ 112 10700
+ 112 222
+ 17 10702
+ 127 10703
= 10704 1
+ 112 10699
+ 5 10706
+ 127 10702
+ 17 10708
= 10709 25
+ 127 113
+ 112 128
= 10711 10712
spec 10556 17 10557
spec 10713 127 10714
refl 10707
law 10716
subst 10710 10706 10641 10715 10717
+ 127 25
+ 17 128
= 10719 10720
spec 10556 5 10557
spec 10721 10699 10722
subst 10705 10707 10642 10718 10723
+ 127 1116
+ 112 10725
+ 222 8561
+ 127 10727
= 10728 128
= 10727 1
+ 5 133
+ 17 2235
= 10732 25
spec 9627 17 9628
refl 10731
law 10735
subst 10733 133 10699 10734 10736
+ 222 25
= 10738 10671
spec 10484 5 10485
spec 10739 17 10740
subst 10730 10731 10700 10737 10741
refl 10726
law 10743
subst 10729 10725 10700 10742 10744
+ 7889 1
= 10746 10479
spec 10582 127 10583
spec 10747 1116 10748
subst 10698 10726 10701 10745 10749
subst 10698 10701 10642 10724 10750
+ 8563 18
+ 7889 353
= 10753 10746
refl 10752
law 10755
subst 10754 18 1116 10265 10756
= 10639 10436
refl 10638
law 10759
subst 10758 278 8563 9629 10760
subst 10640 10752 10696 10757 10761
subst 10640 10696 10642 10751 10762
subst 10640 10642 10617 10695 10763
= 10448 10639
+ 345 1
= 10766 10639
subst 10767 18 113 9878 10760
subst 10765 278 1084 9645 10768
subst 10637 10638 10617 10764 10769
+ 1 10703
= 1 10636
+ 9559 1117
+ 9561 10464
= 10774 1
+ 1 10702
+ 17 10776
+ 5 113
= 10674 10778
spec 10306 1 10307
spec 10779 10702 10780
+ 222 1117
+ 17 10782
+ 274 10464
+ 112 10784
= 10785 113
= 10784 1
+ 1 2235
+ 274 127
+ 5 10789
= 10790 8
spec 8012 112 8013
refl 10788
law 10793
subst 10791 2235 10702 10792 10794
spec 10388 1 10389
spec 10483 112 10796
subst 10787 10788 10776 10795 10797
refl 10783
law 10799
subst 10786 10782 10776 10798 10800
+ 9561 1
= 10802 10383
spec 10347 222 10348
spec 10803 1117 10804
subst 10775 10783 10777 10801 10805
subst 10775 10777 10771 10781 10806
+ 9559 113
+ 9561 1088
= 10809 10802
refl 10808
law 10811
subst 10810 113 1117 10260 10812
= 10636 10448
refl 10635
law 10815
subst 10814 1084 9559 9585 10816
subst 10637 10808 10773 10813 10817
subst 10637 10773 10771 10807 10818
subst 10772 10635 10771 10819 10816
+ 9626 8561
+ 5 274
+ 10822 8563
= 10823 1
+ 1 10727
+ 274 8563
+ 5 10826
= 10827 8
= 10826 1
+ 112 10789
= 10830 113
refl 10732
law 10832
subst 10831 2235 10702 10792 10833
spec 10384 112 10390
subst 10829 10732 10703 10834 10835
refl 10825
law 10837
subst 10828 10727 10703 10836 10838
+ 10822 1
= 10840 10482
spec 23 1 1486
spec 22 222 10842
spec 10841 8561 10843
subst 10824 10825 10771 10839 10844
+ 9626 353
+ 10822 278
= 10847 10840
refl 10846
law 10849
subst 10848 353 8561 8637 10850
= 10633 10687
spec 8012 1 8013
refl 10616
law 10854
subst 10852 1087 9626 10853 10855
subst 10634 10846 10821 10851 10856
subst 10634 10821 10771 10845 10857
subst 10634 10771 10635 10820 10858
subst 10634 10635 10617 10770 10859
mp 10618 10632 10860
intro 10861
intro 10862
gen 10863
gen 10864
gen 10865
gen 10866
gen 10867
gen 10868
mp 1097 10615 10869
intro 10870
mp 1079 1486 1486
intro 10872
intro 10873
mp 1081 1486 10874
intro 10875
dne 10876
mp 1076 1486 1486
intro 10878
intro 10879
mp 1078 10877 10880
intro 10881
dne 10882
mp 1073 1486 1486
intro 10884
intro 10885
mp 1075 10883 10886
intro 10887
dne 10888
mp 1070 1486 1486
intro 10890
intro 10891
mp 1072 10889 10892
intro 10893
dne 10894
mp 1067 1486 1486
intro 10896
intro 10897
mp 1069 10895 10898
intro 10899
dne 10900
intro 10901
mp 1083 10871 10902
intro 10903
mp 498 10904 6206
intro 10905
imp 117 89
= 212 211
= 25 112
imp 10909 89
all 10910
imp 10911 89
= 113 127
imp 10913 89
all 10914
imp 10915 89
= 211 7172
= 17 112
imp 10917 10918
imp 10916 10919
= 128 17
imp 10921 89
all 10922
imp 10923 89
= 7172 212
= 112 5
imp 10925 10926
imp 10924 10927
all 10928
spec 217 5 1486
spec 10929 17 10930
spec 10920 1 10931
= 128 5
imp 10933 89
all 10934
imp 10935 89
imp 10936 89
= 8 127
imp 10938 89
all 10939
imp 10940 89
imp 10937 10941
spec 197 17 1486
spec 10942 5 10943
mp 10907 10944 1486
mp 10912 10932 10945
= 1 7186
subst 10947 211 212 1486 7199
mp 10908 10946 10948
subst 7155 5 17 10949 7157
mp 37 1486 10950
intro 10951
= 7172 211
= 112 17
imp 10953 10954
imp 132 10955
= 1087 17
imp 10957 89
all 10958
imp 10959 89
imp 10960 7179
all 10961
spec 217 17 1486
spec 10962 5 10963
spec 10956 1 10964
mp 117 10965 1486
mp 213 10966 1486
mp 37 1486 10967
intro 10968
mp 10907 10952 10969
intro 10970
dne 10971
intro 10972
gen 10973
gen 10974
gen 10975
mp 221 10906 10976
intro 10977
* 1 6
= 10979 0
subst 1693 0 1 7050 1705
subst 1024 113 17 1486 10981
intro 10982
+ 64 1
= 10984 0
= 6404 0
imp 10986 182
spec 209 64 1486
spec 10987 1 10988
+ 6401 5
= 10990 1
* 5 159
= 1 10992
mulS 1 5
law 10994
refl 10979
law 10996
subst 10993 10979 10984 10995 10997
subst 10991 10979 0 1486 10998
mp 10985 10989 10999
mp 182 10983 11000
intro 11001
+ 7186 10979
+ 7186 0
= 11003 11004
+ 1 10992
= 11006 1972
= 10992 0
imp 11007 11008
* 17 303
+ 1 11010
= 11011 13
= 11010 5
imp 11012 11013
all 11014
spec 46 10979 1486
spec 11015 0 11016
spec 11009 7186 11017
* 127 159
+ 11019 10992
= 11020 1
* 113 6
* 1088 159
= 11023 1
* 17 6
* 112 159
= 11026 1
+ 11019 0
= 1 11028
add0 7186
law 11030
refl 11004
law 11032
subst 11029 11004 7186 11031 11033
= 1 11019
refl 7186
law 11036
subst 11035 7186 11025 1486 11037
subst 11027 7186 11004 11034 11038
* 1 159
= 11023 11040
refl 11022
law 11042
subst 11041 113 17 1486 11043
subst 11024 11025 11004 11039 11044
+ 6745 112
+ 64 11046
+ 1 11047
= 1 11023
* 1117 1188
* 10464 7029
= 11051 1
+ 1 64
+ 11053 11046
+ 5 6401
+ 11055 1
+ 5 6404
= 11056 11057
spec 22 64 10842
spec 11058 11046 11059
* 1 1188
* 112 1188
+ 11061 11062
* 5 7029
* 127 7029
+ 11064 11065
= 11066 1
+ 11053 11062
+ 11055 11065
= 11069 11056
= 11065 1
+ 112 6745
spec 6932 6745 6933
* 112 51
+ 11074 148
* 127 51
+ 11076 146
= 11077 1
+ 112 148
+ 127 146
= 11080 128
refl 11079
law 11082
subst 11081 148 6745 6761 11083
= 11077 6911
spec 53 112 1486
refl 11075
law 11087
subst 11085 11074 112 11086 11088
subst 11078 11079 11072 11084 11089
* 127 1227
+ 11076 1137
= 11091 11092
spec 8598 51 8599
spec 11093 5 11094
subst 11071 11075 11072 11090 11095
subst 11071 11072 11046 11073 11096
refl 11068
law 11098
subst 11070 11062 11046 11097 11099
+ 1 11065
= 11066 11101
= 11064 1
+ 52 64
* 5 51
+ 11105 6401
+ 1 6401
= 11106 11107
spec 53 1 1486
refl 11104
law 11110
subst 11108 52 1 11109 11111
* 5 1227
+ 11105 59
= 11113 11114
spec 73 51 6452
spec 11115 5 11116
subst 11103 11104 11053 11112 11117
refl 11063
law 11119
subst 11102 11061 11053 11118 11120
subst 11067 11068 11054 11100 11121
* 10464 1
+ 59 1137
= 11123 11124
spec 79 112 6462
spec 11125 1188 11126
subst 11052 11063 11054 11122 11127
subst 11052 11054 11048 11060 11128
* 1117 6
* 10464 159
= 11131 11123
= 159 1
+ 5 51
spec 6470 51 6471
+ 17 51
= 1 11136
= 11136 1
s 7092
s 7090
= 11140 184
refl 11139
law 11142
subst 11141 7092 5 7094 11143
addS 5 0
law 11145
subst 11138 11139 6 11144 11146
refl 11134
law 11148
subst 11137 11134 6 11147 11149
subst 11133 11134 1188 11135 11150
refl 11130
law 11152
subst 11132 6 1188 11151 11153
subst 11041 113 1117 10260 11043
subst 11024 11130 11050 11154 11155
subst 11024 11050 11048 11129 11156
subst 11049 11022 11048 11157 11043
+ 11046 11053
+ 6750 127
+ 11160 11055
= 11161 1
+ 64 112
+ 1 11163
+ 6745 11164
+ 6401 127
+ 5 11166
+ 6750 11167
= 11168 1
+ 6745 11163
+ 1 11170
+ 6750 11166
+ 5 11172
= 11173 8
+ 6750 6404
+ 6401 6751
= 11175 11176
spec 9512 64 9513
spec 11177 112 11178
refl 11171
law 11180
subst 11174 11170 11047 11179 11181
+ 6750 8
+ 5 6751
= 11183 11184
spec 9512 1 9513
spec 11185 11163 11186
subst 11169 11171 11048 11182 11187
+ 112 11053
+ 6745 11189
+ 127 11055
+ 6750 11191
= 11192 6751
= 11191 1
+ 112 64
+ 1 11195
+ 127 6401
+ 5 11197
= 11198 8
spec 6932 64 6933
refl 11196
law 11201
subst 11199 11195 11163 11200 11202
spec 10305 64 10558
subst 11194 11196 11164 11203 11204
refl 11190
law 11206
subst 11193 11189 11164 11205 11207
+ 11160 1
+ 6750 128
= 11209 11210
spec 9549 112 9550
spec 11211 11053 11212
subst 11162 11190 11165 11208 11213
subst 11162 11165 11048 11188 11214
+ 11046 10979
+ 11160 10992
= 11217 11209
= 10992 1
= 10992 59
subst 11220 6 1188 11151 10997
subst 11219 11061 11053 11118 11221
refl 11216
law 11223
subst 11218 10979 11053 11222 11224
= 11020 11006
= 11019 1
= 11019 1137
subst 11228 6 1188 11151 11037
subst 11227 11062 11046 11097 11229
refl 11003
law 11231
subst 11226 7186 11046 11230 11232
subst 11021 11216 11159 11225 11233
subst 11021 11159 11048 11215 11234
subst 11021 11048 11022 11158 11235
subst 11021 11022 11004 11045 11236
mp 11005 11018 11237
mp 10980 11002 11238
mp 10954 1486 11239
intro 11240
gen 11241
mp 116 1486 11242
intro 11243
dne 11244
intro 11245
intro 11246
gen 11247
gen 11248
gen 11249
mp 218 10978 11250
intro 11251
+ 5 184
= 11253 0
= 184 0
imp 11254 11255
imp 208 11256
all 11257
= 1972 0
= 0 0
imp 11259 11260
ind 208
intro 6167
mp 11261 11262 11263
= 9 0
nz 8
law 11266
s 18
= 11268 1
+ 17 6
= 1 11270
addS 5 1
law 11272
refl 11253
law 11274
subst 11271 11253 9 11273 11275
subst 11269 11253 0 1486 11276
mp 11265 11267 11277
intro 11278
dne 11279
intro 11280
intro 11281
gen 11282
mp 11258 11264 11283
gen 11284
mp 210 11252 11285
intro 11286
= 160 17
imp 11288 89
all 11289
imp 11290 89
spec 172 5 1486
= 1222 17
imp 11293 89
all 11294
imp 11295 89
= 1222 5
imp 11297 89
all 11298
imp 11299 89
imp 108 11300
imp 11296 11301
all 11302
spec 125 6 1486
spec 11303 1 11304
spec 7234 5 11305
imp 7085 89
imp 11307 7232
imp 121 11308
spec 201 5 1486
spec 11309 1 11310
mp 108 11311 1486
mp 178 11312 1486
mp 177 11306 11313
mp 195 11314 1486
mp 11291 11292 11315
intro 11316
dne 11317
intro 11318
intro 11319
gen 11320
gen 11321
mp 206 11287 11322
intro 11323
spec 1224 1 1486
+ 1221 5
= 11326 1
= 1 133
refl 135
law 11329
subst 11328 135 17 1486 11330
subst 1694 17 135 11331 1696
= 11326 128
+ 51 1117
+ 112 184
+ 127 6
= 1 11336
= 11336 1
+ 112 1227
+ 127 1188
= 11340 1
+ 51 113
+ 51 1088
= 11343 1227
refl 11342
law 11345
subst 11344 113 1117 10260 11346
+ 127 1227
+ 51 128
= 11348 11349
spec 10556 51 10557
spec 11350 1 11351
subst 11341 11342 11334 11347 11352
= 11336 128
= 6 1
= 1 11134
= 11134 1
s 1972
= 11139 184
add0 1
law 11360
refl 11358
law 11362
subst 11359 1972 1 11361 11363
addS 1 0
law 11365
subst 11357 11358 184 11364 11366
refl 6756
law 11368
subst 11356 6756 184 11367 11369
subst 11355 6756 1227 7248 11370
refl 11335
law 11372
subst 11354 184 1227 11371 11373
subst 11338 11339 11334 11353 11374
subst 11337 11335 11334 11375 11373
+ 1260 1
+ 6899 5
= 11378 1
+ 6899 1
= 11380 11349
spec 10129 112 10130
spec 11381 1 11382
subst 11379 11342 11334 11347 11383
= 11326 13
refl 304
law 11386
subst 11385 303 1260 6950 11387
subst 11327 11377 11334 11384 11388
subst 11327 11334 11335 11376 11389
subst 11333 184 5 7197 11390
subst 11327 135 17 11332 11391
mp 7225 11325 11392
intro 11393
mp 1226 1486 11394
intro 11395
gen 11396
mp 187 7169 11397
intro 11398
dne 11399
mp 7228 1486 11400
intro 11401
= 112 1
= 112 113
= 1 1700
add0 17
law 11406
refl 7090
law 11408
subst 11405 7090 17 11407 11409
subst 11404 0 1 7050 11410
subst 11403 25 5 1486 11411
mp 37 1486 11412
intro 11413
dne 11414
mp 7228 1486 11415
intro 11416
mp 183 11402 11417
intro 11418
dne 11419
mp 7228 1486 11420
intro 11421
gen 11422
mp 107 1486 11423
intro 11424
dne 11425
intro 11426
intro 11427
gen 11428
gen 11429
mp 202 11324 11430
intro 11431
imp 177 89
= 8 159
imp 11434 89
all 11435
imp 11436 89
imp 11433 11437
all 11438
imp 197 11439
all 11440
imp 97 89
imp 11442 6157
all 11443
ind 197
mp 97 1486 6164
intro 11446
dne 11447
intro 11448
gen 11449
mp 11444 11445 11450
= 25 303
imp 11452 89
all 11453
imp 11454 89
= 8 1221
imp 11456 89
all 11457
imp 11458 89
= 8 112
imp 11460 89
all 11461
imp 11462 89
spec 165 17 7243
imp 121 89
spec 10942 1 1486
= 1222 6
imp 11467 89
all 11468
imp 11469 89
imp 10936 11470
spec 166 17 1486
spec 11471 1 11472
mp 121 11473 1486
subst 11300 184 5 7197 11474
mp 7228 1486 11475
intro 11476
mp 11465 11466 11477
mp 11463 11464 11478
subst 11459 184 5 7197 11479
mp 11455 1486 11480
intro 11481
gen 11482
mp 187 7169 11483
intro 11484
dne 11485
mp 11437 1486 11486
intro 11487
= 8 303
imp 11489 89
all 11490
imp 11491 89
spec 97 6 1486
subst 11492 0 1 7050 11493
mp 11437 1486 11494
intro 11495
mp 183 11488 11496
intro 11497
dne 11498
intro 11499
gen 11500
intro 11501
gen 11502
mp 11441 11451 11503
mp 198 11432 11504
intro 11505
imp 11255 89
= 6 184
imp 11508 89
all 11509
imp 11510 89
imp 11507 11511
imp 189 11512
all 11513
imp 11260 89
= 0 184
imp 11516 89
all 11517
imp 11518 89
imp 11515 11519
ind 189
mp 11260 1486 6167
intro 11522
dne 11523
intro 11524
mp 11520 11521 11525
= 184 184
spec 11509 1 1486
refl 184
law 11529
mp 11527 11528 11530
intro 11531
intro 11532
intro 11533
gen 11534
mp 11514 11526 11535
mp 190 11506 11536
intro 11537
mp 177 11306 1486
spec 109 5 6173
subst 7155 5 1 1486 7157
mp 7047 11540 11541
mp 195 11539 11542
mp 11291 11292 11543
intro 11544
intro 11545
gen 11546
gen 11547
mp 181 11538 11548
intro 11549
nz 1
law 11551
= 11253 7092
+ 1 6
= 11554 1972
= 6 0
imp 11555 11556
+ 1 159
= 11558 13
= 159 5
imp 11559 11560
all 11561
spec 46 184 1486
spec 11562 0 11563
spec 11557 5 11564
= 11270 1
+ 159 5
= 11567 1
subst 11568 5 7092 7097 1486
+ 51 13
= 1 11567
+ 7029 5
= 11572 1
+ 51 18
= 11574 1227
refl 10127
law 11576
subst 11575 8 13 6472 11577
+ 7029 1
+ 51 25
= 11579 11580
spec 10129 5 10130
spec 11581 1 11582
subst 11573 10127 11570 11578 11583
= 11567 13
refl 7
law 11586
subst 11585 6 1188 11151 11587
subst 11568 10126 11570 11584 11588
subst 11571 7 11570 11589 11587
+ 5 1227
+ 17 1188
= 11592 1
+ 17 1227
= 11594 11580
all 10779
spec 34 5 1486
spec 11596 51 11597
spec 11595 1 11598
subst 11593 10127 11570 11578 11599
= 11270 25
subst 11601 184 1227 11371 11275
subst 11566 11591 11570 11600 11602
subst 11566 11570 7 11590 11603
subst 11566 7 7092 11569 11604
mp 11553 11565 11605
mp 11255 11552 11606
mp 89 1486 11607
intro 11608
gen 11609
mp 170 1486 11610
intro 11611
dne 11612
intro 11613
gen 11614
mp 173 11550 11615
intro 11616
= 304 159
imp 11618 89
all 11619
imp 11620 89
spec 11619 1 1486
+ 303 5
= 11623 184
= 1 135
refl 25
law 11626
subst 11625 25 5 1486 11627
subst 7155 5 25 11628 7157
= 11623 1
+ 51 42
s 25
s 135
= 1 11633
= 11633 1
+ 42 51
+ 5 112
+ 11637 51
= 11638 1
+ 1 7029
= 11591 10127
spec 34 1 1486
spec 33 51 11642
spec 11641 17 11643
+ 1 11136
+ 5 6931
= 11646 8
spec 10263 51 10264
refl 11645
law 11649
subst 11647 11136 7029 11648 11650
+ 11637 1
= 11652 10778
spec 22 17 10842
spec 11653 51 11654
subst 11639 11645 11640 11651 11655
subst 11639 11640 11631 11644 11656
s 42
= 1 11638
+ 42 0
s 11660
+ 11637 0
s 11662
= 11663 184
add0 42
law 11665
refl 11661
law 11667
subst 11664 11660 42 11666 11668
addS 42 0
law 11670
subst 11639 11661 11658 11669 11671
refl 11636
law 11673
subst 11659 11636 11658 11672 11674
= 11633 184
spec 10263 1 10264
refl 11632
law 11678
subst 11676 25 42 11677 11679
subst 11635 11658 11636 11675 11680
subst 11635 11636 11631 11657 11681
subst 11634 11632 11631 11682 11679
+ 1260 5
= 11684 1
+ 51 135
= 11686 1227
refl 11580
law 11688
subst 11687 25 42 11677 11689
= 11377 11342
spec 10129 17 10130
spec 11691 1 11692
subst 11685 11580 11631 11690 11693
= 11623 13
= 303 1
= 1 6931
= 6931 1
= 6938 184
refl 11140
law 11700
subst 11699 7090 17 11407 11701
addS 17 0
law 11703
subst 11698 11140 159 11702 11704
refl 11136
law 11706
subst 11697 11136 159 11705 11707
subst 11696 11136 7029 11648 11708
refl 160
law 11710
subst 11695 159 7029 11709 11711
subst 11630 11579 11631 11694 11712
subst 11630 11631 11632 11683 11713
subst 11624 25 5 11629 11714
mp 161 11622 11715
intro 11716
mp 11621 1486 11717
intro 11718
gen 11719
mp 107 1486 11720
intro 11721
dne 11722
intro 11723
gen 11724
gen 11725
mp 167 11617 11726
intro 11727
= 6839 146
imp 11729 89
all 11730
imp 11731 89
= 6851 6677
imp 11733 89
all 11734
imp 11735 89
+ 6745 1137
+ 6677 11737
= 11738 146
spec 11734 11737 1486
+ 6750 64
+ 6696 11741
= 11742 9465
= 1 1102
refl 1103
law 11745
subst 11744 1103 127 1486 11746
subst 1785 127 1103 11747 1787
* 1102 5
+ 6750 11749
+ 6696 11750
* 1102 1
= 11751 11752
subst 9877 113 17 1486 9876
subst 1694 17 113 11754 1696
= 11751 1
+ 6745 8842
+ 7275 11757
+ 64 11758
* 1103 113
* 1102 1088
= 1 11761
= 11761 1
* 10293 1117
* 10292 10464
= 11765 1
+ 64 6745
+ 7275 8842
+ 11767 11768
+ 6401 6750
+ 7302 8854
+ 11770 11771
= 11772 1
+ 6745 11768
+ 64 11774
+ 6750 11771
+ 6401 11776
= 11777 6404
spec 9508 8842 9514
refl 11775
law 11780
subst 11778 11774 11758 11779 11781
+ 11770 1
= 11783 11176
spec 9936 6745 9937
spec 11784 11768 11785
subst 11773 11775 11759 11782 11786
* 5 1117
* 222 1117
+ 11788 11789
* 17 10464
* 274 10464
+ 11791 11792
= 11793 1
+ 11767 11789
+ 11770 11792
= 11796 11783
= 11792 1
+ 1143 6677
+ 7384 6696
= 11800 1
+ 7275 6677
+ 7302 6696
= 11803 9229
refl 11802
law 11805
subst 11804 6677 8842 9076 11806
+ 1 6696
= 11800 11808
refl 11799
law 11810
subst 11809 1143 7275 7387 11811
subst 11801 11802 11768 11807 11812
spec 7411 1 7412
spec 8495 112 11814
subst 11798 11799 11768 11813 11815
refl 11795
law 11817
subst 11797 11789 11768 11816 11818
+ 1 11792
= 11793 11820
= 11791 1
+ 59 6745
+ 69 6750
= 11824 6752
refl 11823
law 11826
subst 11825 59 64 6432 11827
spec 72 112 6441
subst 11822 11823 11767 11828 11829
refl 11790
law 11831
subst 11821 11788 11767 11830 11832
subst 11794 11795 11769 11819 11833
* 10292 1
+ 70 1747
= 11835 11836
* 135 1
+ 1139 59
= 11838 11839
all 11840
spec 80 5 1486
spec 11841 222 11842
spec 11837 1117 11843
subst 11766 11790 11769 11834 11844
subst 11766 11769 11759 11787 11845
* 10293 113
* 10292 1088
= 11848 11835
refl 11847
law 11850
subst 11849 113 1117 10260 11851
* 1 1088
= 11761 11853
refl 11760
law 11855
subst 11854 1103 10293 10356 11856
subst 11763 11847 11764 11852 11857
subst 11763 11764 11759 11846 11858
subst 11762 11760 11759 11859 11856
+ 7275 6745
+ 64 11861
+ 8842 11862
+ 7302 6750
+ 6401 11864
+ 8854 11865
= 11866 1
+ 8842 11861
+ 64 11868
+ 8854 11864
+ 6401 11870
= 11871 6404
= 11870 1
+ 8842 6745
+ 7275 11874
+ 8854 6750
+ 7302 11876
= 11877 9229
spec 8984 6745 8985
refl 11875
law 11880
subst 11878 11874 11757 11879 11881
+ 8854 9229
+ 7302 8982
= 11883 11884
spec 9044 7275 9045
spec 11885 6745 11886
subst 11873 11875 11758 11882 11887
refl 11869
law 11889
subst 11872 11868 11758 11888 11890
+ 8854 6404
+ 6401 8982
= 11892 11893
spec 9044 64 9045
spec 11894 11861 11895
subst 11867 11869 11759 11891 11896
+ 6745 9617
+ 8842 11898
+ 8854 11750
= 11900 8982
= 11750 1
+ 64 7275
+ 6745 11903
+ 6401 7302
+ 6750 11905
= 11906 1
+ 6745 7275
+ 64 11908
+ 6750 7302
+ 6401 11910
= 11911 6404
spec 6753 7275 6754
refl 11909
law 11914
subst 11912 11908 11861 11913 11915
spec 11177 7275 11178
subst 11907 11909 11862 11916 11917
= 11750 6751
= 11749 1
* 10293 1
* 10292 5
= 11922 1
+ 59 1143
+ 69 7384
= 11925 1
+ 64 1143
+ 6401 7384
= 11928 6404
refl 11927
law 11930
subst 11929 1143 7275 7387 11931
= 11925 9356
refl 11924
law 11934
subst 11933 59 64 6432 11935
subst 11926 11927 11903 11932 11936
spec 11837 1 11843
subst 11923 11924 11903 11937 11938
= 11749 64
refl 9617
law 11941
subst 11940 1103 10293 10356 11942
subst 11920 11921 11903 11939 11943
refl 11898
law 11945
subst 11919 9617 11903 11944 11946
subst 11902 11904 11862 11918 11947
refl 11899
law 11949
subst 11901 11898 11862 11948 11950
+ 1 11750
= 11751 11952
+ 6677 11898
refl 11954
law 11955
subst 11953 6677 8842 9076 11956
subst 11756 11899 11863 11951 11957
subst 11756 11863 11759 11897 11958
subst 11756 11759 11760 11860 11959
subst 11753 113 17 11755 11960
subst 11743 1103 127 11748 11961
mp 11739 11740 11962
intro 11963
mp 11736 1486 11964
intro 11965
gen 11966
mp 116 1486 11967
intro 11968
dne 11969
mp 11732 1486 11970
intro 11971
gen 11972
mp 131 1486 11973
intro 11974
dne 11975
intro 11976
intro 11977
gen 11978
gen 11979
gen 11980
gen 11981
mp 158 11728 11982
intro 11983
+ 2235 1
= 11985 133
imp 11986 89
all 11987
imp 11988 89
+ 10789 1
= 11990 2235
imp 11991 89
all 11992
imp 11993 89
+ 2235 8
= 11995 133
spec 11992 8 1486
+ 10789 18
= 11998 1117
+ 1102 1
= 11998 12000
= 11998 1
+ 5 10702
+ 1 12003
+ 1103 113
+ 1102 1088
= 1 12006
= 12006 1
+ 10293 1117
+ 10292 10464
= 12010 1
+ 5 10776
spec 11596 1 11597
spec 32 10702 12013
+ 5 10782
+ 17 10784
= 12016 25
refl 12015
law 12018
subst 12017 10782 10776 10798 12019
+ 10292 1
= 12021 10396
spec 10676 222 10677
spec 12022 1117 12023
subst 12011 12015 12012 12020 12024
subst 12011 12012 12004 12014 12025
+ 10293 113
+ 10292 1088
= 12028 12021
refl 12027
law 12030
subst 12029 113 1117 10260 12031
= 12006 10448
refl 12005
law 12034
subst 12033 1103 10293 10356 12035
subst 12008 12027 12009 12032 12036
subst 12008 12009 12004 12026 12037
subst 12007 12005 12004 12038 12035
+ 10702 13
+ 127 274
+ 12041 1116
= 12042 1
+ 1 10293
+ 112 12044
+ 127 10372
= 12046 1
+ 112 10293
+ 1 12048
+ 127 10292
+ 5 12050
= 12051 8
spec 10721 222 10722
refl 12049
law 12054
subst 12052 12048 12003 12053 12055
spec 10305 10293 10558
subst 12047 12049 12004 12056 12057
+ 222 13
+ 112 12059
+ 127 10401
= 12061 128
= 10401 1
= 10407 8
refl 10595
law 12065
subst 12064 1103 10293 10356 12066
spec 10483 5 10796
subst 12063 10595 12044 12067 12068
refl 12060
law 12070
subst 12062 12059 12044 12069 12071
+ 12041 1
+ 127 8010
= 12073 12074
spec 10582 222 10583
spec 12075 13 12076
subst 12043 12060 12045 12072 12077
subst 12043 12045 12004 12058 12078
+ 10702 8
+ 12041 18
= 12081 12073
refl 12080
law 12083
subst 12082 8 13 6472 12084
+ 1 18
= 11998 12086
refl 11995
law 12088
subst 12087 2235 10702 10792 12089
subst 12002 12080 12040 12085 12090
subst 12002 12040 12004 12079 12091
subst 12002 12004 12005 12039 12092
subst 12001 113 17 11755 12093
subst 11999 1103 127 11748 12094
mp 11996 11997 12095
intro 12096
mp 11994 1486 12097
intro 12098
gen 12099
mp 116 1486 12100
intro 12101
dne 12102
mp 11989 1486 12103
intro 12104
gen 12105
mp 131 1486 12106
intro 12107
dne 12108
intro 12109
intro 12110
gen 12111
gen 12112
gen 12113
gen 12114
mp 145 11984 12115
intro 12116
= 1087 112
imp 12118 89
all 12119
imp 12120 89
= 10303 17
spec 12119 8 1486
+ 222 18
= 12124 1
= 12124 13
= 1 127
= 1 1084
refl 1088
law 12129
subst 12128 1088 112 1486 12130
refl 112
law 12132
subst 12127 112 1088 12131 12133
+ 1 10464
+ 1084 5
= 1 12136
= 12136 1
+ 10464 1
+ 9559 5
= 12140 1
+ 5 1801
spec 32 127 12013
+ 17 1103
= 12144 25
refl 10304
law 12146
subst 12145 128 1801 10591 12147
spec 10672 1 10678
subst 12141 10304 12142 12148 12149
subst 12141 12142 12135 12143 12150
= 12136 13
refl 10345
law 12153
subst 12152 1088 10464 10689 12154
subst 12138 12139 12135 12151 12155
subst 12137 10345 12135 12156 12154
+ 127 13
+ 222 1116
= 12159 1
+ 5 1084
= 12161 8
refl 10448
law 12163
subst 12162 1088 10464 10689 12164
spec 10493 5 10494
subst 12160 10448 12135 12165 12166
= 12124 1087
refl 10303
law 12169
subst 12168 8 13 6472 12170
subst 12125 12158 12135 12167 12171
subst 12125 12135 10345 12157 12172
subst 12126 1088 112 12134 12173
subst 12125 113 17 11755 12174
mp 12122 12123 12175
intro 12176
mp 12121 1486 12177
intro 12178
gen 12179
mp 116 1486 12180
intro 12181
dne 12182
mp 10924 1486 12183
intro 12184
gen 12185
mp 116 1486 12186
intro 12187
dne 12188
intro 12189
intro 12190
gen 12191
gen 12192
gen 12193
mp 126 12117 12194
intro 12195
= 7092 1
spec 106 0 1486
= 7090 1
subst 12199 5 1 1486 7094
mp 12197 12198 12200
intro 12201
intro 12202
gen 12203
gen 12204
mp 111 12196 12205
intro 12206
= 6756 184
spec 100 51 1486
= 1 6
subst 12210 184 1227 11371 11530
subst 11357 1227 184 12211 7248
mp 12208 12209 12212
intro 12213
gen 12214
mp 103 12207 12215
intro 12216
spec 95 1 1486
spec 3 1 1486
mp 3 12218 12219
intro 12220
gen 12221
mp 98 12217 12222
intro 12223
= 1972 1
spec 90 0 1486
mp 12225 12226 11361
intro 12227
gen 12228
mp 93 12224 12229
intro 12230
* 69 184
* 17 212
= 12232 12233
imp 84 12234
all 12235
* 59 0
* 5 1776
= 12237 12238
ind 84
* 69 0
= 12241 1
* 5 0
* 17 0
= 12244 70
= 1 12243
mul0 1
law 12247
refl 1776
law 12249
subst 12246 1776 0 12248 12250
refl 12243
law 12252
subst 12245 0 1776 12251 12253
= 1 12244
mul0 5
law 12256
subst 12255 12243 0 12257 12253
subst 604 12243 12238 12254 12258
mul0 59
law 12260
subst 12242 0 12238 12259 12261
mp 12239 12240 12262
* 225 6
= 12264 1
+ 82 69
* 225 5
+ 12267 225
= 12268 1
+ 83 69
* 112 69
+ 12271 225
= 12272 1
+ 59 5
* 17 12274
+ 69 17
* 112 12276
= 12277 1139
= 1 11025
mulS 5 1
law 12280
refl 212
law 12282
subst 12279 212 12274 12281 12283
refl 12275
law 12285
subst 12278 12274 212 12284 12286
= 1 12277
+ 69 1
* 112 12289
+ 12271 1139
= 12290 12291
spec 8614 59 8615
spec 12292 5 12293
subst 12288 12275 12270 12294 12286
subst 12273 12275 12233 12287 12295
+ 1 225
= 12268 12297
refl 12266
law 12299
subst 12298 82 83 1486 12300
subst 12269 12270 12233 12296 12301
mulS 69 1
law 12303
subst 12265 12266 12233 12302 12304
intro 12305
gen 12306
mp 12236 12263 12307
gen 12308
gen 12309
mp 87 12231 12310
intro 12311
* 353 5
= 12313 1
* 5 353
= 12315 1
+ 5789 64
+ 6745 6401
= 12318 1
+ 70 64
+ 148 6401
+ 148 1
= 12321 12322
spec 66 1 1486
spec 65 5 12324
refl 12320
law 12326
subst 12323 64 59 12325 12327
= 12318 11107
spec 65 17 12324
refl 12317
law 12331
subst 12329 5789 70 12330 12332
subst 12319 12320 77 12328 12333
* 5 113
+ 6745 59
= 12335 12336
spec 73 17 6452
spec 12337 5 12338
subst 12316 12317 77 12334 12339
* 353 1
* 1 353
= 12341 12342
spec 66 18 1486
spec 12343 1 12344
subst 12314 6476 77 12340 12345
gen 12346
gen 12347
gen 12348
mp 81 12312 12349
intro 12350
* 17 11253
+ 69 211
= 12352 12353
imp 72 12354
all 12355
* 5 1972
+ 59 12243
= 12357 12358
ind 72
* 17 7092
= 12361 1
= 69 1
+ 59 0
+ 69 0
= 12365 12289
refl 12364
law 12367
subst 12366 0 12243 12258 12368
= 1 12365
add0 59
law 12371
subst 12370 12364 59 12372 12368
subst 12363 12364 12358 12369 12373
= 12361 70
refl 12357
law 12376
subst 12375 1972 1 11361 12377
subst 12362 59 12358 12374 12378
mp 12359 12360 12379
* 112 11270
= 12381 1
* 17 9
* 112 11268
= 12384 1
+ 68 17
* 112 18
+ 12387 112
= 12388 1
+ 71 17
+ 225 148
+ 12391 112
= 12392 1
+ 70 17
+ 69 12394
+ 148 112
+ 225 12396
+ 225 1
= 12397 12398
mulS 17 1
law 12400
subst 10947 211 12394 12401 7199
refl 12395
law 12403
subst 12399 12394 211 12402 12404
+ 12391 1
+ 225 12322
= 12406 12407
+ 4126 5
+ 12409 1
+ 4126 8
= 12410 12411
all 12412
spec 23 69 1486
spec 12413 70 12414
spec 12408 17 12415
subst 12393 12395 12353 12405 12416
= 12388 1117
refl 12386
law 12419
subst 12418 68 71 1486 12420
subst 12389 12390 12353 12417 12421
mulS 17 8
law 12423
subst 12385 12386 12353 12422 12424
= 12381 1139
refl 12352
law 12427
subst 12426 11253 9 11273 12428
subst 12382 12383 12353 12425 12429
intro 12430
gen 12431
mp 12356 12380 12432
gen 12433
gen 12434
mp 75 12351 12435
intro 12436
* 184 5
= 212 12438
imp 65 12439
all 12440
= 1776 48
ind 65
= 12243 1
* 0 5
= 1 12445
spec 49 1 1486
refl 48
law 12448
subst 12446 48 0 12447 12449
subst 12444 0 48 12450 12248
mp 12442 12443 12451
= 11025 1
= 12276 1
+ 64 5
* 6 17
= 1 12456
spec 62 1 1486
spec 61 5 12458
refl 12438
law 12460
subst 12457 12438 12455 12459 12461
= 12276 42
refl 12274
law 12464
subst 12463 59 64 1486 12465
subst 12454 12455 12438 12462 12466
subst 12453 12274 12438 12467 12281
intro 12468
gen 12469
mp 12441 12452 12470
gen 12471
mp 67 12437 12472
intro 12473
* 6 184
+ 212 184
= 12475 12476
imp 61 12477
all 12478
* 184 0
+ 1776 0
= 12480 12481
ind 61
* 6 0
= 12484 1
+ 12243 0
= 1 12486
add0 1776
law 12488
refl 12481
law 12490
subst 12487 12481 1776 12489 12491
subst 604 1776 12481 12492 12251
mul0 184
law 12494
subst 12485 0 12481 12493 12495
mp 12482 12483 12496
* 159 6
= 12498 1
+ 58 6
* 159 5
+ 12501 159
= 12502 1
+ 60 6
+ 69 5
+ 12505 159
= 12506 1
+ 60 5
s 12508
+ 12505 17
s 12510
= 12511 1
+ 12274 1
s 12513
+ 12276 5
s 12515
= 12516 1
+ 12274 184
+ 12276 6
= 12519 11554
refl 12518
law 12521
subst 12520 12274 212 12284 12522
= 1 12519
addS 12274 1
law 12525
subst 12524 12518 12514 12526 12522
subst 12517 12518 12476 12523 12527
= 12511 184
+ 12505 1
+ 12289 5
= 12530 12531
+ 225 5
+ 12533 1
+ 12398 5
= 12534 12535
all 12536
spec 29 59 1486
spec 12537 1 12538
spec 12532 5 12539
refl 12509
law 12541
subst 12529 12508 12513 12540 12542
subst 12512 12514 12476 12528 12543
addS 60 5
law 12545
subst 12507 12509 12476 12544 12546
= 12502 11558
refl 12500
law 12549
subst 12548 58 60 1486 12550
subst 12503 12504 12476 12547 12551
mulS 6 1
law 12553
subst 12499 12500 12476 12552 12554
intro 12555
gen 12556
mp 12479 12497 12557
gen 12558
mp 63 12474 12559
intro 12560
* 51 184
= 12562 184
imp 56 12563
all 12564
* 51 0
= 12566 0
ind 56
mul0 51
law 12569
mp 12567 12568 12570
* 51 6
= 12572 1
+ 55 51
+ 259 51
= 12575 1
+ 55 0
s 12577
+ 259 0
s 12579
= 12580 1
s 55
= 260 184
refl 12582
law 12584
subst 12583 55 1 1486 12585
= 12580 184
add0 55
law 12588
refl 12578
law 12590
subst 12587 12577 55 12589 12591
subst 12581 12582 184 12586 12592
addS 55 0
law 12594
subst 12576 12578 184 12593 12595
mulS 51 1
law 12597
subst 12573 12574 184 12596 12598
intro 12599
gen 12600
mp 12565 12571 12601
mp 57 12561 12602
intro 12603
= 11105 1
+ 1776 1
+ 12243 5
= 12607 1
= 12607 13
refl 12606
law 12610
subst 12609 1776 0 12248 12611
subst 12608 2 1 12219 12612
mulS 1 0
law 12614
subst 12605 12606 1 12613 12615
gen 12616
mp 54 12604 12617
intro 12618
= 7170 0
imp 49 12620
all 12621
= 1789 0
ind 49
mp 12623 12624 1866
= 7189 1
+ 48 0
+ 12445 0
= 12628 1
add0 48
law 12630
subst 12629 48 0 1486 12631
mulS 0 1
law 12633
subst 12626 12627 0 12632 12634
intro 12635
gen 12636
mp 12622 12625 12637
mp 50 12619 12638
intro 12639
= 113 25
imp 12641 10954
= 128 8
imp 12643 7178
all 12644
spec 40 17 1486
spec 12645 5 12646
spec 12642 1 12647
= 135 1
= 11637 1
spec 14 5 7247
subst 12650 13 8 12651 1486
subst 12649 42 8 12652 11677
mp 36 12648 12653
intro 12654
gen 12655
gen 12656
gen 12657
mp 47 12640 12658
intro 12659
+ 17 184
= 12661 11253
imp 12662 37
imp 38 12663
all 12664
= 7092 1972
imp 12666 104
ind 38
subst 12199 1972 1 11361 1486
subst 7085 7092 1 12669 7097
intro 12670
mp 12667 12668 12671
= 11632 9
inj 25 8
law 12674
+ 112 6
= 12676 1
subst 12677 11253 9 11273 1486
= 1 12676
addS 17 1
law 12680
refl 12661
law 12682
subst 12679 12661 11632 12681 12683
subst 11635 12661 9 12678 12684
mp 12673 12675 12685
mp 36 1486 12686
intro 12687
intro 12688
gen 12689
mp 12665 12672 12690
gen 12691
gen 12692
mp 41 12660 12693
intro 12694
+ 112 18
= 12696 1
+ 353 5
= 12698 1
+ 1116 1
+ 8561 1
= 12701 10301
spec 10676 17 10677
spec 12702 1 12703
= 12698 13
refl 19
law 12706
subst 12705 18 1116 10265 12707
subst 12699 12700 31 12704 12708
= 1 12698
+ 353 1
= 12711 10300
spec 10347 5 10348
spec 12712 1 12713
subst 12710 19 20 12714 12707
subst 12697 19 31 12709 12715
gen 12716
gen 12717
gen 12718
mp 35 12695 12719
intro 12720
+ 17 13
+ 135 17
= 1 12723
spec 10347 1 10348
spec 10675 5 12725
refl 26
law 12727
subst 12724 26 12722 12726 12728
= 12696 113
refl 20
law 12731
subst 12730 8 13 6472 12732
subst 12697 12722 26 12729 12733
subst 12699 20 26 12734 12714
gen 12735
gen 12736
gen 12737
mp 30 12721 12738
intro 12739
+ 18 184
+ 17 11253
= 12741 12742
imp 21 12743
all 12744
+ 8 0
+ 5 1972
= 12746 12747
ind 21
+ 18 0
= 12750 1
= 18 25
= 1 7092
refl 1972
law 12754
subst 12753 1972 1 11361 12755
refl 8
law 12757
subst 12752 1 1972 12756 12758
add0 8
law 12760
subst 12751 8 12747 12759 12761
mp 12748 12749 12762
+ 353 6
= 12764 1
s 19
s 12698
= 12767 1
s 20
s 12696
= 12770 1
+ 17 9
+ 112 11268
= 12773 113
refl 12772
law 12775
subst 12774 9 11253 11276 12776
= 1 12773
addS 17 8
law 12779
subst 12778 12772 12769 12780 12776
subst 12771 12772 12742 12777 12781
= 12767 184
refl 12766
law 12784
subst 12783 19 20 1486 12785
subst 12768 12769 12742 12782 12786
addS 18 1
law 12788
subst 12765 12766 12742 12787 12789
intro 12790
gen 12791
mp 12745 12763 12792
gen 12793
gen 12794
mp 24 12740 12795
intro 12796
+ 184 5
= 11253 12798
imp 14 12799
all 12800
= 1972 2
ind 14
= 1 7906
refl 2
law 12805
subst 12804 2 1 12219 12806
subst 12197 1 2 12807 11361
mp 12802 12803 12808
s 13
+ 6 17
= 1 12811
spec 11 1 1486
spec 10 5 12813
refl 12798
law 12815
subst 12812 12798 12810 12814 12816
= 11268 184
refl 9
law 12819
subst 12818 8 13 1486 12820
subst 11269 12810 12798 12817 12821
subst 11566 9 12798 12822 11273
intro 12823
gen 12824
mp 12801 12809 12825
gen 12826
mp 16 12797 12827
intro 12828
+ 6 184
s 11253
= 12830 12831
imp 10 12832
all 12833
+ 184 0
= 12835 11358
ind 10
+ 6 0
= 12838 1
subst 11508 1 1972 12756 11530
add0 184
law 12841
subst 12839 184 11358 12840 12842
mp 12836 12837 12843
+ 159 6
= 12845 1
s 7
s 11567
= 12848 1
s 9
s 11268
= 12851 184
refl 12850
law 12853
subst 12852 9 11253 11276 12854
= 12848 184
refl 12847
law 12857
subst 12856 7 9 1486 12858
subst 12849 12850 12831 12855 12859
addS 6 1
law 12861
subst 12846 12847 12831 12860 12862
intro 12863
gen 12864
mp 12834 12844 12865
gen 12866
mp 12 12829 12867
intro 12868
+ 0 184
= 12870 184
imp 3 12871
all 12872
= 251 0
ind 3
mp 12874 12875 1815
+ 0 6
= 12877 1
s 2
s 7906
= 12880 184
refl 12879
law 12882
subst 12881 2 1 1486 12883
addS 0 1
law 12885
subst 12878 12879 184 12884 12886
intro 12887
gen 12888
mp 12873 12876 12889
mp 4 12869 12890"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = 0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, ((((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) → ((((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) → (((((n19 * n20) = 0) → ((((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) → (((((n21 * n22) = 0) → ((((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((Nat.succ 0) = n6) → ((((0 = n7) → ((((0 = n8) → ((0 = n9) → False)) → False) → False)) → False) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ n6)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 * n8) = 0) → ((((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) → (((((n9 * n10) = 0) → ((((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 = n11) → ((((n8 = n12) → ((((n9 = n13) → ((n10 = n14) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) = 0) → (((((n9 * n10) = 0) → ((((((n7 * n7) + (n8 * n8)) + ((n1 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (n1 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0))) → False)) → False) → False)) → False))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n7) → False)) → False)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n11 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n11) = n2) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n5) + n11) = n4) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((n10 + n11) = n9) → False)) → False))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n15 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n15) = n2) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n5) + n15) = n4) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n15 : Nat, ((((n2 + n3) + n15) = (n11 + n12)) → False)) → False)))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n12 : Nat, (((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = 0)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) ∧ ((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) ∧ (((n19 * n20) = 0) ∧ ((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) ∧ (((n21 * n22) = 0) ∧ (((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21))))))))))))))))))))))))) → (((Nat.succ 0) = n6) ∧ ((0 = n7) ∧ ((0 = n8) ∧ (0 = n9))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ n6))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) ∧ (((n7 * n8) = 0) ∧ ((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) ∧ (((n9 * n10) = 0) ∧ (((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)))))))))))))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)))))))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((n7 = n11) ∧ ((n8 = n12) ∧ ((n9 = n13) ∧ (n10 = n14))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → (((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (((n7 * n8) = 0) ∧ (((n9 * n10) = 0) ∧ (((((n7 * n7) + (n8 * n8)) + ((n1 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (n1 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n2)) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (((Nat.succ n8) + n11) = n7))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n11) = n2)) → ((∃ n11 : Nat, (((Nat.succ n5) + n11) = n4)) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, ((n10 + n11) = n9)))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n15) = n2)) → ((∃ n15 : Nat, (((Nat.succ n5) + n15) = n4)) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → (∃ n15 : Nat, (((n2 + n3) + n15) = (n11 + n12)))))))))))))))))))))))))))))) :=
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
