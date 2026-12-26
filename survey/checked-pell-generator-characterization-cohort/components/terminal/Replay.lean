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
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
= 24 0
imp 108 9
all 109
imp 110 9
* 5 25
s 112
+ 113 3
= 114 55
imp 115 9
all 116
imp 117 9
+ 60 112
= 39 119
imp 120 9
all 121
imp 122 9
imp 123 9
imp 118 124
imp 125 9
imp 48 126
imp 111 127
all 128
all 129
= 74 7
imp 131 9
all 132
imp 133 9
+ 14 32
= 13 135
imp 136 9
all 137
imp 138 9
imp 139 9
imp 134 140
imp 141 9
imp 142 9
imp 130 143
imp 144 9
imp 145 9
imp 22 146
imp 147 9
imp 148 9
all 149
imp 150 9
imp 151 9
all 152
imp 153 9
= 3 1
imp 154 155
all 156
all 157
= 24 49
imp 159 9
all 160
imp 161 9
v n8
* 5 163
s 164
+ 165 3
= 166 55
imp 167 9
all 168
imp 169 9
+ 60 164
= 39 171
imp 172 9
all 173
imp 174 9
imp 175 9
imp 170 176
imp 177 9
imp 48 178
imp 162 179
all 180
all 181
+ 75 3
v n5
s 184
* 185 5
s 186
= 183 187
imp 188 9
all 189
imp 190 9
* 3 187
+ 192 39
= 13 193
imp 194 9
all 195
imp 196 9
imp 197 9
imp 191 198
imp 199 9
imp 200 9
imp 182 201
imp 202 9
imp 203 9
imp 22 204
imp 205 9
imp 206 9
all 207
imp 208 9
imp 209 9
all 210
imp 211 9
s 49
= 24 213
imp 214 9
all 215
imp 216 9
imp 217 179
all 218
all 219
s 185
* 221 5
s 222
= 74 223
imp 224 9
all 225
imp 226 9
* 3 223
+ 228 32
= 13 229
imp 230 9
all 231
imp 232 9
imp 233 9
imp 227 234
imp 235 9
imp 236 9
imp 220 237
imp 238 9
imp 239 9
imp 22 240
imp 241 9
imp 242 9
all 243
imp 244 9
imp 245 9
all 246
imp 247 9
* 5 32
= 3 249
imp 248 250
imp 212 251
all 252
all 253
all 254
all 255
imp 256 9
imp 158 257
imp 258 9
imp 259 9
imp 107 260
imp 261 9
+ 1 3
= 263 13
imp 264 9
all 265
imp 266 9
* 3 3
= 13 268
imp 269 9
all 270
s 2
s 272
* 273 49
+ 274 2
* 275 275
* 275 276
* 275 277
s 278
= 24 279
imp 280 9
all 281
imp 282 9
* 5 272
s 284
+ 285 3
= 286 55
imp 287 9
all 288
imp 289 9
+ 60 284
= 39 291
imp 292 9
all 293
imp 294 9
imp 295 9
imp 290 296
imp 297 9
imp 48 298
imp 283 299
all 300
all 301
* 273 184
+ 303 2
* 304 304
* 304 305
* 304 306
s 307
s 308
* 309 5
s 310
= 74 311
imp 312 9
all 313
imp 314 9
* 3 311
+ 316 32
= 13 317
imp 318 9
all 319
imp 320 9
imp 321 9
imp 315 322
imp 323 9
imp 324 9
imp 302 325
imp 326 9
imp 327 9
imp 22 328
imp 329 9
imp 330 9
all 331
imp 332 9
imp 333 9
all 334
imp 335 9
= 24 184
imp 337 9
all 338
imp 339 9
s 273
+ 274 341
* 5 342
s 343
+ 344 3
= 345 55
imp 346 9
all 347
imp 348 9
+ 60 343
= 39 350
imp 351 9
all 352
imp 353 9
imp 354 9
imp 349 355
imp 356 9
imp 48 357
imp 340 358
all 359
all 360
* 73 5
s 362
= 183 363
imp 364 9
all 365
imp 366 9
* 3 363
+ 368 39
= 13 369
imp 370 9
all 371
imp 372 9
imp 373 9
imp 367 374
imp 375 9
imp 376 9
imp 361 377
imp 378 9
imp 379 9
imp 22 380
imp 381 9
imp 382 9
all 383
imp 384 9
imp 385 9
all 386
imp 387 9
imp 388 9
imp 336 389
imp 390 9
imp 391 9
all 392
imp 393 9
+ 13 3
* 39 39
* 2 39
+ 396 397
+ 398 2
* 32 32
* 399 400
= 395 401
imp 402 9
all 403
imp 404 9
+ 5 3
= 406 401
imp 407 9
all 408
imp 409 9
= 4 13
imp 411 9
all 412
imp 413 9
= 263 5
imp 415 9
all 416
imp 417 9
* 5 5
* 32 268
+ 420 1
= 419 421
imp 422 9
imp 418 423
imp 424 9
* 184 268
+ 426 1
= 419 427
imp 428 9
imp 418 429
imp 430 9
imp 431 9
all 432
imp 433 9
+ 32 3
= 435 5
imp 436 9
all 437
imp 438 9
imp 434 439
all 440
imp 441 9
imp 425 442
imp 443 9
imp 444 9
imp 414 445
imp 446 9
imp 447 9
imp 410 448
imp 449 9
imp 450 9
imp 405 451
imp 452 9
imp 453 9
all 454
imp 455 9
imp 456 9
all 457
imp 458 9
imp 394 459
imp 271 460
imp 267 461
all 462
all 463
* 13 268
+ 465 1
= 419 466
* 0 0
+ 419 468
* 13 0
* 0 3
+ 470 471
* 472 3
* 13 3
+ 468 474
* 475 0
+ 473 476
+ 469 477
+ 478 0
* 0 5
* 5 0
+ 480 481
* 475 3
* 472 0
+ 483 484
+ 482 485
+ 486 1
= 479 487
* 5 3
+ 489 468
* 3 0
+ 480 491
+ 490 492
+ 493 0
+ 471 481
* 3 5
+ 496 468
+ 495 497
+ 498 0
= 494 499
+ 474 468
* 501 0
+ 471 470
* 503 3
+ 502 504
+ 469 505
+ 506 0
* 503 0
* 501 3
+ 508 509
+ 482 510
+ 511 1
= 507 512
+ 481 471
+ 514 497
+ 515 0
+ 468 489
+ 517 492
+ 518 0
= 516 519
imp 520 9
imp 513 521
imp 522 9
imp 523 9
imp 500 524
imp 525 9
imp 526 9
imp 488 527
imp 528 9
imp 467 529
all 530
all 531
all 532
* 32 13
= 534 0
= 489 0
* 13 13
+ 400 537
* 39 3
+ 539 480
* 540 5
* 39 5
+ 471 542
* 543 3
+ 541 544
+ 538 545
+ 546 0
* 13 32
+ 548 534
* 543 5
* 540 3
+ 550 551
+ 549 552
+ 553 1
= 547 554
+ 32 13
* 556 556
* 406 406
* 39 558
+ 559 1
= 557 560
imp 555 561
imp 536 562
imp 535 563
all 564
all 565
all 566
all 567
all 568
imp 467 418
imp 414 570
all 571
all 572
all 573
imp 574 9
imp 569 575
imp 576 9
imp 577 9
imp 533 578
imp 579 9
imp 580 9
imp 464 581
imp 582 9
imp 583 9
imp 262 584
imp 585 9
+ 1 0
* 587 587
+ 588 1
+ 0 0
* 590 590
+ 591 0
+ 589 592
* 593 593
+ 594 589
s 595
+ 596 3
= 597 7
imp 598 9
all 599
imp 600 9
+ 14 595
= 13 602
imp 603 9
all 604
imp 605 9
imp 606 9
imp 601 607
imp 608 9
+ 25 184
* 610 610
+ 611 25
+ 39 32
* 613 613
+ 614 39
+ 612 615
* 616 616
+ 617 612
s 618
+ 619 3
= 620 7
imp 621 9
all 622
imp 623 9
+ 14 618
= 13 625
imp 626 9
all 627
imp 628 9
imp 629 9
imp 624 630
imp 631 9
= 74 0
imp 633 9
all 634
imp 635 9
* 73 39
s 637
= 24 638
imp 639 9
all 640
imp 641 9
* 3 638
+ 643 13
= 184 644
imp 645 9
all 646
imp 647 9
imp 648 9
imp 642 649
imp 650 9
s 73
* 652 39
s 653
= 31 654
imp 655 9
all 656
imp 657 9
* 3 654
+ 659 5
= 184 660
imp 661 9
all 662
imp 663 9
imp 664 9
imp 658 665
imp 666 9
v n9
+ 49 25
* 669 669
+ 670 49
+ 184 39
* 672 672
+ 673 184
+ 671 674
* 675 675
+ 676 671
= 668 677
+ 557 32
+ 558 5
+ 679 680
* 681 681
+ 682 679
= 163 683
v n20
* 49 685
v n19
* 25 687
+ 686 688
v n22
v n18
* 184 691
v n17
* 39 693
+ 692 694
* 690 695
v n21
* 39 691
* 184 693
+ 698 699
* 697 700
+ 696 701
+ 689 702
+ 703 13
* 25 685
* 49 687
+ 705 706
* 697 695
* 690 700
+ 708 709
+ 707 710
+ 711 32
= 704 712
* 49 691
* 25 693
+ 714 715
* 184 685
* 39 687
+ 717 718
+ 716 719
+ 720 3
* 25 691
* 49 693
+ 722 723
* 39 685
* 184 687
+ 725 726
+ 724 727
+ 728 5
= 721 729
imp 730 9
imp 536 731
imp 732 9
imp 733 9
imp 713 734
imp 735 9
imp 736 9
imp 535 737
imp 738 9
imp 739 9
imp 684 740
imp 741 9
imp 742 9
imp 678 743
imp 744 9
imp 745 9
all 746
imp 747 9
imp 748 9
all 749
imp 750 9
imp 751 9
all 752
imp 753 9
imp 754 9
all 755
imp 756 9
imp 757 9
all 758
imp 759 9
imp 760 9
all 761
imp 762 9
imp 763 9
all 764
imp 765 9
imp 766 9
all 767
imp 768 9
imp 667 769
imp 651 770
imp 636 771
all 772
all 773
all 774
imp 775 9
imp 632 776
imp 777 9
imp 778 9
imp 609 779
imp 780 9
imp 781 9
all 782
imp 783 9
imp 784 9
all 785
imp 786 9
= 1 32
= 0 13
= 0 5
= 0 3
imp 791 9
imp 790 792
imp 793 9
imp 794 9
imp 789 795
imp 796 9
imp 797 9
imp 788 798
imp 799 9
imp 787 800
all 801
all 802
all 803
all 804
all 805
all 806
all 807
all 808
all 809
all 810
* 213 5
s 812
= 620 813
imp 814 9
all 815
imp 816 9
* 3 813
+ 818 618
= 13 819
imp 820 9
all 821
imp 822 9
imp 823 9
imp 817 824
imp 825 9
v n10
= 74 827
imp 828 9
all 829
imp 830 9
* 49 697
+ 832 705
v n23
+ 726 698
* 834 835
+ 718 692
* 690 837
+ 836 838
+ 833 839
+ 840 13
* 25 697
+ 842 686
* 690 835
* 834 837
+ 844 845
+ 843 846
+ 847 32
= 841 848
+ 706 722
* 184 697
+ 851 725
+ 850 852
+ 853 3
+ 688 714
* 39 697
+ 856 717
+ 855 857
+ 858 5
= 854 859
imp 860 9
imp 536 861
imp 862 9
imp 863 9
imp 849 864
imp 865 9
imp 866 9
imp 535 867
imp 868 9
imp 869 9
imp 684 870
imp 871 9
imp 872 9
imp 678 873
imp 874 9
imp 875 9
all 876
imp 877 9
imp 878 9
all 879
imp 880 9
imp 881 9
all 882
imp 883 9
imp 884 9
all 885
imp 886 9
imp 887 9
all 888
imp 889 9
imp 890 9
all 891
imp 892 9
imp 893 9
all 894
imp 895 9
imp 896 9
all 897
imp 898 9
imp 667 899
imp 651 900
imp 831 901
all 902
all 903
all 904
imp 905 9
imp 826 906
imp 907 9
imp 908 9
imp 609 909
imp 910 9
imp 911 9
all 912
imp 913 9
imp 914 9
all 915
imp 916 9
imp 917 9
all 918
imp 919 9
imp 920 9
all 921
imp 922 9
imp 923 9
all 924
imp 925 9
imp 926 9
all 927
imp 928 9
all 929
all 930
all 931
all 932
all 933
all 934
all 935
+ 827 668
* 937 937
+ 938 827
+ 163 49
* 940 940
+ 941 163
+ 939 942
* 943 943
+ 944 939
s 945
+ 946 3
v n11
s 948
* 949 5
s 950
= 947 951
imp 952 9
all 953
imp 954 9
* 3 951
+ 956 945
= 13 957
imp 958 9
all 959
imp 960 9
imp 961 9
imp 955 962
imp 963 9
v n14
= 74 965
imp 966 9
all 967
imp 968 9
v n25
* 49 970
v n24
* 25 972
+ 971 973
v n27
* 184 834
* 39 690
+ 976 977
* 975 978
v n26
* 39 834
* 184 690
+ 981 982
* 980 983
+ 979 984
+ 974 985
+ 986 13
* 25 970
* 49 972
+ 988 989
* 980 978
* 975 983
+ 991 992
+ 990 993
+ 994 32
= 987 995
* 49 834
* 25 690
+ 997 998
* 184 970
* 39 972
+ 1000 1001
+ 999 1002
+ 1003 3
* 25 834
* 49 690
+ 1005 1006
* 39 970
* 184 972
+ 1008 1009
+ 1007 1010
+ 1011 5
= 1004 1012
imp 1013 9
imp 536 1014
imp 1015 9
imp 1016 9
imp 996 1017
imp 1018 9
imp 1019 9
imp 535 1020
imp 1021 9
imp 1022 9
imp 684 1023
imp 1024 9
imp 1025 9
imp 678 1026
imp 1027 9
imp 1028 9
all 1029
imp 1030 9
imp 1031 9
all 1032
imp 1033 9
imp 1034 9
all 1035
imp 1036 9
imp 1037 9
all 1038
imp 1039 9
imp 1040 9
all 1041
imp 1042 9
imp 1043 9
all 1044
imp 1045 9
imp 1046 9
all 1047
imp 1048 9
imp 1049 9
all 1050
imp 1051 9
imp 667 1052
imp 651 1053
imp 969 1054
all 1055
all 1056
all 1057
imp 1058 9
imp 964 1059
imp 1060 9
imp 1061 9
imp 609 1062
imp 1063 9
imp 1064 9
all 1065
imp 1066 9
imp 1067 9
all 1068
imp 1069 9
= 620 951
imp 1071 9
all 1072
imp 1073 9
+ 956 618
= 13 1075
imp 1076 9
all 1077
imp 1078 9
imp 1079 9
imp 1074 1080
imp 1081 9
imp 1082 1059
imp 1083 9
imp 1084 9
imp 609 1085
imp 1086 9
imp 1087 9
all 1088
imp 1089 9
imp 1090 9
all 1091
imp 1092 9
= 49 32
= 25 13
= 184 5
= 39 3
imp 1097 9
imp 1096 1098
imp 1099 9
imp 1100 9
imp 1095 1101
imp 1102 9
imp 1103 9
imp 1094 1104
imp 1105 9
imp 1093 1106
imp 1070 1107
all 1108
all 1109
all 1110
all 1111
all 1112
all 1113
all 1114
all 1115
all 1116
all 1117
all 1118
all 1119
all 1120
all 1121
all 1122
s 949
* 1124 5
s 1125
= 620 1126
imp 1127 9
all 1128
imp 1129 9
* 3 1126
+ 1131 618
= 13 1132
imp 1133 9
all 1134
imp 1135 9
imp 1136 9
imp 1130 1137
imp 1138 9
s 965
= 74 1140
imp 1141 9
all 1142
imp 1143 9
imp 1144 1054
all 1145
all 1146
all 1147
imp 1148 9
imp 1139 1149
imp 1150 9
imp 1151 9
imp 609 1152
imp 1153 9
imp 1154 9
all 1155
imp 1156 9
imp 1157 9
all 1158
imp 1159 9
v n12
* 49 1161
* 25 948
+ 1162 1163
* 184 827
* 39 668
+ 1165 1166
* 965 1167
v n13
* 39 827
* 184 668
+ 1170 1171
* 1169 1172
+ 1168 1173
+ 1164 1174
+ 1175 13
* 25 1161
* 49 948
+ 1177 1178
* 1169 1167
* 965 1172
+ 1180 1181
+ 1179 1182
+ 1183 32
= 1176 1184
* 49 827
* 25 668
+ 1186 1187
* 184 1161
* 39 948
+ 1189 1190
+ 1188 1191
+ 1192 3
* 25 827
* 49 668
+ 1194 1195
* 39 1161
* 184 948
+ 1197 1198
+ 1196 1199
+ 1200 5
= 1193 1201
imp 1202 9
imp 536 1203
imp 1204 9
imp 1205 9
imp 1185 1206
imp 1207 9
imp 1208 9
imp 535 1209
imp 1210 9
imp 1160 1211
imp 1070 1212
all 1213
all 1214
all 1215
all 1216
all 1217
all 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
all 1226
all 1227
* 184 39
= 1229 0
+ 419 268
* 39 1231
+ 496 489
* 184 1233
+ 1232 1234
+ 538 1235
+ 1236 0
* 184 1231
* 39 1233
+ 1238 1239
+ 549 1240
+ 1241 1
= 1237 1242
* 668 1231
* 827 1233
+ 1244 1245
+ 538 1246
+ 1247 0
* 827 1231
* 668 1233
+ 1249 1250
+ 549 1251
+ 1252 1
= 1248 1253
imp 1254 9
imp 536 1255
imp 1256 9
imp 1257 9
imp 535 1258
imp 1259 9
imp 917 1260
all 1261
all 1262
all 1263
all 1264
all 1265
imp 1243 1266
imp 536 1267
imp 535 1268
imp 1230 1269
all 1270
all 1271
all 1272
all 1273
all 1274
all 1275
= 74 39
imp 1277 9
all 1278
imp 1279 9
imp 917 1280
all 1281
all 1282
all 1283
all 1284
all 1285
imp 1280 1286
imp 1243 1287
imp 536 1288
imp 535 1289
imp 1230 1290
all 1291
all 1292
all 1293
all 1294
all 1295
all 1296
= 31 13
imp 1298 9
all 1299
imp 1300 9
s 213
* 1302 5
s 1303
= 620 1304
imp 1305 9
all 1306
imp 1307 9
* 3 1304
+ 1309 618
= 13 1310
imp 1311 9
all 1312
imp 1313 9
imp 1314 9
imp 1308 1315
imp 1316 9
s 827
= 74 1318
imp 1319 9
all 1320
imp 1321 9
imp 1322 901
all 1323
all 1324
all 1325
imp 1326 9
imp 1317 1327
imp 1328 9
imp 1329 9
imp 609 1330
imp 1331 9
imp 1332 9
all 1333
imp 1334 9
imp 1335 9
all 1336
imp 1337 9
imp 1338 1301
all 1339
all 1340
all 1341
all 1342
all 1343
imp 1301 1344
imp 1280 1345
imp 1243 1346
imp 536 1347
imp 535 1348
imp 1230 1349
all 1350
all 1351
all 1352
all 1353
all 1354
all 1355
imp 1356 9
imp 1297 1357
imp 1358 9
imp 1359 9
imp 1276 1360
imp 1361 9
imp 1362 9
imp 1228 1363
imp 1364 9
imp 1365 9
imp 1123 1366
imp 1367 9
imp 1368 9
imp 936 1369
imp 1370 9
imp 1371 9
imp 811 1372
imp 1373 9
* 668 163
= 1375 0
* 49 25
= 1377 0
* 49 49
* 25 25
+ 1379 1380
* 184 184
+ 1382 396
* 163 1383
* 39 184
+ 1385 1229
* 668 1386
+ 1384 1387
+ 1381 1388
+ 1389 0
* 25 49
+ 1391 1377
* 668 1383
* 163 1386
+ 1393 1394
+ 1392 1395
+ 1396 1
= 1390 1397
+ 1 49
s 1399
+ 1400 3
= 1401 163
imp 1402 9
all 1403
imp 1404 9
+ 185 3
= 1406 25
imp 1407 9
all 1408
imp 1409 9
* 1161 1231
* 1169 1233
+ 1411 1412
+ 538 1413
+ 1414 0
* 1169 1231
* 1161 1233
+ 1416 1417
+ 549 1418
+ 1419 1
= 1415 1420
+ 1 32
s 1422
+ 1423 3
= 1424 39
imp 1425 9
all 1426
imp 1427 9
+ 1161 948
+ 1429 3
= 1430 613
imp 1431 9
all 1432
imp 1433 9
imp 1428 1434
imp 1421 1435
imp 536 1436
imp 535 1437
all 1438
all 1439
all 1440
all 1441
imp 1442 9
imp 1410 1443
imp 1444 9
imp 1445 9
imp 1405 1446
imp 1447 9
* 163 1231
+ 1449 1250
+ 538 1450
+ 1451 0
* 163 1233
+ 1244 1453
+ 549 1454
+ 1455 1
= 1452 1456
= 406 672
imp 1458 9
all 1459
imp 1460 9
+ 669 0
* 1462 1462
+ 1463 669
+ 672 0
* 1465 1465
+ 1466 672
+ 1464 1467
* 1468 1468
+ 1469 1464
s 1470
+ 1471 3
= 1472 363
imp 1473 9
all 1474
imp 1475 9
+ 368 1470
= 13 1477
imp 1478 9
all 1479
imp 1480 9
imp 1481 9
imp 1476 1482
imp 1483 9
= 74 25
imp 1485 9
all 1486
imp 1487 9
imp 1488 901
all 1489
all 1490
all 1491
imp 1492 9
imp 1484 1493
imp 1494 9
imp 1495 9
imp 609 1496
imp 1497 9
imp 1498 9
all 1499
imp 1500 9
imp 1501 9
all 1502
imp 1503 9
= 39 613
= 32 0
+ 13 5
= 13 1507
= 5 0
imp 1509 9
imp 1508 1510
imp 1511 9
imp 1512 9
imp 1506 1513
imp 1514 9
imp 1515 9
imp 1505 1516
imp 1517 9
imp 1518 9
= 13 0
= 5 1507
imp 1521 9
imp 1520 1522
imp 1523 9
imp 1524 9
imp 1506 1525
imp 1526 9
imp 1527 9
imp 1505 1528
imp 1529 9
imp 1530 9
= 39 0
= 32 613
imp 1533 1525
imp 1534 9
imp 1535 9
imp 1532 1536
imp 1537 9
imp 1538 9
imp 1533 1513
imp 1540 9
imp 1541 9
imp 1532 1542
imp 1543 9
imp 1539 1544
imp 1531 1545
imp 1519 1546
imp 1547 9
imp 1504 1548
imp 1549 9
imp 1550 9
imp 1461 1551
imp 1552 9
imp 1553 9
all 1554
imp 1555 9
imp 1457 1556
imp 536 1557
imp 535 1558
imp 1448 1559
imp 1398 1560
imp 1230 1561
imp 1378 1562
imp 1376 1563
all 1564
all 1565
all 1566
all 1567
all 1568
all 1569
all 1570
all 1571
all 1572
all 1573
imp 1574 9
imp 1374 1575
imp 1576 9
s 163
* 1578 5
s 1579
= 620 1580
imp 1581 9
all 1582
imp 1583 9
* 3 1580
+ 1585 618
= 13 1586
imp 1587 9
all 1588
imp 1589 9
imp 1590 9
imp 1584 1591
imp 1592 9
= 74 948
imp 1594 9
all 1595
imp 1596 9
* 49 980
+ 1598 988
v n28
+ 1009 981
* 1600 1601
+ 1001 976
* 975 1603
+ 1602 1604
+ 1599 1605
+ 1606 13
* 25 980
+ 1608 971
* 975 1601
* 1600 1603
+ 1610 1611
+ 1609 1612
+ 1613 32
= 1607 1614
+ 989 1005
* 184 980
+ 1617 1008
+ 1616 1618
+ 1619 3
+ 973 997
* 39 980
+ 1622 1000
+ 1621 1623
+ 1624 5
= 1620 1625
imp 1626 9
imp 536 1627
imp 1628 9
imp 1629 9
imp 1615 1630
imp 1631 9
imp 1632 9
imp 535 1633
imp 1634 9
imp 1635 9
imp 684 1636
imp 1637 9
imp 1638 9
imp 678 1639
imp 1640 9
imp 1641 9
all 1642
imp 1643 9
imp 1644 9
all 1645
imp 1646 9
imp 1647 9
all 1648
imp 1649 9
imp 1650 9
all 1651
imp 1652 9
imp 1653 9
all 1654
imp 1655 9
imp 1656 9
all 1657
imp 1658 9
imp 1659 9
all 1660
imp 1661 9
imp 1662 9
all 1663
imp 1664 9
imp 667 1665
imp 651 1666
imp 1597 1667
all 1668
all 1669
all 1670
imp 1671 9
imp 1593 1672
imp 1673 9
imp 1674 9
imp 609 1675
imp 1676 9
imp 1677 9
all 1678
imp 1679 9
imp 1680 9
all 1681
imp 1682 9
imp 1532 1683
= 184 0
= 263 184
imp 1686 9
all 1687
imp 1688 9
v n30
* 49 1690
v n29
* 25 1692
+ 1691 1693
v n32
* 184 1600
* 39 975
+ 1696 1697
* 1695 1698
v n31
* 39 1600
* 184 975
+ 1701 1702
* 1700 1703
+ 1699 1704
+ 1694 1705
+ 1706 13
* 25 1690
* 49 1692
+ 1708 1709
* 1700 1698
* 1695 1703
+ 1711 1712
+ 1710 1713
+ 1714 32
= 1707 1715
* 49 1600
* 25 975
+ 1717 1718
* 184 1690
* 39 1692
+ 1720 1721
+ 1719 1722
+ 1723 3
* 25 1600
* 49 975
+ 1725 1726
* 39 1690
* 184 1692
+ 1728 1729
+ 1727 1730
+ 1731 5
= 1724 1732
imp 1733 9
imp 536 1734
imp 1735 9
imp 1736 9
imp 1716 1737
imp 1738 9
imp 1739 9
imp 535 1740
imp 1741 9
imp 1742 9
imp 684 1743
imp 1744 9
imp 1745 9
imp 678 1746
imp 1747 9
imp 1748 9
all 1749
imp 1750 9
imp 1751 9
all 1752
imp 1753 9
imp 1754 9
all 1755
imp 1756 9
imp 1757 9
all 1758
imp 1759 9
imp 1760 9
all 1761
imp 1762 9
imp 1763 9
all 1764
imp 1765 9
imp 1766 9
all 1767
imp 1768 9
imp 1769 9
all 1770
imp 1771 9
imp 667 1772
imp 651 1773
imp 969 1774
all 1775
all 1776
all 1777
imp 1778 9
imp 1082 1779
imp 1780 9
imp 1781 9
imp 609 1782
imp 1783 9
imp 1784 9
all 1785
imp 1786 9
imp 1787 9
all 1788
imp 1789 9
= 184 3
= 39 5
imp 1792 9
imp 1791 1793
imp 1794 9
imp 1795 9
imp 1095 1796
imp 1797 9
imp 1798 9
imp 1094 1799
imp 1800 9
imp 1790 1801
all 1802
all 1803
all 1804
all 1805
imp 1689 1806
imp 1685 1807
imp 1808 9
imp 1684 1809
imp 1810 9
= 668 32
= 163 13
= 49 5
= 25 3
imp 1815 9
imp 1814 1816
imp 1817 9
imp 1818 9
imp 1813 1819
imp 1820 9
imp 1821 9
imp 1812 1822
imp 1823 9
imp 1824 9
= 668 13
= 163 32
= 49 3
= 25 5
imp 1829 9
imp 1828 1830
imp 1831 9
imp 1832 9
imp 1827 1833
imp 1834 9
imp 1835 9
imp 1826 1836
imp 1837 9
imp 1825 1838
imp 1839 9
imp 1811 1840
imp 1841 9
imp 1842 9
imp 1230 1843
imp 1844 9
imp 1845 9
all 1846
imp 1847 9
imp 1848 9
all 1849
imp 1850 9
imp 1851 9
all 1852
imp 1853 9
imp 1854 9
all 1855
imp 1856 9
imp 1857 9
all 1858
imp 1859 9
imp 1860 9
all 1861
imp 1862 9
imp 1457 1863
imp 536 1864
imp 535 1865
all 1866
all 1867
all 1868
all 1869
imp 1870 9
imp 1301 1871
imp 1872 9
imp 1873 9
imp 1428 1874
imp 1875 9
+ 940 3
= 1877 613
imp 1878 9
all 1879
imp 1880 9
imp 1428 1881
imp 1457 1882
imp 536 1883
imp 535 1884
all 1885
all 1886
all 1887
all 1888
imp 1889 9
imp 1301 1890
imp 1891 9
imp 1892 9
imp 1428 1893
imp 1894 9
imp 1876 1895
imp 1243 1896
imp 536 1897
imp 535 1898
imp 1230 1899
all 1900
all 1901
all 1902
all 1903
all 1904
all 1905
imp 1895 1876
imp 1243 1907
imp 536 1908
imp 535 1909
imp 1230 1910
all 1911
all 1912
all 1913
all 1914
all 1915
all 1916
imp 1597 1774
all 1918
all 1919
all 1920
imp 1921 9
imp 1593 1922
imp 1923 9
imp 1924 9
imp 609 1925
imp 1926 9
imp 1927 9
all 1928
imp 1929 9
imp 1930 9
all 1931
imp 1932 9
imp 1532 1933
v n34
* 49 1935
v n33
* 25 1937
+ 1936 1938
v n36
* 184 1695
* 39 1700
+ 1941 1942
* 1940 1943
v n35
* 39 1695
* 184 1700
+ 1946 1947
* 1945 1948
+ 1944 1949
+ 1939 1950
+ 1951 13
* 25 1935
* 49 1937
+ 1953 1954
* 1945 1943
* 1940 1948
+ 1956 1957
+ 1955 1958
+ 1959 32
= 1952 1960
* 49 1695
* 25 1700
+ 1962 1963
* 184 1935
* 39 1937
+ 1965 1966
+ 1964 1967
+ 1968 3
* 25 1695
* 49 1700
+ 1970 1971
* 39 1935
* 184 1937
+ 1973 1974
+ 1972 1975
+ 1976 5
= 1969 1977
imp 1978 9
imp 536 1979
imp 1980 9
imp 1981 9
imp 1961 1982
imp 1983 9
imp 1984 9
imp 535 1985
imp 1986 9
imp 1987 9
imp 684 1988
imp 1989 9
imp 1990 9
imp 678 1991
imp 1992 9
imp 1993 9
all 1994
imp 1995 9
imp 1996 9
all 1997
imp 1998 9
imp 1999 9
all 2000
imp 2001 9
imp 2002 9
all 2003
imp 2004 9
imp 2005 9
all 2006
imp 2007 9
imp 2008 9
all 2009
imp 2010 9
imp 2011 9
all 2012
imp 2013 9
imp 2014 9
all 2015
imp 2016 9
imp 667 2017
imp 651 2018
imp 969 2019
all 2020
all 2021
all 2022
imp 2023 9
imp 1082 2024
imp 2025 9
imp 2026 9
imp 609 2027
imp 2028 9
imp 2029 9
all 2030
imp 2031 9
imp 2032 9
all 2033
imp 2034 9
imp 2035 1801
all 2036
all 2037
all 2038
all 2039
imp 1689 2040
imp 1685 2041
imp 2042 9
imp 1934 2043
imp 2044 9
imp 2045 1840
imp 2046 9
imp 2047 9
imp 1230 2048
imp 2049 9
imp 2050 9
all 2051
imp 2052 9
imp 2053 9
all 2054
imp 2055 9
imp 2056 9
all 2057
imp 2058 9
imp 2059 9
all 2060
imp 2061 9
imp 2062 9
all 2063
imp 2064 9
imp 2065 9
all 2066
imp 2067 9
imp 1421 2068
imp 536 2069
imp 535 2070
all 2071
all 2072
all 2073
all 2074
imp 2075 9
imp 1410 2076
imp 2077 9
imp 2078 9
imp 1405 2079
imp 2080 9
* 1695 1601
* 1700 1603
+ 2082 2083
+ 1599 2084
+ 2085 13
* 1700 1601
* 1695 1603
+ 2087 2088
+ 1609 2089
+ 2090 32
= 2086 2091
imp 2092 1630
imp 2093 9
imp 2094 9
imp 535 2095
imp 2096 9
imp 2097 9
imp 684 2098
imp 2099 9
imp 2100 9
imp 678 2101
imp 2102 9
imp 2103 9
all 2104
imp 2105 9
imp 2106 9
all 2107
imp 2108 9
imp 2109 9
all 2110
imp 2111 9
imp 2112 9
all 2113
imp 2114 9
imp 2115 9
all 2116
imp 2117 9
imp 2118 9
all 2119
imp 2120 9
imp 2121 9
all 2122
imp 2123 9
imp 2124 9
all 2125
imp 2126 9
imp 667 2127
imp 651 2128
imp 1597 2129
all 2130
all 2131
all 2132
imp 2133 9
imp 1593 2134
imp 2135 9
imp 2136 9
imp 609 2137
imp 2138 9
imp 2139 9
all 2140
imp 2141 9
imp 2142 9
all 2143
imp 2144 9
imp 1532 2145
* 1940 1698
* 1945 1703
+ 2147 2148
+ 1694 2149
+ 2150 13
* 1945 1698
* 1940 1703
+ 2152 2153
+ 1710 2154
+ 2155 32
= 2151 2156
imp 2157 1737
imp 2158 9
imp 2159 9
imp 535 2160
imp 2161 9
imp 2162 9
imp 684 2163
imp 2164 9
imp 2165 9
imp 678 2166
imp 2167 9
imp 2168 9
all 2169
imp 2170 9
imp 2171 9
all 2172
imp 2173 9
imp 2174 9
all 2175
imp 2176 9
imp 2177 9
all 2178
imp 2179 9
imp 2180 9
all 2181
imp 2182 9
imp 2183 9
all 2184
imp 2185 9
imp 2186 9
all 2187
imp 2188 9
imp 2189 9
all 2190
imp 2191 9
imp 667 2192
imp 651 2193
imp 969 2194
all 2195
all 2196
all 2197
imp 2198 9
imp 1082 2199
imp 2200 9
imp 2201 9
imp 609 2202
imp 2203 9
imp 2204 9
all 2205
imp 2206 9
imp 2207 9
all 2208
imp 2209 9
imp 2210 1801
all 2211
all 2212
all 2213
all 2214
imp 1689 2215
imp 1685 2216
imp 2217 9
imp 2146 2218
imp 2219 9
imp 2220 1840
imp 2221 9
imp 2222 9
imp 1230 2223
imp 2224 9
imp 2225 9
all 2226
imp 2227 9
imp 2228 9
all 2229
imp 2230 9
imp 2231 9
all 2232
imp 2233 9
imp 2234 9
all 2235
imp 2236 9
imp 2237 9
all 2238
imp 2239 9
imp 2240 9
all 2241
imp 2242 9
imp 1421 2243
imp 536 2244
imp 535 2245
all 2246
all 2247
all 2248
all 2249
imp 2250 9
imp 1301 2251
imp 2252 9
imp 2253 9
imp 1428 2254
imp 2255 9
imp 2256 1106
imp 2081 2257
imp 1457 2258
imp 536 2259
imp 535 2260
imp 1398 2261
imp 1230 2262
imp 1378 2263
imp 1376 2264
all 2265
all 2266
all 2267
all 2268
all 2269
all 2270
all 2271
all 2272
all 2273
all 2274
= 481 0
= 491 0
+ 268 468
* 0 2278
+ 471 491
* 32 2280
+ 2279 2281
+ 469 2282
+ 2283 0
* 32 2278
* 0 2280
+ 2285 2286
+ 482 2287
+ 2288 1
= 2284 2289
s 587
+ 2291 3
= 2292 13
imp 2293 9
all 2294
imp 2295 9
* 0 1231
* 49 1233
+ 2297 2298
+ 538 2299
+ 2300 0
* 49 1231
* 0 1233
+ 2302 2303
+ 549 2304
+ 2305 1
= 2301 2306
* 25 0
+ 989 2308
* 39 0
+ 976 2310
* 980 2311
* 184 0
+ 981 2313
* 0 2314
+ 2312 2315
+ 2309 2316
+ 2317 13
* 49 0
+ 973 2319
* 0 2311
* 980 2314
+ 2321 2322
+ 2320 2323
+ 2324 32
= 2318 2325
+ 997 2308
+ 1009 2310
+ 2327 2328
+ 2329 3
+ 1005 2319
+ 1001 2313
+ 2331 2332
+ 2333 5
= 2330 2334
imp 2335 9
imp 536 2336
imp 2337 9
imp 2338 9
imp 2326 2339
imp 2340 9
imp 2341 9
imp 535 2342
imp 2343 9
imp 2344 9
imp 684 2345
imp 2346 9
imp 2347 9
imp 678 2348
imp 2349 9
imp 2350 9
all 2351
imp 2352 9
imp 2353 9
all 2354
imp 2355 9
imp 2356 9
all 2357
imp 2358 9
imp 2359 9
all 2360
imp 2361 9
imp 2362 9
all 2363
imp 2364 9
imp 2365 9
all 2366
imp 2367 9
imp 2368 9
all 2369
imp 2370 9
imp 2371 9
all 2372
imp 2373 9
imp 667 2374
imp 651 2375
imp 1597 2376
all 2377
all 2378
all 2379
imp 2380 9
imp 1593 2381
imp 2382 9
imp 2383 9
imp 609 2384
imp 2385 9
imp 2386 9
all 2387
imp 2388 9
imp 2389 9
all 2390
imp 2391 9
imp 1532 2392
+ 1717 2308
+ 1702 2310
* 1690 2395
+ 1697 2313
* 0 2397
+ 2396 2398
+ 2394 2399
+ 2400 13
+ 1725 2319
* 0 2395
* 1690 2397
+ 2403 2404
+ 2402 2405
+ 2406 32
= 2401 2407
+ 1726 2308
+ 1696 2310
+ 2409 2410
+ 2411 3
+ 1718 2319
+ 1701 2313
+ 2413 2414
+ 2415 5
= 2412 2416
imp 2417 9
imp 536 2418
imp 2419 9
imp 2420 9
imp 2408 2421
imp 2422 9
imp 2423 9
imp 535 2424
imp 2425 9
imp 2426 9
imp 684 2427
imp 2428 9
imp 2429 9
imp 678 2430
imp 2431 9
imp 2432 9
all 2433
imp 2434 9
imp 2435 9
all 2436
imp 2437 9
imp 2438 9
all 2439
imp 2440 9
imp 2441 9
all 2442
imp 2443 9
imp 2444 9
all 2445
imp 2446 9
imp 2447 9
all 2448
imp 2449 9
imp 2450 9
all 2451
imp 2452 9
imp 2453 9
all 2454
imp 2455 9
imp 667 2456
imp 651 2457
imp 969 2458
all 2459
all 2460
all 2461
imp 2462 9
imp 1082 2463
imp 2464 9
imp 2465 9
imp 609 2466
imp 2467 9
imp 2468 9
all 2469
imp 2470 9
imp 2471 9
all 2472
imp 2473 9
imp 2474 1801
all 2475
all 2476
all 2477
all 2478
imp 1689 2479
imp 1685 2480
imp 2481 9
imp 2393 2482
imp 2483 9
imp 2484 1840
imp 2485 9
imp 2486 9
imp 1230 2487
imp 2488 9
imp 2489 9
all 2490
imp 2491 9
imp 2492 9
all 2493
imp 2494 9
imp 2495 9
all 2496
imp 2497 9
imp 2498 9
all 2499
imp 2500 9
imp 2501 9
all 2502
imp 2503 9
imp 2504 9
all 2505
imp 2506 9
imp 2307 2507
imp 536 2508
imp 535 2509
all 2510
all 2511
all 2512
all 2513
imp 2514 9
imp 418 2515
imp 2516 9
imp 2517 9
imp 2296 2518
imp 2519 9
imp 2520 9
imp 2290 2521
imp 2522 9
imp 2523 9
imp 2277 2524
imp 2525 9
imp 2526 9
imp 2276 2527
imp 2528 9
* 948 1233
+ 2297 2530
+ 538 2531
+ 2532 0
* 948 1231
+ 2534 2303
+ 549 2535
+ 2536 1
= 2533 2537
* 1690 1601
* 0 1603
+ 2539 2540
+ 1599 2541
+ 2542 13
* 0 1601
* 1690 1603
+ 2544 2545
+ 1609 2546
+ 2547 32
= 2543 2548
imp 2549 1630
imp 2550 9
imp 2551 9
imp 535 2552
imp 2553 9
imp 2554 9
imp 684 2555
imp 2556 9
imp 2557 9
imp 678 2558
imp 2559 9
imp 2560 9
all 2561
imp 2562 9
imp 2563 9
all 2564
imp 2565 9
imp 2566 9
all 2567
imp 2568 9
imp 2569 9
all 2570
imp 2571 9
imp 2572 9
all 2573
imp 2574 9
imp 2575 9
all 2576
imp 2577 9
imp 2578 9
all 2579
imp 2580 9
imp 2581 9
all 2582
imp 2583 9
imp 667 2584
imp 651 2585
imp 1597 2586
all 2587
all 2588
all 2589
imp 2590 9
imp 1593 2591
imp 2592 9
imp 2593 9
imp 609 2594
imp 2595 9
imp 2596 9
all 2597
imp 2598 9
imp 2599 9
all 2600
imp 2601 9
imp 1532 2602
* 1935 1698
* 0 1703
+ 2604 2605
+ 1694 2606
+ 2607 13
* 0 1698
* 1935 1703
+ 2609 2610
+ 1710 2611
+ 2612 32
= 2608 2613
imp 2614 1737
imp 2615 9
imp 2616 9
imp 535 2617
imp 2618 9
imp 2619 9
imp 684 2620
imp 2621 9
imp 2622 9
imp 678 2623
imp 2624 9
imp 2625 9
all 2626
imp 2627 9
imp 2628 9
all 2629
imp 2630 9
imp 2631 9
all 2632
imp 2633 9
imp 2634 9
all 2635
imp 2636 9
imp 2637 9
all 2638
imp 2639 9
imp 2640 9
all 2641
imp 2642 9
imp 2643 9
all 2644
imp 2645 9
imp 2646 9
all 2647
imp 2648 9
imp 667 2649
imp 651 2650
imp 969 2651
all 2652
all 2653
all 2654
imp 2655 9
imp 1082 2656
imp 2657 9
imp 2658 9
imp 609 2659
imp 2660 9
imp 2661 9
all 2662
imp 2663 9
imp 2664 9
all 2665
imp 2666 9
imp 2667 1801
all 2668
all 2669
all 2670
all 2671
imp 1689 2672
imp 1685 2673
imp 2674 9
imp 2603 2675
imp 2676 9
imp 2677 1840
imp 2678 9
imp 2679 9
imp 1230 2680
imp 2681 9
imp 2682 9
all 2683
imp 2684 9
imp 2685 9
all 2686
imp 2687 9
imp 2688 9
all 2689
imp 2690 9
imp 2691 9
all 2692
imp 2693 9
imp 2694 9
all 2695
imp 2696 9
imp 2697 9
all 2698
imp 2699 9
imp 2538 2700
imp 536 2701
imp 535 2702
all 2703
all 2704
all 2705
all 2706
imp 2707 9
imp 1301 2708
imp 2709 9
imp 2710 9
imp 1428 2711
imp 2712 9
= 184 32
imp 1792 792
imp 2715 9
imp 2716 9
imp 789 2717
imp 2718 9
imp 2719 9
imp 2714 2720
imp 2721 9
imp 2713 2722
imp 2307 2723
imp 536 2724
imp 535 2725
all 2726
all 2727
all 2728
all 2729
imp 2730 9
imp 2529 2731
imp 2732 9
imp 2733 9
imp 410 2734
imp 2735 9
imp 2736 9
imp 405 2737
imp 2738 9
imp 2739 9
all 2740
imp 2741 9
imp 2742 9
all 2743
imp 2744 9
imp 394 2745
imp 271 2746
imp 267 2747
all 2748
all 2749
imp 2750 9
imp 2275 2751
imp 2752 9
imp 2753 9
imp 1917 2754
imp 2755 9
imp 2756 9
imp 1906 2757
imp 2758 9
imp 2759 9
imp 1577 2760
imp 2761 9
imp 2762 9
imp 586 2763
imp 2764 9
imp 2750 2765
imp 2275 2766
imp 1917 2767
imp 1906 2768
imp 1577 2769
imp 586 2770"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
= 24 0
imp 108 9
all 109
imp 110 9
* 5 25
s 112
+ 113 3
= 114 55
imp 115 9
all 116
imp 117 9
+ 60 112
= 39 119
imp 120 9
all 121
imp 122 9
imp 123 9
imp 118 124
imp 125 9
imp 48 126
imp 111 127
all 128
all 129
= 74 7
imp 131 9
all 132
imp 133 9
+ 14 32
= 13 135
imp 136 9
all 137
imp 138 9
imp 139 9
imp 134 140
imp 141 9
imp 142 9
imp 130 143
imp 144 9
imp 145 9
imp 22 146
imp 147 9
imp 148 9
all 149
imp 150 9
imp 151 9
all 152
imp 153 9
= 3 1
imp 154 155
all 156
all 157
= 24 49
imp 159 9
all 160
imp 161 9
v n8
* 5 163
s 164
+ 165 3
= 166 55
imp 167 9
all 168
imp 169 9
+ 60 164
= 39 171
imp 172 9
all 173
imp 174 9
imp 175 9
imp 170 176
imp 177 9
imp 48 178
imp 162 179
all 180
all 181
+ 75 3
v n5
s 184
* 185 5
s 186
= 183 187
imp 188 9
all 189
imp 190 9
* 3 187
+ 192 39
= 13 193
imp 194 9
all 195
imp 196 9
imp 197 9
imp 191 198
imp 199 9
imp 200 9
imp 182 201
imp 202 9
imp 203 9
imp 22 204
imp 205 9
imp 206 9
all 207
imp 208 9
imp 209 9
all 210
imp 211 9
s 49
= 24 213
imp 214 9
all 215
imp 216 9
imp 217 179
all 218
all 219
s 185
* 221 5
s 222
= 74 223
imp 224 9
all 225
imp 226 9
* 3 223
+ 228 32
= 13 229
imp 230 9
all 231
imp 232 9
imp 233 9
imp 227 234
imp 235 9
imp 236 9
imp 220 237
imp 238 9
imp 239 9
imp 22 240
imp 241 9
imp 242 9
all 243
imp 244 9
imp 245 9
all 246
imp 247 9
* 5 32
= 3 249
imp 248 250
imp 212 251
all 252
all 253
all 254
all 255
imp 256 9
imp 158 257
imp 258 9
imp 259 9
imp 107 260
imp 261 9
+ 1 3
= 263 13
imp 264 9
all 265
imp 266 9
* 3 3
= 13 268
imp 269 9
all 270
s 2
s 272
* 273 49
+ 274 2
* 275 275
* 275 276
* 275 277
s 278
= 24 279
imp 280 9
all 281
imp 282 9
* 5 272
s 284
+ 285 3
= 286 55
imp 287 9
all 288
imp 289 9
+ 60 284
= 39 291
imp 292 9
all 293
imp 294 9
imp 295 9
imp 290 296
imp 297 9
imp 48 298
imp 283 299
all 300
all 301
* 273 184
+ 303 2
* 304 304
* 304 305
* 304 306
s 307
s 308
* 309 5
s 310
= 74 311
imp 312 9
all 313
imp 314 9
* 3 311
+ 316 32
= 13 317
imp 318 9
all 319
imp 320 9
imp 321 9
imp 315 322
imp 323 9
imp 324 9
imp 302 325
imp 326 9
imp 327 9
imp 22 328
imp 329 9
imp 330 9
all 331
imp 332 9
imp 333 9
all 334
imp 335 9
= 24 184
imp 337 9
all 338
imp 339 9
s 273
+ 274 341
* 5 342
s 343
+ 344 3
= 345 55
imp 346 9
all 347
imp 348 9
+ 60 343
= 39 350
imp 351 9
all 352
imp 353 9
imp 354 9
imp 349 355
imp 356 9
imp 48 357
imp 340 358
all 359
all 360
* 73 5
s 362
= 183 363
imp 364 9
all 365
imp 366 9
* 3 363
+ 368 39
= 13 369
imp 370 9
all 371
imp 372 9
imp 373 9
imp 367 374
imp 375 9
imp 376 9
imp 361 377
imp 378 9
imp 379 9
imp 22 380
imp 381 9
imp 382 9
all 383
imp 384 9
imp 385 9
all 386
imp 387 9
imp 388 9
imp 336 389
imp 390 9
imp 391 9
all 392
imp 393 9
+ 13 3
* 39 39
* 2 39
+ 396 397
+ 398 2
* 32 32
* 399 400
= 395 401
imp 402 9
all 403
imp 404 9
+ 5 3
= 406 401
imp 407 9
all 408
imp 409 9
= 4 13
imp 411 9
all 412
imp 413 9
= 263 5
imp 415 9
all 416
imp 417 9
* 5 5
* 32 268
+ 420 1
= 419 421
imp 422 9
imp 418 423
imp 424 9
* 184 268
+ 426 1
= 419 427
imp 428 9
imp 418 429
imp 430 9
imp 431 9
all 432
imp 433 9
+ 32 3
= 435 5
imp 436 9
all 437
imp 438 9
imp 434 439
all 440
imp 441 9
imp 425 442
imp 443 9
imp 444 9
imp 414 445
imp 446 9
imp 447 9
imp 410 448
imp 449 9
imp 450 9
imp 405 451
imp 452 9
imp 453 9
all 454
imp 455 9
imp 456 9
all 457
imp 458 9
imp 394 459
imp 271 460
imp 267 461
all 462
all 463
* 13 268
+ 465 1
= 419 466
* 0 0
+ 419 468
* 13 0
* 0 3
+ 470 471
* 472 3
* 13 3
+ 468 474
* 475 0
+ 473 476
+ 469 477
+ 478 0
* 0 5
* 5 0
+ 480 481
* 475 3
* 472 0
+ 483 484
+ 482 485
+ 486 1
= 479 487
* 5 3
+ 489 468
* 3 0
+ 480 491
+ 490 492
+ 493 0
+ 471 481
* 3 5
+ 496 468
+ 495 497
+ 498 0
= 494 499
+ 474 468
* 501 0
+ 471 470
* 503 3
+ 502 504
+ 469 505
+ 506 0
* 503 0
* 501 3
+ 508 509
+ 482 510
+ 511 1
= 507 512
+ 481 471
+ 514 497
+ 515 0
+ 468 489
+ 517 492
+ 518 0
= 516 519
imp 520 9
imp 513 521
imp 522 9
imp 523 9
imp 500 524
imp 525 9
imp 526 9
imp 488 527
imp 528 9
imp 467 529
all 530
all 531
all 532
* 32 13
= 534 0
= 489 0
* 13 13
+ 400 537
* 39 3
+ 539 480
* 540 5
* 39 5
+ 471 542
* 543 3
+ 541 544
+ 538 545
+ 546 0
* 13 32
+ 548 534
* 543 5
* 540 3
+ 550 551
+ 549 552
+ 553 1
= 547 554
+ 32 13
* 556 556
* 406 406
* 39 558
+ 559 1
= 557 560
imp 555 561
imp 536 562
imp 535 563
all 564
all 565
all 566
all 567
all 568
imp 467 418
imp 414 570
all 571
all 572
all 573
imp 574 9
imp 569 575
imp 576 9
imp 577 9
imp 533 578
imp 579 9
imp 580 9
imp 464 581
imp 582 9
imp 583 9
imp 262 584
imp 585 9
imp 586 586
+ 1 0
* 588 588
+ 589 1
+ 0 0
* 591 591
+ 592 0
+ 590 593
* 594 594
+ 595 590
s 596
+ 597 3
= 598 7
imp 599 9
all 600
imp 601 9
+ 14 596
= 13 603
imp 604 9
all 605
imp 606 9
imp 607 9
imp 602 608
imp 609 9
+ 25 184
* 611 611
+ 612 25
+ 39 32
* 614 614
+ 615 39
+ 613 616
* 617 617
+ 618 613
s 619
+ 620 3
= 621 7
imp 622 9
all 623
imp 624 9
+ 14 619
= 13 626
imp 627 9
all 628
imp 629 9
imp 630 9
imp 625 631
imp 632 9
= 74 0
imp 634 9
all 635
imp 636 9
* 73 39
s 638
= 24 639
imp 640 9
all 641
imp 642 9
* 3 639
+ 644 13
= 184 645
imp 646 9
all 647
imp 648 9
imp 649 9
imp 643 650
imp 651 9
s 73
* 653 39
s 654
= 31 655
imp 656 9
all 657
imp 658 9
* 3 655
+ 660 5
= 184 661
imp 662 9
all 663
imp 664 9
imp 665 9
imp 659 666
imp 667 9
v n9
+ 49 25
* 670 670
+ 671 49
+ 184 39
* 673 673
+ 674 184
+ 672 675
* 676 676
+ 677 672
= 669 678
+ 557 32
+ 558 5
+ 680 681
* 682 682
+ 683 680
= 163 684
v n20
* 49 686
v n19
* 25 688
+ 687 689
v n22
v n18
* 184 692
v n17
* 39 694
+ 693 695
* 691 696
v n21
* 39 692
* 184 694
+ 699 700
* 698 701
+ 697 702
+ 690 703
+ 704 13
* 25 686
* 49 688
+ 706 707
* 698 696
* 691 701
+ 709 710
+ 708 711
+ 712 32
= 705 713
* 49 692
* 25 694
+ 715 716
* 184 686
* 39 688
+ 718 719
+ 717 720
+ 721 3
* 25 692
* 49 694
+ 723 724
* 39 686
* 184 688
+ 726 727
+ 725 728
+ 729 5
= 722 730
imp 731 9
imp 536 732
imp 733 9
imp 734 9
imp 714 735
imp 736 9
imp 737 9
imp 535 738
imp 739 9
imp 740 9
imp 685 741
imp 742 9
imp 743 9
imp 679 744
imp 745 9
imp 746 9
all 747
imp 748 9
imp 749 9
all 750
imp 751 9
imp 752 9
all 753
imp 754 9
imp 755 9
all 756
imp 757 9
imp 758 9
all 759
imp 760 9
imp 761 9
all 762
imp 763 9
imp 764 9
all 765
imp 766 9
imp 767 9
all 768
imp 769 9
imp 668 770
imp 652 771
imp 637 772
all 773
all 774
all 775
imp 776 9
imp 633 777
imp 778 9
imp 779 9
imp 610 780
imp 781 9
imp 782 9
all 783
imp 784 9
imp 785 9
all 786
imp 787 9
= 1 32
= 0 13
= 0 5
= 0 3
imp 792 9
imp 791 793
imp 794 9
imp 795 9
imp 790 796
imp 797 9
imp 798 9
imp 789 799
imp 800 9
imp 788 801
all 802
all 803
all 804
all 805
all 806
all 807
all 808
all 809
all 810
all 811
* 213 5
s 813
= 621 814
imp 815 9
all 816
imp 817 9
* 3 814
+ 819 619
= 13 820
imp 821 9
all 822
imp 823 9
imp 824 9
imp 818 825
imp 826 9
v n10
= 74 828
imp 829 9
all 830
imp 831 9
* 49 698
+ 833 706
v n23
+ 727 699
* 835 836
+ 719 693
* 691 838
+ 837 839
+ 834 840
+ 841 13
* 25 698
+ 843 687
* 691 836
* 835 838
+ 845 846
+ 844 847
+ 848 32
= 842 849
+ 707 723
* 184 698
+ 852 726
+ 851 853
+ 854 3
+ 689 715
* 39 698
+ 857 718
+ 856 858
+ 859 5
= 855 860
imp 861 9
imp 536 862
imp 863 9
imp 864 9
imp 850 865
imp 866 9
imp 867 9
imp 535 868
imp 869 9
imp 870 9
imp 685 871
imp 872 9
imp 873 9
imp 679 874
imp 875 9
imp 876 9
all 877
imp 878 9
imp 879 9
all 880
imp 881 9
imp 882 9
all 883
imp 884 9
imp 885 9
all 886
imp 887 9
imp 888 9
all 889
imp 890 9
imp 891 9
all 892
imp 893 9
imp 894 9
all 895
imp 896 9
imp 897 9
all 898
imp 899 9
imp 668 900
imp 652 901
imp 832 902
all 903
all 904
all 905
imp 906 9
imp 827 907
imp 908 9
imp 909 9
imp 610 910
imp 911 9
imp 912 9
all 913
imp 914 9
imp 915 9
all 916
imp 917 9
imp 918 9
all 919
imp 920 9
imp 921 9
all 922
imp 923 9
imp 924 9
all 925
imp 926 9
imp 927 9
all 928
imp 929 9
all 930
all 931
all 932
all 933
all 934
all 935
all 936
+ 828 669
* 938 938
+ 939 828
+ 163 49
* 941 941
+ 942 163
+ 940 943
* 944 944
+ 945 940
s 946
+ 947 3
v n11
s 949
* 950 5
s 951
= 948 952
imp 953 9
all 954
imp 955 9
* 3 952
+ 957 946
= 13 958
imp 959 9
all 960
imp 961 9
imp 962 9
imp 956 963
imp 964 9
v n14
= 74 966
imp 967 9
all 968
imp 969 9
v n25
* 49 971
v n24
* 25 973
+ 972 974
v n27
* 184 835
* 39 691
+ 977 978
* 976 979
v n26
* 39 835
* 184 691
+ 982 983
* 981 984
+ 980 985
+ 975 986
+ 987 13
* 25 971
* 49 973
+ 989 990
* 981 979
* 976 984
+ 992 993
+ 991 994
+ 995 32
= 988 996
* 49 835
* 25 691
+ 998 999
* 184 971
* 39 973
+ 1001 1002
+ 1000 1003
+ 1004 3
* 25 835
* 49 691
+ 1006 1007
* 39 971
* 184 973
+ 1009 1010
+ 1008 1011
+ 1012 5
= 1005 1013
imp 1014 9
imp 536 1015
imp 1016 9
imp 1017 9
imp 997 1018
imp 1019 9
imp 1020 9
imp 535 1021
imp 1022 9
imp 1023 9
imp 685 1024
imp 1025 9
imp 1026 9
imp 679 1027
imp 1028 9
imp 1029 9
all 1030
imp 1031 9
imp 1032 9
all 1033
imp 1034 9
imp 1035 9
all 1036
imp 1037 9
imp 1038 9
all 1039
imp 1040 9
imp 1041 9
all 1042
imp 1043 9
imp 1044 9
all 1045
imp 1046 9
imp 1047 9
all 1048
imp 1049 9
imp 1050 9
all 1051
imp 1052 9
imp 668 1053
imp 652 1054
imp 970 1055
all 1056
all 1057
all 1058
imp 1059 9
imp 965 1060
imp 1061 9
imp 1062 9
imp 610 1063
imp 1064 9
imp 1065 9
all 1066
imp 1067 9
imp 1068 9
all 1069
imp 1070 9
= 621 952
imp 1072 9
all 1073
imp 1074 9
+ 957 619
= 13 1076
imp 1077 9
all 1078
imp 1079 9
imp 1080 9
imp 1075 1081
imp 1082 9
imp 1083 1060
imp 1084 9
imp 1085 9
imp 610 1086
imp 1087 9
imp 1088 9
all 1089
imp 1090 9
imp 1091 9
all 1092
imp 1093 9
= 49 32
= 25 13
= 184 5
= 39 3
imp 1098 9
imp 1097 1099
imp 1100 9
imp 1101 9
imp 1096 1102
imp 1103 9
imp 1104 9
imp 1095 1105
imp 1106 9
imp 1094 1107
imp 1071 1108
all 1109
all 1110
all 1111
all 1112
all 1113
all 1114
all 1115
all 1116
all 1117
all 1118
all 1119
all 1120
all 1121
all 1122
all 1123
s 950
* 1125 5
s 1126
= 621 1127
imp 1128 9
all 1129
imp 1130 9
* 3 1127
+ 1132 619
= 13 1133
imp 1134 9
all 1135
imp 1136 9
imp 1137 9
imp 1131 1138
imp 1139 9
s 966
= 74 1141
imp 1142 9
all 1143
imp 1144 9
imp 1145 1055
all 1146
all 1147
all 1148
imp 1149 9
imp 1140 1150
imp 1151 9
imp 1152 9
imp 610 1153
imp 1154 9
imp 1155 9
all 1156
imp 1157 9
imp 1158 9
all 1159
imp 1160 9
v n12
* 49 1162
* 25 949
+ 1163 1164
* 184 828
* 39 669
+ 1166 1167
* 966 1168
v n13
* 39 828
* 184 669
+ 1171 1172
* 1170 1173
+ 1169 1174
+ 1165 1175
+ 1176 13
* 25 1162
* 49 949
+ 1178 1179
* 1170 1168
* 966 1173
+ 1181 1182
+ 1180 1183
+ 1184 32
= 1177 1185
* 49 828
* 25 669
+ 1187 1188
* 184 1162
* 39 949
+ 1190 1191
+ 1189 1192
+ 1193 3
* 25 828
* 49 669
+ 1195 1196
* 39 1162
* 184 949
+ 1198 1199
+ 1197 1200
+ 1201 5
= 1194 1202
imp 1203 9
imp 536 1204
imp 1205 9
imp 1206 9
imp 1186 1207
imp 1208 9
imp 1209 9
imp 535 1210
imp 1211 9
imp 1161 1212
imp 1071 1213
all 1214
all 1215
all 1216
all 1217
all 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
all 1226
all 1227
all 1228
* 184 39
= 1230 0
+ 419 268
* 39 1232
+ 496 489
* 184 1234
+ 1233 1235
+ 538 1236
+ 1237 0
* 184 1232
* 39 1234
+ 1239 1240
+ 549 1241
+ 1242 1
= 1238 1243
* 669 1232
* 828 1234
+ 1245 1246
+ 538 1247
+ 1248 0
* 828 1232
* 669 1234
+ 1250 1251
+ 549 1252
+ 1253 1
= 1249 1254
imp 1255 9
imp 536 1256
imp 1257 9
imp 1258 9
imp 535 1259
imp 1260 9
imp 918 1261
all 1262
all 1263
all 1264
all 1265
all 1266
imp 1244 1267
imp 536 1268
imp 535 1269
imp 1231 1270
all 1271
all 1272
all 1273
all 1274
all 1275
all 1276
= 74 39
imp 1278 9
all 1279
imp 1280 9
imp 918 1281
all 1282
all 1283
all 1284
all 1285
all 1286
imp 1281 1287
imp 1244 1288
imp 536 1289
imp 535 1290
imp 1231 1291
all 1292
all 1293
all 1294
all 1295
all 1296
all 1297
= 31 13
imp 1299 9
all 1300
imp 1301 9
s 213
* 1303 5
s 1304
= 621 1305
imp 1306 9
all 1307
imp 1308 9
* 3 1305
+ 1310 619
= 13 1311
imp 1312 9
all 1313
imp 1314 9
imp 1315 9
imp 1309 1316
imp 1317 9
s 828
= 74 1319
imp 1320 9
all 1321
imp 1322 9
imp 1323 902
all 1324
all 1325
all 1326
imp 1327 9
imp 1318 1328
imp 1329 9
imp 1330 9
imp 610 1331
imp 1332 9
imp 1333 9
all 1334
imp 1335 9
imp 1336 9
all 1337
imp 1338 9
imp 1339 1302
all 1340
all 1341
all 1342
all 1343
all 1344
imp 1302 1345
imp 1281 1346
imp 1244 1347
imp 536 1348
imp 535 1349
imp 1231 1350
all 1351
all 1352
all 1353
all 1354
all 1355
all 1356
imp 1357 9
imp 1298 1358
imp 1359 9
imp 1360 9
imp 1277 1361
imp 1362 9
imp 1363 9
imp 1229 1364
imp 1365 9
imp 1366 9
imp 1124 1367
imp 1368 9
imp 1369 9
imp 937 1370
imp 1371 9
imp 1372 9
imp 812 1373
imp 1374 9
* 669 163
= 1376 0
* 49 25
= 1378 0
* 49 49
* 25 25
+ 1380 1381
* 184 184
+ 1383 396
* 163 1384
* 39 184
+ 1386 1230
* 669 1387
+ 1385 1388
+ 1382 1389
+ 1390 0
* 25 49
+ 1392 1378
* 669 1384
* 163 1387
+ 1394 1395
+ 1393 1396
+ 1397 1
= 1391 1398
+ 1 49
s 1400
+ 1401 3
= 1402 163
imp 1403 9
all 1404
imp 1405 9
+ 185 3
= 1407 25
imp 1408 9
all 1409
imp 1410 9
* 1162 1232
* 1170 1234
+ 1412 1413
+ 538 1414
+ 1415 0
* 1170 1232
* 1162 1234
+ 1417 1418
+ 549 1419
+ 1420 1
= 1416 1421
+ 1 32
s 1423
+ 1424 3
= 1425 39
imp 1426 9
all 1427
imp 1428 9
+ 1162 949
+ 1430 3
= 1431 614
imp 1432 9
all 1433
imp 1434 9
imp 1429 1435
imp 1422 1436
imp 536 1437
imp 535 1438
all 1439
all 1440
all 1441
all 1442
imp 1443 9
imp 1411 1444
imp 1445 9
imp 1446 9
imp 1406 1447
imp 1448 9
* 163 1232
+ 1450 1251
+ 538 1451
+ 1452 0
* 163 1234
+ 1245 1454
+ 549 1455
+ 1456 1
= 1453 1457
= 406 673
imp 1459 9
all 1460
imp 1461 9
+ 670 0
* 1463 1463
+ 1464 670
+ 673 0
* 1466 1466
+ 1467 673
+ 1465 1468
* 1469 1469
+ 1470 1465
s 1471
+ 1472 3
= 1473 363
imp 1474 9
all 1475
imp 1476 9
+ 368 1471
= 13 1478
imp 1479 9
all 1480
imp 1481 9
imp 1482 9
imp 1477 1483
imp 1484 9
= 74 25
imp 1486 9
all 1487
imp 1488 9
imp 1489 902
all 1490
all 1491
all 1492
imp 1493 9
imp 1485 1494
imp 1495 9
imp 1496 9
imp 610 1497
imp 1498 9
imp 1499 9
all 1500
imp 1501 9
imp 1502 9
all 1503
imp 1504 9
= 39 614
= 32 0
+ 13 5
= 13 1508
= 5 0
imp 1510 9
imp 1509 1511
imp 1512 9
imp 1513 9
imp 1507 1514
imp 1515 9
imp 1516 9
imp 1506 1517
imp 1518 9
imp 1519 9
= 13 0
= 5 1508
imp 1522 9
imp 1521 1523
imp 1524 9
imp 1525 9
imp 1507 1526
imp 1527 9
imp 1528 9
imp 1506 1529
imp 1530 9
imp 1531 9
= 39 0
= 32 614
imp 1534 1526
imp 1535 9
imp 1536 9
imp 1533 1537
imp 1538 9
imp 1539 9
imp 1534 1514
imp 1541 9
imp 1542 9
imp 1533 1543
imp 1544 9
imp 1540 1545
imp 1532 1546
imp 1520 1547
imp 1548 9
imp 1505 1549
imp 1550 9
imp 1551 9
imp 1462 1552
imp 1553 9
imp 1554 9
all 1555
imp 1556 9
imp 1458 1557
imp 536 1558
imp 535 1559
imp 1449 1560
imp 1399 1561
imp 1231 1562
imp 1379 1563
imp 1377 1564
all 1565
all 1566
all 1567
all 1568
all 1569
all 1570
all 1571
all 1572
all 1573
all 1574
imp 1575 9
imp 1375 1576
imp 1577 9
imp 1578 1578
s 163
* 1580 5
s 1581
= 621 1582
imp 1583 9
all 1584
imp 1585 9
* 3 1582
+ 1587 619
= 13 1588
imp 1589 9
all 1590
imp 1591 9
imp 1592 9
imp 1586 1593
imp 1594 9
= 74 949
imp 1596 9
all 1597
imp 1598 9
* 49 981
+ 1600 989
v n28
+ 1010 982
* 1602 1603
+ 1002 977
* 976 1605
+ 1604 1606
+ 1601 1607
+ 1608 13
* 25 981
+ 1610 972
* 976 1603
* 1602 1605
+ 1612 1613
+ 1611 1614
+ 1615 32
= 1609 1616
+ 990 1006
* 184 981
+ 1619 1009
+ 1618 1620
+ 1621 3
+ 974 998
* 39 981
+ 1624 1001
+ 1623 1625
+ 1626 5
= 1622 1627
imp 1628 9
imp 536 1629
imp 1630 9
imp 1631 9
imp 1617 1632
imp 1633 9
imp 1634 9
imp 535 1635
imp 1636 9
imp 1637 9
imp 685 1638
imp 1639 9
imp 1640 9
imp 679 1641
imp 1642 9
imp 1643 9
all 1644
imp 1645 9
imp 1646 9
all 1647
imp 1648 9
imp 1649 9
all 1650
imp 1651 9
imp 1652 9
all 1653
imp 1654 9
imp 1655 9
all 1656
imp 1657 9
imp 1658 9
all 1659
imp 1660 9
imp 1661 9
all 1662
imp 1663 9
imp 1664 9
all 1665
imp 1666 9
imp 668 1667
imp 652 1668
imp 1599 1669
all 1670
all 1671
all 1672
imp 1673 9
imp 1595 1674
imp 1675 9
imp 1676 9
imp 610 1677
imp 1678 9
imp 1679 9
all 1680
imp 1681 9
imp 1682 9
all 1683
imp 1684 9
imp 1533 1685
= 184 0
= 263 184
imp 1688 9
all 1689
imp 1690 9
v n30
* 49 1692
v n29
* 25 1694
+ 1693 1695
v n32
* 184 1602
* 39 976
+ 1698 1699
* 1697 1700
v n31
* 39 1602
* 184 976
+ 1703 1704
* 1702 1705
+ 1701 1706
+ 1696 1707
+ 1708 13
* 25 1692
* 49 1694
+ 1710 1711
* 1702 1700
* 1697 1705
+ 1713 1714
+ 1712 1715
+ 1716 32
= 1709 1717
* 49 1602
* 25 976
+ 1719 1720
* 184 1692
* 39 1694
+ 1722 1723
+ 1721 1724
+ 1725 3
* 25 1602
* 49 976
+ 1727 1728
* 39 1692
* 184 1694
+ 1730 1731
+ 1729 1732
+ 1733 5
= 1726 1734
imp 1735 9
imp 536 1736
imp 1737 9
imp 1738 9
imp 1718 1739
imp 1740 9
imp 1741 9
imp 535 1742
imp 1743 9
imp 1744 9
imp 685 1745
imp 1746 9
imp 1747 9
imp 679 1748
imp 1749 9
imp 1750 9
all 1751
imp 1752 9
imp 1753 9
all 1754
imp 1755 9
imp 1756 9
all 1757
imp 1758 9
imp 1759 9
all 1760
imp 1761 9
imp 1762 9
all 1763
imp 1764 9
imp 1765 9
all 1766
imp 1767 9
imp 1768 9
all 1769
imp 1770 9
imp 1771 9
all 1772
imp 1773 9
imp 668 1774
imp 652 1775
imp 970 1776
all 1777
all 1778
all 1779
imp 1780 9
imp 1083 1781
imp 1782 9
imp 1783 9
imp 610 1784
imp 1785 9
imp 1786 9
all 1787
imp 1788 9
imp 1789 9
all 1790
imp 1791 9
= 184 3
= 39 5
imp 1794 9
imp 1793 1795
imp 1796 9
imp 1797 9
imp 1096 1798
imp 1799 9
imp 1800 9
imp 1095 1801
imp 1802 9
imp 1792 1803
all 1804
all 1805
all 1806
all 1807
imp 1691 1808
imp 1687 1809
imp 1810 9
imp 1686 1811
imp 1812 9
= 669 32
= 163 13
= 49 5
= 25 3
imp 1817 9
imp 1816 1818
imp 1819 9
imp 1820 9
imp 1815 1821
imp 1822 9
imp 1823 9
imp 1814 1824
imp 1825 9
imp 1826 9
= 669 13
= 163 32
= 49 3
= 25 5
imp 1831 9
imp 1830 1832
imp 1833 9
imp 1834 9
imp 1829 1835
imp 1836 9
imp 1837 9
imp 1828 1838
imp 1839 9
imp 1827 1840
imp 1841 9
imp 1813 1842
imp 1843 9
imp 1844 9
imp 1231 1845
imp 1846 9
imp 1847 9
all 1848
imp 1849 9
imp 1850 9
all 1851
imp 1852 9
imp 1853 9
all 1854
imp 1855 9
imp 1856 9
all 1857
imp 1858 9
imp 1859 9
all 1860
imp 1861 9
imp 1862 9
all 1863
imp 1864 9
imp 1458 1865
imp 536 1866
imp 535 1867
all 1868
all 1869
all 1870
all 1871
imp 1872 9
imp 1302 1873
imp 1874 9
imp 1875 9
imp 1429 1876
imp 1877 9
+ 941 3
= 1879 614
imp 1880 9
all 1881
imp 1882 9
imp 1429 1883
imp 1458 1884
imp 536 1885
imp 535 1886
all 1887
all 1888
all 1889
all 1890
imp 1891 9
imp 1302 1892
imp 1893 9
imp 1894 9
imp 1429 1895
imp 1896 9
imp 1878 1897
imp 1244 1898
imp 536 1899
imp 535 1900
imp 1231 1901
all 1902
all 1903
all 1904
all 1905
all 1906
all 1907
imp 1908 1908
imp 1897 1878
imp 1244 1910
imp 536 1911
imp 535 1912
imp 1231 1913
all 1914
all 1915
all 1916
all 1917
all 1918
all 1919
imp 1920 1920
imp 1599 1776
all 1922
all 1923
all 1924
imp 1925 9
imp 1595 1926
imp 1927 9
imp 1928 9
imp 610 1929
imp 1930 9
imp 1931 9
all 1932
imp 1933 9
imp 1934 9
all 1935
imp 1936 9
imp 1533 1937
v n34
* 49 1939
v n33
* 25 1941
+ 1940 1942
v n36
* 184 1697
* 39 1702
+ 1945 1946
* 1944 1947
v n35
* 39 1697
* 184 1702
+ 1950 1951
* 1949 1952
+ 1948 1953
+ 1943 1954
+ 1955 13
* 25 1939
* 49 1941
+ 1957 1958
* 1949 1947
* 1944 1952
+ 1960 1961
+ 1959 1962
+ 1963 32
= 1956 1964
* 49 1697
* 25 1702
+ 1966 1967
* 184 1939
* 39 1941
+ 1969 1970
+ 1968 1971
+ 1972 3
* 25 1697
* 49 1702
+ 1974 1975
* 39 1939
* 184 1941
+ 1977 1978
+ 1976 1979
+ 1980 5
= 1973 1981
imp 1982 9
imp 536 1983
imp 1984 9
imp 1985 9
imp 1965 1986
imp 1987 9
imp 1988 9
imp 535 1989
imp 1990 9
imp 1991 9
imp 685 1992
imp 1993 9
imp 1994 9
imp 679 1995
imp 1996 9
imp 1997 9
all 1998
imp 1999 9
imp 2000 9
all 2001
imp 2002 9
imp 2003 9
all 2004
imp 2005 9
imp 2006 9
all 2007
imp 2008 9
imp 2009 9
all 2010
imp 2011 9
imp 2012 9
all 2013
imp 2014 9
imp 2015 9
all 2016
imp 2017 9
imp 2018 9
all 2019
imp 2020 9
imp 668 2021
imp 652 2022
imp 970 2023
all 2024
all 2025
all 2026
imp 2027 9
imp 1083 2028
imp 2029 9
imp 2030 9
imp 610 2031
imp 2032 9
imp 2033 9
all 2034
imp 2035 9
imp 2036 9
all 2037
imp 2038 9
imp 2039 1803
all 2040
all 2041
all 2042
all 2043
imp 1691 2044
imp 1687 2045
imp 2046 9
imp 1938 2047
imp 2048 9
imp 2049 1842
imp 2050 9
imp 2051 9
imp 1231 2052
imp 2053 9
imp 2054 9
all 2055
imp 2056 9
imp 2057 9
all 2058
imp 2059 9
imp 2060 9
all 2061
imp 2062 9
imp 2063 9
all 2064
imp 2065 9
imp 2066 9
all 2067
imp 2068 9
imp 2069 9
all 2070
imp 2071 9
imp 1422 2072
imp 536 2073
imp 535 2074
all 2075
all 2076
all 2077
all 2078
imp 2079 9
imp 1411 2080
imp 2081 9
imp 2082 9
imp 1406 2083
imp 2084 9
* 1697 1603
* 1702 1605
+ 2086 2087
+ 1601 2088
+ 2089 13
* 1702 1603
* 1697 1605
+ 2091 2092
+ 1611 2093
+ 2094 32
= 2090 2095
imp 2096 1632
imp 2097 9
imp 2098 9
imp 535 2099
imp 2100 9
imp 2101 9
imp 685 2102
imp 2103 9
imp 2104 9
imp 679 2105
imp 2106 9
imp 2107 9
all 2108
imp 2109 9
imp 2110 9
all 2111
imp 2112 9
imp 2113 9
all 2114
imp 2115 9
imp 2116 9
all 2117
imp 2118 9
imp 2119 9
all 2120
imp 2121 9
imp 2122 9
all 2123
imp 2124 9
imp 2125 9
all 2126
imp 2127 9
imp 2128 9
all 2129
imp 2130 9
imp 668 2131
imp 652 2132
imp 1599 2133
all 2134
all 2135
all 2136
imp 2137 9
imp 1595 2138
imp 2139 9
imp 2140 9
imp 610 2141
imp 2142 9
imp 2143 9
all 2144
imp 2145 9
imp 2146 9
all 2147
imp 2148 9
imp 1533 2149
* 1944 1700
* 1949 1705
+ 2151 2152
+ 1696 2153
+ 2154 13
* 1949 1700
* 1944 1705
+ 2156 2157
+ 1712 2158
+ 2159 32
= 2155 2160
imp 2161 1739
imp 2162 9
imp 2163 9
imp 535 2164
imp 2165 9
imp 2166 9
imp 685 2167
imp 2168 9
imp 2169 9
imp 679 2170
imp 2171 9
imp 2172 9
all 2173
imp 2174 9
imp 2175 9
all 2176
imp 2177 9
imp 2178 9
all 2179
imp 2180 9
imp 2181 9
all 2182
imp 2183 9
imp 2184 9
all 2185
imp 2186 9
imp 2187 9
all 2188
imp 2189 9
imp 2190 9
all 2191
imp 2192 9
imp 2193 9
all 2194
imp 2195 9
imp 668 2196
imp 652 2197
imp 970 2198
all 2199
all 2200
all 2201
imp 2202 9
imp 1083 2203
imp 2204 9
imp 2205 9
imp 610 2206
imp 2207 9
imp 2208 9
all 2209
imp 2210 9
imp 2211 9
all 2212
imp 2213 9
imp 2214 1803
all 2215
all 2216
all 2217
all 2218
imp 1691 2219
imp 1687 2220
imp 2221 9
imp 2150 2222
imp 2223 9
imp 2224 1842
imp 2225 9
imp 2226 9
imp 1231 2227
imp 2228 9
imp 2229 9
all 2230
imp 2231 9
imp 2232 9
all 2233
imp 2234 9
imp 2235 9
all 2236
imp 2237 9
imp 2238 9
all 2239
imp 2240 9
imp 2241 9
all 2242
imp 2243 9
imp 2244 9
all 2245
imp 2246 9
imp 1422 2247
imp 536 2248
imp 535 2249
all 2250
all 2251
all 2252
all 2253
imp 2254 9
imp 1302 2255
imp 2256 9
imp 2257 9
imp 1429 2258
imp 2259 9
imp 2260 1107
imp 2085 2261
imp 1458 2262
imp 536 2263
imp 535 2264
imp 1399 2265
imp 1231 2266
imp 1379 2267
imp 1377 2268
all 2269
all 2270
all 2271
all 2272
all 2273
all 2274
all 2275
all 2276
all 2277
all 2278
imp 2279 2279
= 481 0
= 491 0
+ 268 468
* 0 2283
+ 471 491
* 32 2285
+ 2284 2286
+ 469 2287
+ 2288 0
* 32 2283
* 0 2285
+ 2290 2291
+ 482 2292
+ 2293 1
= 2289 2294
s 588
+ 2296 3
= 2297 13
imp 2298 9
all 2299
imp 2300 9
* 0 1232
* 49 1234
+ 2302 2303
+ 538 2304
+ 2305 0
* 49 1232
* 0 1234
+ 2307 2308
+ 549 2309
+ 2310 1
= 2306 2311
* 25 0
+ 990 2313
* 39 0
+ 977 2315
* 981 2316
* 184 0
+ 982 2318
* 0 2319
+ 2317 2320
+ 2314 2321
+ 2322 13
* 49 0
+ 974 2324
* 0 2316
* 981 2319
+ 2326 2327
+ 2325 2328
+ 2329 32
= 2323 2330
+ 998 2313
+ 1010 2315
+ 2332 2333
+ 2334 3
+ 1006 2324
+ 1002 2318
+ 2336 2337
+ 2338 5
= 2335 2339
imp 2340 9
imp 536 2341
imp 2342 9
imp 2343 9
imp 2331 2344
imp 2345 9
imp 2346 9
imp 535 2347
imp 2348 9
imp 2349 9
imp 685 2350
imp 2351 9
imp 2352 9
imp 679 2353
imp 2354 9
imp 2355 9
all 2356
imp 2357 9
imp 2358 9
all 2359
imp 2360 9
imp 2361 9
all 2362
imp 2363 9
imp 2364 9
all 2365
imp 2366 9
imp 2367 9
all 2368
imp 2369 9
imp 2370 9
all 2371
imp 2372 9
imp 2373 9
all 2374
imp 2375 9
imp 2376 9
all 2377
imp 2378 9
imp 668 2379
imp 652 2380
imp 1599 2381
all 2382
all 2383
all 2384
imp 2385 9
imp 1595 2386
imp 2387 9
imp 2388 9
imp 610 2389
imp 2390 9
imp 2391 9
all 2392
imp 2393 9
imp 2394 9
all 2395
imp 2396 9
imp 1533 2397
+ 1719 2313
+ 1704 2315
* 1692 2400
+ 1699 2318
* 0 2402
+ 2401 2403
+ 2399 2404
+ 2405 13
+ 1727 2324
* 0 2400
* 1692 2402
+ 2408 2409
+ 2407 2410
+ 2411 32
= 2406 2412
+ 1728 2313
+ 1698 2315
+ 2414 2415
+ 2416 3
+ 1720 2324
+ 1703 2318
+ 2418 2419
+ 2420 5
= 2417 2421
imp 2422 9
imp 536 2423
imp 2424 9
imp 2425 9
imp 2413 2426
imp 2427 9
imp 2428 9
imp 535 2429
imp 2430 9
imp 2431 9
imp 685 2432
imp 2433 9
imp 2434 9
imp 679 2435
imp 2436 9
imp 2437 9
all 2438
imp 2439 9
imp 2440 9
all 2441
imp 2442 9
imp 2443 9
all 2444
imp 2445 9
imp 2446 9
all 2447
imp 2448 9
imp 2449 9
all 2450
imp 2451 9
imp 2452 9
all 2453
imp 2454 9
imp 2455 9
all 2456
imp 2457 9
imp 2458 9
all 2459
imp 2460 9
imp 668 2461
imp 652 2462
imp 970 2463
all 2464
all 2465
all 2466
imp 2467 9
imp 1083 2468
imp 2469 9
imp 2470 9
imp 610 2471
imp 2472 9
imp 2473 9
all 2474
imp 2475 9
imp 2476 9
all 2477
imp 2478 9
imp 2479 1803
all 2480
all 2481
all 2482
all 2483
imp 1691 2484
imp 1687 2485
imp 2486 9
imp 2398 2487
imp 2488 9
imp 2489 1842
imp 2490 9
imp 2491 9
imp 1231 2492
imp 2493 9
imp 2494 9
all 2495
imp 2496 9
imp 2497 9
all 2498
imp 2499 9
imp 2500 9
all 2501
imp 2502 9
imp 2503 9
all 2504
imp 2505 9
imp 2506 9
all 2507
imp 2508 9
imp 2509 9
all 2510
imp 2511 9
imp 2312 2512
imp 536 2513
imp 535 2514
all 2515
all 2516
all 2517
all 2518
imp 2519 9
imp 418 2520
imp 2521 9
imp 2522 9
imp 2301 2523
imp 2524 9
imp 2525 9
imp 2295 2526
imp 2527 9
imp 2528 9
imp 2282 2529
imp 2530 9
imp 2531 9
imp 2281 2532
imp 2533 9
* 949 1234
+ 2302 2535
+ 538 2536
+ 2537 0
* 949 1232
+ 2539 2308
+ 549 2540
+ 2541 1
= 2538 2542
* 1692 1603
* 0 1605
+ 2544 2545
+ 1601 2546
+ 2547 13
* 0 1603
* 1692 1605
+ 2549 2550
+ 1611 2551
+ 2552 32
= 2548 2553
imp 2554 1632
imp 2555 9
imp 2556 9
imp 535 2557
imp 2558 9
imp 2559 9
imp 685 2560
imp 2561 9
imp 2562 9
imp 679 2563
imp 2564 9
imp 2565 9
all 2566
imp 2567 9
imp 2568 9
all 2569
imp 2570 9
imp 2571 9
all 2572
imp 2573 9
imp 2574 9
all 2575
imp 2576 9
imp 2577 9
all 2578
imp 2579 9
imp 2580 9
all 2581
imp 2582 9
imp 2583 9
all 2584
imp 2585 9
imp 2586 9
all 2587
imp 2588 9
imp 668 2589
imp 652 2590
imp 1599 2591
all 2592
all 2593
all 2594
imp 2595 9
imp 1595 2596
imp 2597 9
imp 2598 9
imp 610 2599
imp 2600 9
imp 2601 9
all 2602
imp 2603 9
imp 2604 9
all 2605
imp 2606 9
imp 1533 2607
* 1939 1700
* 0 1705
+ 2609 2610
+ 1696 2611
+ 2612 13
* 0 1700
* 1939 1705
+ 2614 2615
+ 1712 2616
+ 2617 32
= 2613 2618
imp 2619 1739
imp 2620 9
imp 2621 9
imp 535 2622
imp 2623 9
imp 2624 9
imp 685 2625
imp 2626 9
imp 2627 9
imp 679 2628
imp 2629 9
imp 2630 9
all 2631
imp 2632 9
imp 2633 9
all 2634
imp 2635 9
imp 2636 9
all 2637
imp 2638 9
imp 2639 9
all 2640
imp 2641 9
imp 2642 9
all 2643
imp 2644 9
imp 2645 9
all 2646
imp 2647 9
imp 2648 9
all 2649
imp 2650 9
imp 2651 9
all 2652
imp 2653 9
imp 668 2654
imp 652 2655
imp 970 2656
all 2657
all 2658
all 2659
imp 2660 9
imp 1083 2661
imp 2662 9
imp 2663 9
imp 610 2664
imp 2665 9
imp 2666 9
all 2667
imp 2668 9
imp 2669 9
all 2670
imp 2671 9
imp 2672 1803
all 2673
all 2674
all 2675
all 2676
imp 1691 2677
imp 1687 2678
imp 2679 9
imp 2608 2680
imp 2681 9
imp 2682 1842
imp 2683 9
imp 2684 9
imp 1231 2685
imp 2686 9
imp 2687 9
all 2688
imp 2689 9
imp 2690 9
all 2691
imp 2692 9
imp 2693 9
all 2694
imp 2695 9
imp 2696 9
all 2697
imp 2698 9
imp 2699 9
all 2700
imp 2701 9
imp 2702 9
all 2703
imp 2704 9
imp 2543 2705
imp 536 2706
imp 535 2707
all 2708
all 2709
all 2710
all 2711
imp 2712 9
imp 1302 2713
imp 2714 9
imp 2715 9
imp 1429 2716
imp 2717 9
= 184 32
imp 1794 793
imp 2720 9
imp 2721 9
imp 790 2722
imp 2723 9
imp 2724 9
imp 2719 2725
imp 2726 9
imp 2718 2727
imp 2312 2728
imp 536 2729
imp 535 2730
all 2731
all 2732
all 2733
all 2734
imp 2735 9
imp 2534 2736
imp 2737 9
imp 2738 9
imp 410 2739
imp 2740 9
imp 2741 9
imp 405 2742
imp 2743 9
imp 2744 9
all 2745
imp 2746 9
imp 2747 9
all 2748
imp 2749 9
imp 394 2750
imp 271 2751
imp 267 2752
all 2753
all 2754
imp 2755 2755
imp 2755 9
imp 2279 2757
imp 2758 9
imp 2759 9
imp 1920 2760
imp 2761 9
imp 2762 9
imp 1908 2763
imp 2764 9
imp 2765 9
imp 1578 2766
imp 2767 9
hyp
mp 586 2769 2769
mp 586 2769 2770
mp 1578 2769 2769
mp 1578 2769 2772
mp 1908 2769 2769
mp 1908 2769 2774
mp 1920 2769 2769
mp 1920 2769 2776
mp 2279 2769 2769
mp 2279 2769 2778
mp 2755 2769 2769
mp 2755 2779 2780
intro 2781
mp 2759 2777 2782
intro 2783
mp 2762 2775 2784
intro 2785
mp 2765 2773 2786
intro 2787
mp 2768 2771 2788
intro 2789
intro 2790
intro 2791
intro 2792
intro 2793
intro 2794
intro 2795
intro 2796
intro 2769
mp 2756 2797 2798
intro 2799
mp 2280 2800 2798
intro 2801
mp 1921 2802 2798
intro 2803
mp 1909 2804 2798
intro 2805
mp 1579 2806 2798
intro 2807
mp 587 2808 2798"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
