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
s 0
+ 35 10
v n6
= 36 37
bot
imp 38 39
all 40
imp 41 39
+ 5 6
* 43 3
= 44 3
+ 9 10
* 46 3
= 47 3
* 43 43
* 3 3
+ 49 50
* 46 46
+ 52 50
* 1 53
* 3 46
+ 55 47
* 0 56
+ 54 57
+ 51 58
+ 59 3
* 3 43
+ 61 44
* 0 53
* 1 56
+ 63 64
+ 62 65
+ 66 32
= 60 67
+ 32 10
+ 1 5
= 69 70
imp 71 39
all 72
imp 73 39
+ 3 10
+ 6 9
= 75 76
imp 77 39
all 78
imp 79 39
= 5 43
= 6 3
= 9 46
= 10 3
imp 84 39
imp 83 85
imp 86 39
imp 87 39
imp 82 88
imp 89 39
imp 90 39
imp 81 91
imp 92 39
imp 93 39
= 9 3
= 10 46
imp 96 39
imp 95 97
imp 98 39
imp 99 39
imp 82 100
imp 101 39
imp 102 39
imp 81 103
imp 104 39
imp 105 39
= 5 3
= 6 43
imp 108 100
imp 109 39
imp 110 39
imp 107 111
imp 112 39
imp 113 39
imp 108 88
imp 115 39
imp 116 39
imp 107 117
imp 118 39
imp 114 119
imp 106 120
imp 94 121
imp 122 39
imp 80 123
imp 124 39
imp 125 39
imp 74 126
imp 127 39
imp 128 39
imp 68 129
imp 130 39
imp 131 39
imp 48 132
imp 133 39
imp 134 39
imp 45 135
imp 136 39
imp 42 137
imp 34 138
imp 12 139
imp 8 140
imp 4 141
all 142
all 143
all 144
all 145
all 146
all 147"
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
= 8 6
imp 94 89
all 95
imp 96 89
all 97
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
s 17
+ 122 1
= 123 6
imp 124 89
all 125
imp 126 89
imp 103 127
all 128
all 129
= 7 5
imp 131 89
all 132
imp 133 89
imp 134 89
all 135
= 123 5
imp 137 89
all 138
imp 139 89
imp 99 89
imp 140 141
all 142
all 143
= 1 0
imp 145 89
s 1
= 5 147
imp 148 89
all 149
imp 150 89
imp 146 151
all 152
imp 103 89
= 8 17
imp 155 89
all 156
imp 157 89
imp 154 158
all 159
all 160
imp 141 140
imp 103 162
all 163
all 164
imp 158 99
imp 103 166
all 167
all 168
= 8 0
imp 170 145
all 171
all 172
* 17 147
* 5 147
= 174 175
imp 176 37
imp 112 177
all 178
all 179
all 180
all 177
all 182
all 183
v n5
+ 185 17
v n4
+ 187 107
= 186 188
= 108 18
+ 185 1
+ 187 5
= 191 192
imp 190 193
imp 189 194
all 195
all 196
all 197
all 198
all 199
all 200
v n7
+ 202 187
v n6
+ 204 185
= 203 205
+ 202 107
+ 187 1
+ 207 208
+ 204 17
+ 185 5
+ 210 211
= 209 212
imp 190 213
imp 206 214
all 215
all 216
all 217
all 218
all 219
all 220
all 221
all 222
+ 5 17
+ 1 107
= 224 225
imp 190 226
all 227
all 228
all 229
all 230
= 59 0
* 5 5
* 1 1
+ 233 234
+ 235 0
+ 64 59
* 8 8
+ 237 238
= 236 239
imp 232 240
all 241
all 242
= 18 108
imp 190 244
all 245
all 246
all 247
all 248
* 185 5
* 187 1
+ 250 251
* 107 1
+ 69 253
+ 252 254
* 187 5
* 185 1
+ 256 257
* 107 5
+ 259 70
+ 258 260
= 255 261
imp 189 262
all 263
all 264
all 265
all 266
all 267
all 268
* 202 107
* 204 17
+ 270 271
+ 272 258
* 204 107
* 202 17
+ 274 275
+ 276 252
= 273 277
imp 190 278
imp 206 279
all 280
all 281
all 282
all 283
all 284
all 285
all 286
all 287
* 107 17
= 289 0
* 107 107
* 17 17
+ 291 292
* 187 235
* 185 237
+ 294 295
+ 293 296
+ 297 0
* 17 107
+ 299 289
* 185 235
* 187 237
+ 301 302
+ 300 303
+ 304 51
= 298 305
+ 107 17
* 307 307
* 187 238
+ 308 309
* 185 238
+ 51 311
= 310 312
imp 306 313
imp 232 314
imp 290 315
all 316
all 317
all 318
all 319
all 320
all 321
= 5 0
imp 146 323
imp 232 324
all 325
all 326
imp 158 145
imp 232 328
all 329
all 330
+ 51 1
= 332 6
imp 333 89
all 334
imp 335 89
all 336
* 185 187
= 338 0
= 191 204
imp 340 89
all 341
imp 342 89
= 307 0
imp 344 89
imp 343 345
imp 313 346
imp 232 347
imp 290 348
imp 339 349
all 350
all 351
all 352
all 353
all 354
all 355
* 8 0
= 357 0
* 0 0
+ 308 359
+ 238 359
* 187 361
* 0 8
+ 363 357
* 185 364
+ 362 365
+ 360 366
+ 367 0
* 0 307
* 307 0
+ 369 370
* 185 361
* 187 364
+ 372 373
+ 371 374
+ 375 51
= 368 376
= 332 188
imp 378 89
all 379
imp 380 89
= 2 18
imp 382 89
all 383
imp 384 89
= 107 307
= 17 0
= 5 8
imp 388 146
imp 389 89
imp 390 89
imp 387 391
imp 392 89
imp 393 89
imp 386 394
imp 395 89
imp 396 89
= 1 8
imp 398 89
imp 323 399
imp 400 89
imp 401 89
imp 387 402
imp 403 89
imp 404 89
imp 386 405
imp 406 89
imp 407 89
= 107 0
= 17 307
imp 410 402
imp 411 89
imp 412 89
imp 409 413
imp 414 89
imp 415 89
imp 410 391
imp 417 89
imp 418 89
imp 409 419
imp 420 89
imp 416 421
imp 408 422
imp 397 423
imp 424 89
imp 385 425
imp 426 89
imp 427 89
imp 381 428
imp 429 89
imp 430 89
imp 377 431
imp 432 89
imp 433 89
imp 358 434
imp 435 89
= 370 0
hyp
* 188 0
= 439 1
+ 17 107
* 441 0
mul0 441
law 443
* 1 0
= 439 445
+ 1 187
= 208 447
spec 15 107 438
spec 448 17 449
refl 370
law 451
subst 446 307 441 450 452
subst 440 442 0 444 453
mp 437 438 454
* 18 0
= 456 1
* 13 0
mul0 13
law 459
= 456 445
= 25 42
spec 15 5 438
spec 462 1 463
refl 357
law 465
subst 461 8 13 464 466
subst 457 458 0 460 467
mp 358 438 468
* 188 188
+ 470 359
* 18 18
+ 472 359
* 185 473
* 0 18
+ 475 456
* 204 476
+ 474 477
+ 471 478
+ 479 0
= 480 1
* 185 472
+ 470 482
= 483 1
* 204 472
+ 51 485
= 486 1
* 1 185
* 1 488
* 5 185
* 1 490
* 5 490
+ 491 492
+ 491 493
+ 489 494
+ 51 495
* 0 188
+ 497 439
* 204 473
* 185 476
+ 499 500
+ 498 501
+ 502 51
= 1 503
= 503 1
+ 495 51
* 5 204
* 5 507
* 17 204
* 5 509
* 17 509
+ 510 511
+ 510 512
+ 508 513
+ 514 51
= 515 1
+ 51 494
+ 489 517
+ 508 332
+ 508 1
+ 51 520
= 519 521
* 17 202
* 17 523
+ 524 8
+ 524 1
+ 5 526
= 525 527
all 528
spec 34 489 438
spec 529 51 530
spec 522 494 531
+ 494 51
+ 489 533
+ 513 51
+ 508 535
= 536 520
= 535 1
+ 51 493
+ 491 539
+ 510 332
+ 510 1
+ 51 542
= 541 543
* 107 202
* 17 545
+ 546 8
+ 546 1
+ 5 548
= 547 549
all 550
spec 34 491 438
spec 551 51 552
spec 544 493 553
+ 493 51
+ 491 555
+ 512 51
+ 510 557
= 558 542
= 557 1
+ 51 492
+ 491 561
spec 544 492 553
+ 492 51
+ 491 564
+ 511 51
+ 510 566
= 567 542
+ 511 1
+ 1 511
= 569 570
spec 15 492 438
spec 571 51 572
refl 565
law 574
subst 568 564 561 573 575
+ 512 1
+ 510 569
= 577 578
+ 546 5
+ 580 1
= 581 547
all 582
spec 23 491 438
spec 583 492 584
spec 579 51 585
subst 560 565 562 576 586
subst 560 562 539 563 587
refl 556
law 589
subst 559 555 539 588 590
+ 513 1
+ 510 577
= 592 593
spec 583 493 584
spec 594 51 595
subst 538 556 540 591 596
subst 538 540 517 554 597
refl 534
law 599
subst 537 533 517 598 600
+ 514 1
+ 508 592
= 602 603
+ 524 5
+ 605 1
= 606 525
all 607
spec 23 489 438
spec 608 494 609
spec 604 51 610
subst 516 534 518 601 611
subst 516 518 496 532 612
+ 1 51
= 503 614
= 502 1
+ 0 495
spec 3 495 438
+ 0 374
+ 0 501
= 620 2
= 501 1
+ 495 0
add0 495
law 624
+ 495 373
+ 514 500
= 627 602
= 500 1
* 187 0
mul0 187
law 631
= 500 257
= 476 1
+ 0 0
add0 0
law 636
+ 0 357
+ 0 456
= 639 2
refl 638
law 641
subst 640 357 0 468 642
+ 1 456
= 476 644
= 475 1
* 0 13
spec 49 13 438
= 475 48
refl 363
law 650
subst 649 8 13 464 651
subst 646 647 0 648 652
refl 364
law 654
subst 645 363 0 653 655
subst 634 638 635 643 656
subst 634 635 0 637 657
refl 373
law 659
subst 633 364 0 658 660
subst 629 630 0 632 661
refl 626
law 663
subst 628 373 0 662 664
+ 1 500
= 501 666
= 499 1
+ 64 233
+ 64 669
+ 234 670
* 185 671
* 5 17
+ 673 292
+ 673 674
+ 233 675
* 204 676
= 677 1
* 185 234
* 185 670
+ 679 680
* 204 233
* 204 675
+ 682 683
= 684 1
+ 489 680
+ 508 683
= 687 520
= 683 1
* 185 64
* 185 669
+ 690 691
* 204 673
* 204 674
+ 693 694
= 695 1
+ 491 691
+ 510 694
= 698 542
= 694 1
* 185 233
+ 690 701
* 204 292
+ 693 703
= 704 1
+ 491 701
+ 510 703
= 707 542
= 703 1
* 5 250
* 17 271
= 711 70
* 204 1
* 1 204
= 713 714
spec 66 185 438
spec 715 5 716
refl 710
law 718
subst 712 250 490 717 719
* 490 5
* 509 1
* 17 713
= 722 723
* 259 1
* 107 59
= 725 726
all 727
spec 86 5 438
spec 728 185 729
spec 724 5 730
* 250 5
* 271 17
* 1 17
= 733 734
refl 732
law 736
subst 735 250 490 717 737
= 1 733
* 271 1
* 204 70
= 740 741
* 202 5
* 743 1
* 202 59
= 744 745
all 746
spec 86 185 438
spec 747 5 748
spec 742 5 749
subst 739 732 701 750 737
subst 709 732 721 738 751
subst 709 721 710 731 752
subst 709 710 492 720 753
refl 706
law 755
subst 708 701 492 754 756
+ 1 703
= 704 758
= 693 1
* 1 250
* 5 271
= 762 59
refl 761
law 764
subst 763 250 490 717 765
* 488 5
* 507 1
* 5 713
= 768 769
spec 86 1 438
spec 85 185 771
spec 770 5 772
* 257 5
* 204 5
* 775 17
= 776 734
spec 715 1 716
refl 774
law 779
subst 777 257 488 778 780
= 1 776
* 775 1
* 204 59
= 783 784
spec 747 1 748
spec 785 5 786
subst 782 774 690 787 780
subst 760 774 767 781 788
subst 760 767 761 773 789
subst 760 761 491 766 790
refl 702
law 792
subst 759 690 491 791 793
subst 705 706 493 757 794
+ 673 1
* 204 796
+ 693 713
= 797 798
* 202 8
* 202 1
+ 743 801
= 800 802
all 803
spec 74 185 438
spec 804 64 805
spec 799 233 806
subst 700 702 493 795 807
refl 697
law 809
subst 699 691 493 808 810
+ 1 694
= 695 812
refl 692
law 814
subst 813 690 491 791 815
subst 696 697 494 811 816
spec 799 669 806
subst 689 692 494 817 818
refl 686
law 820
subst 688 680 494 819 821
+ 1 683
= 684 823
= 682 1
* 1 257
* 5 775
= 827 59
refl 826
law 829
subst 828 257 488 778 830
* 488 1
spec 770 1 772
* 257 1
* 775 5
= 835 64
refl 834
law 837
subst 836 257 488 778 838
= 1 835
spec 785 1 786
subst 840 834 679 841 838
subst 825 834 832 839 842
subst 825 832 826 833 843
subst 825 826 489 831 844
refl 681
law 846
subst 824 679 489 845 847
subst 685 686 495 822 848
+ 233 1
* 204 850
+ 682 713
= 851 852
spec 804 234 805
spec 853 670 854
subst 678 681 495 849 855
= 499 713
= 473 1
+ 671 0
add0 671
law 860
+ 671 359
+ 676 359
+ 676 1
= 863 864
mul0 0
law 866
refl 862
law 868
subst 865 359 0 867 869
+ 1 359
= 473 871
= 472 1
* 13 13
* 224 224
= 875 1
+ 234 64
+ 877 669
+ 233 673
+ 879 1
+ 233 796
= 880 881
+ 292 5
+ 883 1
+ 292 8
= 884 885
all 886
spec 23 234 438
spec 887 64 888
spec 882 669 889
* 1 13
* 5 13
+ 891 892
* 5 224
* 17 224
+ 894 895
= 896 1
+ 877 892
+ 879 895
= 899 880
= 895 1
+ 59 233
+ 69 292
+ 1 292
= 903 904
= 70 734
spec 66 5 438
spec 906 1 907
refl 902
law 909
subst 905 59 64 908 910
* 107 8
+ 259 253
= 912 913
all 914
spec 74 5 438
spec 915 1 916
spec 72 5 917
subst 901 902 669 911 918
refl 898
law 920
subst 900 892 669 919 921
+ 1 895
= 896 923
* 5 8
+ 233 59
= 925 926
spec 74 1 438
spec 73 1 928
spec 927 5 929
refl 893
law 931
subst 924 891 877 930 932
subst 897 898 878 922 933
* 224 1
+ 59 70
= 935 936
spec 80 1 438
spec 79 5 938
spec 937 13 939
subst 876 893 878 934 940
subst 876 878 671 890 941
* 13 8
* 224 18
= 944 935
refl 943
law 946
subst 945 8 13 464 947
* 1 18
= 472 949
refl 238
law 951
subst 950 8 13 464 952
subst 873 943 874 948 953
subst 873 874 671 942 954
refl 361
law 956
subst 872 238 671 955 957
subst 858 862 859 870 958
subst 858 859 671 861 959
refl 372
law 961
subst 857 361 671 960 962
subst 668 672 495 856 963
refl 374
law 965
subst 667 372 495 964 966
subst 622 626 623 665 967
subst 622 623 495 625 968
refl 619
law 970
subst 621 374 495 969 971
+ 1 501
= 502 973
= 498 1
+ 0 370
+ 0 439
= 977 2
refl 976
law 979
subst 978 370 0 454 980
+ 1 439
= 498 982
= 497 1
* 0 441
spec 49 441 438
= 497 48
refl 369
law 988
subst 987 307 441 450 989
subst 984 985 0 986 990
refl 371
law 992
subst 983 369 0 991 993
subst 975 976 635 981 994
subst 975 635 0 637 995
refl 375
law 997
subst 974 371 0 996 998
subst 616 619 617 972 999
subst 616 617 495 618 1000
refl 376
law 1002
subst 615 375 495 1001 1003
subst 505 506 496 613 1004
subst 504 376 496 1005 1003
= 486 332
= 485 1
= 485 713
refl 311
law 1010
subst 1009 238 671 955 1011
subst 1008 672 495 856 1012
refl 312
law 1014
subst 1007 311 495 1013 1015
subst 487 496 376 1006 1016
subst 484 312 376 1017 438
* 1 187
* 1 1019
* 5 187
* 1 1021
* 5 1021
+ 299 291
+ 299 1024
+ 292 1025
+ 1023 1026
+ 1022 1027
+ 1022 1028
+ 1020 1029
= 1 483
+ 1022 1023
+ 1022 1032
+ 1020 1033
+ 1026 1034
* 107 187
* 187 187
+ 1036 1037
+ 1036 1038
+ 291 1039
* 17 185
* 5 1041
* 17 1041
+ 1042 1043
+ 1042 1044
+ 492 1045
+ 1040 1046
= 1047 1
+ 1023 1025
+ 1022 1049
+ 1022 1050
+ 1020 1051
+ 292 1052
+ 1043 1039
+ 1042 1054
+ 1042 1055
+ 492 1056
+ 291 1057
= 1058 1
+ 292 1051
+ 1020 1060
+ 291 1056
+ 492 1062
+ 492 1
= 1063 1064
= 1062 1
+ 292 1050
+ 1022 1067
+ 291 1055
+ 1042 1069
+ 1042 1
= 1070 1071
= 1069 1
+ 292 1049
+ 1022 1074
+ 291 1054
+ 1042 1076
= 1077 1071
+ 1043 1
+ 291 1079
+ 291 1
+ 1043 1081
= 1080 1082
+ 1037 8
+ 1037 1
+ 5 1085
= 1084 1086
all 1087
spec 34 292 438
spec 1088 1023 1089
spec 1083 1025 1090
refl 1075
law 1092
subst 1078 1074 1027 1091 1093
+ 291 1071
+ 1042 1081
= 1095 1096
spec 1088 1022 1089
spec 1097 1049 1098
subst 1073 1075 1028 1094 1099
refl 1068
law 1101
subst 1072 1067 1028 1100 1102
spec 1097 1050 1098
subst 1066 1068 1029 1103 1104
refl 1061
law 1106
subst 1065 1060 1029 1105 1107
+ 291 1064
+ 492 1081
= 1109 1110
spec 1088 1020 1089
spec 1111 1051 1112
subst 1059 1061 1030 1108 1113
+ 1025 1034
+ 292 1115
+ 1039 1046
+ 291 1117
= 1118 1081
= 1117 1
+ 1023 1024
+ 1022 1121
+ 1022 1122
+ 1020 1123
+ 299 1124
+ 1043 1038
+ 1042 1126
+ 1042 1127
+ 492 1128
+ 1036 1129
= 1130 1
+ 299 1123
+ 1020 1132
+ 1036 1128
+ 492 1134
= 1135 1064
= 1134 1
+ 299 1122
+ 1022 1138
+ 1036 1127
+ 1042 1140
= 1141 1071
= 1140 1
+ 299 1121
+ 1022 1144
+ 1036 1126
+ 1042 1146
= 1147 1071
+ 1036 1079
+ 1036 1
+ 1043 1150
= 1149 1151
* 187 185
+ 1153 8
+ 1153 1
+ 5 1155
= 1154 1156
all 1157
spec 34 299 438
spec 1158 1023 1159
spec 1152 1024 1160
refl 1145
law 1162
subst 1148 1144 1049 1161 1163
+ 1036 1071
+ 1042 1150
= 1165 1166
spec 1158 1022 1159
spec 1167 1121 1168
subst 1143 1145 1050 1164 1169
refl 1139
law 1171
subst 1142 1138 1050 1170 1172
spec 1167 1122 1168
subst 1137 1139 1051 1173 1174
refl 1133
law 1176
subst 1136 1132 1051 1175 1177
+ 1036 1064
+ 492 1150
= 1179 1180
spec 1158 1020 1159
spec 1181 1123 1182
subst 1131 1133 1052 1178 1183
+ 1024 1034
+ 299 1185
+ 1038 1046
+ 1036 1187
= 1188 1150
= 1187 1
+ 1023 291
+ 1022 1191
+ 1022 1192
+ 1020 1193
+ 299 1194
+ 1043 1037
+ 1042 1196
+ 1042 1197
+ 492 1198
+ 1036 1199
= 1200 1
+ 299 1193
+ 1020 1202
+ 1036 1198
+ 492 1204
= 1205 1064
= 1204 1
+ 299 1192
+ 1022 1208
+ 1036 1197
+ 1042 1210
= 1211 1071
= 1210 1
+ 299 1191
+ 1022 1214
+ 1036 1196
+ 1042 1216
= 1217 1071
spec 1152 291 1160
refl 1215
law 1220
subst 1218 1214 1121 1219 1221
spec 1167 1191 1168
subst 1213 1215 1122 1222 1223
refl 1209
law 1225
subst 1212 1208 1122 1224 1226
spec 1167 1192 1168
subst 1207 1209 1123 1227 1228
refl 1203
law 1230
subst 1206 1202 1123 1229 1231
spec 1181 1193 1182
subst 1201 1203 1124 1232 1233
+ 291 1034
+ 299 1235
+ 1037 1046
+ 1036 1237
= 1238 1150
= 1237 1
+ 291 1033
+ 1020 1241
+ 1037 1045
+ 492 1243
= 1244 1064
= 1243 1
+ 291 1032
+ 1022 1247
+ 1037 1044
+ 1042 1249
= 1250 1071
= 1249 1
+ 291 1023
+ 1022 1253
+ 1037 1043
+ 1042 1255
= 1256 1071
+ 1 1037
= 1085 1258
spec 15 291 438
spec 1259 1023 1260
refl 1254
law 1262
subst 1257 1253 1191 1261 1263
+ 1037 1071
+ 1042 1085
= 1265 1266
* 185 185
+ 1268 8
+ 1268 1
+ 5 1270
= 1269 1271
all 1272
spec 34 291 438
spec 1273 1022 1274
spec 1267 1023 1275
subst 1252 1254 1192 1264 1276
refl 1248
law 1278
subst 1251 1247 1192 1277 1279
spec 1267 1032 1275
subst 1246 1248 1193 1280 1281
refl 1242
law 1283
subst 1245 1241 1193 1282 1284
+ 1037 1064
+ 492 1085
= 1286 1287
spec 1273 1020 1274
spec 1288 1033 1289
subst 1240 1242 1194 1285 1290
refl 1236
law 1292
subst 1239 1235 1194 1291 1293
+ 1038 1
+ 1036 1085
= 1295 1296
+ 1153 5
+ 1298 1
= 1299 1154
all 1300
spec 23 299 438
spec 1301 291 1302
spec 1297 1034 1303
subst 1190 1236 1195 1294 1304
subst 1190 1195 1124 1234 1305
refl 1186
law 1307
subst 1189 1185 1124 1306 1308
+ 1039 1
+ 1036 1295
= 1310 1311
spec 1301 1024 1302
spec 1312 1034 1313
subst 1120 1186 1125 1309 1314
subst 1120 1125 1052 1184 1315
refl 1116
law 1317
subst 1119 1115 1052 1316 1318
+ 1040 1
+ 291 1310
= 1320 1321
+ 1037 5
+ 1323 1
= 1324 1084
all 1325
spec 23 292 438
spec 1326 1025 1327
spec 1322 1034 1328
subst 1048 1116 1053 1319 1329
subst 1048 1053 1030 1114 1330
+ 1026 309
+ 1040 482
= 1333 1320
= 482 1
* 187 671
* 185 676
= 1337 1
* 187 234
* 187 670
+ 1339 1340
* 185 675
+ 701 1342
= 1343 1
+ 1020 1340
+ 492 1342
= 1346 1064
= 1342 1
* 187 64
* 187 669
+ 1349 1350
* 185 673
* 185 674
+ 1352 1353
= 1354 1
+ 1022 1350
+ 1042 1353
= 1357 1071
= 1353 1
* 187 233
+ 1349 1360
* 185 292
+ 1352 1362
= 1363 1
+ 1022 1360
+ 1042 1362
= 1366 1071
= 1362 1
* 5 256
* 185 17
* 17 1370
= 1371 70
= 257 488
spec 66 187 438
spec 1373 5 1374
refl 1369
law 1376
subst 1372 256 1021 1375 1377
* 1021 5
* 1041 1
* 17 257
= 1380 1381
spec 728 187 729
spec 1382 5 1383
* 256 5
* 1370 17
= 1386 734
refl 1385
law 1388
subst 1387 256 1021 1375 1389
= 1 1386
* 1370 1
* 185 70
= 1392 1393
all 785
spec 86 187 438
spec 1395 5 1396
spec 1394 5 1397
subst 1391 1385 1360 1398 1389
subst 1368 1385 1379 1390 1399
subst 1368 1379 1369 1384 1400
subst 1368 1369 1023 1378 1401
refl 1365
law 1403
subst 1367 1360 1023 1402 1404
+ 1 1362
= 1363 1406
= 1352 1
* 1 256
* 5 1370
= 1410 59
refl 1409
law 1412
subst 1411 256 1021 1375 1413
* 1019 5
* 490 1
* 5 257
= 1416 1417
spec 85 187 771
spec 1418 5 1419
* 251 5
* 250 17
= 1422 734
spec 1373 1 1374
refl 1421
law 1425
subst 1423 251 1019 1424 1426
= 1 1422
* 250 1
* 185 59
= 1429 1430
spec 1395 1 1396
spec 1431 5 1432
subst 1428 1421 1349 1433 1426
subst 1408 1421 1415 1427 1434
subst 1408 1415 1409 1420 1435
subst 1408 1409 1022 1414 1436
refl 1361
law 1438
subst 1407 1349 1022 1437 1439
subst 1364 1365 1032 1405 1440
* 185 796
+ 1352 257
= 1442 1443
* 204 8
+ 775 713
= 1445 1446
all 1447
spec 74 187 438
spec 1448 64 1449
spec 1444 233 1450
subst 1359 1361 1032 1441 1451
refl 1356
law 1453
subst 1358 1350 1032 1452 1454
+ 1 1353
= 1354 1456
refl 1351
law 1458
subst 1457 1349 1022 1437 1459
subst 1355 1356 1033 1455 1460
spec 1444 669 1450
subst 1348 1351 1033 1461 1462
refl 1345
law 1464
subst 1347 1340 1033 1463 1465
+ 1 1342
= 1343 1467
= 701 1
* 1 251
= 710 59
refl 1470
law 1472
subst 1471 251 1019 1424 1473
* 1019 1
spec 1418 1 1419
* 251 1
= 732 64
refl 1477
law 1479
subst 1478 251 1019 1424 1480
= 1 732
spec 1431 1 1432
subst 1482 1477 1339 1483 1480
subst 1469 1477 1475 1481 1484
subst 1469 1475 1470 1476 1485
subst 1469 1470 1020 1474 1486
refl 1341
law 1488
subst 1468 1339 1020 1487 1489
subst 1344 1345 1034 1466 1490
* 185 850
+ 701 257
= 1492 1493
spec 1448 234 1449
spec 1494 670 1495
subst 1338 1341 1034 1491 1496
= 482 257
refl 309
law 1499
subst 1498 238 671 955 1500
subst 1335 1336 1034 1497 1501
refl 1332
law 1503
subst 1334 309 1034 1502 1504
+ 1 482
= 483 1506
= 470 1
* 441 441
+ 107 187
* 1510 1510
= 1511 1
+ 292 299
+ 1513 1024
+ 291 1036
+ 1515 1
+ 291 1150
= 1516 1517
spec 1326 299 1327
spec 1518 1024 1519
* 17 441
* 107 441
+ 1521 1522
* 107 1510
* 187 1510
+ 1524 1525
= 1526 1
+ 1513 1522
+ 1515 1525
= 1529 1516
= 1525 1
+ 289 291
* 187 107
+ 1533 1037
= 1534 1258
= 251 1019
spec 66 107 438
spec 1536 17 1537
refl 1532
law 1539
subst 1535 289 299 1538 1540
* 187 108
+ 1533 251
= 1542 1543
* 185 8
+ 250 257
= 1545 1546
all 1547
spec 74 107 438
spec 1548 17 1549
spec 1544 107 1550
subst 1531 1532 1024 1541 1551
refl 1528
law 1553
subst 1530 1522 1024 1552 1554
+ 1 1525
= 1526 1556
* 107 108
+ 291 253
= 1558 1559
* 187 8
+ 256 251
= 1561 1562
all 1563
spec 74 17 438
spec 1564 17 1565
spec 1560 107 1566
refl 1523
law 1568
subst 1557 1521 1513 1567 1569
subst 1527 1528 1514 1555 1570
* 1510 1
+ 253 251
= 1572 1573
* 192 1
+ 251 59
= 1575 1576
all 1577
spec 80 17 438
spec 1578 107 1579
spec 1574 441 1580
subst 1512 1523 1514 1571 1581
subst 1512 1514 1026 1520 1582
* 441 307
* 1510 188
= 1585 1572
refl 1584
law 1587
subst 1586 307 441 450 1588
* 1 188
= 470 1590
refl 308
law 1592
subst 1591 307 441 450 1593
subst 1508 1584 1509 1589 1594
subst 1508 1509 1026 1583 1595
refl 310
law 1597
subst 1507 308 1026 1596 1598
subst 484 1332 1035 1505 1599
subst 484 1035 1030 1331 1600
subst 1031 310 1030 1601 1598
+ 1030 0
add0 1030
law 1604
+ 1 0
= 480 1606
= 479 1
+ 1026 366
+ 1040 478
= 1610 1320
= 478 1
+ 1034 0
add0 1034
law 1614
+ 1034 365
+ 1046 477
+ 1046 1
= 1617 1618
= 477 1
* 185 0
mul0 185
law 1622
= 477 713
refl 365
law 1625
subst 1624 364 0 658 1626
subst 1620 1621 0 1623 1627
refl 1616
law 1629
subst 1619 365 0 1628 1630
+ 1 477
= 478 1632
= 474 1
= 474 257
refl 362
law 1636
subst 1635 361 671 960 1637
subst 1634 1336 1034 1497 1638
refl 366
law 1640
subst 1633 362 1034 1639 1641
subst 1612 1616 1613 1631 1642
subst 1612 1613 1034 1615 1643
refl 1609
law 1645
subst 1611 366 1034 1644 1646
+ 1 478
= 479 1648
= 471 1
+ 1026 0
add0 1026
law 1652
+ 1026 359
+ 1040 359
= 1655 1320
refl 1654
law 1657
subst 1656 359 0 867 1658
= 471 871
refl 360
law 1661
subst 1660 308 1026 1596 1662
subst 1650 1654 1651 1659 1663
subst 1650 1651 1026 1653 1664
refl 367
law 1666
subst 1649 360 1026 1665 1667
subst 1608 1609 1035 1647 1668
subst 1608 1035 1030 1331 1669
refl 368
law 1671
subst 1607 367 1030 1670 1672
subst 481 1603 1030 1605 1673
subst 481 1030 310 1602 1674
subst 481 310 376 1018 1675
mp 377 438 1676
= 0 307
imp 1678 89
= 2 188
imp 1680 89
all 1681
imp 1682 89
= 0 1
imp 1684 89
= 332 5
imp 1686 89
all 1687
imp 1688 89
imp 1685 1689
imp 92 1690
spec 164 0 438
spec 1691 307 1692
spec 92 307 438
mp 1683 1693 1694
* 204 185
= 1696 0
= 1533 0
= 70 0
* 25 25
* 185 1700
+ 470 1701
* 204 1700
+ 51 1703
= 1702 1704
+ 204 1
= 1706 202
imp 1707 89
all 1708
imp 1709 89
= 188 0
imp 1711 89
imp 1710 1712
imp 1705 1713
imp 1699 1714
imp 1698 1715
imp 1697 1716
* 202 204
= 1718 0
+ 185 187
* 1720 1720
* 204 238
+ 1721 1722
* 202 238
+ 51 1724
= 1723 1725
+ 202 1
v n8
= 1727 1728
imp 1729 89
all 1730
imp 1731 89
= 1720 0
imp 1733 89
imp 1732 1734
imp 1726 1735
imp 232 1736
imp 339 1737
imp 1719 1738
all 1739
* 1728 202
= 1741 0
= 271 0
* 210 210
+ 1744 1724
* 1728 238
+ 51 1746
= 1745 1747
+ 1728 1
v n9
= 1749 1750
imp 1751 89
all 1752
imp 1753 89
= 210 0
imp 1755 89
imp 1754 1756
imp 1748 1757
imp 232 1758
imp 1743 1759
imp 1742 1760
all 1761
all 1762
* 1750 1728
= 1764 0
+ 308 1746
* 1750 238
+ 51 1767
= 1766 1768
+ 1750 1
v n10
= 1770 1771
imp 1772 89
all 1773
imp 1774 89
imp 1775 345
imp 1769 1776
imp 232 1777
imp 290 1778
imp 1765 1779
all 1780
all 1781
all 1782
* 1771 187
= 1784 0
* 1771 238
+ 51 1786
= 310 1787
v n11
= 191 1789
imp 1790 89
all 1791
imp 1792 89
imp 1793 345
imp 1788 1794
imp 232 1795
imp 290 1796
imp 1785 1797
all 1798
all 1799
all 1800
all 1801
spec 355 185 438
spec 1802 187 1803
spec 1783 107 1804
spec 1763 17 1805
spec 1740 5 1806
spec 1717 1 1807
mp 339 1808 438
mp 290 1809 438
mp 232 1810 438
mp 313 1811 438
s 185
+ 1813 1
= 1814 204
imp 1815 89
all 1816
imp 1817 89
= 191 1813
imp 1819 89
all 1820
imp 1821 89
s 204
= 1706 1823
imp 1824 89
all 1825
imp 1826 89
+ 1823 1
= 1828 5
imp 1829 89
all 1830
imp 1831 89
= 1706 5
imp 1833 89
all 1834
imp 1835 89
imp 1832 1836
imp 1827 1837
= 1727 17
imp 1839 89
all 1840
imp 1841 89
= 1727 5
imp 1843 89
all 1844
imp 1845 89
imp 103 1846
imp 1842 1847
all 1848
s 187
spec 120 187 438
spec 1849 1850 1851
spec 1838 185 1852
spec 97 187 438
mp 1822 1853 1854
mp 1818 1855 438
mp 343 1812 1856
refl 0
law 1858
subst 145 0 307 438 1859
mp 344 1857 1860
intro 1861
mp 1679 1695 1862
mp 381 438 1863
spec 92 8 438
mp 385 438 1865
imp 409 89
imp 323 89
= 187 208
= 1 107
refl 17
law 1871
subst 1870 17 0 438 1872
+ 187 0
= 1 1874
+ 107 0
add0 107
law 1877
refl 1876
law 1879
subst 1875 1876 107 1878 1880
subst 1869 0 17 1873 1881
mp 386 438 1882
subst 145 0 17 1873 1859
mp 387 438 1884
= 17 25
= 1 5
refl 1
law 1888
subst 1887 1 0 438 1889
+ 17 0
= 1 1891
+ 5 0
add0 5
law 1894
refl 1893
law 1896
subst 1892 1893 5 1895 1897
subst 1886 0 1 1890 1898
mp 388 438 1899
subst 145 0 1 1890 1859
mp 145 1900 1901
intro 1902
mp 390 1885 1903
intro 1904
mp 393 1883 1905
intro 1906
mp 396 438 1907
intro 1908
dne 1909
intro 1910
intro 1911
= 64 0
spec 326 1 438
spec 325 5 1914
= 673 1
= 1 69
refl 59
law 1918
subst 1917 59 64 908 1919
subst 1916 59 0 438 1920
mp 1913 1915 1921
mp 1868 1922 438
mp 145 1912 1923
mp 424 438 1924
intro 1925
= 1 17
refl 5
law 1928
subst 1927 5 0 438 1929
subst 145 0 5 1930 1859
mp 323 438 1931
= 5 13
+ 0 5
= 1 1934
spec 3 1 438
refl 2
law 1937
subst 1935 2 1 1936 1938
subst 1933 0 5 1930 1939
mp 398 1932 1940
intro 1941
mp 401 1885 1942
intro 1943
mp 404 1883 1944
intro 1945
mp 407 438 1946
intro 1947
dne 1948
intro 1949
intro 1950
mp 424 438 1951
intro 1952
mp 1868 1926 1953
intro 1954
dne 1955
intro 1956
= 299 0
= 253 0
imp 146 409
imp 1959 1960
spec 326 17 438
spec 1961 107 1962
= 1036 1
= 1 1533
refl 289
law 1966
subst 1965 289 299 1538 1967
subst 1964 289 0 438 1968
mp 1958 1963 1969
mp 1867 1970 438
mp 387 1957 1971
mp 424 438 1972
intro 1973
= 1 187
refl 107
law 1976
subst 1975 107 0 438 1977
subst 145 0 107 1978 1859
mp 409 438 1979
= 107 225
+ 0 107
= 1 1982
+ 0 17
spec 3 17 438
refl 1984
law 1986
subst 1983 1984 17 1985 1987
subst 1981 0 107 1978 1988
mp 410 438 1989
mp 390 1990 1903
intro 1991
mp 418 1980 1992
intro 1993
intro 1994
intro 1995
intro 1996
intro 1997
mp 145 1998 1923
mp 424 438 1999
intro 2000
mp 401 1990 1942
intro 2002
mp 412 1980 2003
intro 2004
mp 415 438 2005
intro 2006
dne 2007
intro 2008
intro 2009
intro 2010
mp 424 438 2011
intro 2012
mp 1868 2001 2013
intro 2014
dne 2015
mp 424 438 2016
intro 2017
mp 1867 1974 2018
intro 2019
dne 2020
mp 424 1866 2021
intro 2022
mp 427 1864 2023
intro 2024
mp 430 1677 2025
intro 2026
mp 433 469 2027
intro 2028
mp 436 455 2029
intro 2030
intro 2031
+ 1037 291
+ 292 234
* 185 2034
+ 734 70
* 204 2036
+ 2035 2037
+ 2033 2038
+ 2039 0
+ 1036 1533
* 204 2034
* 185 2036
+ 2042 2043
+ 2041 2044
+ 2045 51
= 2040 2046
imp 2047 1705
imp 1699 2048
imp 1698 2049
+ 1268 1037
* 204 235
* 202 237
+ 2052 2053
+ 2051 2054
+ 2055 0
+ 1153 338
* 202 235
* 204 237
+ 2058 2059
+ 2057 2060
+ 2061 51
= 2056 2062
imp 2063 1726
imp 232 2064
imp 339 2065
all 2066
* 204 204
+ 2068 292
* 1728 237
+ 2058 2070
+ 2069 2071
+ 2072 0
+ 509 271
* 1728 235
+ 2075 2053
+ 2074 2076
+ 2077 51
= 2073 2078
imp 2079 1748
imp 232 2080
imp 1743 2081
all 2082
all 2083
* 1750 237
+ 2075 2085
+ 293 2086
+ 2087 0
* 1750 235
+ 2089 2070
+ 300 2090
+ 2091 51
= 2088 2092
imp 2093 1769
imp 232 2094
imp 290 2095
all 2096
all 2097
all 2098
* 1771 237
+ 294 2100
+ 293 2101
+ 2102 0
* 1771 235
+ 2104 302
+ 300 2105
+ 2106 51
= 2103 2107
imp 2108 1788
imp 232 2109
imp 290 2110
all 2111
all 2112
all 2113
all 2114
spec 321 185 438
spec 2115 187 2116
spec 2099 107 2117
spec 2084 17 2118
spec 2067 5 2119
spec 2050 1 2120
mp 290 2121 438
mp 232 2122 438
mp 306 2123 438
mp 313 2032 2124
intro 2125
intro 2126
intro 2127
intro 2128
intro 2129
gen 2130
gen 2131
gen 2132
gen 2133
gen 2134
gen 2135
intro 2136
= 187 0
= 308 312
= 0 312
= 332 486
imp 2141 89
all 2142
imp 2143 89
imp 1689 1685
spec 143 0 438
spec 2145 312 2146
= 332 51
imp 2148 89
all 2149
imp 2150 89
imp 1689 1689
imp 2151 2152
= 332 17
imp 2154 89
all 2155
imp 2156 89
imp 103 1689
imp 2157 2158
all 2159
spec 120 51 438
spec 2160 51 2161
spec 2153 312 2162
= 51 51
= 51 1
imp 2165 1689
spec 105 51 438
spec 2166 51 2167
refl 51
law 2169
mp 2164 2168 2170
mp 2151 2163 2171
s 485
+ 2173 1
= 2174 486
imp 2175 89
all 2176
imp 2177 89
= 332 2173
imp 2179 89
all 2180
imp 2181 89
* 202 308
s 2183
= 332 2184
imp 2185 89
all 2186
imp 2187 89
+ 2184 1
= 2189 5
imp 2190 89
all 2191
imp 2192 89
imp 2193 1689
imp 2188 2194
s 311
spec 2160 2196 2161
spec 2195 312 2197
spec 336 311 438
mp 2182 2198 2199
= 2196 312
= 2173 1
imp 2202 2193
spec 105 2196 438
spec 2203 312 2204
= 1 486
subst 2206 312 496 1016 1015
s 495
= 1 515
s 623
+ 514 0
s 2211
= 2212 147
refl 2210
law 2214
subst 2213 623 495 625 2215
addS 495 0
law 2217
subst 516 2210 2208 2216 2218
refl 506
law 2220
subst 2209 506 2208 2219 2221
= 2173 147
refl 2196
law 2224
subst 2223 311 495 1013 2225
subst 2202 2208 506 2222 2226
subst 2202 506 496 613 2227
subst 2202 496 312 2207 2228
mp 2201 2205 2229
mp 2178 2200 2230
mp 2144 2172 2231
mp 2144 2147 2232
= 234 486
subst 2234 307 0 438 438
= 1 359
refl 359
law 2237
subst 2236 359 0 867 2238
subst 1684 359 312 2235 2239
mp 2140 2233 2240
intro 2241
dne 2242
intro 2243
* 1 472
+ 470 2245
= 470 2246
= 1 185
refl 187
law 2249
subst 2248 187 0 438 2250
* 0 238
+ 308 2252
* 0 472
+ 470 2254
= 1 2255
= 2255 1
+ 1026 2252
+ 1040 2254
= 2259 1320
= 2254 1
* 0 671
spec 49 671 438
= 2254 48
refl 2252
law 2265
subst 2264 238 671 955 2266
subst 2261 2262 0 2263 2267
refl 2258
law 2269
subst 2260 2252 0 2268 2270
+ 1 2254
= 2255 2272
refl 2253
law 2274
subst 2273 308 1026 1596 2275
subst 2257 2258 1651 2271 2276
subst 2257 1651 1026 1653 2277
subst 2256 2253 1026 2278 2275
subst 1508 1026 2253 2279 1596
subst 2247 0 187 2251 2280
subst 1508 310 312 438 2281
mp 2139 2244 2282
intro 2283
= 713 0
= 8 202
imp 2286 89
all 2287
imp 2288 89
imp 2289 145
imp 2285 2290
spec 330 185 438
spec 2291 187 2292
mp 339 2293 438
mp 343 2294 438
mp 2138 2284 2295
intro 2296
intro 2297
intro 2298
intro 2299
intro 2300
intro 2301
gen 2302
gen 2303
gen 2304
gen 2305
gen 2306
gen 2307
mp 356 2137 2308
intro 2309
imp 92 336
spec 129 0 438
spec 2311 1 2312
spec 92 1 438
mp 92 2313 2314
gen 2315
mp 337 2310 2316
intro 2317
= 332 0
imp 2319 89
all 2320
imp 2321 89
spec 135 0 438
imp 170 89
all 2324
imp 2325 89
spec 2160 1 2161
spec 2159 0 2327
spec 1691 1 1692
mp 92 2329 2314
subst 145 0 1 438 1859
mp 145 438 2331
intro 2332
mp 1685 2330 2333
mp 1689 2328 2334
spec 105 1 438
spec 104 0 2336
spec 168 1 438
spec 167 0 2338
subst 103 5 0 438 438
mp 2326 2339 2340
mp 92 2341 2314
mp 145 2337 2342
mp 2326 2335 2343
mp 2322 2323 2344
intro 2345
dne 2346
intro 2347
imp 146 387
imp 1699 2349
spec 326 5 438
spec 2350 1 2351
mp 232 2352 438
mp 146 2353 438
mp 323 2348 2354
mp 145 438 2355
intro 2356
mp 145 438 438
intro 2358
mp 146 2357 2359
intro 2360
dne 2361
intro 2362
intro 2363
gen 2364
gen 2365
mp 331 2318 2366
intro 2367
spec 152 1 438
mp 146 2369 438
* 0 147
= 174 2371
* 107 147
= 2373 2371
imp 2374 409
* 187 147
= 2376 175
= 187 5
imp 2377 2378
all 2379
spec 183 17 438
spec 2380 0 2381
spec 2375 1 2382
mp 2372 2383 438
intro 2384
* 107 6
= 2386 1
= 289 1
* 0 6
= 1 2389
spec 49 147 438
refl 2371
law 2392
subst 2390 2371 0 2391 2393
subst 2388 0 2371 2394 438
= 2386 253
subst 1927 5 147 438 1929
refl 174
law 2398
subst 2396 147 5 2397 2399
subst 2387 69 2371 2395 2400
mp 2372 2385 2401
mp 387 438 2402
intro 2403
gen 2404
mp 150 2370 2405
intro 2406
dne 2407
intro 2408
intro 2409
gen 2410
gen 2411
mp 327 2368 2412
intro 2413
+ 309 1621
+ 308 2415
+ 2416 0
* 204 0
+ 482 2418
+ 470 2419
+ 2420 0
= 2421 1
+ 311 630
+ 0 2423
+ 2424 51
+ 485 1621
+ 0 2426
+ 2427 51
= 2428 1
= 2428 614
= 2427 1
= 2427 2
= 2426 1
+ 495 630
+ 514 1621
= 2435 602
refl 2434
law 2437
subst 2436 630 0 632 2438
+ 1 1621
= 2426 2440
refl 2423
law 2442
subst 2441 311 495 1013 2443
subst 2433 2434 623 2439 2444
subst 2433 623 495 625 2445
refl 2424
law 2447
subst 2432 2423 495 2446 2448
subst 2431 617 495 618 2449
refl 2425
law 2451
subst 2430 2424 495 2450 2452
subst 2429 506 496 613 2453
subst 2429 496 312 2207 2454
+ 2416 304
+ 2424 297
= 2456 2457
+ 292 233
* 204 2459
+ 673 69
* 185 2461
+ 2460 2462
+ 2041 2463
+ 2420 2464
* 185 2459
* 204 2461
+ 2466 2467
+ 2033 2468
+ 2427 2469
= 2465 2470
+ 2469 1
+ 2464 51
= 2472 2473
+ 2420 1
= 2475 2428
imp 2474 2476
imp 2471 2477
* 204 308
* 202 0
+ 2479 2480
+ 1721 2481
* 202 293
* 204 300
+ 2483 2484
+ 2057 2485
+ 2482 2486
+ 2183 2418
+ 0 2488
* 204 293
* 202 300
+ 2490 2491
+ 2051 2492
+ 2489 2493
= 2487 2494
+ 2493 1
+ 2486 5
= 2496 2497
+ 2482 1
+ 2489 5
= 2499 2500
imp 2498 2501
imp 2495 2502
all 2503
* 205 205
* 202 470
* 1728 0
+ 2506 2507
+ 2505 2508
+ 2509 17
* 1728 470
+ 2511 2480
+ 0 2512
+ 2068 1268
* 202 2033
* 1728 2041
+ 2515 2516
+ 2514 2517
+ 2513 2518
= 2510 2519
+ 2518 1
= 2521 18
+ 2509 1
+ 2513 5
= 2523 2524
imp 2522 2525
imp 2520 2526
all 2527
all 2528
+ 202 204
* 2530 2530
* 1728 1721
* 1750 0
+ 2532 2533
+ 2531 2534
+ 2535 17
* 1750 1721
+ 2537 2507
+ 0 2538
+ 2539 107
= 2536 2540
+ 2535 1
+ 2539 5
= 2542 2543
imp 190 2544
imp 2541 2545
all 2546
all 2547
all 2548
+ 1728 202
* 2550 2550
* 1750 2505
* 1771 0
+ 2552 2553
+ 2551 2554
+ 2555 17
= 2556 188
+ 2555 1
= 2558 192
imp 190 2559
imp 2557 2560
all 2561
all 2562
all 2563
all 2564
spec 200 2416 438
spec 2565 2424 2566
spec 2549 297 2567
spec 2529 304 2568
spec 2504 51 2569
spec 2478 0 2570
+ 2415 303
+ 2423 296
= 2572 2573
+ 308 300
+ 0 293
= 2575 2576
+ 470 2041
+ 0 2033
= 2578 2579
+ 2419 1
+ 2426 2468
= 2581 2582
+ 2041 1
+ 2420 2584
= 2585 2470
imp 2583 2586
imp 2580 2587
+ 1721 2057
+ 0 2051
= 2589 2590
+ 2481 1
+ 2488 5
= 2592 2593
+ 2057 1
+ 2482 2595
+ 2051 5
+ 2489 2597
= 2596 2598
imp 2594 2599
imp 2591 2600
all 2601
* 185 204
+ 2603 1696
+ 2505 2604
+ 0 2514
= 2605 2606
+ 2508 1
= 2608 18
+ 2604 1
+ 2509 2610
+ 2514 5
+ 1984 2612
= 2611 2613
imp 2609 2614
imp 2607 2615
all 2616
all 2617
* 204 202
+ 2619 1718
+ 2531 2620
* 202 202
+ 2622 2068
+ 0 2623
= 2621 2624
+ 2531 107
+ 2620 1
+ 2626 2627
+ 2623 5
+ 1984 2629
= 2628 2630
imp 190 2631
imp 2625 2632
all 2633
all 2634
all 2635
+ 2551 187
* 1728 1728
+ 2638 2622
+ 0 2639
= 2637 2640
+ 2551 107
+ 2642 208
+ 2639 5
+ 1984 2644
= 2643 2645
imp 190 2646
imp 2641 2647
all 2648
all 2649
all 2650
all 2651
+ 1750 1728
* 2653 2653
+ 2654 187
+ 0 185
= 2655 2656
+ 2654 107
+ 2658 208
+ 1984 211
= 2659 2660
imp 190 2661
imp 2657 2662
all 2663
all 2664
all 2665
all 2666
all 2667
+ 1771 1750
* 2669 2669
+ 2670 187
= 2671 205
+ 2670 107
+ 2673 208
= 2674 212
imp 190 2675
imp 2672 2676
all 2677
all 2678
all 2679
all 2680
all 2681
all 2682
spec 222 308 438
spec 2683 0 2684
spec 2668 293 2685
spec 2652 300 2686
spec 2636 2415 2687
spec 2618 2423 2688
spec 2602 296 2689
spec 2588 303 2690
+ 293 0
+ 300 308
= 2692 2693
+ 2033 1
+ 2041 470
= 2695 2696
+ 1 2033
= 2578 2698
imp 2697 2699
+ 2051 1
+ 2057 5
= 2701 2702
+ 5 2057
+ 1 2051
= 2704 2705
imp 2703 2706
all 2707
+ 2514 1
= 2709 18
+ 1 2514
= 224 2711
imp 2710 2712
all 2713
all 2714
spec 230 293 438
spec 2715 300 2716
spec 2708 308 2717
spec 2700 0 2718
= 251 0
+ 1037 234
+ 2721 0
+ 1019 251
* 208 208
+ 2723 2724
= 2722 2725
imp 2720 2726
spec 242 107 438
spec 2727 17 2728
mp 290 2729 438
mp 2694 2719 2730
mp 2577 2691 2731
= 2573 2572
+ 2426 1
+ 2419 2463
= 2734 2735
= 2735 2734
imp 2736 2737
+ 2488 1
+ 2481 5
= 2739 2740
= 2740 2739
imp 2741 2742
all 2743
+ 2512 1
= 2745 18
= 18 2745
imp 2746 2747
all 2748
all 2749
spec 248 2423 438
spec 2750 2415 2751
spec 2744 303 2752
spec 2738 296 2753
+ 238 237
+ 0 235
= 2755 2756
+ 187 185
= 1720 2758
+ 185 204
= 205 2760
+ 472 1
+ 0 2459
= 2762 2763
+ 2466 713
+ 2426 2765
+ 2460 257
+ 2419 2767
= 2766 2768
imp 2764 2769
imp 2761 2770
+ 204 202
= 2530 2772
+ 308 1
= 2774 1934
+ 775 801
+ 2488 2776
+ 743 713
+ 2481 2778
= 2777 2779
imp 2775 2780
imp 2773 2781
all 2782
+ 202 1728
= 2550 2784
+ 470 1
= 2786 18
+ 2511 275
* 1728 1
+ 743 2789
+ 2788 2790
* 1728 17
+ 2506 2792
* 1728 5
+ 2794 801
+ 2793 2795
= 2791 2796
imp 2787 2797
imp 2785 2798
all 2799
all 2800
+ 1728 1750
= 2653 2802
* 1750 107
+ 2804 2792
* 1750 1
+ 2794 2806
+ 2805 2807
* 1728 107
* 1750 17
+ 2809 2810
* 1750 5
+ 2812 2789
+ 2811 2813
= 2808 2814
imp 190 2815
imp 2803 2816
all 2817
all 2818
all 2819
+ 1771 187
+ 1750 1771
= 2821 2822
* 1771 107
+ 2824 2810
* 1771 1
+ 256 2826
+ 2825 2827
* 1771 17
+ 2804 2829
* 1771 5
+ 2831 251
+ 2830 2832
= 2828 2833
imp 190 2834
imp 2823 2835
all 2836
all 2837
all 2838
all 2839
+ 1789 187
+ 1771 185
= 2841 2842
* 1789 107
+ 2844 2829
+ 2845 258
* 1789 17
+ 2824 2847
+ 2848 252
= 2846 2849
imp 190 2850
imp 2843 2851
all 2852
all 2853
all 2854
all 2855
all 2856
v n12
+ 2858 187
= 2859 205
* 2858 107
+ 2861 271
+ 2862 258
* 2858 17
+ 274 2864
+ 2865 252
= 2863 2866
imp 190 2867
imp 2860 2868
all 2869
all 2870
all 2871
all 2872
all 2873
all 2874
spec 287 185 438
spec 2875 187 2876
spec 2857 185 2877
spec 2840 187 2878
spec 2820 238 2879
spec 2801 0 2880
spec 2783 235 2881
spec 2771 237 2882
+ 1 204
= 1706 2884
spec 15 185 438
spec 2885 187 2886
mp 2759 2883 2887
+ 2459 1
+ 2461 472
= 2889 2890
+ 472 2461
+ 1 2459
= 2892 2893
imp 2891 2894
+ 293 1
+ 300 5
= 2896 2897
+ 5 300
+ 1 293
= 2899 2900
imp 2898 2901
all 2902
= 2695 18
= 224 2698
imp 2904 2905
all 2906
all 2907
spec 230 235 438
spec 2908 237 2909
spec 2903 238 2910
spec 2895 0 2911
+ 2034 0
+ 2036 1700
= 2913 2914
imp 1699 2915
spec 242 5 438
spec 2916 1 2917
mp 232 2918 438
mp 240 2912 2919
mp 2757 2888 2920
mp 2733 2754 2921
mp 2574 2732 2922
mp 2458 2571 2923
mp 306 2924 438
subst 2422 2425 312 2455 2925
= 1 2421
= 2421 1606
= 2420 1
+ 1026 2415
+ 1040 2419
= 2931 1320
= 2419 1
+ 1034 1621
+ 1046 2418
= 2935 1618
refl 2934
law 2937
subst 2936 1621 0 1623 2938
+ 1 2418
= 2419 2940
refl 2415
law 2942
subst 2941 309 1034 1502 2943
subst 2933 2934 1613 2939 2944
subst 2933 1613 1034 1615 2945
refl 2930
law 2947
subst 2932 2415 1034 2946 2948
+ 1 2419
= 2420 2950
refl 2416
law 2952
subst 2951 308 1026 1596 2953
subst 2929 2930 1035 2949 2954
subst 2929 1035 1030 1331 2955
refl 2417
law 2957
subst 2928 2416 1030 2956 2958
subst 2422 1603 1030 1605 2959
subst 2927 2417 1030 2960 2958
subst 484 1030 2417 2961 1601
subst 484 2417 312 2926 2962
intro 2963
intro 2964
intro 2965
gen 2966
gen 2967
gen 2968
gen 2969
gen 2970
gen 2971
mp 322 2414 2972
intro 2973
* 185 107
* 187 17
+ 2975 2976
+ 2977 258
+ 1533 1370
+ 2979 252
= 2978 2980
+ 272 2979
+ 276 2977
= 2982 2983
* 1728 187
+ 2985 270
+ 338 274
+ 2986 2987
* 202 187
+ 2989 2809
* 204 187
+ 2991 2975
+ 2990 2992
= 2988 2993
+ 2992 1
+ 271 250
+ 2987 2996
= 2995 2997
+ 2986 1
+ 2990 2996
= 2999 3000
imp 2998 3001
imp 2994 3002
* 1750 185
+ 3004 2985
+ 1696 2989
+ 3005 3006
* 1728 185
* 1750 187
+ 3008 3009
* 202 185
+ 3011 2991
+ 3010 3012
= 3007 3013
+ 3012 1
+ 3006 5
= 3015 3016
+ 3005 1
+ 3010 5
= 3018 3019
imp 3017 3020
imp 3014 3021
all 3022
* 1771 204
+ 3024 3004
+ 3025 17
* 1750 204
* 1771 185
+ 3027 3028
* 1728 204
+ 3030 3011
+ 3029 3031
= 3026 3032
+ 3031 1
= 3034 18
+ 3025 1
+ 3029 5
= 3036 3037
imp 3035 3038
imp 3033 3039
all 3040
all 3041
* 1789 202
+ 3043 3024
+ 3044 17
* 1771 202
* 1789 204
+ 3046 3047
+ 3048 107
= 3045 3049
+ 3044 1
+ 3048 5
= 3051 3052
imp 190 3053
imp 3050 3054
all 3055
all 3056
all 3057
* 2858 1728
+ 3059 3043
+ 3060 17
= 3061 188
+ 3060 1
= 3063 192
imp 190 3064
imp 3062 3065
all 3066
all 3067
all 3068
all 3069
spec 200 272 438
spec 3070 276 3071
spec 3058 2977 3072
spec 3042 2979 3073
spec 3023 252 3074
spec 3003 258 3075
+ 1728 185
= 3077 2530
+ 2985 801
+ 338 713
+ 3079 3080
+ 2989 2789
+ 2991 257
+ 3082 3083
= 3081 3084
imp 3078 3085
+ 1750 204
= 3087 2550
+ 2813 2776
+ 2807 2778
= 3089 3090
imp 3088 3091
all 3092
+ 1771 17
= 3094 2653
+ 2831 2806
+ 69 2789
+ 3096 3097
+ 2812 2826
+ 2794 70
+ 3099 3100
= 3098 3101
imp 3095 3102
all 3103
all 3104
+ 1789 17
+ 1771 107
= 3106 3107
* 1789 5
+ 3109 2826
+ 3110 254
* 1789 1
+ 2831 3112
+ 3113 260
= 3111 3114
imp 3108 3115
all 3116
all 3117
all 3118
+ 2858 17
= 3120 188
* 2858 5
+ 3122 251
+ 3123 254
* 2858 1
+ 256 3125
+ 3126 260
= 3124 3127
imp 3121 3128
all 3129
all 3130
all 3131
all 3132
spec 268 202 438
spec 3133 204 3134
spec 3119 185 3135
spec 3105 187 3136
spec 3093 107 3137
spec 3086 17 3138
mp 206 3139 438
mp 2984 3076 3140
* 107 185
* 17 187
+ 3142 3143
+ 3144 258
+ 1041 1036
+ 3146 252
= 3145 3147
+ 2977 3146
+ 2979 3144
= 3149 3150
* 107 204
+ 3152 1153
+ 2992 3153
* 187 204
+ 3155 3142
+ 2987 3156
= 3154 3157
+ 3156 1
+ 3153 2996
= 3159 3160
imp 3161 2998
imp 3158 3162
* 187 202
+ 3164 2603
+ 3012 3165
* 185 202
+ 3167 3155
+ 3006 3168
= 3166 3169
+ 3168 1
+ 3165 5
= 3171 3172
imp 3173 3017
imp 3170 3174
all 3175
+ 3031 17
+ 1718 3008
* 204 1728
+ 3179 3167
+ 3178 3180
= 3177 3181
+ 3180 1
= 3183 18
+ 3178 5
= 3034 3185
imp 3184 3186
imp 3182 3187
all 3188
all 3189
* 1750 202
+ 3191 3030
+ 3192 17
+ 1741 3027
+ 3194 107
= 3193 3195
+ 3192 1
+ 3194 5
= 3197 3198
imp 190 3199
imp 3196 3200
all 3201
all 3202
all 3203
* 1771 1728
+ 3205 3191
+ 3206 17
= 3207 188
+ 3206 1
= 3209 192
imp 190 3210
imp 3208 3211
all 3212
all 3213
all 3214
all 3215
spec 200 2977 438
spec 3216 2979 3217
spec 3204 3144 3218
spec 3190 3146 3219
spec 3176 252 3220
spec 3163 258 3221
= 3154 1
+ 1036 3142
+ 1041 3224
+ 3143 3225
= 1 3157
= 3157 1
+ 3143 3142
+ 3146 3229
+ 3142 3155
+ 3153 3231
= 3232 1
+ 3143 3224
+ 1041 3234
+ 3142 1
+ 3152 3236
+ 3152 1
+ 3142 3238
= 3237 3239
+ 3164 8
+ 3164 1
+ 5 3242
= 3241 3243
all 3244
spec 34 1041 438
spec 3245 3143 3246
spec 3240 3224 3247
+ 1036 3229
+ 1041 3249
+ 1153 3231
+ 3152 3251
= 3252 3238
+ 1153 3236
+ 3142 1155
= 3254 3255
+ 2603 8
+ 2603 1
+ 5 3258
= 3257 3259
all 3260
spec 34 1036 438
spec 3261 3143 3262
spec 3256 3142 3263
refl 3250
law 3265
subst 3253 3249 3234 3264 3266
+ 3153 1
+ 3152 1155
= 3268 3269
+ 3164 5
+ 3271 1
= 3272 3241
all 3273
spec 23 1041 438
spec 3274 1036 3275
spec 3270 3229 3276
subst 3233 3250 3235 3267 3277
subst 3233 3235 3226 3248 3278
+ 3146 3144
+ 3153 3156
= 3281 3268
+ 3155 1
+ 1 3155
= 3283 3284
spec 15 3142 438
spec 3285 3143 3286
refl 3280
law 3288
subst 3282 3144 3229 3287 3289
+ 1 3156
= 3157 3291
= 2987 1
+ 1036 1041
+ 1 1153
= 1155 3295
spec 15 1036 438
spec 3296 1041 3297
+ 1036 1370
+ 1153 274
= 3300 1155
spec 715 17 716
refl 3299
law 3303
subst 3301 1370 1041 3302 3304
+ 1 274
= 2987 3306
spec 1373 107 1374
refl 2979
law 3309
subst 3307 1533 1036 3308 3310
subst 3293 3299 3294 3305 3311
subst 3293 3294 3146 3298 3312
refl 3150
law 3314
subst 3292 2979 3146 3313 3315
subst 3228 3280 3230 3290 3316
subst 3228 3230 3226 3279 3317
subst 3227 3150 3226 3318 3315
+ 3229 3146
+ 3231 3153
= 3321 1
+ 3142 3146
+ 3143 3323
+ 3155 3153
+ 3142 3325
= 3326 3236
= 3325 1
+ 3142 1036
+ 1041 3329
+ 3155 1153
+ 3152 3331
= 3332 3238
spec 3285 1036 3286
refl 3330
law 3335
subst 3333 3329 3224 3334 3336
+ 3155 3238
+ 3152 3283
= 3338 3339
+ 3167 8
+ 3167 1
+ 5 3342
= 3341 3343
all 3344
spec 34 3142 438
spec 3345 1041 3346
spec 3340 1036 3347
subst 3328 3330 3225 3337 3348
refl 3324
law 3350
subst 3327 3323 3225 3349 3351
+ 3231 1
+ 3142 3283
= 3353 3354
+ 3155 5
+ 3356 1
+ 3155 8
= 3357 3358
all 3359
spec 23 3143 438
spec 3360 3142 3361
spec 3355 3146 3362
subst 3322 3324 3226 3352 3363
+ 1 3153
= 3154 3365
= 2992 1
+ 3142 2976
+ 3155 2975
= 3369 3283
spec 1373 17 1374
refl 3368
law 3372
subst 3370 2976 3143 3371 3373
+ 1 2975
= 2992 3375
spec 715 107 716
refl 2977
law 3378
subst 3376 2975 3142 3377 3379
subst 3367 3368 3144 3374 3380
subst 3367 3144 3229 3287 3381
refl 3149
law 3383
subst 3366 2977 3229 3382 3384
subst 3223 3320 3226 3364 3385
subst 3223 3226 3150 3319 3386
mp 3151 3222 3387
+ 490 1019
+ 3389 258
+ 488 1021
+ 3391 252
= 3390 3392
+ 3144 3391
+ 3146 3389
= 3394 3395
+ 507 1041
+ 3156 3397
+ 509 490
+ 3153 3399
= 3398 3400
+ 3399 1
+ 3397 2996
= 3402 3403
imp 3404 3161
imp 3401 3405
+ 523 3152
+ 3168 3407
+ 545 509
+ 3165 3409
= 3408 3410
+ 3409 1
+ 3407 5
= 3412 3413
imp 3414 3173
imp 3411 3415
all 3416
+ 3180 17
* 185 1728
+ 3419 2619
* 187 1728
+ 3421 545
+ 3420 3422
= 3418 3423
+ 3422 1
= 3425 18
+ 3420 5
= 3183 3427
imp 3426 3428
imp 3424 3429
all 3430
all 3431
* 202 1750
+ 3433 3179
+ 3434 17
* 204 1750
* 202 1728
+ 3436 3437
+ 3438 107
= 3435 3439
+ 3434 1
+ 3438 5
= 3441 3442
imp 190 3443
imp 3440 3444
all 3445
all 3446
all 3447
* 1728 1771
+ 3449 3433
+ 3450 17
= 3451 188
+ 3450 1
= 3453 192
imp 190 3454
imp 3452 3455
all 3456
all 3457
all 3458
all 3459
spec 200 3144 438
spec 3460 3146 3461
spec 3448 3389 3462
spec 3432 3391 3463
spec 3417 252 3464
spec 3406 258 3465
= 192 307
+ 3155 253
+ 507 70
+ 3468 3469
+ 3152 251
+ 509 59
+ 3471 3472
= 3470 3473
imp 3467 3474
= 210 1720
+ 775 257
+ 69 251
+ 3477 3478
+ 250 713
+ 256 70
+ 3480 3481
= 3479 3482
imp 3476 3483
all 3484
all 3485
+ 202 17
+ 204 107
= 3487 3488
+ 2778 254
+ 2776 260
= 3490 3491
imp 3489 3492
all 3493
all 3494
all 3495
+ 1728 17
= 3497 188
+ 2794 251
+ 3499 254
+ 256 2789
+ 3501 260
= 3500 3502
imp 3498 3503
all 3504
all 3505
all 3506
all 3507
spec 268 107 438
spec 3508 17 3509
spec 3496 5 3510
spec 3486 1 3511
spec 264 185 3512
spec 3475 187 3513
mp 190 3514 438
mp 3396 3466 3515
+ 1370 775
+ 3399 3517
= 3518 1
+ 1021 490
+ 488 3520
+ 1019 3521
= 1 3403
= 3403 1
+ 1019 490
+ 3391 3525
+ 490 509
+ 3397 3527
= 3528 1
+ 1019 3520
+ 488 3530
+ 490 1
+ 507 3532
+ 507 1
+ 490 3534
= 3533 3535
+ 523 8
+ 523 1
+ 5 3538
= 3537 3539
all 3540
spec 34 488 438
spec 3541 1019 3542
spec 3536 3520 3543
+ 1021 3525
+ 488 3545
+ 1041 3527
+ 507 3547
= 3548 3534
+ 1041 3532
+ 1041 1
+ 490 3551
= 3550 3552
+ 3152 8
+ 5 3238
= 3554 3555
all 3556
spec 34 1021 438
spec 3557 1019 3558
spec 3553 490 3559
refl 3546
law 3561
subst 3549 3545 3530 3560 3562
+ 3397 1
+ 507 3551
= 3564 3565
+ 523 5
+ 3567 1
= 3568 3537
all 3569
spec 23 488 438
spec 3570 1021 3571
spec 3566 3525 3572
subst 3529 3546 3531 3563 3573
subst 3529 3531 3522 3544 3574
= 3403 3564
= 2996 1
+ 509 1
+ 1 509
= 3578 3579
spec 15 490 438
spec 3580 1019 3581
+ 490 251
+ 509 250
= 3584 3578
refl 3583
law 3586
subst 3585 251 1019 1424 3587
+ 1 250
= 2996 3589
refl 252
law 3591
subst 3590 250 490 717 3592
subst 3577 3583 3389 3588 3593
subst 3577 3389 3525 3582 3594
refl 3392
law 3596
subst 3576 252 3525 3595 3597
subst 3524 3526 3522 3575 3598
subst 3523 3392 3522 3599 3597
+ 3525 3391
+ 3527 3397
= 3602 1
+ 490 3391
+ 1019 3604
+ 509 3397
+ 490 3606
= 3607 3532
= 3606 1
+ 490 1021
+ 488 3610
+ 509 1041
+ 507 3612
= 3613 3534
spec 3580 1021 3581
refl 3611
law 3616
subst 3614 3610 3520 3615 3617
+ 509 3534
+ 507 3578
= 3619 3620
+ 545 8
+ 545 1
+ 5 3623
= 3622 3624
all 3625
spec 34 490 438
spec 3626 488 3627
spec 3621 1021 3628
subst 3609 3611 3521 3618 3629
refl 3605
law 3631
subst 3608 3604 3521 3630 3632
+ 3527 1
+ 490 3578
= 3634 3635
+ 509 5
+ 3637 1
+ 509 8
= 3638 3639
all 3640
spec 23 1019 438
spec 3641 490 3642
spec 3636 3391 3643
subst 3603 3605 3522 3633 3644
+ 3525 258
+ 3527 3517
= 3647 3634
= 3517 1
+ 1021 488
+ 1 1041
= 3551 3651
spec 15 1021 438
spec 3652 488 3653
+ 1021 257
+ 1041 775
= 3656 3551
refl 3655
law 3658
subst 3657 257 488 778 3659
+ 1 775
= 3517 3661
refl 258
law 3663
subst 3662 256 1021 1375 3664
subst 3649 3655 3650 3660 3665
subst 3649 3650 3391 3654 3666
refl 3646
law 3668
subst 3648 258 3391 3667 3669
+ 1 3517
= 3518 3671
refl 3390
law 3673
subst 3672 3389 3525 3582 3674
subst 3519 3646 3601 3670 3675
subst 3519 3601 3522 3645 3676
subst 3519 3522 3392 3600 3677
mp 3393 3516 3678
mp 3148 3388 3679
mp 2981 3141 3680
intro 3681
intro 3682
gen 3683
gen 3684
gen 3685
gen 3686
gen 3687
gen 3688
gen 3689
gen 3690
mp 288 2974 3691
intro 3692
+ 289 256
+ 2996 3694
= 3695 1
* 186 5
* 188 1
+ 3697 3698
* 3488 17
* 1720 5
+ 3700 3701
= 3702 1
* 188 5
+ 3704 3698
* 1720 17
+ 3706 3701
= 3707 1
* 186 1
+ 3704 3709
* 3488 5
+ 3706 3711
= 3712 1
* 5 107
+ 3714 1021
+ 488 3715
+ 734 3716
+ 2976 259
+ 3517 3718
= 1 3719
= 3719 1
+ 734 3714
+ 3391 3722
+ 3714 3143
+ 3397 3724
= 3725 1
+ 734 3715
+ 488 3727
+ 3714 1
+ 507 3729
+ 3714 3534
= 3730 3731
spec 3541 734 3542
spec 3732 3715 3733
+ 1021 3722
+ 488 3735
+ 1041 3724
+ 507 3737
= 3738 3534
= 3737 1
+ 1021 3714
+ 734 3741
+ 1041 3143
+ 3714 3743
= 3744 3729
spec 3652 3714 3653
refl 3742
law 3747
subst 3745 3741 3715 3746 3748
+ 1041 3729
+ 3714 3551
= 3750 3751
spec 3557 734 3558
spec 3752 3714 3753
subst 3740 3742 3727 3749 3754
refl 3736
law 3756
subst 3739 3735 3727 3755 3757
spec 3566 3722 3572
subst 3726 3736 3728 3758 3759
subst 3726 3728 3717 3734 3760
+ 3391 260
+ 3397 3718
= 3763 3564
= 3718 1
+ 3714 734
+ 3143 1
+ 1 3143
= 3767 3768
spec 15 3714 438
spec 3769 734 3770
+ 3714 70
+ 3143 259
= 3773 3767
* 1 107
= 253 3775
spec 66 17 438
spec 3776 1 3777
refl 3772
law 3779
subst 3774 70 734 3778 3780
+ 1 259
= 3718 3782
spec 1536 5 1537
refl 260
law 3785
subst 3783 259 3714 3784 3786
subst 3765 3772 3766 3781 3787
subst 3765 3766 3722 3771 3788
refl 3762
law 3790
subst 3764 260 3722 3789 3791
+ 1 3718
= 3719 3793
refl 261
law 3795
subst 3794 258 3391 3667 3796
subst 3721 3762 3723 3792 3797
subst 3721 3723 3717 3761 3798
subst 3720 261 3717 3799 3796
+ 734 488
+ 3715 3801
+ 3143 1041
+ 3714 507
+ 3803 3804
= 3805 1
+ 734 3391
+ 3714 3807
+ 3714 3397
+ 3143 3809
= 3810 1
+ 3714 3391
+ 734 3812
+ 3143 3397
+ 3714 3814
= 3815 3729
+ 3143 3534
+ 507 3767
= 3817 3818
+ 3142 8
+ 5 3236
= 3820 3821
all 3822
spec 34 3714 438
spec 3823 488 3824
spec 3819 1021 3825
refl 3813
law 3827
subst 3816 3812 3716 3826 3828
+ 3143 3729
+ 3714 3767
= 3830 3831
spec 3823 734 3824
spec 3832 3391 3833
subst 3811 3813 3717 3829 3834
+ 1021 3801
+ 3714 3836
+ 1041 3804
+ 3143 3838
= 3839 3767
= 3838 1
+ 734 3650
+ 1041 507
+ 3714 3843
= 3844 3729
refl 3842
law 3846
subst 3845 3650 3391 3654 3847
spec 3752 488 3753
subst 3841 3842 3807 3848 3849
refl 3837
law 3851
subst 3840 3836 3807 3850 3852
+ 3803 1
+ 3143 3551
= 3854 3855
+ 3142 5
+ 3857 1
= 3858 3820
all 3859
spec 23 3714 438
spec 3860 1021 3861
spec 3856 3801 3862
subst 3806 3837 3808 3853 3863
subst 3806 3808 3717 3835 3864
+ 3715 3709
+ 3803 3711
= 3867 3854
= 3711 1
+ 17 185
* 3870 1
+ 107 204
* 3872 5
= 3873 1
+ 70 257
+ 259 775
= 3876 1
+ 734 257
+ 3714 775
= 3879 3729
refl 3878
law 3881
subst 3880 257 488 778 3882
= 3876 3661
refl 3875
law 3885
subst 3884 70 734 3778 3886
subst 3877 3878 3801 3883 3887
* 3872 1
+ 253 713
= 3889 3890
spec 1578 185 1579
spec 3891 1 3892
subst 3874 3875 3801 3888 3893
= 3711 64
spec 2885 17 2886
refl 3709
law 3897
subst 3895 186 3870 3896 3898
subst 3869 3871 3801 3894 3899
refl 3866
law 3901
subst 3868 3709 3801 3900 3902
+ 1 3711
= 3712 3904
= 3706 1
* 1510 5
* 2758 17
= 3908 1
+ 259 256
+ 2976 1370
= 3911 1
+ 3714 256
+ 3143 1370
= 3914 3767
refl 3913
law 3916
subst 3915 256 1021 1375 3917
+ 1 1370
= 3911 3919
refl 3910
law 3921
subst 3920 259 3714 3784 3922
subst 3912 3913 3715 3918 3923
* 2758 1
+ 251 257
= 3925 3926
* 211 1
+ 257 59
= 3928 3929
all 3930
spec 80 107 438
spec 3931 187 3932
spec 3927 5 3933
subst 3909 3910 3715 3924 3934
= 3706 734
+ 1 185
= 191 3937
spec 15 187 438
spec 3938 107 3939
refl 3704
law 3941
subst 3936 188 1510 3940 3942
subst 3906 3907 3715 3935 3943
refl 3710
law 3945
subst 3905 3704 3715 3944 3946
subst 3713 3866 3802 3903 3947
subst 3713 3802 3717 3865 3948
subst 3713 3717 261 3800 3949
+ 3706 64
= 3707 3951
= 1 3488
refl 186
law 3954
subst 3953 186 188 438 3955
refl 3705
law 3957
subst 3952 188 186 3956 3958
subst 3708 3710 261 3950 3959
+ 734 3701
= 3702 3961
refl 3699
law 3963
subst 3962 186 188 438 3964
subst 3703 3705 261 3960 3965
+ 673 490
+ 1019 3967
+ 3775 3968
= 1 3702
+ 3775 1019
+ 3967 3971
+ 299 509
+ 3973 3520
= 3974 1
+ 3775 3525
+ 673 3976
+ 1021 3527
+ 299 3978
= 3979 1
+ 673 3525
+ 3775 3981
+ 299 3527
+ 1021 3983
+ 1021 1
= 3984 3985
+ 299 3532
+ 299 1
+ 490 3988
= 3987 3989
+ 1036 8
+ 5 1150
= 3991 3992
all 3993
spec 34 673 438
spec 3994 1019 3995
spec 3990 490 3996
refl 3982
law 3998
subst 3986 3981 3968 3997 3999
+ 299 3985
+ 1021 3988
= 4001 4002
spec 3994 3775 3995
spec 4003 3525 4004
subst 3980 3982 3969 4000 4005
+ 490 3971
+ 673 4007
+ 509 3520
+ 299 4009
= 4010 3988
= 4009 1
+ 3775 3389
+ 1021 3399
= 4014 3985
refl 4013
law 4016
subst 4015 3389 3525 3582 4017
+ 509 3985
+ 1021 3578
= 4019 4020
spec 3626 3775 3627
spec 4021 1019 4022
subst 4012 4013 3976 4018 4023
refl 4008
law 4025
subst 4011 4007 3976 4024 4026
+ 3973 1
+ 299 3578
= 4028 4029
+ 1036 5
+ 4031 1
= 4032 3991
all 4033
spec 23 673 438
spec 4034 490 4035
spec 4030 3971 4036
subst 3975 4008 3977 4027 4037
subst 3975 3977 3969 4006 4038
+ 3967 3698
+ 3973 3701
= 4041 4028
= 3701 1
* 2758 5
= 4044 1
+ 256 250
= 4046 1
+ 3775 251
+ 1021 250
= 4049 3985
refl 4048
law 4051
subst 4050 251 1019 1424 4052
= 4046 3589
spec 1536 1 1537
refl 1573
law 4056
subst 4054 253 3775 4055 4057
subst 4047 4048 3971 4053 4058
spec 3927 1 3933
subst 4045 1573 3971 4059 4060
= 3701 64
refl 3698
law 4063
subst 4062 188 1510 3940 4064
subst 4043 1572 3971 4061 4065
refl 4040
law 4067
subst 4042 3698 3971 4066 4068
+ 1 3701
= 3702 4070
= 3700 1
* 3870 5
* 3872 17
= 4074 1
+ 69 250
+ 289 271
= 4077 1
+ 673 250
+ 299 271
= 4080 3988
refl 4079
law 4082
subst 4081 250 490 717 4083
+ 1 271
= 4077 4085
spec 3776 5 3777
refl 4076
law 4088
subst 4086 69 673 4087 4089
subst 4078 4079 3967 4084 4090
spec 3891 5 3892
subst 4075 4076 3967 4091 4092
= 3700 734
refl 3697
law 4095
subst 4094 186 3870 3896 4096
subst 4072 4073 3967 4093 4097
subst 4071 3697 3967 4098 3964
subst 3703 4040 3972 4069 4099
subst 3703 3972 3969 4039 4100
subst 3970 3699 3969 4101 3964
+ 3775 673
+ 3525 4103
+ 1021 299
+ 3527 4105
= 4106 1
+ 3775 3967
+ 1019 4108
+ 490 3985
+ 1021 3532
= 4110 4111
+ 5 3578
= 3639 4113
all 4114
spec 34 1019 438
spec 4115 3775 4116
spec 4112 3967 4117
+ 490 4103
+ 1019 4119
+ 509 4105
+ 490 4121
= 4122 3532
= 4121 1
+ 490 673
+ 3775 4125
+ 509 299
+ 1021 4127
= 4128 3985
spec 3580 673 3581
refl 4126
law 4131
subst 4129 4125 3967 4130 4132
spec 4021 673 4022
subst 4124 4126 4108 4133 4134
refl 4120
law 4136
subst 4123 4119 4108 4135 4137
spec 3636 4103 3643
subst 4107 4120 4109 4138 4139
subst 4107 4109 3969 4118 4140
+ 3525 254
+ 3527 3694
= 4143 3634
= 3694 1
+ 673 3775
+ 1 299
= 3988 4147
spec 15 673 438
spec 4148 3775 4149
+ 673 253
+ 299 256
= 4152 3988
refl 4151
law 4154
subst 4153 253 3775 4055 4155
+ 1 256
= 3694 4157
refl 254
law 4159
subst 4158 69 673 4087 4160
subst 4145 4151 4146 4156 4161
subst 4145 4146 4103 4150 4162
refl 4142
law 4164
subst 4144 254 4103 4163 4165
+ 1 3694
= 3695 4167
refl 255
law 4169
subst 4168 252 3525 3595 4170
subst 3696 4142 4104 4166 4171
subst 3696 4104 3969 4141 4172
subst 3696 3969 3699 4102 4173
subst 3696 3699 261 3966 4174
intro 4175
gen 4176
gen 4177
gen 4178
gen 4179
gen 4180
gen 4181
mp 269 3693 4182
intro 4183
= 307 1
refl 108
law 4186
= 1 192
subst 4188 108 18 438 4187
subst 4185 108 108 4187 4189
refl 18
law 4191
subst 4185 18 108 4190 4192
intro 4193
gen 4194
gen 4195
gen 4196
gen 4197
mp 249 4184 4198
intro 4199
+ 2459 0
= 4201 1
= 2459 1
s 51
s 4204
s 4205
* 4206 59
+ 235 4207
* 4206 69
+ 2459 4209
= 4210 1
+ 64 670
+ 64 4212
+ 234 4213
= 1 2890
= 2890 1
+ 64 64
+ 4217 671
+ 673 673
+ 4219 676
= 4220 1
+ 234 4212
+ 64 4222
+ 673 850
= 4224 881
+ 299 8
+ 5 3988
= 4226 4227
all 4228
spec 34 64 438
spec 4229 234 4230
spec 4225 4212 4231
+ 64 671
+ 64 4233
+ 673 676
+ 673 4235
= 4236 796
spec 4225 670 4231
refl 4234
law 4239
subst 4237 4233 4222 4238 4240
+ 4219 1
+ 673 796
= 4242 4243
+ 299 5
+ 4245 1
= 4246 4226
all 4247
spec 23 64 438
spec 4248 64 4249
spec 4244 671 4250
subst 4221 4234 4223 4241 4251
subst 4221 4223 4214 4232 4252
+ 4217 238
+ 4219 472
= 4255 4242
refl 4254
law 4257
subst 4256 238 671 955 4258
+ 1 472
= 2890 4260
= 2461 796
refl 237
law 4263
subst 4262 59 64 908 4264
refl 239
law 4266
subst 4261 237 4217 4265 4267
subst 4216 4254 4218 4259 4268
subst 4216 4218 4214 4253 4269
subst 4215 239 4214 4270 4267
+ 234 233
+ 64 4217
+ 64 4273
+ 4272 4274
+ 233 292
+ 673 4219
+ 673 4277
+ 4276 4278
= 4279 1
+ 233 4274
+ 234 4281
+ 292 4278
+ 233 4283
= 4284 850
= 4283 1
+ 233 4273
+ 64 4287
+ 292 4277
+ 673 4289
= 4290 796
= 4289 1
+ 233 4217
+ 64 4293
+ 292 4219
+ 673 4295
= 4296 796
= 4295 1
+ 233 64
+ 64 4299
+ 292 673
+ 673 4301
= 4302 796
+ 292 1
= 4304 904
spec 15 233 438
spec 4305 64 4306
refl 4300
law 4308
subst 4303 4299 669 4307 4309
+ 292 796
+ 673 4304
= 4311 4312
+ 291 8
+ 5 1081
= 4314 4315
all 4316
spec 34 233 438
spec 4317 64 4318
spec 4313 64 4319
subst 4298 4300 670 4310 4320
refl 4294
law 4322
subst 4297 4293 670 4321 4323
spec 4313 4217 4319
subst 4292 4294 4212 4324 4325
refl 4288
law 4327
subst 4291 4287 4212 4326 4328
spec 4313 4273 4319
subst 4286 4288 4213 4329 4330
refl 4282
law 4332
subst 4285 4281 4213 4331 4333
+ 4276 1
+ 233 4304
= 4335 4336
spec 887 233 888
spec 4337 4274 4338
subst 4280 4282 4214 4334 4339
+ 4272 4207
+ 4276 4209
= 4342 4335
= 4209 1
+ 51 51
+ 51 4345
+ 51 4346
* 4347 64
* 4347 673
= 4349 1
* 51 64
* 4346 64
+ 4351 4352
* 51 673
* 4346 673
+ 4354 4355
= 4356 1
+ 64 4352
+ 673 4355
= 4359 796
= 4355 1
* 4345 64
+ 4351 4362
* 4345 673
+ 4354 4364
= 4365 1
+ 64 4362
+ 673 4364
= 4368 796
= 4364 1
+ 4351 4351
+ 4354 4354
= 4372 1
+ 64 4351
+ 673 4354
= 4375 796
spec 56 64 438
refl 4374
law 4378
subst 4376 4351 64 4377 4379
+ 1 4354
= 4372 4381
refl 4371
law 4383
subst 4382 4351 64 4377 4384
subst 4373 4374 4217 4380 4385
* 4345 1
+ 55 55
= 4387 4388
+ 51 5
* 4390 1
+ 55 59
= 4391 4392
all 4393
spec 80 51 438
spec 4394 51 4395
spec 4389 64 4396
subst 4370 4371 4217 4386 4397
refl 4367
law 4399
subst 4369 4362 4217 4398 4400
+ 1 4364
= 4365 4402
refl 4363
law 4404
subst 4403 4351 64 4377 4405
subst 4366 4367 4273 4401 4406
* 4346 1
+ 55 4387
= 4408 4409
spec 4394 4345 4395
spec 4410 64 4411
subst 4361 4363 4273 4407 4412
refl 4358
law 4414
subst 4360 4352 4273 4413 4415
+ 1 4355
= 4356 4417
refl 4353
law 4419
subst 4418 4351 64 4377 4420
subst 4357 4358 4274 4416 4421
* 4347 1
+ 55 4408
= 4423 4424
spec 4394 4346 4395
spec 4425 64 4426
subst 4350 4353 4274 4422 4427
* 4347 59
* 4347 69
= 4430 4423
refl 4429
law 4432
subst 4431 59 64 908 4433
* 1 69
= 4209 4435
= 4206 1
+ 4346 51
= 4438 1
+ 4345 51
+ 51 4440
= 4441 332
+ 4345 1
+ 51 332
= 4443 4444
+ 4390 1
+ 51 8
= 4446 4447
all 4448
spec 23 51 438
spec 4449 51 4450
spec 4445 51 4451
refl 4441
law 4453
subst 4442 4440 4346 4452 4454
+ 4346 1
+ 51 4443
= 4456 4457
spec 4449 4345 4450
spec 4458 51 4459
subst 4439 4441 4347 4455 4460
s 4346
= 1 4438
+ 4346 0
s 4464
= 4465 147
add0 4346
law 4467
refl 4465
law 4469
subst 4466 4464 4346 4468 4470
addS 4346 0
law 4472
subst 4439 4465 4462 4471 4473
refl 4438
law 4475
subst 4463 4438 4462 4474 4476
= 4206 147
= 4205 1
s 4345
= 1 4440
= 4440 1
+ 4345 0
s 4483
= 4484 147
add0 4345
law 4486
refl 4484
law 4488
subst 4485 4483 4345 4487 4489
addS 4345 0
law 4491
subst 4482 4484 4480 4490 4492
refl 4440
law 4494
subst 4481 4440 4480 4493 4495
= 4205 147
= 1 4345
= 4345 1
+ 51 0
s 4500
= 4501 147
add0 51
law 4503
refl 4501
law 4505
subst 4502 4500 51 4504 4506
addS 51 0
law 4508
subst 4499 4501 4204 4507 4509
refl 4345
law 4511
subst 4498 4345 4204 4510 4512
refl 4205
law 4514
subst 4497 4204 4345 4513 4515
subst 4479 4480 4440 4496 4516
subst 4479 4440 4346 4452 4517
refl 4206
law 4519
subst 4478 4205 4346 4518 4520
subst 4437 4462 4438 4477 4521
subst 4437 4438 4347 4461 4522
refl 4207
law 4524
subst 4436 4206 4347 4523 4525
subst 4344 4429 4348 4434 4526
subst 4344 4348 4274 4428 4527
refl 4341
law 4529
subst 4343 4207 4274 4528 4530
+ 1 4209
= 4210 4532
spec 4305 234 4306
refl 4208
law 4535
subst 4533 235 4272 4534 4536
subst 4211 4341 4275 4531 4537
subst 4211 4275 4214 4340 4538
subst 4211 4214 239 4271 4539
* 4206 1
+ 2459 4541
= 2459 4542
subst 1917 59 0 438 1919
* 4206 0
+ 235 4545
+ 2459 4545
= 1 4547
= 4547 1
+ 4272 0
add0 4272
law 4551
+ 4272 4545
+ 4276 4545
= 4554 4335
= 4545 1
* 4347 0
mul0 4347
law 4558
= 4545 445
refl 4545
law 4561
subst 4560 4206 4347 4523 4562
subst 4556 4557 0 4559 4563
refl 4553
law 4565
subst 4555 4545 0 4564 4566
+ 1 4545
= 4547 4568
refl 4546
law 4570
subst 4569 235 4272 4534 4571
subst 4549 4553 4550 4567 4572
subst 4549 4550 4272 4552 4573
subst 4548 4546 4272 4574 4571
subst 4203 4272 4546 4575 4534
subst 4543 0 59 4544 4576
subst 4203 4208 239 4540 4577
= 1 2459
refl 235
law 4580
subst 4579 235 4272 4534 4581
= 4201 1606
refl 236
law 4584
subst 4583 235 4272 4534 4585
subst 4202 4550 4272 4552 4586
subst 4202 4272 235 4582 4587
subst 4202 235 239 4578 4588
intro 4589
gen 4590
gen 4591
mp 243 4200 4592
intro 4593
= 441 1
spec 448 1 449
subst 4185 108 225 4596 4189
= 1 307
= 108 225
spec 15 17 438
spec 4599 5 4600
subst 4598 18 224 4601 4192
subst 4595 18 225 4597 4602
intro 4603
gen 4604
gen 4605
gen 4606
gen 4607
mp 231 4594 4608
intro 4609
+ 1728 187
+ 4611 211
= 4612 1
+ 203 108
+ 3077 192
= 4615 1
+ 205 108
+ 2530 192
= 4618 1
+ 205 18
+ 2530 307
= 4621 1
+ 17 2760
+ 5 4623
+ 207 210
= 1 4625
= 4625 1
+ 17 204
+ 5 185
+ 4628 4629
+ 107 202
+ 4631 4628
= 4632 1
+ 5 2760
+ 17 4634
+ 107 25
+ 17 108
= 4636 4637
+ 187 8
+ 5 208
= 4639 4640
all 4641
spec 34 17 438
spec 4642 5 4643
spec 4638 2760 4644
+ 204 4629
+ 17 4646
+ 202 4628
+ 107 4648
= 4649 108
= 4648 1
+ 5 205
+ 17 2530
= 4653 25
+ 1 202
= 1727 4655
spec 15 204 438
spec 4656 185 4657
refl 4652
law 4659
subst 4654 205 2760 4658 4660
+ 202 25
+ 17 1727
= 4662 4663
+ 1728 8
+ 5 1749
= 4665 4666
all 4667
spec 34 204 438
spec 4668 5 4669
spec 4664 185 4670
subst 4651 4652 4634 4661 4671
refl 4647
law 4673
subst 4650 4646 4634 4672 4674
+ 4631 1
+ 107 1727
= 4676 4677
+ 192 1
= 4679 4639
all 4680
spec 23 17 438
spec 4681 204 4682
spec 4678 4629 4683
subst 4633 4647 4635 4675 4684
subst 4633 4635 4624 4645 4685
+ 4628 211
+ 4631 210
= 4688 4676
spec 2885 5 2886
refl 4687
law 4691
subst 4689 211 4629 4690 4692
+ 1 210
= 4625 4694
spec 4656 17 4657
refl 212
law 4697
subst 4695 210 4628 4696 4698
subst 4627 4687 4630 4693 4699
subst 4627 4630 4624 4686 4700
subst 4626 212 4624 4701 4698
+ 2760 224
+ 2772 441
= 4704 1
+ 5 4628
+ 185 4706
+ 17 4631
+ 204 4708
= 4709 1
+ 185 4628
+ 5 4711
+ 204 4631
+ 17 4713
= 4714 25
+ 204 108
+ 107 1706
= 4716 4717
+ 202 8
+ 5 1727
= 4719 4720
all 4721
spec 34 185 438
spec 4722 17 4723
spec 4718 204 4724
refl 4712
law 4726
subst 4715 4711 4623 4725 4727
+ 204 25
+ 17 1706
= 4729 4730
spec 4722 5 4723
spec 4731 4628 4732
subst 4710 4712 4624 4728 4733
+ 204 224
+ 185 4735
+ 202 441
+ 204 4737
= 4738 1706
= 4737 1
+ 5 210
+ 17 207
= 4742 25
refl 4741
law 4744
subst 4743 210 4628 4696 4745
spec 4664 17 4670
subst 4740 4741 4706 4746 4747
refl 4736
law 4749
subst 4739 4735 4706 4748 4750
+ 2772 1
+ 204 1727
= 4752 4753
+ 202 5
+ 4755 1
= 4756 4719
all 4757
spec 23 185 438
spec 4758 204 4759
spec 4754 224 4760
subst 4705 4736 4707 4751 4761
subst 4705 4707 4624 4734 4762
+ 2760 18
+ 2772 307
= 4765 4752
refl 4764
law 4767
subst 4766 18 224 4601 4768
+ 1 307
= 4621 4770
refl 4620
law 4772
subst 4771 205 2760 4658 4773
subst 4622 4764 4703 4769 4774
subst 4622 4703 4624 4763 4775
subst 4622 4624 212 4702 4776
+ 2530 1
= 4778 4621
subst 4779 18 108 4189 4773
subst 4619 4620 212 4777 4780
+ 1 192
= 4782 4618
= 1 3077
refl 203
law 4785
subst 4784 203 205 438 4786
refl 4617
law 4788
subst 4783 205 203 4787 4789
subst 4616 4617 212 4781 4790
+ 187 202
+ 107 4792
+ 1 4793
= 1 4615
+ 4792 225
+ 185 1728
+ 5 187
+ 4797 4798
= 4799 1
+ 1 4631
+ 187 4801
+ 187 1728
+ 5 4803
+ 185 4804
= 4805 1
+ 187 4631
+ 1 4807
+ 185 4803
+ 5 4809
= 4810 8
+ 185 208
+ 187 191
= 4812 4813
+ 204 8
+ 5 1706
= 4815 4816
all 4817
spec 34 187 438
spec 4818 107 4819
spec 4814 202 4820
refl 4808
law 4822
subst 4811 4807 4793 4821 4823
+ 185 8
+ 5 191
= 4825 4826
spec 4818 1 4819
spec 4827 4631 4828
subst 4806 4808 4794 4824 4829
+ 202 225
+ 187 4831
+ 1728 4798
+ 185 4833
= 4834 191
= 4833 1
+ 1 207
+ 5 4611
= 4838 8
+ 1 1728
= 1749 4840
spec 15 202 438
spec 4841 107 4842
refl 4837
law 4844
subst 4839 207 4631 4843 4845
+ 1750 8
+ 5 1770
= 4847 4848
all 4849
spec 34 202 438
spec 4850 1 4851
spec 4667 107 4852
subst 4836 4837 4801 4846 4853
refl 4832
law 4855
subst 4835 4831 4801 4854 4856
+ 4797 1
+ 185 1749
= 4858 4859
+ 204 5
+ 4861 1
= 4862 4815
all 4863
spec 23 187 438
spec 4864 202 4865
spec 4860 225 4866
subst 4800 4832 4802 4857 4867
subst 4800 4802 4794 4830 4868
+ 4792 108
+ 4797 192
= 4871 4858
refl 4870
law 4873
subst 4872 108 225 4596 4874
= 4615 4782
spec 4841 187 4842
refl 4614
law 4878
subst 4876 203 4792 4877 4879
subst 4616 4870 4796 4875 4880
subst 4616 4796 4794 4869 4881
subst 4795 4614 4794 4882 4879
+ 4631 447
+ 4803 4629
= 4885 1
+ 1 4792
+ 107 4887
all 4827
spec 34 107 438
spec 4889 1 4890
spec 4641 4792 4891
+ 202 447
+ 107 4893
+ 1728 4629
+ 187 4895
= 4896 208
= 4895 1
+ 1 203
+ 5 3077
= 4900 8
refl 4899
law 4902
subst 4901 203 4792 4877 4903
spec 4667 187 4852
subst 4898 4899 4887 4904 4905
refl 4894
law 4907
subst 4897 4893 4887 4906 4908
+ 4803 1
+ 187 1749
= 4910 4911
+ 211 1
= 4913 4825
all 4914
spec 23 107 438
spec 4915 202 4916
spec 4912 447 4917
subst 4886 4894 4888 4909 4918
subst 4886 4888 4794 4892 4919
+ 4631 208
+ 4803 211
= 4922 4910
spec 3938 1 3939
refl 4921
law 4925
subst 4923 208 447 4924 4926
+ 1 211
= 4612 4928
refl 209
law 4930
subst 4929 207 4631 4843 4931
subst 4613 4921 4884 4927 4932
subst 4613 4884 4794 4920 4933
subst 4613 4794 4614 4883 4934
subst 4613 4614 212 4791 4935
intro 4936
intro 4937
gen 4938
gen 4939
gen 4940
gen 4941
gen 4942
gen 4943
gen 4944
gen 4945
mp 223 4610 4946
intro 4947
+ 191 307
+ 192 307
= 4949 4950
+ 186 1
= 4862 4952
= 4861 186
imp 4953 4954
+ 3487 1
= 4956 8
= 3487 5
imp 4957 4958
all 4959
spec 40 191 438
spec 4960 192 4961
spec 4955 307 4962
mp 4951 4963 438
intro 4964
+ 4861 188
= 4966 1
+ 186 108
+ 3488 192
= 4969 1
+ 188 18
+ 1720 307
= 4972 1
+ 17 1510
+ 5 4974
+ 186 188
= 1 4976
= 4976 1
+ 4798 441
+ 3870 1510
= 4980 1
+ 187 441
+ 5 4982
+ 185 1510
+ 17 4984
= 4985 25
= 4984 1
+ 17 188
+ 107 1720
= 4989 108
refl 4988
law 4991
subst 4990 188 1510 3940 4992
+ 185 108
+ 107 191
= 4994 4995
spec 4818 17 4819
spec 4996 107 4997
subst 4987 4988 4974 4993 4998
refl 4983
law 5000
subst 4986 4982 4974 4999 5001
+ 3870 1
+ 17 191
= 5003 5004
+ 107 5
+ 5006 1
+ 107 8
= 5007 5008
all 5009
spec 23 5 438
spec 5010 187 5011
spec 5005 441 5012
subst 4981 4983 4975 5002 5013
+ 4798 307
+ 3870 188
= 5016 5003
refl 5015
law 5018
subst 5017 307 441 450 5019
+ 1 188
= 4976 5021
spec 3938 5 3939
refl 4950
law 5024
subst 5022 192 4798 5023 5025
subst 4978 5015 4979 5020 5026
subst 4978 4979 4975 5014 5027
subst 4977 4950 4975 5028 5025
+ 1510 224
+ 2758 441
= 5031 1
+ 17 187
+ 5 5033
+ 107 5034
+ 107 185
+ 17 5036
+ 187 5037
= 5038 1
+ 107 5033
+ 5 5040
+ 187 5036
+ 17 5042
= 5043 25
+ 187 108
+ 107 208
= 5045 5046
spec 4889 17 4890
spec 5047 187 5048
refl 5041
law 5050
subst 5044 5040 4974 5049 5051
+ 187 25
+ 17 208
= 5053 5054
spec 4889 5 4890
spec 5055 5033 5056
subst 5039 5041 4975 5052 5057
+ 187 224
+ 107 5059
+ 185 441
+ 187 5061
= 5062 208
= 5061 1
+ 187 17
+ 5 5065
+ 185 107
+ 17 5067
= 5068 25
spec 3938 17 3939
refl 5066
law 5071
subst 5069 5065 5033 5070 5072
+ 185 25
= 5074 5004
spec 4818 5 4819
spec 5075 17 5076
subst 5064 5066 5034 5073 5077
refl 5060
law 5079
subst 5063 5059 5034 5078 5080
+ 2758 1
= 5082 4813
spec 4915 187 4916
spec 5083 224 5084
subst 5032 5060 5035 5081 5085
subst 5032 5035 4975 5058 5086
+ 1510 18
+ 2758 307
= 5089 5082
refl 5088
law 5091
subst 5090 18 224 4601 5092
= 4972 4770
refl 4971
law 5095
subst 5094 188 1510 3940 5096
subst 4973 5088 5030 5093 5097
subst 4973 5030 4975 5087 5098
subst 4973 4975 4950 5029 5099
= 4782 4972
+ 1720 1
= 5102 4972
subst 5103 18 108 4189 5096
subst 5101 188 186 3956 5104
subst 4970 4971 4950 5100 5105
+ 1 5037
= 1 4969
+ 3870 225
+ 3872 4798
= 5110 1
+ 1 5036
+ 17 5112
+ 5 108
= 5008 5114
spec 4642 1 4643
spec 5115 5036 5116
+ 185 225
+ 17 5118
+ 204 4798
+ 107 5120
= 5121 108
= 5120 1
+ 1 5067
+ 204 187
+ 5 5125
= 5126 8
spec 2885 107 2886
refl 5124
law 5129
subst 5127 5067 5036 5128 5130
spec 4722 1 4723
spec 4817 107 5132
subst 5123 5124 5112 5131 5133
refl 5119
law 5135
subst 5122 5118 5112 5134 5136
+ 3872 1
= 5138 4717
spec 4681 185 4682
spec 5139 225 5140
subst 5111 5119 5113 5137 5141
subst 5111 5113 5107 5117 5142
+ 3870 108
+ 3872 192
= 5145 5138
refl 5144
law 5147
subst 5146 108 225 4596 5148
= 4969 4782
refl 4968
law 5151
subst 5150 186 3870 3896 5152
subst 4970 5144 5109 5149 5153
subst 4970 5109 5107 5143 5154
subst 5108 4968 5107 5155 5152
+ 3937 441
+ 5 204
+ 5158 1510
= 5159 1
+ 1 5061
+ 204 1510
+ 5 5162
= 5163 8
= 5162 1
+ 107 5125
= 5166 108
refl 5068
law 5168
subst 5167 5067 5036 5128 5169
spec 4718 107 4724
subst 5165 5068 5037 5170 5171
refl 5161
law 5173
subst 5164 5061 5037 5172 5174
+ 5158 1
= 5176 4816
spec 23 1 438
spec 22 185 5178
spec 5177 441 5179
subst 5160 5161 5107 5175 5180
+ 3937 307
+ 5158 188
= 5183 5176
refl 5182
law 5185
subst 5184 307 441 450 5186
= 4966 5021
spec 2885 1 2886
refl 4949
law 5190
subst 5188 191 3937 5189 5191
subst 4967 5182 5157 5187 5192
subst 4967 5157 5107 5181 5193
subst 4967 5107 4968 5156 5194
subst 4967 4968 4950 5106 5195
mp 4951 4965 5196
intro 5197
intro 5198
gen 5199
gen 5200
gen 5201
gen 5202
gen 5203
gen 5204
mp 201 4948 5205
intro 5206
imp 112 89
= 175 174
= 25 107
imp 5210 89
all 5211
imp 5212 89
= 108 187
imp 5214 89
all 5215
imp 5216 89
= 174 2373
= 17 107
imp 5218 5219
imp 5217 5220
= 208 17
imp 5222 89
all 5223
imp 5224 89
= 2373 175
= 107 5
imp 5226 5227
imp 5225 5228
all 5229
spec 180 5 438
spec 5230 17 5231
spec 5221 1 5232
= 208 5
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
= 8 187
imp 5239 89
all 5240
imp 5241 89
imp 5238 5242
spec 160 17 438
spec 5243 5 5244
mp 5208 5245 438
mp 5213 5233 5246
= 1 2386
subst 5248 174 175 438 2399
mp 5209 5247 5249
subst 1927 5 17 5250 1929
mp 37 438 5251
intro 5252
= 208 107
imp 5254 89
all 5255
imp 5256 89
= 2373 174
= 107 17
imp 5258 5259
imp 5257 5260
= 191 17
imp 5262 89
all 5263
imp 5264 89
imp 5265 2379
all 5266
spec 180 17 438
spec 5267 5 5268
spec 5261 1 5269
mp 112 5270 438
mp 176 5271 438
mp 37 438 5272
intro 5273
mp 5208 5253 5274
intro 5275
dne 5276
intro 5277
gen 5278
gen 5279
gen 5280
mp 184 5207 5281
intro 5282
* 1 6
= 5284 0
= 187 1
subst 1869 0 1 1890 1881
subst 5286 108 17 438 5287
intro 5288
+ 64 1
= 5290 0
= 796 0
imp 5292 145
spec 172 64 438
spec 5293 1 5294
+ 673 5
= 5296 1
* 5 122
= 1 5298
mulS 1 5
law 5300
refl 5284
law 5302
subst 5299 5284 5290 5301 5303
subst 5297 5284 0 438 5304
mp 5291 5295 5305
mp 145 5289 5306
intro 5307
+ 2386 5284
+ 2386 0
= 5309 5310
+ 1 5298
= 5312 1606
= 5298 0
imp 5313 5314
s 107
* 17 5316
+ 1 5317
= 5318 13
= 5317 5
imp 5319 5320
all 5321
spec 46 5284 438
spec 5322 0 5323
spec 5315 2386 5324
* 187 122
+ 5326 5298
= 5327 1
* 108 6
* 192 122
= 5330 1
* 17 6
* 107 122
= 5333 1
+ 5326 0
= 1 5335
add0 2386
law 5337
refl 5310
law 5339
subst 5336 5310 2386 5338 5340
= 1 5326
refl 2386
law 5343
subst 5342 2386 5332 438 5344
subst 5334 2386 5310 5341 5345
* 1 122
= 5330 5347
refl 5329
law 5349
subst 5348 108 17 438 5350
subst 5331 5332 5310 5346 5351
+ 3714 107
+ 64 5353
+ 1 5354
= 1 5330
* 225 4390
+ 51 17
* 4798 5358
= 5359 1
+ 1 64
+ 5361 5353
+ 5 673
+ 5363 1
+ 5 796
= 5364 5365
spec 22 64 5178
spec 5366 5353 5367
* 1 4390
* 107 4390
+ 5369 5370
* 5 5358
* 187 5358
+ 5372 5373
= 5374 1
+ 5361 5370
+ 5363 5373
= 5377 5364
= 5373 1
+ 107 3714
spec 448 3714 449
* 107 51
+ 5382 259
* 187 51
+ 5384 2976
= 5385 1
+ 107 259
+ 187 2976
= 5388 208
refl 5387
law 5390
subst 5389 259 3714 3784 5391
+ 1 2976
= 5385 5393
spec 53 107 438
refl 5383
law 5396
subst 5394 5382 107 5395 5397
subst 5386 5387 5380 5392 5398
* 187 332
+ 5384 251
= 5400 5401
spec 1548 51 1549
spec 5402 5 5403
subst 5379 5383 5380 5399 5404
subst 5379 5380 5353 5381 5405
refl 5376
law 5407
subst 5378 5370 5353 5406 5408
+ 1 5373
= 5374 5410
= 5372 1
+ 52 64
* 5 51
+ 5414 673
+ 1 673
= 5415 5416
spec 53 1 438
refl 5413
law 5419
subst 5417 52 1 5418 5420
* 5 332
+ 5414 59
= 5422 5423
spec 73 51 928
spec 5424 5 5425
subst 5412 5413 5361 5421 5426
refl 5371
law 5428
subst 5411 5369 5361 5427 5429
subst 5375 5376 5362 5409 5430
* 4798 1
+ 59 251
= 5432 5433
spec 79 107 938
spec 5434 4390 5435
subst 5360 5371 5362 5431 5436
subst 5360 5362 5355 5368 5437
* 225 6
* 4798 122
= 5440 5432
= 122 1
+ 5 51
spec 462 51 463
+ 17 51
= 1 5445
= 5445 1
s 1893
s 1891
= 5449 147
refl 5448
law 5451
subst 5450 1893 5 1895 5452
addS 5 0
law 5454
subst 5447 5448 6 5453 5455
refl 5443
law 5457
subst 5446 5443 6 5456 5458
subst 5442 5443 4390 5444 5459
refl 5439
law 5461
subst 5441 6 4390 5460 5462
subst 5348 108 225 4596 5350
subst 5331 5439 5357 5463 5464
subst 5331 5357 5355 5438 5465
subst 5356 5329 5355 5466 5350
+ 5353 5361
+ 3143 187
+ 5469 5363
= 5470 1
+ 64 107
+ 1 5472
+ 3714 5473
+ 673 187
+ 5 5475
+ 3143 5476
= 5477 1
+ 3714 5472
+ 1 5479
+ 3143 5475
+ 5 5481
= 5482 8
+ 3143 796
+ 673 3767
= 5484 5485
spec 3823 64 3824
spec 5486 107 5487
refl 5480
law 5489
subst 5483 5479 5354 5488 5490
+ 3143 8
+ 5 3767
= 5492 5493
spec 3823 1 3824
spec 5494 5472 5495
subst 5478 5480 5355 5491 5496
+ 107 5361
+ 3714 5498
+ 187 5363
+ 3143 5500
= 5501 3767
= 5500 1
+ 107 64
+ 1 5504
+ 187 673
+ 5 5506
= 5507 8
spec 448 64 449
refl 5505
law 5510
subst 5508 5504 5472 5509 5511
spec 4641 64 4891
subst 5503 5505 5473 5512 5513
refl 5499
law 5515
subst 5502 5498 5473 5514 5516
+ 5469 1
+ 3143 208
= 5518 5519
spec 3860 107 3861
spec 5520 5361 5521
subst 5471 5499 5474 5517 5522
subst 5471 5474 5355 5497 5523
+ 5353 5284
+ 5469 5298
= 5526 5518
= 5298 1
= 5298 59
subst 5529 6 4390 5460 5303
subst 5528 5369 5361 5427 5530
refl 5525
law 5532
subst 5527 5284 5361 5531 5533
= 5327 5312
= 5326 1
= 5326 251
subst 5537 6 4390 5460 5344
subst 5536 5370 5353 5406 5538
refl 5309
law 5540
subst 5535 2386 5353 5539 5541
subst 5328 5525 5468 5534 5542
subst 5328 5468 5355 5524 5543
subst 5328 5355 5329 5467 5544
subst 5328 5329 5310 5352 5545
mp 5311 5325 5546
mp 5285 5308 5547
mp 5259 438 5548
intro 5549
gen 5550
mp 111 438 5551
intro 5552
dne 5553
intro 5554
intro 5555
gen 5556
gen 5557
gen 5558
mp 181 5283 5559
intro 5560
+ 5 147
= 5562 0
= 147 0
imp 5563 5564
imp 171 5565
all 5566
= 1606 0
= 0 0
imp 5568 5569
ind 171
intro 1859
mp 5570 5571 5572
= 9 0
nz 8
law 5575
s 18
= 5577 1
+ 17 6
= 1 5579
addS 5 1
law 5581
refl 5562
law 5583
subst 5580 5562 9 5582 5584
subst 5578 5562 0 438 5585
mp 5574 5576 5586
intro 5587
dne 5588
intro 5589
intro 5590
gen 5591
mp 5567 5573 5592
gen 5593
mp 173 5561 5594
intro 5595
= 123 17
imp 5597 89
all 5598
imp 5599 89
spec 135 5 438
+ 5316 1
= 5602 17
imp 5603 89
all 5604
imp 5605 89
= 5602 5
imp 5607 89
all 5608
imp 5609 89
imp 103 5610
imp 5606 5611
+ 1850 1
= 5613 17
imp 5614 89
all 5615
imp 5616 89
= 5613 5
imp 5618 89
all 5619
imp 5620 89
imp 103 5621
imp 5617 5622
all 5623
spec 120 6 438
spec 5624 1 5625
spec 5612 5 5626
= 17 1
imp 5628 89
imp 5629 5610
imp 116 5630
spec 164 5 438
spec 5631 1 5632
mp 103 5633 438
mp 141 5634 438
mp 140 5627 5635
mp 158 5636 438
mp 5600 5601 5637
intro 5638
dne 5639
intro 5640
intro 5641
gen 5642
gen 5643
mp 169 5596 5644
intro 5645
= 5613 107
imp 5647 89
all 5648
imp 5649 89
spec 5648 1 438
+ 1850 5
= 5652 1
= 1 5065
refl 5006
law 5655
subst 5654 5006 17 438 5656
subst 1870 17 5006 5657 1872
= 5652 208
+ 51 225
+ 107 147
+ 187 6
= 1 5662
= 5662 1
+ 107 332
+ 187 4390
= 5666 1
+ 51 108
+ 51 192
= 5669 332
refl 5668
law 5671
subst 5670 108 225 4596 5672
+ 187 332
+ 51 208
= 5674 5675
spec 4889 51 4890
spec 5676 1 5677
subst 5667 5668 5660 5673 5678
= 5662 208
= 6 1
spec 15 1 438
spec 14 51 5682
= 1 5443
= 5443 1
s 1606
= 5448 147
add0 1
law 5688
refl 5686
law 5690
subst 5687 1606 1 5689 5691
addS 1 0
law 5693
subst 5685 5686 147 5692 5694
refl 614
law 5696
subst 5684 614 147 5695 5697
subst 5681 614 332 5683 5698
refl 5661
law 5700
subst 5680 147 332 5699 5701
subst 5664 5665 5660 5679 5702
subst 5663 5661 5660 5703 5701
+ 51 107
+ 5705 1
+ 51 187
+ 5707 5
= 5708 1
+ 5707 1
= 5710 5675
spec 4449 107 4450
spec 5711 1 5712
subst 5709 5668 5660 5673 5713
= 5652 13
= 1850 1
+ 107 51
spec 448 51 449
+ 187 51
= 1 5719
= 5719 1
s 1876
s 1874
= 5723 147
refl 5722
law 5725
subst 5724 1876 107 1878 5726
addS 107 0
law 5728
subst 5721 5722 5316 5727 5729
refl 5717
law 5731
subst 5720 5717 5316 5730 5732
subst 5716 5717 5705 5718 5733
refl 5602
law 5735
subst 5715 5316 5705 5734 5736
subst 5653 5706 5660 5714 5737
subst 5653 5660 5661 5704 5738
subst 5659 147 5 2397 5739
subst 5653 5006 17 5658 5740
mp 5603 5651 5741
intro 5742
mp 5650 438 5743
intro 5744
gen 5745
mp 150 2370 5746
intro 5747
dne 5748
mp 5606 438 5749
intro 5750
= 107 1
= 107 108
= 1 1876
add0 17
law 5755
refl 1891
law 5757
subst 5754 1891 17 5756 5758
subst 5753 0 1 1890 5759
subst 5752 25 5 438 5760
mp 37 438 5761
intro 5762
dne 5763
mp 5606 438 5764
intro 5765
mp 146 5751 5766
intro 5767
dne 5768
mp 5606 438 5769
intro 5770
gen 5771
mp 102 438 5772
intro 5773
dne 5774
intro 5775
intro 5776
gen 5777
gen 5778
mp 165 5646 5779
intro 5780
imp 140 89
= 8 122
imp 5783 89
all 5784
imp 5785 89
imp 5782 5786
all 5787
imp 160 5788
all 5789
imp 92 89
imp 5791 2326
all 5792
ind 160
mp 92 438 2314
intro 5795
dne 5796
intro 5797
gen 5798
mp 5793 5794 5799
= 25 5316
imp 5801 89
all 5802
imp 5803 89
= 8 1850
imp 5805 89
all 5806
imp 5807 89
= 8 107
imp 5809 89
all 5810
imp 5811 89
spec 129 1 438
spec 128 17 5813
imp 116 89
spec 5243 1 438
= 5613 6
imp 5817 89
all 5818
imp 5819 89
imp 5237 5820
spec 129 17 438
spec 5821 1 5822
mp 116 5823 438
subst 5621 147 5 2397 5824
mp 5606 438 5825
intro 5826
mp 5815 5816 5827
mp 5812 5814 5828
subst 5808 147 5 2397 5829
mp 5804 438 5830
intro 5831
gen 5832
mp 150 2370 5833
intro 5834
dne 5835
mp 5786 438 5836
intro 5837
= 8 5316
imp 5839 89
all 5840
imp 5841 89
spec 92 6 438
subst 5842 0 1 1890 5843
mp 5786 438 5844
intro 5845
mp 146 5838 5846
intro 5847
dne 5848
intro 5849
gen 5850
intro 5851
gen 5852
mp 5790 5800 5853
mp 161 5781 5854
intro 5855
imp 5564 89
= 6 147
imp 5858 89
all 5859
imp 5860 89
imp 5857 5861
imp 152 5862
all 5863
imp 5569 89
= 0 147
imp 5866 89
all 5867
imp 5868 89
imp 5865 5869
ind 152
mp 5569 438 1859
intro 5872
dne 5873
intro 5874
mp 5870 5871 5875
= 147 147
spec 5859 1 438
refl 147
law 5879
mp 5877 5878 5880
intro 5881
intro 5882
intro 5883
gen 5884
mp 5864 5876 5885
mp 153 5856 5886
intro 5887
mp 140 5627 438
spec 104 5 2336
subst 1927 5 1 438 1929
mp 1887 5890 5891
mp 158 5889 5892
mp 5600 5601 5893
intro 5894
intro 5895
gen 5896
gen 5897
mp 144 5888 5898
intro 5899
nz 1
law 5901
= 5562 1893
+ 1 6
= 5904 1606
= 6 0
imp 5905 5906
+ 1 122
= 5908 13
= 122 5
imp 5909 5910
all 5911
spec 46 147 438
spec 5912 0 5913
spec 5907 5 5914
= 5579 1
+ 122 5
= 5917 1
subst 5918 5 1893 1898 438
+ 51 13
= 1 5917
+ 5358 5
= 5922 1
+ 51 18
= 5924 332
refl 4447
law 5926
subst 5925 8 13 464 5927
+ 5358 1
+ 51 25
= 5929 5930
spec 4449 5 4450
spec 5931 1 5932
subst 5923 4447 5920 5928 5933
= 5917 13
refl 7
law 5936
subst 5935 6 4390 5460 5937
subst 5918 4446 5920 5934 5938
subst 5921 7 5920 5939 5937
+ 5 332
+ 17 4390
= 5942 1
+ 17 332
= 5944 5930
all 5115
spec 34 5 438
spec 5946 51 5947
spec 5945 1 5948
subst 5943 4447 5920 5928 5949
= 5579 25
subst 5951 147 332 5699 5584
subst 5916 5941 5920 5950 5952
subst 5916 5920 7 5940 5953
subst 5916 7 1893 5919 5954
mp 5903 5915 5955
mp 5564 5902 5956
mp 89 438 5957
intro 5958
gen 5959
mp 133 438 5960
intro 5961
dne 5962
intro 5963
gen 5964
mp 136 5900 5965
intro 5966
= 5602 122
imp 5968 89
all 5969
imp 5970 89
spec 5969 1 438
+ 5316 5
= 5973 147
= 1 5006
refl 25
law 5976
subst 5975 25 5 438 5977
subst 1927 5 25 5978 1929
= 5973 1
+ 51 42
s 25
s 5006
= 1 5983
= 5983 1
+ 42 51
+ 5 107
+ 5987 51
= 5988 1
+ 1 5358
= 5941 4447
spec 34 1 438
spec 33 51 5992
spec 5991 17 5993
+ 1 5445
+ 5 5717
= 5996 8
spec 4599 51 4600
refl 5995
law 5999
subst 5997 5445 5358 5998 6000
+ 5987 1
= 6002 5114
spec 22 17 5178
spec 6003 51 6004
subst 5989 5995 5990 6001 6005
subst 5989 5990 5981 5994 6006
s 42
= 1 5988
+ 42 0
s 6010
+ 5987 0
s 6012
= 6013 147
add0 42
law 6015
refl 6011
law 6017
subst 6014 6010 42 6016 6018
addS 42 0
law 6020
subst 5989 6011 6008 6019 6021
refl 5986
law 6023
subst 6009 5986 6008 6022 6024
= 5983 147
spec 4599 1 4600
refl 5982
law 6028
subst 6026 25 42 6027 6029
subst 5985 6008 5986 6025 6030
subst 5985 5986 5981 6007 6031
subst 5984 5982 5981 6032 6029
+ 5705 5
= 6034 1
+ 51 5006
= 6036 332
refl 5930
law 6038
subst 6037 25 42 6027 6039
= 5706 5668
spec 4449 17 4450
spec 6041 1 6042
subst 6035 5930 5981 6040 6043
= 5973 13
= 5316 1
= 1 5717
= 5717 1
= 5722 147
refl 5449
law 6050
subst 6049 1891 17 5756 6051
addS 17 0
law 6053
subst 6048 5449 122 6052 6054
refl 5445
law 6056
subst 6047 5445 122 6055 6057
subst 6046 5445 5358 5998 6058
refl 123
law 6060
subst 6045 122 5358 6059 6061
subst 5980 5929 5981 6044 6062
subst 5980 5981 5982 6033 6063
subst 5974 25 5 5979 6064
mp 124 5972 6065
intro 6066
mp 5971 438 6067
intro 6068
gen 6069
mp 102 438 6070
intro 6071
dne 6072
intro 6073
gen 6074
gen 6075
mp 130 5967 6076
intro 6077
= 191 107
imp 6079 89
all 6080
imp 6081 89
= 4639 17
spec 6080 8 438
+ 185 18
= 6085 1
subst 4188 108 17 438 4187
subst 1870 17 108 6087 1872
= 6085 13
= 1 186
refl 192
law 6091
subst 6090 192 107 438 6092
subst 1975 107 192 6093 1977
+ 1 4798
+ 186 5
= 1 6096
= 6096 1
+ 4798 1
+ 3870 5
= 6100 1
+ 5 447
spec 5946 1 5947
spec 32 187 6103
+ 17 211
= 6105 25
refl 4640
law 6107
subst 6106 208 447 4924 6108
spec 5005 1 5012
subst 6101 4640 6102 6109 6110
subst 6101 6102 6095 6104 6111
= 6096 13
refl 4679
law 6114
subst 6113 192 4798 5023 6115
subst 6098 6099 6095 6112 6116
subst 6097 4679 6095 6117 6115
+ 187 13
+ 185 224
= 6120 1
+ 5 186
= 6122 8
refl 4782
law 6124
subst 6123 192 4798 5023 6125
spec 4827 5 4828
subst 6121 4782 6095 6126 6127
= 6085 191
refl 4639
law 6130
subst 6129 8 13 464 6131
subst 6086 6119 6095 6128 6132
subst 6086 6095 4679 6118 6133
subst 6089 192 107 6094 6134
subst 6086 108 17 6088 6135
mp 6083 6084 6136
intro 6137
mp 6082 438 6138
intro 6139
gen 6140
mp 111 438 6141
intro 6142
dne 6143
mp 5225 438 6144
intro 6145
gen 6146
mp 111 438 6147
intro 6148
dne 6149
intro 6150
intro 6151
gen 6152
gen 6153
gen 6154
mp 121 6078 6155
intro 6156
= 1893 1
spec 101 0 438
= 1891 1
subst 6160 5 1 438 1895
mp 6158 6159 6161
intro 6162
intro 6163
gen 6164
gen 6165
mp 106 6157 6166
intro 6167
= 614 147
spec 95 51 438
= 1 6
subst 6171 147 332 5699 5880
subst 5685 332 147 6172 5683
mp 6169 6170 6173
intro 6174
gen 6175
mp 98 6168 6176
intro 6177
spec 90 1 438
mp 3 6179 1936
intro 6180
gen 6181
mp 93 6178 6182
intro 6183
* 69 147
* 17 175
= 6185 6186
imp 84 6187
all 6188
* 59 0
* 5 445
= 6190 6191
ind 84
* 69 0
= 6194 1
* 5 0
* 17 0
= 6197 70
= 1 6196
mul0 1
law 6200
refl 445
law 6202
subst 6199 445 0 6201 6203
refl 6196
law 6205
subst 6198 0 445 6204 6206
= 1 6197
mul0 5
law 6209
subst 6208 6196 0 6210 6206
subst 1684 6196 6191 6207 6211
mul0 59
law 6213
subst 6195 0 6191 6212 6214
mp 6192 6193 6215
* 289 6
= 6217 1
+ 82 69
* 289 5
+ 6220 289
= 6221 1
+ 83 69
* 107 69
+ 6224 289
= 6225 1
+ 59 5
* 17 6227
+ 69 17
* 107 6229
= 6230 253
= 1 5332
mulS 5 1
law 6233
refl 175
law 6235
subst 6232 175 6227 6234 6236
refl 6228
law 6238
subst 6231 6227 175 6237 6239
= 1 6230
+ 69 1
* 107 6242
+ 6224 253
= 6243 6244
spec 1564 59 1565
spec 6245 5 6246
subst 6241 6228 6223 6247 6239
subst 6226 6228 6186 6240 6248
+ 1 289
= 6221 6250
refl 6219
law 6252
subst 6251 82 83 438 6253
subst 6222 6223 6186 6249 6254
mulS 69 1
law 6256
subst 6218 6219 6186 6255 6257
intro 6258
gen 6259
mp 6189 6216 6260
gen 6261
gen 6262
mp 87 6184 6263
intro 6264
* 307 5
= 6266 1
* 5 307
= 6268 1
+ 734 64
+ 3714 673
= 6271 1
+ 70 64
+ 259 673
+ 259 1
= 6274 6275
spec 66 1 438
spec 65 5 6277
refl 6273
law 6279
subst 6276 64 59 6278 6280
= 6271 5416
spec 65 17 6277
refl 6270
law 6284
subst 6282 734 70 6283 6285
subst 6272 6273 77 6281 6286
* 5 108
+ 3714 59
= 6288 6289
spec 73 17 928
spec 6290 5 6291
subst 6269 6270 77 6287 6292
* 307 1
* 1 307
= 6294 6295
spec 66 18 438
spec 6296 1 6297
subst 6267 949 77 6293 6298
gen 6299
gen 6300
gen 6301
mp 81 6265 6302
intro 6303
* 17 5562
+ 69 174
= 6305 6306
imp 72 6307
all 6308
* 5 1606
+ 59 6196
= 6310 6311
ind 72
* 17 1893
= 6314 1
= 69 1
+ 59 0
+ 69 0
= 6318 6242
refl 6317
law 6320
subst 6319 0 6196 6211 6321
= 1 6318
add0 59
law 6324
subst 6323 6317 59 6325 6321
subst 6316 6317 6311 6322 6326
= 6314 70
refl 6310
law 6329
subst 6328 1606 1 5689 6330
subst 6315 59 6311 6327 6331
mp 6312 6313 6332
* 107 5579
= 6334 1
* 17 9
* 107 5577
= 6337 1
+ 68 17
* 107 18
+ 6340 107
= 6341 1
+ 71 17
+ 289 259
+ 6344 107
= 6345 1
+ 70 17
+ 69 6347
+ 259 107
+ 289 6349
+ 289 1
= 6350 6351
mulS 17 1
law 6353
subst 5248 174 6347 6354 2399
refl 6348
law 6356
subst 6352 6347 174 6355 6357
+ 6344 1
+ 289 6275
= 6359 6360
+ 1533 5
+ 6362 1
+ 1533 8
= 6363 6364
all 6365
spec 23 69 438
spec 6366 70 6367
spec 6361 17 6368
subst 6346 6348 6306 6358 6369
= 6341 225
refl 6339
law 6372
subst 6371 68 71 438 6373
subst 6342 6343 6306 6370 6374
mulS 17 8
law 6376
subst 6338 6339 6306 6375 6377
= 6334 253
refl 6305
law 6380
subst 6379 5562 9 5582 6381
subst 6335 6336 6306 6378 6382
intro 6383
gen 6384
mp 6309 6333 6385
gen 6386
gen 6387
mp 75 6304 6388
intro 6389
* 147 5
= 175 6391
imp 65 6392
all 6393
= 445 48
ind 65
= 6196 1
* 0 5
= 1 6398
spec 49 1 438
refl 48
law 6401
subst 6399 48 0 6400 6402
subst 6397 0 48 6403 6201
mp 6395 6396 6404
= 5332 1
= 6229 1
+ 64 5
* 6 17
= 1 6409
spec 62 1 438
spec 61 5 6411
refl 6391
law 6413
subst 6410 6391 6408 6412 6414
= 6229 42
refl 6227
law 6417
subst 6416 59 64 438 6418
subst 6407 6408 6391 6415 6419
subst 6406 6227 6391 6420 6234
intro 6421
gen 6422
mp 6394 6405 6423
gen 6424
mp 67 6390 6425
intro 6426
* 6 147
+ 175 147
= 6428 6429
imp 61 6430
all 6431
* 147 0
+ 445 0
= 6433 6434
ind 61
* 6 0
= 6437 1
+ 6196 0
= 1 6439
add0 445
law 6441
refl 6434
law 6443
subst 6440 6434 445 6442 6444
subst 1684 445 6434 6445 6204
mul0 147
law 6447
subst 6438 0 6434 6446 6448
mp 6435 6436 6449
* 122 6
= 6451 1
+ 58 6
* 122 5
+ 6454 122
= 6455 1
+ 60 6
+ 69 5
+ 6458 122
= 6459 1
+ 60 5
s 6461
+ 6458 17
s 6463
= 6464 1
+ 6227 1
s 6466
+ 6229 5
s 6468
= 6469 1
+ 6227 147
+ 6229 6
= 6472 5904
refl 6471
law 6474
subst 6473 6227 175 6237 6475
= 1 6472
addS 6227 1
law 6478
subst 6477 6471 6467 6479 6475
subst 6470 6471 6429 6476 6480
= 6464 147
+ 6458 1
+ 6242 5
= 6483 6484
+ 289 5
+ 6486 1
+ 6351 5
= 6487 6488
all 6489
spec 29 59 438
spec 6490 1 6491
spec 6485 5 6492
refl 6462
law 6494
subst 6482 6461 6466 6493 6495
subst 6465 6467 6429 6481 6496
addS 60 5
law 6498
subst 6460 6462 6429 6497 6499
= 6455 5908
refl 6453
law 6502
subst 6501 58 60 438 6503
subst 6456 6457 6429 6500 6504
mulS 6 1
law 6506
subst 6452 6453 6429 6505 6507
intro 6508
gen 6509
mp 6432 6450 6510
gen 6511
mp 63 6427 6512
intro 6513
* 51 147
= 6515 147
imp 56 6516
all 6517
* 51 0
= 6519 0
ind 56
mul0 51
law 6522
mp 6520 6521 6523
* 51 6
= 6525 1
+ 55 51
* 51 5
+ 6528 51
= 6529 1
+ 55 0
s 6531
+ 6528 0
s 6533
= 6534 1
s 55
s 6528
= 6537 147
refl 6536
law 6539
subst 6538 55 1 438 6540
= 6534 147
add0 55
law 6543
refl 6532
law 6545
subst 6542 6531 55 6544 6546
subst 6535 6536 147 6541 6547
addS 55 0
law 6549
subst 6530 6532 147 6548 6550
mulS 51 1
law 6552
subst 6526 6527 147 6551 6553
intro 6554
gen 6555
mp 6518 6524 6556
mp 57 6514 6557
intro 6558
= 5414 1
+ 445 1
+ 6196 5
= 6562 1
= 6562 13
refl 6561
law 6565
subst 6564 445 0 6201 6566
subst 6563 2 1 1936 6567
mulS 1 0
law 6569
subst 6560 6561 1 6568 6570
gen 6571
mp 54 6559 6572
intro 6573
= 2371 0
imp 49 6575
all 6576
= 359 0
ind 49
mp 6578 6579 867
= 2389 1
+ 48 0
+ 6398 0
= 6583 1
add0 48
law 6585
subst 6584 48 0 438 6586
mulS 0 1
law 6588
subst 6581 6582 0 6587 6589
intro 6590
gen 6591
mp 6577 6580 6592
mp 50 6574 6593
intro 6594
= 108 25
imp 6596 5259
= 208 8
imp 6598 2378
all 6599
spec 40 17 438
spec 6600 5 6601
spec 6597 1 6602
= 5006 1
= 5987 1
spec 14 5 5682
subst 6605 13 8 6606 438
subst 6604 42 8 6607 6027
mp 36 6603 6608
intro 6609
gen 6610
gen 6611
gen 6612
mp 47 6595 6613
intro 6614
+ 17 147
= 6616 5562
imp 6617 37
imp 38 6618
all 6619
= 1893 1606
imp 6621 99
ind 38
subst 6160 1606 1 5689 438
subst 5628 1893 1 6624 1898
intro 6625
mp 6622 6623 6626
= 5982 9
inj 25 8
law 6629
+ 107 6
= 6631 1
subst 6632 5562 9 5582 438
= 1 6631
addS 17 1
law 6635
refl 6616
law 6637
subst 6634 6616 5982 6636 6638
subst 5985 6616 9 6633 6639
mp 6628 6630 6640
mp 36 438 6641
intro 6642
intro 6643
gen 6644
mp 6620 6627 6645
gen 6646
gen 6647
mp 41 6615 6648
intro 6649
+ 107 18
= 6651 1
+ 307 5
= 6653 1
+ 224 1
+ 441 1
= 6656 4637
spec 5010 17 5011
spec 6657 1 6658
= 6653 13
refl 19
law 6661
subst 6660 18 224 4601 6662
subst 6654 6655 31 6659 6663
= 1 6653
+ 307 1
= 6666 4636
spec 4681 5 4682
spec 6667 1 6668
subst 6665 19 20 6669 6662
subst 6652 19 31 6664 6670
gen 6671
gen 6672
gen 6673
mp 35 6650 6674
intro 6675
+ 17 13
+ 5006 17
= 1 6678
spec 4681 1 4682
spec 5009 5 6680
refl 26
law 6682
subst 6679 26 6677 6681 6683
= 6651 108
refl 20
law 6686
subst 6685 8 13 464 6687
subst 6652 6677 26 6684 6688
subst 6654 20 26 6689 6669
gen 6690
gen 6691
gen 6692
mp 30 6676 6693
intro 6694
+ 18 147
+ 17 5562
= 6696 6697
imp 21 6698
all 6699
+ 8 0
+ 5 1606
= 6701 6702
ind 21
+ 18 0
= 6705 1
= 18 25
= 1 1893
refl 1606
law 6709
subst 6708 1606 1 5689 6710
refl 8
law 6712
subst 6707 1 1606 6711 6713
add0 8
law 6715
subst 6706 8 6702 6714 6716
mp 6703 6704 6717
+ 307 6
= 6719 1
s 19
s 6653
= 6722 1
s 20
s 6651
= 6725 1
+ 17 9
+ 107 5577
= 6728 108
refl 6727
law 6730
subst 6729 9 5562 5585 6731
= 1 6728
addS 17 8
law 6734
subst 6733 6727 6724 6735 6731
subst 6726 6727 6697 6732 6736
= 6722 147
refl 6721
law 6739
subst 6738 19 20 438 6740
subst 6723 6724 6697 6737 6741
addS 18 1
law 6743
subst 6720 6721 6697 6742 6744
intro 6745
gen 6746
mp 6700 6718 6747
gen 6748
gen 6749
mp 24 6695 6750
intro 6751
+ 147 5
= 5562 6753
imp 14 6754
all 6755
= 1606 2
ind 14
subst 6158 1 2 1939 5689
mp 6757 6758 6759
s 13
+ 6 17
= 1 6762
spec 11 1 438
spec 10 5 6764
refl 6753
law 6766
subst 6763 6753 6761 6765 6767
= 5577 147
refl 9
law 6770
subst 6769 8 13 438 6771
subst 5578 6761 6753 6768 6772
subst 5916 9 6753 6773 5582
intro 6774
gen 6775
mp 6756 6760 6776
gen 6777
mp 16 6752 6778
intro 6779
+ 6 147
s 5562
= 6781 6782
imp 10 6783
all 6784
+ 147 0
= 6786 5686
ind 10
+ 6 0
= 6789 1
subst 5858 1 1606 6711 5880
add0 147
law 6792
subst 6790 147 5686 6791 6793
mp 6787 6788 6794
+ 122 6
= 6796 1
s 7
s 5917
= 6799 1
s 9
s 5577
= 6802 147
refl 6801
law 6804
subst 6803 9 5562 5585 6805
= 6799 147
refl 6798
law 6808
subst 6807 7 9 438 6809
subst 6800 6801 6782 6806 6810
addS 6 1
law 6812
subst 6797 6798 6782 6811 6813
intro 6814
gen 6815
mp 6785 6795 6816
gen 6817
mp 12 6780 6818
intro 6819
+ 0 147
= 6821 147
imp 3 6822
all 6823
= 635 0
ind 3
mp 6825 6826 637
+ 0 6
= 6828 1
s 2
s 1934
= 6831 147
refl 6830
law 6833
subst 6832 2 1 438 6834
addS 0 1
law 6836
subst 6829 6830 147 6835 6837
intro 6838
gen 6839
mp 6824 6827 6840
mp 4 6820 6841"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → (((((n2 + n3) * 0) = 0) → ((((((n4 + n5) * 0) = 0) → (((((((((n2 + n3) * (n2 + n3)) + (0 * 0)) + ((n1 * (((n4 + n5) * (n4 + n5)) + (0 * 0))) + (n0 * ((0 * (n4 + n5)) + ((n4 + n5) * 0))))) + 0) = ((((0 * (n2 + n3)) + ((n2 + n3) * 0)) + ((n0 * (((n4 + n5) * (n4 + n5)) + (0 * 0))) + (n1 * ((0 * (n4 + n5)) + ((n4 + n5) * 0))))) + (Nat.succ 0))) → (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n2 + n3)) → False)) → False) → (((((∀ n6 : Nat, (((0 + n6) = (n4 + n5)) → False)) → False) → ((((((n2 = (n2 + n3)) → ((((n3 = 0) → ((((n4 = (n4 + n5)) → ((n5 = 0) → False)) → False) → False)) → False) → False)) → False) → False) → (((((n2 = (n2 + n3)) → ((((n3 = 0) → ((((n4 = 0) → ((n5 = (n4 + n5)) → False)) → False) → False)) → False) → False)) → False) → False) → (((((n2 = 0) → ((((n3 = (n2 + n3)) → ((((n4 = 0) → ((n5 = (n4 + n5)) → False)) → False) → False)) → False) → False)) → False) → False) → (((n2 = 0) → ((((n3 = (n2 + n3)) → ((((n4 = (n4 + n5)) → ((n5 = 0) → False)) → False) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → ((((n2 + n3) * 0) = 0) ∧ ((((n4 + n5) * 0) = 0) ∧ (((((((n2 + n3) * (n2 + n3)) + (0 * 0)) + ((n1 * (((n4 + n5) * (n4 + n5)) + (0 * 0))) + (n0 * ((0 * (n4 + n5)) + ((n4 + n5) * 0))))) + 0) = ((((0 * (n2 + n3)) + ((n2 + n3) * 0)) + ((n0 * (((n4 + n5) * (n4 + n5)) + (0 * 0))) + (n1 * ((0 * (n4 + n5)) + ((n4 + n5) * 0))))) + (Nat.succ 0))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n2 + n3))) ∧ ((∃ n6 : Nat, ((0 + n6) = (n4 + n5))) ∧ ((((n2 = (n2 + n3)) ∧ ((n3 = 0) ∧ ((n4 = (n4 + n5)) ∧ (n5 = 0)))) → False) → ((((n2 = (n2 + n3)) ∧ ((n3 = 0) ∧ ((n4 = 0) ∧ (n5 = (n4 + n5))))) → False) → ((((n2 = 0) ∧ ((n3 = (n2 + n3)) ∧ ((n4 = 0) ∧ (n5 = (n4 + n5))))) → False) → ((n2 = 0) ∧ ((n3 = (n2 + n3)) ∧ ((n4 = (n4 + n5)) ∧ (n5 = 0))))))))))))))))))))))) :=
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
