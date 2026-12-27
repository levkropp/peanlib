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
+ 3 1
= 12 13
* 3 3
= 11 15
imp 16 7
all 17
imp 14 18
imp 10 19
all 20
all 21"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 5 1
= 25 5
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 1
= 102 17
imp 103 83
all 104
imp 105 83
= 102 5
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 1
= 117 101
imp 118 83
all 119
imp 120 83
+ 116 17
+ 122 1
+ 101 5
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
* 116 17
+ 135 1
* 101 5
= 136 137
imp 138 83
all 139
imp 140 83
imp 97 141
imp 121 142
all 143
all 144
all 145
all 146
+ 124 1
= 148 18
imp 149 83
all 150
imp 151 83
imp 152 106
all 153
all 154
all 155
s 17
+ 157 1
= 158 6
imp 159 83
all 160
imp 161 83
imp 97 162
all 163
all 164
= 7 5
imp 166 83
all 167
imp 168 83
imp 169 83
all 170
= 1 0
imp 172 83
s 1
= 5 174
imp 175 83
all 176
imp 177 83
imp 173 178
all 179
imp 97 83
= 8 17
imp 182 83
all 183
imp 184 83
imp 181 185
all 186
all 187
imp 93 83
= 158 5
imp 190 83
all 191
imp 192 83
imp 189 193
imp 97 194
all 195
all 196
imp 185 93
imp 97 198
all 199
all 200
= 7 17
imp 202 83
all 203
imp 204 83
imp 181 205
all 206
all 207
* 17 17
* 1 1
s 210
= 209 211
= 7 101
imp 213 83
all 214
imp 215 83
+ 5 5
+ 217 1
= 218 0
imp 219 83
all 220
imp 221 83
= 209 51
s 51
+ 224 1
= 225 51
imp 226 83
all 227
imp 228 83
hyp
spec 170 51 230
* 101 101
+ 232 1
= 233 51
imp 234 83
all 235
imp 236 83
= 225 232
imp 238 83
all 239
imp 240 83
* 116 116
= 225 242
imp 243 83
all 244
imp 245 83
+ 242 1
= 247 5
imp 248 83
all 249
imp 250 83
= 225 5
imp 252 83
all 253
imp 254 83
imp 251 255
imp 246 256
= 225 17
imp 258 83
all 259
imp 260 83
imp 97 255
imp 261 262
all 263
spec 114 224 230
spec 264 209 265
spec 257 51 266
s 224
s 268
+ 269 1
= 270 232
imp 271 83
all 272
imp 273 83
= 225 269
imp 275 83
all 276
imp 277 83
= 270 5
imp 279 83
all 280
imp 281 83
imp 282 255
imp 278 283
spec 264 269 265
spec 284 209 285
+ 224 224
= 287 269
spec 276 224 230
= 287 1
+ 51 51
+ 51 291
+ 51 292
= 1 269
= 269 1
+ 292 51
= 296 1
+ 291 51
+ 51 298
+ 51 1
= 299 300
+ 291 1
+ 51 300
= 302 303
+ 51 5
+ 305 1
+ 51 8
= 306 307
all 308
spec 23 51 230
spec 309 51 310
spec 304 51 311
refl 299
law 313
subst 301 298 292 312 314
+ 292 1
+ 51 302
= 316 317
spec 309 291 310
spec 318 51 319
subst 297 299 293 315 320
s 292
= 1 296
+ 292 0
s 324
= 325 174
add0 292
law 327
refl 325
law 329
subst 326 324 292 328 330
addS 292 0
law 332
subst 297 325 322 331 333
refl 296
law 335
subst 323 296 322 334 336
= 269 174
= 268 1
s 291
= 1 298
= 298 1
+ 291 0
s 343
= 344 174
add0 291
law 346
refl 344
law 348
subst 345 343 291 347 349
addS 291 0
law 351
subst 342 344 340 350 352
refl 298
law 354
subst 341 298 340 353 355
= 268 174
= 1 291
= 291 1
+ 51 0
s 360
= 361 174
add0 51
law 363
refl 361
law 365
subst 362 360 51 364 366
addS 51 0
law 368
subst 359 361 224 367 369
refl 291
law 371
subst 358 291 224 370 372
refl 268
law 374
subst 357 224 291 373 375
subst 339 340 298 356 376
subst 339 298 292 312 377
refl 269
law 379
subst 338 268 292 378 380
subst 295 322 296 337 381
subst 295 296 293 321 382
subst 294 269 293 383 380
+ 291 291
spec 304 291 311
+ 291 224
= 387 302
refl 387
law 389
subst 388 224 291 373 390
+ 1 224
= 287 392
refl 287
law 394
subst 393 224 291 373 395
subst 290 387 385 391 396
subst 290 385 293 386 397
subst 290 293 269 384 398
mp 288 289 399
intro 400
mp 278 286 401
* 224 224
+ 403 1
= 404 232
imp 405 83
all 406
imp 407 83
= 270 403
imp 409 83
all 410
imp 411 83
= 404 5
imp 413 83
all 414
imp 415 83
imp 416 282
imp 412 417
= 270 17
imp 419 83
all 420
imp 421 83
imp 97 282
imp 422 423
all 424
spec 114 269 230
spec 425 403 426
spec 418 209 427
= 269 403
imp 295 282
spec 99 269 230
spec 430 403 431
= 1 403
= 403 1
* 291 291
= 435 1
* 51 291
+ 437 437
= 438 1
+ 291 437
= 440 302
= 437 1
* 51 51
+ 443 443
= 444 1
+ 51 443
= 446 300
spec 56 51 230
refl 446
law 449
subst 447 443 51 448 450
+ 1 443
= 444 452
refl 444
law 454
subst 453 443 51 448 455
subst 445 446 291 451 456
* 51 300
+ 443 55
= 458 459
* 51 8
* 51 5
+ 462 55
= 461 463
all 464
spec 74 51 230
spec 465 51 466
spec 460 51 467
subst 442 444 291 457 468
refl 440
law 470
subst 441 437 291 469 471
+ 1 437
= 438 473
refl 438
law 475
subst 474 437 291 469 476
subst 439 440 385 472 477
* 291 1
+ 55 55
= 479 480
* 305 1
+ 55 59
= 482 483
all 484
spec 80 51 230
spec 485 51 486
spec 481 291 487
subst 436 438 385 478 488
subst 436 385 293 386 489
* 291 224
= 491 479
refl 491
law 493
subst 492 224 291 373 494
* 1 224
= 403 496
refl 403
law 498
subst 497 224 291 373 499
subst 434 491 435 495 500
subst 434 435 293 490 501
subst 433 403 293 502 499
subst 295 293 403 503 383
mp 429 432 504
mp 412 428 505
= 233 232
imp 507 83
all 508
imp 509 83
= 404 242
imp 511 83
all 512
imp 513 83
imp 251 416
imp 514 515
= 404 17
imp 517 83
all 518
imp 519 83
imp 97 416
imp 520 521
all 522
spec 114 403 230
spec 523 209 524
spec 516 209 525
= 225 101
imp 527 83
all 528
imp 529 83
= 225 116
imp 531 83
all 532
imp 533 83
* 116 5
= 404 535
imp 536 83
all 537
imp 538 83
imp 255 539
imp 534 540
v n5
= 225 542
imp 543 83
all 544
imp 545 83
* 224 17
+ 547 1
* 542 5
= 548 549
imp 550 83
all 551
imp 552 83
imp 97 553
imp 546 554
all 555
= 548 137
imp 557 83
all 558
imp 559 83
imp 97 560
imp 530 561
all 562
all 563
spec 146 224 230
spec 564 17 565
spec 556 224 566
spec 541 17 567
mp 530 568 230
mp 530 569 230
mp 408 526 570
= 209 209
= 232 1
imp 573 251
spec 99 209 230
spec 574 209 575
refl 209
law 577
mp 572 576 578
mp 510 571 579
mp 408 506 580
mp 274 402 581
mp 241 267 582
spec 574 51 575
mp 223 584 230
mp 237 583 585
mp 229 231 586
intro 587
dne 588
intro 589
* 5 5
s 591
= 592 1
* 0 0
s 594
= 595 174
mul0 0
law 597
refl 595
law 599
subst 596 594 0 598 600
= 592 211
refl 211
law 603
subst 602 1 0 230 604
subst 593 595 51 601 605
subst 573 211 51 606 230
mp 223 590 607
intro 608
= 8 0
imp 610 83
all 611
imp 612 83
spec 200 1 230
spec 199 0 614
= 8 217
imp 616 83
all 617
imp 618 83
+ 17 17
= 25 620
imp 621 83
all 622
imp 623 83
+ 620 1
= 625 5
imp 626 83
all 627
imp 628 83
imp 629 97
imp 624 630
+ 1 1
spec 114 1 230
spec 113 632 633
spec 631 0 634
+ 5 0
+ 636 1
= 637 217
imp 638 83
all 639
imp 640 83
= 8 636
imp 642 83
all 643
imp 644 83
+ 17 0
= 25 646
imp 647 83
all 648
imp 649 83
+ 646 1
= 651 5
imp 652 83
all 653
imp 654 83
imp 655 97
imp 650 656
+ 1 0
spec 113 658 633
spec 657 632 659
= 1 658
spec 99 1 230
spec 98 658 662
= 1 636
add0 1
law 665
refl 658
law 667
subst 664 658 1 666 668
mp 661 663 669
mp 645 660 670
= 218 217
imp 672 83
all 673
imp 674 83
= 651 620
imp 676 83
all 677
imp 678 83
imp 629 655
imp 679 680
+ 101 0
+ 682 1
= 683 17
imp 684 83
all 685
imp 686 83
= 683 5
imp 688 83
all 689
imp 690 83
imp 97 691
imp 687 692
all 693
spec 114 658 230
spec 694 632 695
spec 681 632 696
= 25 17
imp 698 83
all 699
imp 700 83
= 651 18
imp 702 83
all 703
imp 704 83
imp 91 705
imp 701 706
= 102 101
imp 708 83
all 709
imp 710 83
+ 101 17
+ 712 1
= 713 124
imp 714 83
all 715
imp 716 83
imp 97 717
imp 711 718
all 719
spec 133 1 230
spec 132 1 721
spec 720 0 722
spec 707 1 723
spec 86 1 230
mp 86 724 725
spec 91 1 230
mp 91 726 727
mp 641 697 728
= 632 632
= 217 1
imp 731 629
spec 99 632 230
spec 732 632 733
refl 632
law 735
mp 730 734 736
mp 675 729 737
mp 641 671 738
mp 619 635 739
+ 217 592
+ 741 1
+ 0 592
= 742 743
imp 744 83
all 745
imp 746 83
+ 620 5
+ 748 1
+ 0 5
= 749 750
imp 751 83
all 752
imp 753 83
= 625 0
imp 755 83
all 756
imp 757 83
imp 754 758
+ 101 101
+ 760 5
+ 761 1
= 762 18
imp 763 83
all 764
imp 765 83
+ 760 1
= 767 17
imp 768 83
all 769
imp 770 83
imp 766 771
all 772
spec 155 632 230
spec 773 0 774
spec 759 211 775
* 6 6
+ 777 1
= 778 743
imp 779 83
all 780
imp 781 83
= 742 777
imp 783 83
all 784
imp 785 83
s 209
+ 620 787
+ 788 1
* 157 157
= 789 790
imp 791 83
all 792
imp 793 83
+ 790 1
= 795 5
imp 796 83
all 797
imp 798 83
= 789 5
imp 800 83
all 801
imp 802 83
imp 799 803
imp 794 804
+ 0 211
s 232
+ 760 807
+ 808 1
= 809 17
imp 810 83
all 811
imp 812 83
= 809 5
imp 814 83
all 815
imp 816 83
imp 97 817
imp 813 818
all 819
* 174 174
+ 632 211
spec 114 822 230
spec 820 821 823
spec 805 806 824
= 822 821
= 741 1
imp 827 803
spec 99 822 230
spec 828 821 829
+ 1 210
+ 1 831
+ 51 832
= 1 777
= 777 1
* 300 300
* 305 305
= 837 1
+ 300 831
spec 309 1 310
spec 308 831 840
* 1 300
+ 458 842
* 51 305
* 5 305
+ 844 845
= 846 1
+ 300 842
+ 305 845
= 849 306
= 845 1
+ 52 210
* 5 51
+ 853 591
+ 1 591
= 854 855
spec 53 1 230
refl 852
law 858
subst 856 52 1 857 859
* 5 300
+ 853 59
= 861 862
spec 74 1 230
spec 73 51 864
spec 863 1 865
subst 851 852 831 860 866
refl 848
law 868
subst 850 842 831 867 869
+ 1 845
= 846 871
= 844 1
+ 443 462
= 874 1
+ 51 55
+ 51 462
= 877 300
spec 56 1 230
refl 876
law 880
subst 878 55 1 879 881
+ 1 462
= 874 883
refl 459
law 885
subst 884 443 51 448 886
subst 875 876 300 882 887
spec 460 1 467
subst 873 459 300 888 889
refl 843
law 891
subst 872 458 300 890 892
subst 847 848 839 870 893
spec 485 1 486
spec 484 300 895
subst 838 843 839 894 896
subst 838 839 833 841 897
* 300 174
* 305 6
= 900 482
= 6 1
+ 1 51
spec 15 1 230
spec 14 51 904
+ 5 51
= 1 906
= 906 1
s 658
s 636
= 910 174
refl 909
law 912
subst 911 658 1 666 913
addS 1 0
law 915
subst 908 909 174 914 916
refl 903
law 918
subst 907 903 174 917 919
subst 902 903 300 905 920
refl 899
law 922
subst 901 174 300 921 923
* 1 6
= 777 925
refl 821
law 927
subst 926 174 300 921 928
subst 835 899 836 924 929
subst 835 836 833 898 930
subst 834 821 833 931 928
+ 51 210
+ 632 933
+ 51 591
+ 217 935
= 936 1
+ 51 831
+ 1 938
+ 5 300
= 940 307
spec 34 1 230
spec 33 51 942
spec 941 831 943
+ 1 933
+ 1 945
+ 5 935
+ 5 947
= 948 8
spec 941 210 943
refl 946
law 951
subst 949 945 938 950 952
+ 5 8
= 218 954
spec 23 1 230
spec 22 1 956
spec 955 933 957
subst 937 946 939 953 958
subst 937 939 833 944 959
= 741 218
+ 210 51
+ 591 1
= 963 855
spec 15 210 230
spec 964 51 965
+ 591 51
= 1 967
= 967 1
+ 210 0
s 970
+ 591 0
s 972
= 973 174
add0 210
law 975
refl 971
law 977
subst 974 970 210 976 978
addS 210 0
law 980
subst 969 971 211 979 981
refl 962
law 983
subst 968 962 211 982 984
subst 593 962 933 966 985
refl 822
law 987
subst 961 211 933 986 988
subst 827 934 833 960 989
subst 827 833 821 932 990
mp 826 830 991
mp 786 825 992
+ 592 1
= 994 743
imp 995 83
all 996
imp 997 83
= 778 592
imp 999 83
all 1000
imp 1001 83
= 795 787
imp 1003 83
all 1004
imp 1005 83
+ 787 1
= 1007 5
imp 1008 83
all 1009
imp 1010 83
imp 1011 799
imp 1006 1012
s 101
* 1014 1014
+ 1015 1
= 1016 17
imp 1017 83
all 1018
imp 1019 83
= 1016 5
imp 1021 83
all 1022
imp 1023 83
imp 97 1024
imp 1020 1025
all 1026
spec 114 821 230
spec 1027 211 1028
spec 1013 806 1029
= 233 592
imp 1031 83
all 1032
imp 1033 83
= 778 232
imp 1035 83
all 1036
imp 1037 83
= 795 242
imp 1039 83
all 1040
imp 1041 83
imp 251 799
imp 1042 1043
spec 1027 209 1028
spec 1044 211 1045
= 158 116
imp 1047 83
all 1048
imp 1049 83
= 795 535
imp 1051 83
all 1052
imp 1053 83
imp 193 1054
imp 1050 1055
+ 1014 1
= 1057 542
imp 1058 83
all 1059
imp 1060 83
* 1014 17
+ 1062 1
= 1063 549
imp 1064 83
all 1065
imp 1066 83
imp 97 1067
imp 1061 1068
all 1069
s 116
+ 1071 1
= 1072 101
imp 1073 83
all 1074
imp 1075 83
* 1071 17
+ 1077 1
= 1078 137
imp 1079 83
all 1080
imp 1081 83
imp 97 1082
imp 1076 1083
all 1084
all 1085
spec 146 174 230
spec 1086 17 1087
spec 1070 174 1088
spec 1056 17 1089
mp 216 1090 230
mp 216 1091 230
mp 1038 1046 1092
spec 574 211 575
mp 212 1094 230
mp 1034 1093 1095
mp 1002 1030 1096
= 211 806
imp 593 1011
spec 99 211 230
spec 1099 806 1100
= 1 743
= 743 1
+ 0 933
spec 3 933 230
= 743 2
refl 806
law 1107
subst 1106 211 933 986 1108
subst 1103 1104 933 1105 1109
subst 1102 806 933 1110 1108
subst 593 933 806 1111 986
mp 1098 1101 1112
mp 998 1097 1113
mp 782 993 1114
mp 747 776 1115
mp 222 740 1116
mp 613 615 1117
mp 91 1118 727
mp 172 609 1119
intro 1120
mp 222 1121 1116
intro 1122
imp 110 83
= 117 5
imp 1125 83
all 1126
imp 1127 83
imp 1128 83
= 7 116
imp 1130 83
all 1131
imp 1132 83
imp 1129 1133
spec 207 17 230
spec 1134 1 1135
= 994 591
imp 1137 83
all 1138
imp 1139 83
spec 170 210 230
= 233 591
imp 1142 83
all 1143
imp 1144 83
= 994 232
imp 1146 83
all 1147
imp 1148 83
= 1007 242
imp 1150 83
all 1151
imp 1152 83
imp 251 1011
imp 1153 1154
+ 807 1
= 1156 17
imp 1157 83
all 1158
imp 1159 83
= 1156 5
imp 1161 83
all 1162
imp 1163 83
imp 97 1164
imp 1160 1165
all 1166
spec 114 211 230
spec 1167 209 1168
spec 1155 210 1169
= 211 209
spec 1099 209 1100
= 1 232
subst 1173 209 211 230 578
mp 1171 1172 1174
mp 1149 1170 1175
= 117 17
imp 1177 83
all 1178
imp 1179 83
= 247 69
imp 1181 83
all 1182
imp 1183 83
imp 1128 1184
imp 1180 1185
+ 542 1
= 1187 101
imp 1188 83
all 1189
imp 1190 83
* 542 17
+ 1192 1
= 1193 137
imp 1194 83
all 1195
imp 1196 83
imp 97 1197
imp 1191 1198
all 1199
v n6
+ 1201 1
= 1202 101
imp 1203 83
all 1204
imp 1205 83
* 1201 17
+ 1207 1
= 1208 137
imp 1209 83
all 1210
imp 1211 83
imp 97 1212
imp 1206 1213
all 1214
all 1215
spec 146 17 230
spec 1216 1 1217
spec 1200 17 1218
spec 1186 1 1219
mp 110 1220 230
mp 110 1221 230
mp 1145 1176 1222
mp 1140 1141 1223
intro 1224
mp 1124 1136 1225
mp 216 1123 1226
intro 1227
+ 17 51
= 1229 1
= 1 592
subst 1231 211 933 986 604
subst 969 933 211 1232 966
= 1229 903
refl 906
law 1235
subst 1234 5 210 230 1236
subst 1230 962 211 1233 1237
subst 573 906 211 1238 230
mp 212 1228 1239
intro 1240
gen 1241
intro 1242
intro 1243
gen 1244
gen 1245
intro 1246
= 1 5
imp 1248 83
spec 196 1 230
spec 195 5 1250
= 8 101
imp 1252 83
all 1253
imp 1254 83
imp 1124 1255
spec 187 5 230
spec 1256 1 1257
mp 181 1258 230
mp 185 1251 1259
= 17 1
imp 1261 110
spec 99 5 230
spec 1262 1 1263
refl 1
law 1265
subst 1248 1 5 230 1266
mp 93 1264 1267
mp 97 230 1268
intro 1269
mp 1249 1260 1270
intro 1271
gen 1272
gen 1273
mp 208 1247 1274
intro 1275
= 158 17
imp 1277 83
all 1278
imp 1279 83
spec 170 5 230
= 1057 17
imp 1282 83
all 1283
imp 1284 83
= 1057 5
imp 1286 83
all 1287
imp 1288 83
imp 97 1289
imp 1285 1290
= 1072 17
imp 1292 83
all 1293
imp 1294 83
= 1072 5
imp 1296 83
all 1297
imp 1298 83
imp 97 1299
imp 1295 1300
all 1301
spec 114 6 230
spec 1302 1 1303
spec 1291 5 1304
imp 1261 83
imp 1306 1289
imp 110 1307
spec 196 5 230
spec 1308 1 1309
mp 97 1310 230
mp 189 1311 230
mp 193 1305 1312
mp 185 1313 230
mp 1280 1281 1314
intro 1315
dne 1316
intro 1317
intro 1318
gen 1319
gen 1320
mp 201 1276 1321
intro 1322
spec 179 1 230
mp 173 1324 230
spec 1074 1 230
+ 1071 5
= 1327 1
= 1 101
= 1 122
refl 124
law 1331
subst 1330 124 17 230 1332
refl 17
law 1334
subst 1329 17 124 1333 1335
= 1327 117
= 1 17
refl 5
law 1339
subst 1338 5 174 230 1340
+ 1 101
+ 51 1342
+ 101 174
+ 116 6
= 1 1345
= 1345 1
+ 101 300
+ 116 305
= 1349 1
+ 51 102
+ 116 5
+ 51 1352
= 1353 300
+ 1 116
= 117 1355
spec 15 101 230
spec 1356 1 1357
refl 1351
law 1359
subst 1354 102 1342 1358 1360
+ 116 300
+ 51 117
= 1362 1363
+ 542 8
+ 5 1187
= 1365 1366
all 1367
spec 34 101 230
spec 1368 51 1369
spec 1364 1 1370
subst 1350 1351 1343 1361 1371
= 1345 117
refl 1344
law 1374
subst 1373 174 300 921 1375
subst 1347 1348 1343 1372 1376
subst 1346 1344 1343 1377 1375
+ 51 101
+ 1379 1
+ 51 116
+ 1381 5
= 1382 1
+ 1381 1
= 1384 1363
spec 309 101 310
spec 1385 1 1386
subst 1383 1351 1343 1361 1387
= 1327 13
= 1071 1
+ 101 51
spec 1356 51 1357
+ 116 51
= 1 1393
= 1393 1
s 682
+ 116 0
s 1397
= 1398 174
add0 101
law 1400
refl 1396
law 1402
subst 1399 682 101 1401 1403
addS 101 0
law 1405
subst 1395 1396 1014 1404 1406
refl 1391
law 1408
subst 1394 1391 1014 1407 1409
subst 1390 1391 1379 1392 1410
refl 1057
law 1412
subst 1389 1014 1379 1411 1413
subst 1328 1380 1343 1388 1414
subst 1328 1343 1344 1378 1415
subst 1337 174 5 1341 1416
subst 1328 124 17 1336 1417
mp 1282 1326 1418
intro 1419
mp 1076 230 1420
intro 1421
gen 1422
mp 177 1325 1423
intro 1424
dne 1425
mp 1285 230 1426
intro 1427
= 101 1
= 101 102
subst 1248 1 0 230 1266
= 1 682
add0 17
law 1433
refl 646
law 1435
subst 1432 646 17 1434 1436
subst 1430 0 1 1431 1437
subst 1429 25 5 230 1438
mp 37 230 1439
intro 1440
dne 1441
mp 1285 230 1442
intro 1443
mp 173 1428 1444
intro 1445
dne 1446
mp 1285 230 1447
intro 1448
gen 1449
mp 96 230 1450
intro 1451
dne 1452
intro 1453
intro 1454
gen 1455
gen 1456
mp 197 1323 1457
intro 1458
imp 193 83
= 8 157
imp 1461 83
all 1462
imp 1463 83
imp 1460 1464
all 1465
imp 187 1466
all 1467
imp 91 83
imp 1469 613
all 1470
ind 187
mp 91 230 727
intro 1473
dne 1474
intro 1475
gen 1476
mp 1471 1472 1477
= 25 1014
imp 1479 83
all 1480
imp 1481 83
= 8 1071
imp 1483 83
all 1484
imp 1485 83
spec 164 1 230
spec 163 17 1487
= 8 116
imp 1489 83
all 1490
imp 1491 83
imp 1129 1492
spec 1493 1 230
= 1072 6
imp 1495 83
all 1496
imp 1497 83
imp 1128 1498
spec 164 17 230
spec 1499 1 1500
mp 110 1501 230
subst 1299 174 5 1341 1502
mp 1285 230 1503
intro 1504
mp 1124 1494 1505
mp 1255 1488 1506
subst 1486 174 5 1341 1507
mp 1482 230 1508
intro 1509
gen 1510
mp 177 1325 1511
intro 1512
dne 1513
mp 1464 230 1514
intro 1515
= 8 1014
imp 1517 83
all 1518
imp 1519 83
spec 91 6 230
subst 1520 0 1 1431 1521
mp 1464 230 1522
intro 1523
mp 173 1516 1524
intro 1525
dne 1526
intro 1527
gen 1528
intro 1529
gen 1530
mp 1468 1478 1531
mp 188 1459 1532
intro 1533
= 174 0
imp 1535 83
= 6 174
imp 1537 83
all 1538
imp 1539 83
imp 1536 1540
imp 179 1541
all 1542
= 0 0
imp 1544 83
= 0 174
imp 1546 83
all 1547
imp 1548 83
imp 1545 1549
ind 179
refl 0
law 1552
mp 1544 230 1553
intro 1554
dne 1555
intro 1556
mp 1550 1551 1557
= 174 174
spec 1538 1 230
refl 174
law 1561
mp 1559 1560 1562
intro 1563
intro 1564
intro 1565
gen 1566
mp 1543 1558 1567
mp 180 1534 1568
intro 1569
nz 1
law 1571
+ 5 174
= 1573 636
+ 1 6
= 1575 658
= 6 0
imp 1576 1577
+ 1 157
= 1579 13
= 157 5
imp 1580 1581
all 1582
spec 46 174 230
spec 1583 0 1584
spec 1578 5 1585
+ 17 6
= 1587 1
+ 157 5
= 1589 1
= 1 646
add0 5
law 1592
refl 636
law 1594
subst 1591 636 5 1593 1595
subst 1590 5 636 1596 230
+ 51 13
= 1 1589
+ 51 17
+ 1600 5
= 1601 1
+ 51 18
= 1603 300
= 25 42
spec 15 5 230
spec 1605 1 1606
refl 307
law 1608
subst 1604 8 13 1607 1609
+ 1600 1
+ 51 25
= 1611 1612
spec 309 5 310
spec 1613 1 1614
subst 1602 307 1598 1610 1615
= 1589 13
= 157 1
spec 1605 51 1606
= 1 1229
s 646
= 1621 174
refl 910
law 1623
subst 1622 636 5 1593 1624
addS 5 0
law 1626
subst 1230 910 6 1625 1627
subst 1620 906 6 1628 1236
subst 1618 906 305 1619 1629
refl 7
law 1631
subst 1617 6 305 1630 1632
subst 1590 306 1598 1616 1633
subst 1599 7 1598 1634 1632
+ 17 305
= 1636 1
+ 17 300
= 1638 1612
+ 101 8
+ 5 102
= 1640 1641
all 1642
spec 34 5 230
spec 1643 51 1644
spec 1639 1 1645
subst 1637 307 1598 1610 1646
= 1587 25
refl 1573
law 1649
subst 1648 174 300 921 1650
subst 1588 940 1598 1647 1651
subst 1588 1598 7 1635 1652
subst 1588 7 636 1597 1653
mp 1574 1586 1654
mp 1535 1572 1655
mp 83 230 1656
intro 1657
gen 1658
mp 168 230 1659
intro 1660
dne 1661
intro 1662
gen 1663
mp 171 1570 1664
intro 1665
= 1057 157
imp 1667 83
all 1668
imp 1669 83
spec 1668 1 230
+ 1014 5
= 1672 174
= 1 124
refl 25
law 1675
subst 1674 25 5 230 1676
subst 1338 5 25 1677 1340
= 1672 1
+ 51 42
s 25
s 124
= 1 1682
= 1682 1
+ 42 51
+ 5 101
+ 1686 51
= 1687 1
+ 1 1600
spec 941 17 943
+ 1 1229
+ 5 1391
= 1692 8
= 102 1342
spec 15 17 230
spec 1694 51 1695
refl 1691
law 1697
subst 1693 1229 1600 1696 1698
+ 1686 1
= 1700 1641
spec 22 17 956
spec 1701 51 1702
subst 1688 1691 1689 1699 1703
subst 1688 1689 1680 1690 1704
s 42
= 1 1687
+ 42 0
s 1708
+ 1686 0
s 1710
= 1711 174
add0 42
law 1713
refl 1709
law 1715
subst 1712 1708 42 1714 1716
addS 42 0
law 1718
subst 1688 1709 1706 1717 1719
refl 1685
law 1721
subst 1707 1685 1706 1720 1722
= 1682 174
spec 1694 1 1695
refl 1681
law 1726
subst 1724 25 42 1725 1727
subst 1684 1706 1685 1723 1728
subst 1684 1685 1680 1705 1729
subst 1683 1681 1680 1730 1727
+ 1379 5
= 1732 1
+ 51 124
= 1734 300
refl 1612
law 1736
subst 1735 25 42 1725 1737
= 1380 1351
spec 309 17 310
spec 1739 1 1740
subst 1733 1612 1680 1738 1741
= 1672 13
= 1014 1
= 1 1391
= 1391 1
= 1396 174
refl 1621
law 1748
subst 1747 646 17 1434 1749
addS 17 0
law 1751
subst 1746 1621 157 1750 1752
refl 1229
law 1754
subst 1745 1229 157 1753 1755
subst 1744 1229 1600 1696 1756
refl 158
law 1758
subst 1743 157 1600 1757 1759
subst 1679 1611 1680 1742 1760
subst 1679 1680 1681 1731 1761
subst 1673 25 5 1678 1762
mp 159 1671 1763
intro 1764
mp 1670 230 1765
intro 1766
gen 1767
mp 96 230 1768
intro 1769
dne 1770
intro 1771
gen 1772
gen 1773
mp 165 1666 1774
intro 1775
spec 119 1 230
+ 102 5
= 1778 18
+ 1352 1
= 1780 102
= 1352 101
imp 1781 1782
+ 542 17
+ 1784 1
= 1785 8
= 1784 5
imp 1786 1787
all 1788
spec 40 102 230
spec 1789 17 1790
spec 1783 5 1791
+ 1352 17
= 1793 1
+ 1 1686
+ 122 5
= 1 1796
= 1796 1
+ 17 116
+ 1799 5
= 1800 1
+ 5 1342
spec 1643 1 1644
spec 32 101 1803
+ 17 1352
= 1805 25
refl 1641
law 1807
subst 1806 102 1342 1358 1808
+ 1799 1
+ 17 117
= 1810 1811
= 148 1640
all 1813
spec 23 5 230
spec 1814 101 1815
spec 1812 1 1816
subst 1801 1641 1802 1809 1817
subst 1801 1802 1795 1804 1818
= 1796 13
spec 1356 5 1357
refl 148
law 1822
subst 1820 124 1686 1821 1823
subst 1798 1700 1795 1819 1824
subst 1797 148 1795 1825 1823
+ 1342 5
+ 5 116
+ 1828 17
= 1829 1
+ 1 124
+ 5 122
= 1832 8
refl 1831
law 1834
subst 1833 124 1686 1821 1835
+ 1828 1
+ 5 117
= 1837 1838
spec 22 101 956
spec 1839 5 1840
subst 1830 1831 1795 1836 1841
= 1793 42
refl 1778
law 1844
subst 1843 102 1342 1358 1845
subst 1794 1827 1795 1842 1846
subst 1794 1795 148 1826 1847
subst 1794 148 18 230 1848
mp 1779 1792 1849
mp 103 1777 1850
intro 1851
mp 121 230 1852
intro 1853
gen 1854
mp 151 230 1855
intro 1856
dne 1857
intro 1858
gen 1859
gen 1860
gen 1861
mp 156 1776 1862
intro 1863
* 542 101
+ 1865 1
= 1866 135
imp 1867 83
all 1868
imp 1869 83
* 1201 116
+ 1871 1
= 1872 1865
imp 1873 83
all 1874
imp 1875 83
* 5 101
* 116 1
+ 1877 1878
+ 1865 1879
= 1880 135
spec 1874 1879 230
* 17 116
+ 1883 64
+ 1871 1884
* 1 101
= 1885 1886
+ 542 5
= 1 542
+ 1201 17
= 1 1890
refl 1888
law 1892
subst 1891 1888 116 230 1893
refl 116
law 1895
subst 1889 116 1888 1894 1896
* 1890 5
+ 1883 1898
+ 1871 1899
* 1890 1
= 1900 1901
= 1 1352
refl 102
law 1904
subst 1903 102 17 230 1905
subst 1329 17 102 1906 1335
= 1900 1
* 1 542
* 101 542
+ 1877 1910
+ 1909 1911
+ 64 1912
* 1888 102
* 1890 1352
= 1 1915
= 1915 1
+ 5 542
* 1918 1342
+ 17 1201
* 1920 1828
= 1921 1
+ 64 1877
+ 1909 1910
+ 1923 1924
* 5 17
+ 1926 1883
* 5 1201
* 116 1201
+ 1928 1929
+ 1927 1930
= 1931 1
+ 1877 1924
+ 64 1933
+ 1883 1930
+ 1926 1935
+ 1926 1
= 1936 1937
+ 1928 1
+ 1883 1939
+ 1883 1
+ 1928 1941
= 1940 1942
+ 1910 8
+ 1910 1
+ 5 1945
= 1944 1946
all 1947
spec 34 1877 230
spec 1948 1909 1949
spec 1943 1910 1950
refl 1934
law 1952
subst 1938 1933 1912 1951 1953
+ 1927 1
+ 1926 1941
= 1955 1956
* 17 101
+ 1958 5
+ 1959 1
+ 1958 8
= 1960 1961
all 1962
spec 23 64 230
spec 1963 1877 1964
spec 1957 1924 1965
subst 1932 1934 1913 1954 1966
* 5 1342
* 542 1342
+ 1968 1969
* 17 1828
* 1201 1828
+ 1971 1972
= 1973 1
+ 1923 1969
+ 1927 1972
= 1976 1955
= 1972 1
* 542 1
+ 1979 1865
* 1201 5
+ 1981 1871
= 1982 1
+ 1909 1865
+ 1928 1871
= 1985 1939
* 1201 1
* 1 1201
= 1987 1988
spec 66 542 230
spec 1989 101 1990
refl 1984
law 1992
subst 1986 1865 1910 1991 1993
+ 1 1871
= 1982 1995
spec 1989 1 1990
refl 1980
law 1998
subst 1996 1979 1909 1997 1999
subst 1983 1984 1924 1994 2000
* 1201 8
+ 1981 1987
= 2002 2003
v n7
* 2005 8
* 2005 5
* 2005 1
+ 2007 2008
= 2006 2009
all 2010
spec 74 542 230
spec 2011 1 2012
spec 2004 101 2013
subst 1978 1980 1924 2001 2014
refl 1975
law 2016
subst 1977 1969 1924 2015 2017
+ 1 1972
= 1973 2019
= 1971 1
+ 59 1877
+ 69 1883
+ 1 1883
= 2023 2024
* 1 17
= 70 2026
spec 66 5 230
spec 2027 1 2028
refl 2022
law 2030
subst 2025 59 64 2029 2031
* 101 8
* 101 1
+ 137 2034
= 2033 2035
all 2036
spec 74 5 230
spec 2037 1 2038
spec 72 101 2039
subst 2021 2022 1923 2032 2040
refl 1970
law 2042
subst 2020 1968 1923 2041 2043
subst 1974 1975 1925 2018 2044
* 1920 1
+ 70 1987
= 2046 2047
* 124 1
+ 2034 59
= 2049 2050
all 2051
spec 80 5 230
spec 2052 542 2053
spec 2048 1342 2054
subst 1922 1970 1925 2045 2055
subst 1922 1925 1913 1967 2056
* 1918 102
* 1920 1352
= 2059 2046
refl 2058
law 2061
subst 2060 102 1342 1358 2062
* 1 1352
= 1915 2064
+ 1 1201
= 1202 2066
spec 15 542 230
spec 2067 5 2068
refl 1914
law 2070
subst 2065 1888 1918 2069 2071
subst 1917 2058 1919 2063 2072
subst 1917 1919 1913 2057 2073
subst 1916 1914 1913 2074 2071
+ 1909 1877
+ 64 2076
+ 1910 2077
+ 1928 1883
+ 1926 2079
+ 1929 2080
= 2081 1
+ 1910 2076
+ 64 2083
+ 1929 2079
+ 1926 2085
= 2086 1937
= 2085 1
+ 1910 1877
+ 1909 2089
+ 1929 1883
+ 1928 2091
= 2092 1939
+ 1929 1
+ 1 1929
= 2094 2095
spec 15 1910 230
spec 2096 1877 2097
refl 2090
law 2099
subst 2093 2089 1911 2098 2100
+ 1929 1939
+ 1928 2094
= 2102 2103
* 542 2005
+ 2105 8
+ 2105 1
+ 5 2107
= 2106 2108
all 2109
spec 34 1910 230
spec 2110 1909 2111
spec 2104 1877 2112
subst 2088 2090 1912 2101 2113
refl 2084
law 2115
subst 2087 2083 1912 2114 2116
+ 1929 1937
+ 1926 2094
= 2118 2119
spec 2110 64 2111
spec 2120 2076 2121
subst 2082 2084 1913 2117 2122
* 1888 1
+ 1877 2124
+ 1910 2125
+ 1929 1899
= 2127 2094
= 1899 1
+ 64 1909
+ 1877 2130
+ 1926 1928
+ 1883 2132
= 2133 1
+ 1877 1909
+ 64 2135
+ 1883 1928
+ 1926 2137
= 2138 1937
= 1941 2024
spec 15 1877 230
spec 2140 1909 2141
refl 2136
law 2143
subst 2139 2135 2076 2142 2144
+ 1883 1937
= 2146 1956
spec 1948 64 1949
spec 2147 1909 2148
subst 2134 2136 2077 2145 2149
= 1899 1941
= 1898 1
* 1918 1
* 1920 5
= 2154 1
+ 59 1979
+ 69 1981
= 2157 1
+ 64 1979
+ 1926 1981
= 2160 1937
refl 2159
law 2162
subst 2161 1979 1909 1997 2163
+ 1 1981
= 2157 2165
refl 2156
law 2167
subst 2166 59 64 2029 2168
subst 2158 2159 2130 2164 2169
spec 2048 1 2054
subst 2155 2156 2130 2170 2171
= 1898 64
refl 2124
law 2174
subst 2173 1888 1918 2069 2175
subst 2152 2153 2130 2172 2176
refl 2125
law 2178
subst 2151 2124 2130 2177 2179
subst 2129 2131 2077 2150 2180
refl 2126
law 2182
subst 2128 2125 2077 2181 2183
+ 1 1899
= 1900 2185
+ 1865 2125
refl 2187
law 2188
subst 2186 1865 1910 1991 2189
subst 1908 2126 2078 2184 2190
subst 1908 2078 1913 2123 2191
subst 1908 1913 1914 2075 2192
subst 1902 102 17 1907 2193
subst 1887 1888 116 1897 2194
mp 1881 1882 2195
intro 2196
mp 1876 230 2197
intro 2198
gen 2199
mp 105 230 2200
intro 2201
dne 2202
mp 1870 230 2203
intro 2204
gen 2205
mp 120 230 2206
intro 2207
dne 2208
intro 2209
intro 2210
gen 2211
gen 2212
gen 2213
gen 2214
mp 147 1864 2215
intro 2216
+ 542 101
+ 2218 1
= 2219 122
imp 2220 83
all 2221
imp 2222 83
+ 1201 116
+ 2224 1
= 2225 2218
imp 2226 83
all 2227
imp 2228 83
+ 2218 8
= 2230 122
spec 2227 8 230
+ 2224 18
= 2233 1342
+ 1890 1
= 2233 2235
= 2233 1
+ 101 542
+ 5 2238
+ 1 2239
+ 1888 102
+ 1890 1352
= 1 2242
= 2242 1
+ 1918 1342
+ 1920 1828
= 2246 1
+ 1 2238
+ 5 2248
spec 32 2238 1803
+ 542 1342
+ 5 2251
+ 1201 1828
+ 17 2253
= 2254 25
= 2253 1
+ 1 2218
+ 5 2224
= 2258 8
spec 2067 101 2068
refl 2257
law 2261
subst 2259 2218 2238 2260 2262
+ 1201 8
+ 5 1202
= 2264 2265
+ 2005 8
+ 2005 1
+ 5 2268
= 2267 2269
all 2270
spec 34 542 230
spec 2271 1 2272
spec 2266 101 2273
subst 2256 2257 2248 2263 2274
refl 2252
law 2276
subst 2255 2251 2248 2275 2277
+ 1920 1
+ 17 1202
= 2279 2280
spec 1814 542 1815
spec 2281 1342 2282
subst 2247 2252 2249 2278 2283
subst 2247 2249 2240 2250 2284
+ 1918 102
+ 1920 1352
= 2287 2279
refl 2286
law 2289
subst 2288 102 1342 1358 2290
+ 1 1352
= 2242 2292
refl 2241
law 2294
subst 2293 1888 1918 2069 2295
subst 2244 2286 2245 2291 2296
subst 2244 2245 2240 2285 2297
subst 2243 2241 2240 2298 2295
+ 2238 13
+ 116 1201
+ 5 17
+ 2301 2302
= 2303 1
+ 1 1918
+ 101 2305
+ 5 1920
+ 116 2307
= 2308 1
+ 101 1918
+ 1 2310
+ 116 1920
+ 5 2312
= 2313 8
+ 116 25
= 2315 1811
spec 1368 5 1369
spec 2316 542 2317
refl 2311
law 2319
subst 2314 2310 2239 2318 2320
+ 116 8
= 2322 1838
spec 1368 1 1369
spec 2323 1918 2324
subst 2309 2311 2240 2321 2325
+ 542 13
+ 101 2327
+ 1201 2302
+ 116 2329
= 2330 117
= 2329 1
+ 1 1888
+ 5 1890
= 2334 8
refl 2333
law 2336
subst 2335 1888 1918 2069 2337
spec 2266 5 2273
subst 2332 2333 2305 2338 2339
refl 2328
law 2341
subst 2331 2327 2305 2340 2342
+ 2301 1
+ 116 1202
= 2344 2345
+ 1888 1
= 2347 1365
all 2348
spec 23 101 230
spec 2349 542 2350
spec 2346 13 2351
subst 2304 2328 2306 2343 2352
subst 2304 2306 2240 2326 2353
+ 2238 8
+ 2301 18
= 2356 2344
refl 2355
law 2358
subst 2357 8 13 1607 2359
+ 1 18
= 2233 2361
refl 2230
law 2363
subst 2362 2218 2238 2260 2364
subst 2237 2355 2300 2360 2365
subst 2237 2300 2240 2354 2366
subst 2237 2240 2241 2299 2367
subst 2236 102 17 1907 2368
subst 2234 1888 116 1897 2369
mp 2231 2232 2370
intro 2371
mp 2229 230 2372
intro 2373
gen 2374
mp 105 230 2375
intro 2376
dne 2377
mp 2223 230 2378
intro 2379
gen 2380
mp 120 230 2381
intro 2382
dne 2383
intro 2384
intro 2385
gen 2386
gen 2387
gen 2388
gen 2389
mp 134 2217 2390
intro 2391
= 2322 17
spec 1189 8 230
+ 542 18
= 2395 1
= 2395 13
= 1 116
= 1 1784
refl 1352
law 2400
subst 2399 1352 101 230 2401
refl 101
law 2403
subst 2398 101 1352 2402 2404
+ 1 1828
+ 1784 5
= 1 2407
= 2407 1
+ 17 542
+ 2410 5
= 2411 1
+ 5 1355
spec 32 116 1803
+ 17 1888
= 2415 25
+ 1 542
= 1187 2417
spec 15 116 230
spec 2418 1 2419
refl 1838
law 2421
subst 2416 117 1355 2420 2422
+ 2410 1
+ 17 1187
= 2424 2425
spec 1814 116 1815
spec 2426 1 2427
subst 2412 1838 2413 2423 2428
subst 2412 2413 2406 2414 2429
= 2407 13
spec 2418 5 2419
refl 1780
law 2433
subst 2431 1352 1828 2432 2434
subst 2409 1837 2406 2430 2435
subst 2408 1780 2406 2436 2434
+ 116 13
+ 542 2302
= 2439 1
+ 5 1784
= 2441 8
refl 2292
law 2443
subst 2442 1352 1828 2432 2444
all 2266
spec 34 116 230
spec 2446 1 2447
spec 1367 5 2448
subst 2440 2292 2406 2445 2449
= 2395 1187
refl 2322
law 2452
subst 2451 8 13 1607 2453
subst 2396 2438 2406 2450 2454
subst 2396 2406 1780 2437 2455
subst 2397 1352 101 2405 2456
subst 2396 102 17 1907 2457
mp 2393 2394 2458
intro 2459
mp 1191 230 2460
intro 2461
gen 2462
mp 105 230 2463
intro 2464
dne 2465
mp 1180 230 2466
intro 2467
gen 2468
mp 105 230 2469
intro 2470
dne 2471
intro 2472
intro 2473
gen 2474
gen 2475
gen 2476
mp 115 2392 2477
intro 2478
= 636 1
spec 95 0 230
= 646 1
subst 2482 5 1 230 1593
mp 2480 2481 2483
intro 2484
intro 2485
gen 2486
gen 2487
mp 100 2479 2488
intro 2489
spec 89 1 230
spec 3 1 230
mp 3 2491 2492
intro 2493
gen 2494
mp 92 2490 2495
intro 2496
= 658 1
spec 84 0 230
mp 2498 2499 666
intro 2500
gen 2501
mp 87 2497 2502
intro 2503
* 712 5
= 2505 1
* 1 18
* 5 712
= 2508 1
+ 2026 64
+ 1877 1926
= 2511 1
+ 70 64
+ 137 1926
+ 137 1
= 2514 2515
spec 66 1 230
spec 65 5 2517
refl 2513
law 2519
subst 2516 64 59 2518 2520
+ 1 1926
= 2511 2522
spec 65 17 2517
refl 2510
law 2525
subst 2523 2026 70 2524 2526
subst 2512 2513 77 2521 2527
* 5 102
+ 1877 59
= 2529 2530
spec 73 17 864
spec 2531 5 2532
subst 2509 2510 77 2528 2533
* 712 1
* 1 712
= 2535 2536
spec 66 18 230
spec 2537 1 2538
subst 2506 2507 77 2534 2539
gen 2540
gen 2541
gen 2542
mp 81 2504 2543
intro 2544
* 17 1573
* 17 174
+ 69 2547
= 2546 2548
imp 72 2549
all 2550
* 5 658
* 5 0
+ 59 2553
= 2552 2554
ind 72
* 17 636
= 2557 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 2561 2562
* 17 0
= 1 2564
mul0 5
law 2566
refl 2553
law 2568
subst 2565 2553 0 2567 2569
refl 2560
law 2571
subst 2563 0 2553 2570 2572
= 1 2561
add0 59
law 2575
subst 2574 2560 59 2576 2572
subst 2559 2560 2554 2573 2577
= 2557 70
refl 2552
law 2580
subst 2579 658 1 666 2581
subst 2558 59 2554 2578 2582
mp 2555 2556 2583
* 101 1587
= 2585 1
* 17 9
s 18
* 101 2588
= 2589 1
+ 68 17
* 101 18
+ 2592 101
= 2593 1
+ 71 17
* 101 17
+ 2596 137
+ 2597 101
= 2598 1
+ 70 17
+ 69 2600
+ 137 101
+ 2596 2602
+ 2596 1
= 2603 2604
* 101 6
= 1 2606
mulS 17 1
law 2608
refl 2547
law 2610
subst 2607 2547 2600 2609 2611
refl 2601
law 2613
subst 2605 2600 2547 2612 2614
+ 2597 1
+ 2596 2515
= 2616 2617
* 116 101
+ 2619 5
+ 2620 1
+ 2619 8
= 2621 2622
all 2623
spec 23 69 230
spec 2624 70 2625
spec 2618 17 2626
subst 2599 2601 2548 2615 2627
= 2593 1342
refl 2591
law 2630
subst 2629 68 71 230 2631
subst 2594 2595 2548 2628 2632
mulS 17 8
law 2634
subst 2590 2591 2548 2633 2635
= 2585 2034
addS 5 1
law 2638
refl 2546
law 2640
subst 2637 1573 9 2639 2641
subst 2586 2587 2548 2636 2642
intro 2643
gen 2644
mp 2551 2584 2645
gen 2646
gen 2647
mp 75 2545 2648
intro 2649
* 5 174
* 174 5
= 2651 2652
imp 65 2653
all 2654
* 1 0
= 2656 48
ind 65
= 2553 1
* 0 5
= 1 2660
spec 49 1 230
refl 48
law 2663
subst 2661 48 0 2662 2664
mul0 1
law 2666
subst 2659 0 48 2665 2667
mp 2657 2658 2668
* 17 6
= 2670 1
+ 59 5
+ 69 17
= 2673 1
+ 64 5
* 6 17
= 1 2676
spec 62 1 230
spec 61 5 2678
refl 2652
law 2680
subst 2677 2652 2675 2679 2681
= 2673 42
refl 2672
law 2684
subst 2683 59 64 230 2685
subst 2674 2675 2652 2682 2686
mulS 5 1
law 2688
subst 2671 2672 2652 2687 2689
intro 2690
gen 2691
mp 2655 2669 2692
gen 2693
mp 67 2650 2694
intro 2695
* 6 174
+ 2651 174
= 2697 2698
imp 61 2699
all 2700
* 174 0
+ 2656 0
= 2702 2703
ind 61
* 6 0
= 2706 1
= 0 1
+ 2553 0
= 1 2709
add0 2656
law 2711
refl 2703
law 2713
subst 2710 2703 2656 2712 2714
= 1 2553
refl 2656
law 2717
subst 2716 2656 0 2667 2718
subst 2708 2656 2703 2715 2719
mul0 174
law 2721
subst 2707 0 2703 2720 2722
mp 2704 2705 2723
* 157 6
= 2725 1
+ 58 6
* 157 5
+ 2728 157
= 2729 1
+ 60 6
+ 69 5
+ 2732 157
= 2733 1
+ 60 5
s 2735
+ 2732 17
s 2737
= 2738 1
+ 2672 1
s 2740
+ 2673 5
s 2742
= 2743 1
+ 2672 174
+ 2673 6
= 2746 1575
= 1 2670
refl 2651
law 2749
subst 2748 2651 2672 2689 2750
refl 2745
law 2752
subst 2747 2672 2651 2751 2753
= 1 2746
addS 2672 1
law 2756
subst 2755 2745 2741 2757 2753
subst 2744 2745 2698 2754 2758
= 2738 174
+ 2732 1
+ 2562 5
= 2761 2762
+ 2596 5
+ 2764 1
+ 2604 5
= 2765 2766
all 2767
spec 29 59 230
spec 2768 1 2769
spec 2763 5 2770
refl 2736
law 2772
subst 2760 2735 2740 2771 2773
subst 2739 2741 2698 2759 2774
addS 60 5
law 2776
subst 2734 2736 2698 2775 2777
= 2729 1579
refl 2727
law 2780
subst 2779 58 60 230 2781
subst 2730 2731 2698 2778 2782
mulS 6 1
law 2784
subst 2726 2727 2698 2783 2785
intro 2786
gen 2787
mp 2701 2724 2788
gen 2789
mp 63 2696 2790
intro 2791
* 51 174
= 2793 174
imp 56 2794
all 2795
* 51 0
= 2797 0
ind 56
mul0 51
law 2800
mp 2798 2799 2801
* 51 6
= 2803 1
+ 55 51
+ 462 51
= 2806 1
+ 55 0
s 2808
+ 462 0
s 2810
= 2811 1
s 55
s 462
= 2814 174
refl 2813
law 2816
subst 2815 55 1 230 2817
= 2811 174
add0 55
law 2820
refl 2809
law 2822
subst 2819 2808 55 2821 2823
subst 2812 2813 174 2818 2824
addS 55 0
law 2826
subst 2807 2809 174 2825 2827
mulS 51 1
law 2829
subst 2804 2805 174 2828 2830
intro 2831
gen 2832
mp 2796 2802 2833
mp 57 2792 2834
intro 2835
= 853 1
+ 2656 1
+ 2553 5
= 2839 1
= 2839 13
refl 2838
law 2842
subst 2841 2656 0 2667 2843
subst 2840 2 1 2492 2844
mulS 1 0
law 2846
subst 2837 2838 1 2845 2847
gen 2848
mp 54 2836 2849
intro 2850
* 0 174
= 2852 0
imp 49 2853
all 2854
= 594 0
ind 49
mp 2856 2857 598
* 0 6
= 2859 1
+ 48 0
+ 2660 0
= 2862 1
add0 48
law 2864
subst 2863 48 0 230 2865
mulS 0 1
law 2867
subst 2860 2861 0 2866 2868
intro 2869
gen 2870
mp 2855 2858 2871
mp 50 2851 2872
intro 2873
= 102 25
= 101 17
imp 2875 2876
= 117 8
= 116 5
imp 2878 2879
all 2880
spec 40 17 230
spec 2881 5 2882
spec 2877 1 2883
= 124 1
= 1686 1
spec 14 5 904
subst 2886 13 8 2887 230
subst 2885 42 8 2888 1725
mp 36 2884 2889
intro 2890
gen 2891
gen 2892
gen 2893
mp 47 2874 2894
intro 2895
+ 17 174
= 2897 1573
imp 2898 37
imp 38 2899
all 2900
= 636 658
imp 2902 93
ind 38
subst 2482 658 1 666 230
subst 1261 636 1 2905 1596
intro 2906
mp 2903 2904 2907
= 1681 9
inj 25 8
law 2910
+ 101 6
= 2912 1
subst 2913 1573 9 2639 230
= 1 2912
addS 17 1
law 2916
refl 2897
law 2918
subst 2915 2897 1681 2917 2919
subst 1684 2897 9 2914 2920
mp 2909 2911 2921
mp 36 230 2922
intro 2923
intro 2924
gen 2925
mp 2901 2908 2926
gen 2927
gen 2928
mp 41 2896 2929
intro 2930
+ 101 18
= 2932 1
+ 712 5
= 2934 1
+ 2302 1
+ 17 101
+ 2937 1
+ 17 102
= 2938 2939
spec 1814 17 1815
spec 2940 1 2941
= 2934 13
spec 1694 5 1695
refl 19
law 2945
subst 2943 18 2302 2944 2946
subst 2935 2936 31 2942 2947
= 1 2934
+ 101 25
= 713 2950
= 1780 2322
all 2952
spec 23 17 230
spec 2953 5 2954
spec 2951 1 2955
subst 2949 19 20 2956 2946
subst 2933 19 31 2948 2957
gen 2958
gen 2959
gen 2960
mp 35 2931 2961
intro 2962
+ 17 13
+ 124 17
= 1 2965
spec 2953 1 2954
spec 1813 5 2967
refl 26
law 2969
subst 2966 26 2964 2968 2970
= 2932 102
refl 20
law 2973
subst 2972 8 13 1607 2974
subst 2933 2964 26 2971 2975
subst 2935 20 26 2976 2956
gen 2977
gen 2978
gen 2979
mp 30 2963 2980
intro 2981
+ 18 174
+ 17 1573
= 2983 2984
imp 21 2985
all 2986
+ 8 0
+ 5 658
= 2988 2989
ind 21
+ 18 0
= 2992 1
= 18 25
refl 8
law 2995
subst 2994 1 658 669 2996
add0 8
law 2998
subst 2993 8 2989 2997 2999
mp 2990 2991 3000
+ 712 6
= 3002 1
s 19
s 2934
= 3005 1
s 20
s 2932
= 3008 1
+ 17 9
+ 101 2588
= 3011 102
= 1 1587
subst 3013 1573 9 2639 1650
refl 3010
law 3015
subst 3012 9 1573 3014 3016
= 1 3011
addS 17 8
law 3019
subst 3018 3010 3007 3020 3016
subst 3009 3010 2984 3017 3021
= 3005 174
refl 3004
law 3024
subst 3023 19 20 230 3025
subst 3006 3007 2984 3022 3026
addS 18 1
law 3028
subst 3003 3004 2984 3027 3029
intro 3030
gen 3031
mp 2987 3001 3032
gen 3033
gen 3034
mp 24 2982 3035
intro 3036
+ 174 5
= 1573 3038
imp 14 3039
all 3040
= 658 2
ind 14
= 1 750
refl 2
law 3045
subst 3044 2 1 2492 3046
subst 2480 1 2 3047 666
mp 3042 3043 3048
= 2588 1
s 13
+ 6 17
= 1 3052
spec 11 1 230
spec 10 5 3054
refl 3038
law 3056
subst 3053 3038 3051 3055 3057
= 2588 174
refl 9
law 3060
subst 3059 8 13 230 3061
subst 3050 3051 3038 3058 3062
subst 1588 9 3038 3063 2639
intro 3064
gen 3065
mp 3041 3049 3066
gen 3067
mp 16 3037 3068
intro 3069
+ 6 174
s 1573
= 3071 3072
imp 10 3073
all 3074
+ 174 0
= 3076 909
ind 10
+ 6 0
= 3079 1
subst 1537 1 658 669 1562
add0 174
law 3082
subst 3080 174 909 3081 3083
mp 3077 3078 3084
+ 157 6
= 3086 1
s 7
s 1589
= 3089 1
s 9
s 2588
= 3092 174
refl 3091
law 3094
subst 3093 9 1573 3014 3095
= 3089 174
refl 3088
law 3098
subst 3097 7 9 230 3099
subst 3090 3091 3072 3096 3100
addS 6 1
law 3102
subst 3087 3088 3072 3101 3103
intro 3104
gen 3105
mp 3075 3085 3106
gen 3107
mp 12 3070 3108
intro 3109
+ 0 174
= 3111 174
imp 3 3112
all 3113
+ 0 0
= 3115 0
ind 3
add0 0
law 3118
mp 3116 3117 3119
+ 0 6
= 3121 1
s 2
s 750
= 3124 174
refl 3123
law 3126
subst 3125 2 1 230 3127
addS 0 1
law 3129
subst 3122 3123 174 3128 3130
intro 3131
gen 3132
mp 3114 3120 3133
mp 4 3110 3134"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((n0 * n0) = (n1 + (Nat.succ 0))) → (∀ n2 : Nat, ((n1 = (n2 * n2)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (((n0 * n0) = (n1 + (Nat.succ 0))) → (∀ n2 : Nat, ((n1 = (n2 * n2)) → False)))))) :=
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
