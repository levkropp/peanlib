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
v n4
s 5
= 4 6
bot
imp 7 8
all 9
imp 10 8
v n1
* 12 3
v n5
s 14
= 13 15
imp 16 8
all 17
imp 18 8
= 3 1
imp 20 8
= 3 6
imp 21 22
imp 19 23
all 24
imp 25 8
imp 11 26
imp 27 8
v n3
= 4 29
imp 30 8
all 31
imp 32 8
= 13 5
imp 34 8
all 35
imp 36 8
= 3 29
imp 21 38
imp 37 39
all 40
imp 41 8
imp 33 42
imp 43 8
* 1 12
s 45
= 4 46
imp 47 8
all 48
imp 49 8
v n2
* 3 46
+ 52 1
= 51 53
imp 54 8
all 55
imp 56 8
imp 57 8
imp 50 58
imp 59 8
s 51
+ 61 3
v n6
s 63
= 62 64
imp 65 8
all 66
imp 67 8
s 12
+ 69 3
* 61 29
s 71
= 70 72
imp 73 8
all 74
imp 75 8
* 3 72
+ 77 12
= 5 78
imp 79 8
all 80
imp 81 8
imp 82 8
imp 76 83
imp 84 8
v n7
* 12 86
s 87
+ 88 3
s 61
* 90 29
s 91
= 89 92
imp 93 8
all 94
imp 95 8
* 3 92
+ 97 87
= 5 98
imp 99 8
all 100
imp 101 8
imp 102 8
imp 96 103
imp 104 8
imp 85 105
imp 68 106
all 107
all 108
s 29
+ 110 3
s 6
* 112 12
s 113
= 111 114
imp 115 8
all 116
imp 117 8
* 3 114
+ 119 29
= 51 120
imp 121 8
all 122
imp 123 8
imp 124 8
imp 118 125
imp 126 8
imp 127 8
imp 109 128
imp 129 8
imp 130 8
imp 60 131
imp 132 8
imp 133 8
all 134
imp 135 8
imp 136 8
all 137
imp 138 8
+ 1 3
= 140 51
imp 141 8
all 142
imp 143 8
= 62 63
imp 145 8
all 146
imp 147 8
imp 148 106
all 149
all 150
* 6 12
s 152
= 111 153
imp 154 8
all 155
imp 156 8
* 3 153
+ 158 29
= 51 159
imp 160 8
all 161
imp 162 8
imp 163 8
imp 157 164
imp 165 8
imp 166 8
imp 151 167
imp 168 8
imp 169 8
imp 60 170
imp 171 8
imp 172 8
all 173
imp 174 8
imp 175 8
all 176
imp 177 8
v n8
s 179
* 180 12
+ 51 181
* 180 3
+ 1 183
= 182 184
imp 185 8
all 186
imp 187 8
imp 188 8
all 189
imp 190 8
imp 191 8
imp 178 192
imp 193 8
imp 194 8
all 195
imp 196 8
* 29 3
= 198 12
imp 199 8
all 200
imp 201 8
imp 197 202
imp 202 197
imp 204 8
imp 203 205
imp 206 8
all 207
imp 208 8
imp 144 209
imp 210 8
imp 211 8
all 212
imp 213 8
imp 37 214
imp 139 215
imp 44 216
imp 28 217
all 218
all 219
all 220
all 221
= 140 12
imp 223 8
all 224
imp 225 8
* 14 12
+ 51 227
* 14 3
+ 1 229
= 228 230
imp 231 8
all 232
imp 233 8
imp 234 8
all 235
imp 236 8
imp 237 8
imp 178 238
imp 239 8
imp 240 8
all 241
imp 242 8
v n9
* 12 244
s 245
+ 246 3
= 247 92
imp 248 8
all 249
imp 250 8
+ 97 245
= 5 252
imp 253 8
all 254
imp 255 8
imp 256 8
imp 251 257
imp 258 8
imp 85 259
imp 148 260
all 261
all 262
imp 263 167
imp 264 8
imp 265 8
imp 60 266
imp 267 8
imp 268 8
all 269
imp 270 8
imp 271 8
all 272
imp 273 8
* 86 12
+ 51 275
* 86 3
+ 1 277
= 276 278
imp 279 8
all 280
imp 281 8
imp 282 8
all 283
imp 284 8
imp 285 8
imp 274 286
imp 287 8
imp 288 8
all 289
imp 290 8
* 51 3
= 292 12
imp 293 8
all 294
imp 295 8
imp 291 296
imp 296 291
imp 298 8
imp 297 299
imp 300 8
all 301
imp 302 8
imp 226 303
imp 304 8
imp 305 8
all 306
imp 307 8
imp 243 308
imp 226 309
all 310
all 311
all 312
v n10
* 12 314
s 315
+ 316 3
= 317 92
imp 318 8
all 319
imp 320 8
+ 97 315
= 5 322
imp 323 8
all 324
imp 325 8
imp 326 8
imp 321 327
imp 328 8
imp 85 329
imp 148 330
all 331
all 332
imp 333 167
imp 334 8
imp 335 8
imp 60 336
imp 337 8
imp 338 8
all 339
imp 340 8
imp 341 8
all 342
imp 343 8
* 179 12
+ 51 345
* 179 3
+ 1 347
= 346 348
imp 349 8
all 350
imp 351 8
imp 352 8
all 353
imp 354 8
imp 355 8
imp 344 356
imp 357 8
imp 358 8
all 359
imp 360 8
imp 361 202
imp 202 361
imp 363 8
imp 362 364
imp 365 8
all 366
imp 367 8
imp 144 368
imp 369 8
imp 274 356
imp 371 8
imp 372 8
all 373
imp 374 8
imp 375 296
imp 296 375
imp 377 8
imp 376 378
imp 379 8
all 380
imp 381 8
imp 226 382
imp 383 8
= 13 29
imp 385 8
all 386
imp 387 8
= 13 51
imp 389 8
all 390
imp 391 8
imp 392 20
imp 388 393
all 394
* 51 12
= 140 396
imp 397 8
all 398
imp 399 8
* 314 244
* 12 401
s 402
+ 403 3
= 404 92
imp 405 8
all 406
imp 407 8
+ 97 402
= 5 409
imp 410 8
all 411
imp 412 8
imp 413 8
imp 408 414
imp 415 8
imp 85 416
imp 148 417
all 418
all 419
imp 420 167
imp 421 8
imp 422 8
imp 60 423
imp 424 8
imp 425 8
all 426
imp 427 8
imp 428 8
all 429
imp 430 8
imp 431 356
imp 432 8
imp 433 8
all 434
imp 435 8
* 29 51
* 437 3
= 438 12
imp 439 8
all 440
imp 441 8
imp 436 442
imp 442 436
imp 444 8
imp 443 445
imp 446 8
all 447
imp 448 8
imp 400 449
imp 450 8
imp 395 451
imp 384 452
imp 370 453
all 454
all 455
all 456
all 457
all 458
= 62 86
imp 460 8
all 461
imp 462 8
* 12 179
s 464
+ 465 3
= 466 92
imp 467 8
all 468
imp 469 8
+ 97 464
= 5 471
imp 472 8
all 473
imp 474 8
imp 475 8
imp 470 476
imp 477 8
imp 85 478
imp 463 479
all 480
all 481
+ 6 3
* 15 12
s 484
= 483 485
imp 486 8
all 487
imp 488 8
* 3 485
+ 490 5
= 51 491
imp 492 8
all 493
imp 494 8
imp 495 8
imp 489 496
imp 497 8
imp 498 8
imp 482 499
imp 500 8
imp 501 8
imp 60 502
imp 503 8
imp 504 8
all 505
imp 506 8
imp 507 8
all 508
imp 509 8
imp 178 286
imp 511 8
imp 512 8
all 513
imp 514 8
* 179 63
= 62 516
imp 517 8
all 518
imp 519 8
imp 520 260
all 521
all 522
* 63 5
s 524
* 525 12
s 526
= 111 527
imp 528 8
all 529
imp 530 8
* 3 527
+ 532 29
= 51 533
imp 534 8
all 535
imp 536 8
imp 537 8
imp 531 538
imp 539 8
imp 540 8
imp 523 541
imp 542 8
imp 543 8
imp 60 544
imp 545 8
imp 546 8
all 547
imp 548 8
imp 549 8
all 550
imp 551 8
imp 552 286
imp 553 8
imp 554 8
all 555
imp 556 8
imp 515 557
imp 557 515
imp 559 8
imp 558 560
imp 561 8
imp 510 562
all 563
all 564
all 565
all 566
all 567
= 4 12
imp 569 8
all 570
imp 571 8
= 3 12
imp 21 573
imp 392 574
all 575
imp 576 8
imp 572 577
imp 578 8
= 111 485
imp 580 8
all 581
imp 582 8
+ 490 29
= 51 584
imp 585 8
all 586
imp 587 8
imp 588 8
imp 583 589
imp 590 8
imp 591 8
imp 482 592
imp 593 8
imp 594 8
imp 60 595
imp 596 8
imp 597 8
all 598
imp 599 8
imp 600 8
all 601
imp 602 8
+ 12 3
= 604 5
imp 605 8
all 606
imp 607 8
= 29 3
imp 344 609
all 610
imp 611 8
imp 608 612
imp 613 8
imp 614 8
all 615
imp 616 8
imp 296 617
imp 603 618
all 619
all 620
all 621
imp 579 622
all 623
= 4 14
imp 625 8
all 626
imp 627 8
= 13 63
imp 629 8
all 630
imp 631 8
= 3 14
imp 21 633
imp 632 634
all 635
imp 636 8
imp 628 637
imp 638 8
= 62 180
imp 640 8
all 641
imp 642 8
imp 643 260
all 644
all 645
+ 15 3
s 64
* 648 12
s 649
= 647 650
imp 651 8
all 652
imp 653 8
* 3 650
+ 655 14
= 51 656
imp 657 8
all 658
imp 659 8
imp 660 8
imp 654 661
imp 662 8
imp 663 8
imp 646 664
imp 665 8
imp 666 8
imp 60 667
imp 668 8
imp 669 8
all 670
imp 671 8
imp 672 8
all 673
imp 674 8
= 62 179
imp 676 8
all 677
imp 678 8
imp 679 260
all 680
all 681
* 64 12
s 683
= 483 684
imp 685 8
all 686
imp 687 8
* 3 684
+ 689 5
= 51 690
imp 691 8
all 692
imp 693 8
imp 694 8
imp 688 695
imp 696 8
imp 697 8
imp 682 698
imp 699 8
imp 700 8
imp 60 701
imp 702 8
imp 703 8
all 704
imp 705 8
imp 706 8
all 707
imp 708 8
= 3 51
imp 710 8
imp 711 392
imp 388 712
imp 709 713
imp 675 714
imp 639 715
all 716
all 717
all 718
all 719
all 720
imp 463 260
all 722
all 723
imp 724 499
imp 725 8
imp 726 8
imp 60 727
imp 728 8
imp 729 8
all 730
imp 731 8
imp 732 8
all 733
imp 734 8
= 29 13
= 229 12
imp 737 8
all 738
imp 739 8
imp 740 8
imp 741 8
imp 736 742
imp 743 8
imp 744 8
imp 735 745
imp 746 8
imp 747 8
all 748
imp 749 8
imp 750 8
all 751
imp 752 8
imp 753 8
all 754
imp 755 8
imp 226 756
all 757
imp 579 758
all 759
imp 760 8
imp 721 761
imp 762 8
imp 763 8
imp 624 764
imp 765 8
imp 766 8
imp 568 767
imp 768 8
imp 769 8
imp 459 770
imp 771 8
imp 772 8
imp 313 773
imp 774 8
= 4 69
imp 776 8
all 777
imp 778 8
= 13 61
imp 780 8
all 781
imp 782 8
= 3 69
imp 21 784
imp 783 785
all 786
imp 787 8
imp 779 788
imp 789 8
+ 51 484
* 15 3
+ 1 792
= 791 793
imp 794 8
all 795
imp 796 8
imp 797 8
all 798
imp 799 8
imp 800 8
imp 178 801
imp 802 8
imp 803 8
all 804
imp 805 8
imp 806 202
imp 202 806
imp 808 8
imp 807 809
imp 810 8
all 811
imp 812 8
imp 144 813
imp 814 8
imp 815 8
all 816
imp 817 8
imp 790 818
all 819
imp 775 820
imp 222 821"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
imp 188 123
all 246
all 247
s 51
+ 249 1
= 250 5
imp 251 89
all 252
imp 253 89
= 59 17
imp 255 89
all 256
imp 257 89
= 1 51
imp 259 89
= 1 5
imp 260 261
imp 258 262
all 263
imp 264 89
imp 254 265
imp 266 89
imp 267 89
imp 261 89
imp 269 89
imp 260 270
imp 271 89
imp 272 89
imp 258 273
imp 274 89
imp 275 89
all 276
imp 277 89
imp 268 278
imp 254 279
all 280
= 48 5
imp 282 89
all 283
imp 284 89
imp 285 206
all 286
= 70 5
imp 288 89
all 289
imp 290 89
= 5 0
imp 292 89
imp 207 293
imp 291 294
all 295
all 296
+ 51 1
= 298 5
imp 299 89
all 300
imp 301 89
= 25 69
imp 303 89
all 304
imp 305 89
imp 302 306
all 307
all 308
imp 207 123
imp 291 310
all 311
all 312
= 7 17
imp 314 89
all 315
imp 316 89
imp 317 89
imp 254 318
imp 319 89
imp 320 89
imp 258 321
imp 322 89
imp 323 89
all 324
imp 325 89
imp 268 326
imp 254 327
all 328
* 127 1
= 330 17
imp 331 89
all 332
imp 333 89
= 330 5
imp 335 89
all 336
imp 337 89
imp 291 338
imp 334 339
all 340
all 341
all 342
* 0 0
+ 344 1
= 345 0
imp 346 89
all 347
imp 348 89
* 51 51
= 298 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 349 355
imp 356 89
imp 215 317
all 358
all 359
imp 201 89
imp 361 219
all 362
all 363
* 5 5
s 365
+ 366 1
* 6 6
= 367 368
imp 369 89
all 370
imp 371 89
all 372
+ 365 1
= 374 365
imp 375 89
all 376
imp 377 89
imp 372 89
imp 378 379
imp 380 89
all 381
= 374 17
imp 383 89
all 384
imp 385 89
= 184 368
imp 387 89
all 388
imp 389 89
imp 390 89
imp 386 391
imp 392 89
s 127
= 374 394
imp 395 89
all 396
imp 397 89
s 394
+ 399 1
= 400 368
imp 401 89
all 402
imp 403 89
imp 404 89
imp 398 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 393 410
all 411
all 412
imp 393 89
all 414
imp 415 89
all 416
= 5 51
imp 418 89
imp 202 268
imp 419 420
imp 291 421
all 422
all 423
= 250 17
imp 425 89
all 426
imp 427 89
imp 201 268
imp 428 429
imp 291 430
all 431
all 432
s 142
+ 434 1
= 435 127
imp 436 89
all 437
imp 438 89
= 298 17
imp 440 89
all 441
imp 442 89
s 161
+ 444 1
= 445 163
imp 446 89
all 447
imp 448 89
imp 123 449
imp 443 450
imp 439 451
all 452
all 453
all 454
all 455
= 7 365
imp 457 89
all 458
imp 459 89
imp 254 460
all 461
imp 393 317
imp 428 463
all 464
all 465
all 463
imp 254 467
all 468
* 17 17
+ 470 1
= 471 127
imp 472 89
all 473
imp 474 89
= 374 127
imp 476 89
all 477
imp 478 89
+ 394 1
= 480 368
imp 481 89
all 482
imp 483 89
imp 484 89
imp 479 485
imp 486 89
imp 487 123
imp 475 488
all 489
all 490
all 491
all 488
imp 258 89
imp 493 494
imp 254 495
all 496
imp 497 89
imp 254 498
imp 499 89
imp 267 500
imp 500 267
imp 502 89
imp 501 503
imp 504 89
all 505
= 59 127
imp 507 89
all 508
imp 509 89
imp 510 89
imp 219 511
imp 254 512
all 513
= 1 17
imp 260 515
imp 510 516
all 517
imp 518 89
imp 428 519
imp 520 89
imp 514 521
imp 390 522
imp 428 523
all 524
all 525
= 250 249
imp 527 89
all 528
imp 529 89
= 59 249
imp 531 89
all 532
imp 533 89
= 1 249
imp 260 535
imp 534 536
all 537
imp 538 89
imp 530 539
imp 540 89
imp 267 494
imp 542 89
imp 543 89
all 544
imp 545 89
imp 260 546
all 547
= 250 434
imp 549 89
all 550
imp 551 89
v n5
s 553
= 59 554
imp 555 89
all 556
imp 557 89
= 1 434
imp 260 559
imp 558 560
all 561
imp 562 89
imp 552 563
imp 564 89
= 250 127
imp 566 89
all 567
imp 568 89
= 59 142
imp 570 89
all 571
imp 572 89
= 1 127
imp 260 574
imp 573 575
all 576
imp 577 89
imp 569 578
imp 579 89
* 51 5
s 581
= 250 582
imp 583 89
all 584
imp 585 89
* 1 582
+ 587 51
= 17 588
imp 589 89
all 590
imp 591 89
imp 592 89
imp 586 593
imp 594 89
v n6
s 596
= 184 597
imp 598 89
all 599
imp 600 89
* 183 127
s 602
= 7 603
imp 604 89
all 605
imp 606 89
* 1 603
+ 608 5
= 142 609
imp 610 89
all 611
imp 612 89
imp 613 89
imp 607 614
imp 615 89
v n7
* 5 617
s 618
+ 619 1
s 183
* 621 127
s 622
= 620 623
imp 624 89
all 625
imp 626 89
* 1 623
+ 628 618
= 142 629
imp 630 89
all 631
imp 632 89
imp 633 89
imp 627 634
imp 635 89
imp 616 636
imp 601 637
all 638
all 639
s 434
* 641 5
s 642
= 480 643
imp 644 89
all 645
imp 646 89
* 1 643
+ 648 127
= 17 649
imp 650 89
all 651
imp 652 89
imp 653 89
imp 647 654
imp 655 89
imp 656 89
imp 640 657
imp 658 89
imp 659 89
imp 595 660
imp 661 89
imp 662 89
all 663
imp 664 89
imp 665 89
all 666
imp 667 89
= 184 596
imp 669 89
all 670
imp 671 89
imp 672 637
all 673
all 674
* 434 5
s 676
= 480 677
imp 678 89
all 679
imp 680 89
* 1 677
+ 682 127
= 17 683
imp 684 89
all 685
imp 686 89
imp 687 89
imp 681 688
imp 689 89
imp 690 89
imp 675 691
imp 692 89
imp 693 89
imp 595 694
imp 695 89
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
v n8
s 703
* 704 5
+ 17 705
* 704 1
+ 51 707
= 706 708
imp 709 89
all 710
imp 711 89
imp 712 89
all 713
imp 714 89
imp 715 89
imp 702 716
imp 717 89
imp 718 89
all 719
imp 720 89
imp 721 338
imp 338 721
imp 723 89
imp 722 724
imp 725 89
all 726
imp 727 89
imp 443 728
imp 729 89
imp 730 89
all 731
imp 732 89
imp 573 733
imp 668 734
imp 580 735
imp 565 736
all 737
all 738
all 739
all 740
* 553 5
+ 17 742
* 553 1
+ 51 744
= 743 745
imp 746 89
all 747
imp 748 89
imp 749 89
all 750
imp 751 89
imp 752 89
imp 702 753
imp 754 89
imp 755 89
all 756
imp 757 89
v n9
* 5 759
s 760
+ 761 1
= 762 623
imp 763 89
all 764
imp 765 89
+ 628 760
= 142 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 766 772
imp 773 89
imp 616 774
imp 672 775
all 776
all 777
imp 778 691
imp 779 89
imp 780 89
imp 595 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
* 617 5
+ 17 790
* 617 1
+ 51 792
= 791 793
imp 794 89
all 795
imp 796 89
imp 797 89
all 798
imp 799 89
imp 800 89
imp 789 801
imp 802 89
imp 803 89
all 804
imp 805 89
imp 806 291
imp 291 806
imp 808 89
imp 807 809
imp 810 89
all 811
imp 812 89
imp 302 813
imp 814 89
imp 815 89
all 816
imp 817 89
imp 758 818
imp 302 819
all 820
all 821
all 822
v n10
* 5 824
s 825
+ 826 1
= 827 623
imp 828 89
all 829
imp 830 89
+ 628 825
= 142 832
imp 833 89
all 834
imp 835 89
imp 836 89
imp 831 837
imp 838 89
imp 616 839
imp 672 840
all 841
all 842
imp 843 691
imp 844 89
imp 845 89
imp 595 846
imp 847 89
imp 848 89
all 849
imp 850 89
imp 851 89
all 852
imp 853 89
* 703 5
+ 17 855
* 703 1
+ 51 857
= 856 858
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
imp 865 89
imp 854 866
imp 867 89
imp 868 89
all 869
imp 870 89
imp 871 338
imp 338 871
imp 873 89
imp 872 874
imp 875 89
all 876
imp 877 89
imp 443 878
imp 879 89
imp 789 866
imp 881 89
imp 882 89
all 883
imp 884 89
imp 885 291
imp 291 885
imp 887 89
imp 886 888
imp 889 89
all 890
imp 891 89
imp 302 892
imp 893 89
imp 258 259
imp 510 895
all 896
= 298 69
imp 898 89
all 899
imp 900 89
* 824 759
* 5 902
s 903
+ 904 1
= 905 623
imp 906 89
all 907
imp 908 89
+ 628 903
= 142 910
imp 911 89
all 912
imp 913 89
imp 914 89
imp 909 915
imp 916 89
imp 616 917
imp 672 918
all 919
all 920
imp 921 691
imp 922 89
imp 923 89
imp 595 924
imp 925 89
imp 926 89
all 927
imp 928 89
imp 929 89
all 930
imp 931 89
imp 932 866
imp 933 89
imp 934 89
all 935
imp 936 89
* 127 17
* 938 1
= 939 5
imp 940 89
all 941
imp 942 89
imp 937 943
imp 943 937
imp 945 89
imp 944 946
imp 947 89
all 948
imp 949 89
imp 901 950
imp 951 89
imp 897 952
imp 894 953
imp 880 954
all 955
all 956
all 957
all 958
all 959
= 184 617
imp 961 89
all 962
imp 963 89
* 5 703
s 965
+ 966 1
= 967 623
imp 968 89
all 969
imp 970 89
+ 628 965
= 142 972
imp 973 89
all 974
imp 975 89
imp 976 89
imp 971 977
imp 978 89
imp 616 979
imp 964 980
all 981
all 982
* 554 5
s 984
= 435 985
imp 986 89
all 987
imp 988 89
* 1 985
+ 990 142
= 17 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 989 996
imp 997 89
imp 998 89
imp 983 999
imp 1000 89
imp 1001 89
imp 595 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 702 801
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
* 703 596
= 184 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 775
all 1021
all 1022
* 596 142
s 1024
* 1025 5
s 1026
= 480 1027
imp 1028 89
all 1029
imp 1030 89
* 1 1027
+ 1032 127
= 17 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 1031 1038
imp 1039 89
imp 1040 89
imp 1023 1041
imp 1042 89
imp 1043 89
imp 595 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 1052 801
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 1015 1057
imp 1057 1015
imp 1059 89
imp 1058 1060
imp 1061 89
imp 1010 1062
all 1063
all 1064
all 1065
all 1066
all 1067
= 480 985
imp 1069 89
all 1070
imp 1071 89
+ 990 127
= 17 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1072 1078
imp 1079 89
imp 1080 89
imp 983 1081
imp 1082 89
imp 1083 89
imp 595 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
= 8 142
imp 1093 89
all 1094
imp 1095 89
= 127 1
imp 854 1097
all 1098
imp 1099 89
imp 1096 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 291 1105
imp 1092 1106
all 1107
all 1108
all 1109
imp 267 1110
all 1111
= 250 553
imp 1113 89
all 1114
imp 1115 89
= 59 596
imp 1117 89
all 1118
imp 1119 89
= 1 553
imp 260 1121
imp 1120 1122
all 1123
imp 1124 89
imp 1116 1125
imp 1126 89
= 184 704
imp 1128 89
all 1129
imp 1130 89
imp 1131 775
all 1132
all 1133
+ 554 1
s 597
* 1136 5
s 1137
= 1135 1138
imp 1139 89
all 1140
imp 1141 89
* 1 1138
+ 1143 553
= 17 1144
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
imp 1142 1149
imp 1150 89
imp 1151 89
imp 1134 1152
imp 1153 89
imp 1154 89
imp 595 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
= 184 703
imp 1164 89
all 1165
imp 1166 89
imp 1167 775
all 1168
all 1169
* 597 5
s 1171
= 435 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 142
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 89
imp 1170 1186
imp 1187 89
imp 1188 89
imp 595 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 515 89
imp 1198 258
imp 510 1199
imp 1197 1200
imp 1163 1201
imp 1127 1202
all 1203
all 1204
all 1205
all 1206
all 1207
imp 964 775
all 1209
all 1210
imp 1211 999
imp 1212 89
imp 1213 89
imp 595 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
= 127 59
= 744 5
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
imp 1228 89
imp 1223 1229
imp 1230 89
imp 1231 89
imp 1222 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 302 1243
all 1244
imp 267 1245
all 1246
imp 1247 89
imp 1208 1248
imp 1249 89
imp 1250 89
imp 1112 1251
imp 1252 89
imp 1253 89
imp 1068 1254
imp 1255 89
imp 1256 89
imp 960 1257
imp 1258 89
imp 1259 89
imp 823 1260
imp 1261 89
imp 1262 1246
imp 741 1263
all 1264
= 435 554
imp 1266 89
all 1267
imp 1268 89
+ 676 127
= 1270 553
* 434 1
+ 1272 17
= 1273 553
imp 1274 219
imp 1271 1275
imp 1269 1276
all 1277
all 1278
all 1279
all 1280
all 1281
all 1282
= 184 394
imp 1284 89
all 1285
imp 1286 89
* 394 1
+ 1288 17
= 1289 142
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1287 1294
imp 1295 89
= 7 394
imp 1297 89
all 1298
imp 1299 89
+ 1288 5
= 1301 142
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1300 1306
imp 1307 89
imp 1308 119
imp 1296 1309
all 1310
all 1311
all 1312
all 1313
* 603 1
+ 1315 5
= 1316 142
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
imp 607 1321
imp 1322 89
imp 616 1323
all 1324
all 1325
all 1326
all 1327
* 394 142
s 1329
= 184 1330
imp 1331 89
all 1332
imp 1333 89
* 1 1330
+ 1335 17
= 553 1336
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
imp 1334 1341
imp 1342 89
= 7 1330
imp 1344 89
all 1345
imp 1346 89
+ 1335 5
= 553 1348
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
imp 1347 1353
imp 1354 89
imp 1355 119
imp 1343 1356
all 1357
all 1358
all 1359
all 1360
all 1361
= 184 0
imp 1363 89
all 1364
imp 1365 89
* 5 596
s 1367
+ 1368 1
= 1369 623
imp 1370 89
all 1371
imp 1372 89
+ 628 1367
= 142 1374
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
imp 1373 1379
imp 1380 89
imp 616 1381
imp 1366 1382
all 1383
all 1384
= 480 582
imp 1386 89
all 1387
imp 1388 89
+ 587 127
= 17 1390
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
imp 1389 1395
imp 1396 89
imp 1397 89
imp 1385 1398
imp 1399 89
imp 1400 89
imp 595 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 259
all 1410
all 1411
imp 1262 737
imp 741 1413
all 1414
all 1415
all 1416
all 1417
* 5 553
s 1419
+ 1420 1
= 1421 623
imp 1422 89
all 1423
imp 1424 89
+ 628 1419
= 142 1426
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
imp 1425 1431
imp 1432 89
imp 616 1433
imp 1366 1434
all 1435
all 1436
imp 595 89
imp 1437 1438
imp 1439 89
imp 1440 89
imp 595 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
all 1449
= 298 6
imp 1451 89
all 1452
imp 1453 89
all 1454
imp 302 901
imp 443 1456
all 1457
all 1458
= 330 69
imp 1460 89
all 1461
imp 1462 89
imp 334 1463
all 1464
all 1465
all 1466
= 8 127
imp 1468 89
all 1469
imp 1470 89
imp 1471 258
imp 302 1472
all 1473
imp 136 89
imp 1474 1475
imp 1476 89
imp 1477 89
imp 302 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
all 1483
all 1484
= 1301 17
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
imp 1300 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
all 1495
all 1496
imp 1323 616
all 1498
all 1499
all 1500
all 1501
imp 616 89
all 1503
imp 1504 89
all 1505
all 1506
all 1507
imp 302 212
all 1509
* 5 365
s 1511
= 58 1512
imp 1513 89
all 1514
imp 1515 89
imp 302 1516
all 1517
* 938 59
* 163 70
= 1519 1520
all 1521
all 1522
all 1523
all 1524
= 298 142
imp 1526 89
all 1527
imp 1528 89
= 59 553
imp 1530 89
all 1531
imp 1532 89
imp 1096 1533
imp 302 1534
all 1535
= 25 127
imp 1537 89
all 1538
imp 1539 89
* 183 553
s 1541
* 1542 5
* 394 553
s 1544
* 1545 1
s 1546
= 1543 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 317 1554
imp 1540 1555
imp 1536 1556
imp 1529 1557
all 1558
all 1559
all 1560
all 1561
s 70
* 5 1563
+ 1564 1
* 17 1565
s 1566
s 69
* 1568 1563
= 1567 1569
all 1570
all 1571
all 1572
imp 219 510
imp 302 1574
all 1575
= 7 127
imp 1577 89
all 1578
imp 1579 89
* 6 142
s 1581
* 1582 1
* 1330 17
s 1584
= 1583 1585
imp 1586 89
all 1587
imp 1588 89
imp 1580 1589
all 1590
imp 1591 89
all 1592
imp 1593 89
imp 1576 1594
imp 443 1595
all 1596
all 1597
s 1288
+ 938 5
* 1599 1600
+ 17 1601
* 1 1600
+ 1603 17
* 1604 394
+ 1605 5
= 1602 1606
all 1607
all 1608
all 1609
all 1610
* 1330 1
= 1612 5
imp 1613 89
all 1614
imp 1615 89
+ 553 5
= 1617 1336
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
imp 1334 1622
imp 1623 89
imp 1616 1624
imp 1343 1625
all 1626
all 1627
all 1628
all 1629
all 1630
= 298 127
imp 1632 89
all 1633
imp 1634 89
imp 1471 573
imp 302 1636
all 1637
= 5 1336
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
imp 1334 1643
imp 1644 89
= 184 553
imp 1646 89
all 1647
imp 1648 89
* 183 596
s 1650
= 7 1651
imp 1652 89
all 1653
imp 1654 89
* 1 1651
+ 1656 5
= 617 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1655 1662
imp 1663 89
= 127 1657
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
imp 1655 1669
imp 1670 89
imp 1664 1671
imp 1649 1672
all 1673
all 1674
imp 1675 89
imp 1645 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1471 1681
imp 1638 1682
imp 1635 1683
all 1684
all 1685
all 1686
all 1687
imp 616 1096
all 1689
all 1690
all 1691
all 1692
= 143 5
imp 1694 89
all 1695
imp 1696 89
* 183 142
s 1698
= 7 1699
imp 1700 89
all 1701
imp 1702 89
* 1 1699
+ 1704 5
= 127 1705
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 1703 1710
imp 1711 89
imp 1664 1712
imp 1649 1713
all 1714
all 1715
imp 1716 89
all 1717
imp 1718 89
imp 1697 1719
imp 1474 1720
imp 302 1721
all 1722
all 1723
all 1724
all 1725
* 183 617
s 1727
= 7 1728
imp 1729 89
all 1730
imp 1731 89
* 1 1728
+ 1733 5
= 703 1734
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
imp 1732 1739
imp 1740 89
imp 1741 616
imp 672 1742
all 1743
all 1744
imp 1745 89
imp 690 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
all 1754
all 1755
all 1756
all 1757
* 183 703
s 1759
= 7 1760
imp 1761 89
all 1762
imp 1763 89
* 1 1760
+ 1765 5
= 759 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 1764 1771
imp 1772 89
imp 1773 1664
imp 1649 1774
all 1775
all 1776
= 184 127
imp 1778 89
all 1779
imp 1780 89
= 553 1705
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
imp 1703 1786
imp 1787 89
imp 1788 1664
imp 1781 1789
imp 1777 1790
all 1791
all 1792
all 1793
all 1794
all 1795
all 1796
all 1797
* 127 553
s 1799
+ 1800 1
= 1801 643
imp 1802 89
all 1803
imp 1804 89
+ 648 1799
= 17 1806
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 1805 1811
imp 1812 89
imp 1813 89
imp 640 1814
imp 1815 89
imp 1816 89
imp 595 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 702 1825
all 1826
all 1827
all 1828
imp 702 89
all 1830
imp 1831 89
all 1832
all 1833
* 1 127
= 5 1835
imp 1836 89
imp 1092 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 668 1842
all 1843
all 1844
all 1845
imp 1092 119
imp 1010 1847
all 1848
all 1849
all 1850
all 1851
+ 703 596
= 184 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 775
all 1858
all 1859
* 553 127
s 1861
+ 1862 1
+ 596 142
s 1864
* 1865 5
s 1866
= 1863 1867
imp 1868 89
all 1869
imp 1870 89
* 1 1867
+ 1872 1861
= 17 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1871 1878
imp 1879 89
imp 1880 89
imp 1860 1881
imp 1882 89
imp 1883 89
imp 595 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 789 1892
all 1893
all 1894
imp 702 1895
all 1896
all 1897
all 1898
imp 1211 1081
imp 1900 89
imp 1901 89
imp 595 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 1910 291
imp 1197 1911
imp 147 1912
all 1913
all 1914
all 1915
all 1916
all 1917
imp 702 302
all 1919
all 1920
imp 302 1921
all 1922
= 298 553
imp 1924 89
all 1925
imp 1926 89
imp 1910 123
imp 1197 1928
imp 147 1929
imp 1927 1930
all 1931
all 1932
all 1933
all 1934
all 1935
= 184 51
imp 1937 89
all 1938
imp 1939 89
imp 1940 1434
all 1941
all 1942
* 249 5
s 1944
= 480 1945
imp 1946 89
all 1947
imp 1948 89
* 1 1945
+ 1950 127
= 17 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1949 1956
imp 1957 89
imp 1958 89
imp 1943 1959
imp 1960 89
imp 1961 89
imp 595 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
all 1970
imp 1262 955
imp 741 1972
all 1973
all 1974
all 1975
all 1976
all 1977
imp 510 259
imp 258 1979
all 1980
imp 897 1981
all 1982
all 1983
imp 258 119
imp 291 1985
all 1986
all 1987
= 59 51
imp 1989 89
all 1990
imp 1991 89
imp 1992 259
all 1993
imp 231 89
all 1995
imp 1996 89
imp 1997 206
all 1998
imp 258 258
imp 102 2000
all 2001
imp 2002 89
imp 92 2003
imp 2004 89
imp 2005 89
imp 102 2006
imp 2007 89
all 2008
+ 69 1
= 2010 127
imp 2011 89
imp 1580 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 302 2020
all 2021
all 2022
= 17 0
imp 2024 574
+ 330 5
= 2026 142
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
imp 1580 2031
imp 2032 89
imp 1635 2033
imp 2034 89
imp 2025 2035
imp 2036 89
imp 2014 2037
all 2038
all 2039
all 2040
all 2041
imp 292 515
+ 70 5
= 2044 127
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 317 2049
imp 2050 89
imp 443 2051
imp 2052 89
imp 2043 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
all 2058
all 2059
imp 510 258
imp 573 2061
all 2062
imp 2063 89
imp 258 2064
imp 2065 89
imp 2066 89
imp 510 2067
imp 2068 89
imp 573 258
imp 510 2070
all 2071
imp 2072 89
imp 510 2073
imp 2074 89
imp 2075 89
imp 258 2076
imp 2077 89
imp 2069 2078
all 2079
all 2080
all 2081
= 330 18
imp 2083 89
all 2084
imp 2085 89
imp 2086 338
imp 334 2087
all 2088
all 2089
all 2090
imp 2086 334
imp 338 2092
all 2093
all 2094
all 2095
+ 17 163
+ 0 330
= 2097 2098
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 291
all 2106
all 2107
+ 142 742
+ 127 744
= 2109 2110
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
+ 127 742
+ 17 744
= 2118 2119
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
= 2109 2119
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2126 2133
imp 2117 2134
all 2135
all 2136
all 2137
all 2138
* 142 5
+ 127 2140
* 142 1
+ 17 2142
= 2141 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
+ 17 2140
+ 127 2142
= 2151 2152
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2150 2159
all 2160
all 2161
all 2162
= 2142 127
imp 2164 89
all 2165
imp 2166 89
imp 2150 2126
imp 2167 2168
all 2169
all 2170
all 2171
all 2172
imp 291 2105
all 2174
all 2175
imp 1533 258
imp 573 2177
all 2178
imp 2179 89
imp 573 2180
imp 2181 89
imp 2182 89
imp 510 2183
imp 2184 89
imp 510 2177
all 2186
imp 2187 89
imp 573 2188
imp 2189 89
imp 2190 89
imp 258 2191
imp 2192 89
imp 2185 2193
imp 2117 2194
all 2195
all 2196
all 2197
all 2198
imp 2024 292
= 7 142
imp 2201 89
all 2202
imp 2203 89
+ 938 1
= 2205 142
imp 2206 89
imp 2204 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 1635 2212
imp 2213 89
imp 2200 2214
imp 2215 89
imp 2014 2216
all 2217
all 2218
all 2219
all 2220
imp 292 206
imp 443 2017
imp 2223 89
imp 2222 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
all 2229
all 2230
= 480 553
imp 2232 89
all 2233
imp 2234 89
* 142 127
+ 2236 17
= 2237 553
imp 2238 89
imp 2235 2239
imp 2240 89
= 7 553
imp 2242 89
all 2243
imp 2244 89
+ 2140 1
= 2246 553
imp 2247 89
imp 2245 2248
imp 2249 89
= 127 5
= 17 1
imp 2252 89
imp 2251 2253
imp 2254 89
imp 2250 2255
imp 2241 2256
all 2257
all 2258
all 2259
all 2260
all 2261
all 2262
imp 2037 2014
imp 2216 2264
imp 1635 2265
all 2266
all 2267
all 2268
all 2269
imp 2037 2011
imp 2216 2271
all 2272
all 2273
all 2274
all 2275
+ 142 330
= 2097 2277
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2055 2284
all 2285
all 2286
all 2287
= 127 0
= 5 17
imp 2289 2290
= 184 142
imp 2292 89
all 2293
imp 2294 89
+ 2142 17
= 2296 127
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2295 2301
imp 2302 89
imp 1529 2303
imp 2304 89
imp 2291 2305
imp 2306 89
imp 1533 2070
all 2308
imp 2309 89
imp 510 2310
imp 2311 89
imp 2312 89
imp 573 2313
imp 2314 89
imp 2193 2315
imp 2307 2316
all 2317
all 2318
all 2319
all 2320
imp 2069 89
all 2322
imp 2323 89
imp 1540 2324
all 2325
all 2326
all 2327
all 2324
all 2329
= 939 163
imp 2331 89
all 2332
imp 2333 89
imp 291 2334
all 2335
all 2336
all 2337
imp 2024 89
imp 2334 291
imp 2339 2340
all 2341
all 2342
all 2343
= 330 553
imp 2345 89
all 2346
imp 2347 89
= 330 142
imp 2349 89
all 2350
imp 2351 89
imp 1533 573
imp 1120 2353
all 2354
imp 2355 89
imp 2352 2356
imp 2357 89
imp 2358 89
imp 2348 2359
imp 2360 89
* 17 553
= 59 2362
imp 2363 89
all 2364
imp 2365 89
* 17 142
= 59 2367
imp 2368 89
all 2369
imp 2370 89
* 17 127
= 59 2372
imp 2373 89
all 2374
imp 2375 89
imp 2371 2376
imp 2366 2377
imp 2361 2378
all 2379
all 2380
all 2381
all 2382
all 2383
imp 119 291
all 2385
all 2386
= 55 17
imp 2388 89
all 2389
imp 2390 89
imp 258 1992
imp 510 2392
all 2393
imp 2394 89
imp 97 2395
imp 2396 89
imp 2397 89
imp 2391 2398
imp 2399 89
imp 897 2400
all 2401
all 2402
= 59 938
imp 2404 89
all 2405
imp 2406 89
imp 2407 510
imp 510 2407
imp 2409 89
imp 2408 2410
imp 2411 89
imp 1981 2412
all 2413
all 2414
all 2415
imp 573 895
all 2417
imp 897 2418
imp 334 2419
all 2420
all 2421
all 2422
imp 1533 895
all 2424
imp 702 2425
all 2426
all 2427
imp 897 2428
all 2429
all 2430
* 5 51
s 2432
+ 2433 1
= 2434 623
imp 2435 89
all 2436
imp 2437 89
+ 628 2432
= 142 2439
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
imp 2438 2444
imp 2445 89
imp 616 2446
imp 1649 2447
all 2448
all 2449
* 394 5
s 2451
= 250 2452
imp 2453 89
all 2454
imp 2455 89
* 1 2452
+ 2457 51
= 17 2458
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
imp 2456 2463
imp 2464 89
imp 2465 89
imp 2450 2466
imp 2467 89
imp 2468 89
imp 595 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
all 2477
+ 17 330
= 2097 2479
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
all 2486
all 2487
= 298 51
imp 2489 89
all 2490
imp 2491 89
imp 672 2447
all 2493
all 2494
imp 2495 691
imp 2496 89
imp 2497 89
imp 595 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
+ 17 676
+ 51 1272
= 2507 2508
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
imp 2506 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 97
imp 97 2521
imp 2523 89
imp 2522 2524
imp 2525 89
all 2526
imp 2527 89
imp 2492 2528
imp 2529 89
all 2530
= 250 6
imp 2532 89
all 2533
imp 2534 89
= 59 183
imp 2536 89
all 2537
imp 2538 89
= 1 6
imp 260 2540
imp 2539 2541
all 2542
imp 2543 89
imp 2535 2544
imp 2545 89
+ 17 1171
* 597 1
+ 51 2548
= 2547 2549
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
imp 702 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 338
imp 338 2562
imp 2564 89
imp 2563 2565
imp 2566 89
all 2567
imp 2568 89
imp 443 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 258 2574
imp 302 2575
all 2576
imp 2546 2577
imp 1262 2578
imp 741 2579
all 2580
+ 17 984
* 554 1
+ 51 2583
= 2582 2584
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 702 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 338
imp 338 2597
imp 2599 89
imp 2598 2600
imp 2601 89
all 2602
imp 2603 89
imp 443 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2546 2609
imp 1262 2610
imp 741 2611
all 2612
hyp
spec 2612 1 2614
mp 741 2615 2614
mp 1262 2616 2614
gen 2617
intro 2618
intro 2619
intro 2620
spec 2580 1 2614
mp 741 2622 2614
mp 1262 2623 2614
mp 2546 2624 2614
spec 2576 1 2625
imp 2535 302
spec 247 51 2614
spec 2627 1 2628
mp 2535 2614 2614
intro 2630
intro 2631
mp 2545 2614 2632
intro 2633
dne 2634
mp 2535 2629 2635
mp 302 2626 2636
spec 92 1 2614
mp 92 2637 2638
intro 2639
intro 2640
intro 2641
gen 2642
mp 2613 2621 2643
intro 2644
s 617
* 2646 5
+ 17 2647
* 2646 1
+ 51 2649
= 2648 2650
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 702 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2663 338
imp 338 2663
imp 2665 89
imp 2664 2666
imp 2667 89
all 2668
imp 2669 89
imp 443 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 510 2675
imp 302 2676
imp 317 2677
all 2678
all 2679
= 7 6
imp 2681 89
all 2682
imp 2683 89
= 7 183
imp 2685 89
all 2686
imp 2687 89
imp 2688 2677
imp 302 734
imp 317 2690
all 2691
spec 2692 208 2614
spec 2689 1 2693
spec 107 208 2614
mp 2684 2694 2695
gen 2696
intro 2697
all 2689
imp 2679 2699
all 2700
= 7 0
imp 2702 89
all 2703
imp 2704 89
imp 2705 2576
all 2706
ind 2679
spec 196 1 2614
imp 112 201
imp 1366 2710
= 480 17
imp 2712 89
all 2713
imp 2714 89
= 480 5
imp 2716 89
all 2717
imp 2718 89
imp 123 2719
imp 2715 2720
all 2721
spec 140 208 2614
spec 2722 0 2723
spec 2711 1 2724
mp 2705 2725 2614
spec 112 1 2614
mp 112 2726 2727
mp 195 2709 2728
intro 2729
dne 2730
intro 2731
gen 2732
mp 2707 2708 2733
spec 547 1 2614
mp 260 2735 2614
= 2142 5
imp 2737 89
all 2738
imp 2739 89
imp 721 2740
imp 2740 721
imp 2742 89
imp 2741 2743
imp 2744 89
all 2745
imp 2746 89
imp 1635 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
= 142 59
imp 2740 89
imp 2754 89
imp 2753 2755
imp 2756 89
imp 2757 89
imp 1010 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
spec 1264 1 2614
mp 741 2769 2614
mp 1262 2770 2614
mp 267 2771 2614
spec 1244 5 2772
mp 443 2773 2614
s 759
* 2775 5
+ 17 2776
* 2775 1
+ 51 2778
= 2777 2779
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
imp 702 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 1227
imp 1227 2792
imp 2794 89
imp 2793 2795
imp 2796 89
all 2797
imp 2798 89
imp 1529 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
s 824
* 2805 5
+ 17 2806
* 2805 1
+ 51 2808
= 2807 2809
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 702 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
* 596 1
= 2823 5
imp 2824 89
all 2825
imp 2826 89
imp 2822 2827
imp 2827 2822
imp 2829 89
imp 2828 2830
imp 2831 89
all 2832
imp 2833 89
imp 1927 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
= 298 596
imp 2840 89
all 2841
imp 2842 89
v n11
s 2844
* 2845 5
+ 17 2846
* 2845 1
+ 51 2848
= 2847 2849
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 702 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
= 792 5
imp 2863 89
all 2864
imp 2865 89
imp 2862 2866
imp 2866 2862
imp 2868 89
imp 2867 2869
imp 2870 89
all 2871
imp 2872 89
imp 2843 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
= 127 208
imp 2879 89
all 2880
spec 213 17 2614
= 553 1
= 69 1
spec 56 1 2614
= 69 64
imp 1366 980
all 2887
all 2888
= 435 582
imp 2890 89
all 2891
imp 2892 89
+ 587 142
= 17 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2893 2899
imp 2900 89
imp 2901 89
imp 2889 2902
imp 2903 89
imp 2904 89
imp 595 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 1366 775
all 2914
all 2915
imp 2916 1398
imp 2917 89
imp 2918 89
imp 595 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2927 259
spec 1411 127 2614
spec 2928 5 2929
imp 1649 775
all 2931
all 2932
= 1135 2452
imp 2934 89
all 2935
imp 2936 89
+ 2457 553
= 17 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
imp 2937 2943
imp 2944 89
imp 2945 89
imp 2933 2946
imp 2947 89
imp 2948 89
imp 595 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
subst 2957 17 0 2614 2614
mp 2913 2930 2958
refl 59
law 2960
subst 2886 5 51 2959 2961
subst 2884 55 1 2885 2962
subst 2883 59 1 2963 2614
subst 1227 142 1 2964 2614
mp 2740 2614 2965
intro 2966
mp 2339 2882 2967
= 298 617
imp 2969 89
all 2970
imp 2971 89
v n12
s 2973
* 2974 5
+ 17 2975
* 2974 1
+ 51 2977
= 2976 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 702 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
= 857 5
imp 2992 89
all 2993
imp 2994 89
imp 2991 2995
imp 2995 2991
imp 2997 89
imp 2996 2998
imp 2999 89
all 3000
imp 3001 89
imp 2972 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 2991 1227
imp 1227 2991
imp 3009 89
imp 3008 3010
imp 3011 89
all 3012
imp 3013 89
imp 1529 3014
imp 3015 89
imp 3016 89
all 3017
= 330 703
imp 3019 89
all 3020
imp 3021 89
= 184 554
imp 3023 89
all 3024
imp 3025 89
imp 3026 775
all 3027
all 3028
* 399 5
s 3030
= 1135 3031
imp 3032 89
all 3033
imp 3034 89
* 1 3031
+ 3036 553
= 17 3037
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 3035 3042
imp 3043 89
imp 3044 89
imp 3029 3045
imp 3046 89
imp 3047 89
imp 595 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
= 250 704
imp 3057 89
all 3058
imp 3059 89
= 59 2775
imp 3061 89
all 3062
imp 3063 89
= 1 704
imp 260 3065
imp 3064 3066
all 3067
imp 3068 89
imp 3060 3069
imp 3070 89
= 250 2775
imp 3072 89
all 3073
imp 3074 89
= 59 2805
imp 3076 89
all 3077
imp 3078 89
= 1 2775
imp 260 3080
imp 3079 3081
all 3082
imp 3083 89
imp 3075 3084
imp 3085 89
= 250 596
imp 3087 89
all 3088
imp 3089 89
= 59 617
imp 3091 89
all 3092
imp 3093 89
= 1 596
imp 260 3095
imp 3094 3096
all 3097
imp 3098 89
imp 3090 3099
imp 3100 89
imp 601 840
all 3102
all 3103
imp 3104 657
imp 3105 89
imp 3106 89
imp 595 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
= 59 759
imp 3116 89
all 3117
imp 3118 89
v n13
s 3120
* 3121 5
+ 17 3122
* 3121 1
+ 51 3124
= 3123 3125
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
imp 702 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 338
imp 338 3138
imp 3140 89
imp 3139 3141
imp 3142 89
all 3143
imp 3144 89
imp 443 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3119 3150
imp 3115 3151
imp 3101 3152
imp 3086 3153
imp 1262 3154
imp 741 3155
= 250 2805
imp 3157 89
all 3158
imp 3159 89
= 59 2845
imp 3161 89
all 3162
imp 3163 89
= 1 2805
imp 260 3165
imp 3164 3166
all 3167
imp 3168 89
imp 3160 3169
imp 3170 89
= 250 617
imp 3172 89
all 3173
imp 3174 89
= 59 703
imp 3176 89
all 3177
imp 3178 89
= 1 617
imp 260 3180
imp 3179 3181
all 3182
imp 3183 89
imp 3175 3184
imp 3185 89
* 5 2844
s 3187
+ 3188 1
= 3189 623
imp 3190 89
all 3191
imp 3192 89
+ 628 3187
= 142 3194
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
imp 3193 3199
imp 3200 89
imp 616 3201
imp 601 3202
all 3203
all 3204
imp 3205 657
imp 3206 89
imp 3207 89
imp 595 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
= 59 824
imp 3217 89
all 3218
imp 3219 89
v n14
s 3221
* 3222 5
+ 17 3223
* 3222 1
+ 51 3225
= 3224 3226
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 702 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 338
imp 338 3239
imp 3241 89
imp 3240 3242
imp 3243 89
all 3244
imp 3245 89
imp 443 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3220 3251
imp 3216 3252
imp 3186 3253
imp 3171 3254
imp 1262 3255
imp 741 3256
all 3257
= 250 2845
imp 3259 89
all 3260
imp 3261 89
= 59 2974
imp 3263 89
all 3264
imp 3265 89
= 1 2845
imp 260 3267
imp 3266 3268
all 3269
imp 3270 89
imp 3262 3271
imp 3272 89
= 59 2844
imp 3274 89
all 3275
imp 3276 89
v n15
s 3278
* 3279 5
+ 17 3280
* 3279 1
+ 51 3282
= 3281 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
imp 702 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 338
imp 338 3296
imp 3298 89
imp 3297 3299
imp 3300 89
all 3301
imp 3302 89
imp 443 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3277 3308
imp 668 3309
imp 580 3310
imp 3273 3311
imp 1262 3312
imp 741 3313
all 3314
all 3315
spec 1417 617 2614
spec 3316 142 3317
spec 3258 1 3318
spec 3156 17 3319
mp 741 3320 2614
mp 1262 3321 2614
mp 3071 3322 2614
mp 1127 3323 2614
imp 1649 840
all 3325
all 3326
+ 597 1
= 3328 2452
imp 3329 89
all 3330
imp 3331 89
+ 2457 596
= 17 3333
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
imp 3332 3338
imp 3339 89
imp 3340 89
imp 3327 3341
imp 3342 89
imp 3343 89
imp 595 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
subst 3352 127 208 2614 2614
mp 3056 3324 3353
= 2823 703
imp 3355 89
all 3356
imp 3357 89
= 330 596
imp 3359 89
all 3360
imp 3361 89
= 2142 617
imp 3363 89
all 3364
imp 3365 89
imp 2866 2740
imp 3366 3367
= 744 17
imp 3369 89
all 3370
imp 3371 89
imp 291 1227
imp 3372 3373
all 3374
spec 342 17 2614
spec 3375 553 3376
spec 3368 617 3377
= 69 553
spec 3360 5 2614
refl 553
law 3381
subst 3095 553 69 2614 3382
mp 3379 3380 3383
intro 3384
mp 3362 3378 3385
mp 3358 3386 2614
mp 3022 3354 3387
= 298 703
imp 3389 89
all 3390
imp 3391 89
* 759 1
= 3393 5
imp 3394 89
all 3395
imp 3396 89
imp 3138 3397
imp 3397 3138
imp 3399 89
imp 3398 3400
imp 3401 89
all 3402
imp 3403 89
imp 3392 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3138 1227
imp 1227 3138
imp 3411 89
imp 3410 3412
imp 3413 89
all 3414
imp 3415 89
imp 1529 3416
imp 3417 89
imp 3418 89
all 3419
= 330 759
imp 3421 89
all 3422
imp 3423 89
= 480 617
imp 3425 89
all 3426
imp 3427 89
= 7 703
imp 3429 89
all 3430
imp 3431 89
imp 302 3252
imp 3432 3433
spec 3434 17 2614
= 435 5
imp 3436 89
all 3437
imp 3438 89
refl 596
law 3440
subst 3180 596 938 2614 3441
* 553 142
= 7 3443
imp 3444 89
all 3445
imp 3446 89
* 51 17
spec 56 17 2614
= 128 127
imp 3450 89
all 3451
imp 3452 89
= 250 142
imp 3454 89
all 3455
imp 3456 89
* 51 142
s 3458
+ 3459 1
= 3460 742
imp 3461 89
all 3462
imp 3463 89
imp 1697 3464
imp 1529 3465
imp 1116 3466
s 3448
+ 3468 1
* 596 5
= 3469 3470
imp 3471 89
all 3472
imp 3473 89
imp 123 3474
imp 443 3475
imp 3090 3476
all 3477
= 3469 163
imp 3479 89
all 3480
imp 3481 89
imp 123 3482
imp 443 3483
imp 569 3484
all 3485
all 3486
spec 455 51 2614
spec 3487 127 3488
spec 3478 17 3489
spec 3467 17 3490
+ 596 1
= 3492 142
imp 3493 89
all 3494
imp 3495 89
+ 617 1
= 3497 5
imp 3498 89
all 3499
imp 3500 89
imp 3501 254
imp 3175 3502
imp 123 254
imp 428 3504
all 3505
spec 140 249 2614
spec 3506 553 3507
spec 3503 127 3508
mp 3090 2614 2614
intro 3510
intro 3511
mp 3100 2614 3512
intro 3513
dne 3514
mp 3090 3509 3515
= 184 759
imp 3517 89
all 3518
imp 3519 89
imp 3520 840
all 3521
all 3522
s 2647
= 3328 3524
imp 3525 89
all 3526
imp 3527 89
* 1 3524
+ 3529 596
= 17 3530
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
imp 3528 3535
imp 3536 89
imp 3537 89
imp 3523 3538
imp 3539 89
imp 3540 89
imp 595 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 1940 840
all 3550
all 3551
+ 704 1
= 3553 1945
imp 3554 89
all 3555
imp 3556 89
+ 1950 703
= 17 3558
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
imp 3557 3563
imp 3564 89
imp 3565 89
imp 3552 3566
imp 3567 89
imp 3568 89
imp 595 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 1940 3202
all 3578
all 3579
+ 2775 1
= 3581 1945
imp 3582 89
all 3583
imp 3584 89
+ 1950 759
= 17 3586
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 3585 3591
imp 3592 89
imp 3593 89
imp 3580 3594
imp 3595 89
imp 3596 89
imp 595 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
= 184 824
imp 3606 89
all 3607
imp 3608 89
imp 3609 3202
all 3610
all 3611
s 705
= 480 3613
imp 3614 89
all 3615
imp 3616 89
* 1 3613
+ 3618 127
= 17 3619
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
imp 3617 3624
imp 3625 89
imp 3626 89
imp 3612 3627
imp 3628 89
imp 3629 89
imp 595 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 3501
imp 3605 3639
imp 2843 3640
imp 2972 3641
* 5 2973
s 3643
+ 3644 1
= 3645 623
imp 3646 89
all 3647
imp 3648 89
+ 628 3643
= 142 3650
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
imp 3649 3655
imp 3656 89
imp 616 3657
imp 1940 3658
all 3659
all 3660
= 435 1945
imp 3662 89
all 3663
imp 3664 89
+ 1950 142
= 17 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3665 3671
imp 3672 89
imp 3673 89
imp 3661 3674
imp 3675 89
imp 3676 89
imp 595 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
= 184 2844
imp 3686 89
all 3687
imp 3688 89
imp 3689 3658
all 3690
all 3691
s 2776
= 480 3693
imp 3694 89
all 3695
imp 3696 89
* 1 3693
+ 3698 127
= 17 3699
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
imp 3697 3704
imp 3705 89
imp 3706 89
imp 3692 3707
imp 3708 89
imp 3709 89
imp 595 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3718 123
imp 3685 3719
imp 2972 3720
imp 3392 3721
all 3722
= 298 759
imp 3724 89
all 3725
imp 3726 89
* 5 3120
s 3728
+ 3729 1
= 3730 623
imp 3731 89
all 3732
imp 3733 89
+ 628 3728
= 142 3735
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
imp 3734 3740
imp 3741 89
imp 616 3742
imp 1940 3743
all 3744
all 3745
imp 3746 3674
imp 3747 89
imp 3748 89
imp 595 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 964 3743
all 3758
all 3759
imp 3760 1081
imp 3761 89
imp 3762 89
imp 595 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 123
imp 3757 3772
imp 1635 3773
imp 3727 3774
all 3775
all 3776
= 298 824
imp 3778 89
all 3779
imp 3780 89
* 5 3221
s 3782
+ 3783 1
= 3784 623
imp 3785 89
all 3786
imp 3787 89
+ 628 3782
= 142 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 3788 3794
imp 3795 89
imp 616 3796
imp 1167 3797
all 3798
all 3799
imp 3800 1186
imp 3801 89
imp 3802 89
imp 595 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 964 3797
all 3812
all 3813
imp 3814 1081
imp 3815 89
imp 3816 89
imp 595 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 123
imp 3811 3826
imp 147 3827
imp 3781 3828
all 3829
all 3830
all 3831
spec 1935 553 2614
spec 3832 51 3833
spec 3777 142 3834
spec 3723 553 3835
spec 3642 127 3836
= 298 249
imp 3838 89
all 3839
imp 3840 89
imp 254 302
imp 3841 3842
imp 123 302
imp 443 3844
all 3845
spec 140 51 2614
spec 3846 249 3847
spec 3843 553 3848
spec 117 51 2614
mp 3841 3849 3850
mp 3090 3851 3515
mp 2843 3837 3852
= 0 142
imp 3854 89
= 2 553
imp 3856 89
all 3857
imp 3858 89
= 0 1
imp 3860 89
imp 3861 302
imp 112 3862
spec 225 0 2614
spec 3863 142 3864
spec 112 142 2614
mp 3859 3865 3866
= 142 0
= 2823 127
imp 3869 89
all 3870
imp 3871 89
= 617 1
= 2236 1
= 2236 1835
imp 1366 840
all 3876
all 3877
= 3328 582
imp 3879 89
all 3880
imp 3881 89
+ 587 596
= 17 3883
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
imp 3882 3888
imp 3889 89
imp 3890 89
imp 3878 3891
imp 3892 89
imp 3893 89
imp 595 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 1366 3202
all 3903
all 3904
imp 3905 1398
imp 3906 89
imp 3907 89
imp 595 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 259
spec 1411 553 2614
spec 3917 127 3918
imp 1649 3202
all 3920
all 3921
+ 2646 1
= 3923 2452
imp 3924 89
all 3925
imp 3926 89
+ 2457 617
= 17 3928
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
imp 3927 3933
imp 3934 89
imp 3935 89
imp 3922 3936
imp 3937 89
imp 3938 89
imp 595 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
subst 3947 142 0 2614 2614
mp 3902 3919 3948
refl 938
law 3950
subst 3875 127 51 3949 3951
subst 3874 3448 17 3449 3952
subst 3873 938 17 3953 2614
subst 2866 596 17 3954 2614
mp 3872 2614 3955
intro 3956
refl 0
law 3958
subst 206 0 142 2614 3959
mp 3868 3957 3960
intro 3961
mp 3855 3867 3962
mp 1927 3853 3963
spec 1970 553 2614
mp 3577 3964 3965
mp 3549 3966 2614
mp 3496 3516 3967
mp 3457 3491 3968
= 0 17
imp 3970 89
= 2 127
imp 3972 89
all 3973
imp 3974 89
spec 3863 17 3864
spec 112 17 2614
mp 3975 3976 3977
= 596 0
= 0 596
imp 302 3861
spec 204 0 2614
spec 3981 596 3982
mp 2972 3983 2614
subst 3180 596 0 2614 3441
mp 3980 3984 3985
intro 3986
= 2142 0
refl 17
law 3989
subst 574 17 0 2614 3990
mul0 127
law 3992
subst 3988 0 17 3991 3993
subst 3873 938 0 3994 2614
mp 3979 3987 3995
intro 3996
subst 206 0 17 2614 3959
mp 2024 3997 3998
intro 3999
mp 3971 3978 4000
mp 1635 3969 4001
spec 107 17 2614
mp 3453 4002 4003
subst 3447 3448 17 3449 4004
subst 3439 938 596 3442 4005
mp 3428 3435 4006
mp 1635 4007 4001
= 792 759
imp 4009 89
all 4010
imp 4011 89
= 330 617
imp 4013 89
all 4014
imp 4015 89
= 2142 703
imp 4017 89
all 4018
imp 4019 89
imp 2995 2740
imp 4020 4021
spec 3375 596 3376
spec 4022 703 4023
= 2372 596
spec 4014 127 2614
* 127 142
= 4027 1
= 1 2236
* 1 142
= 2142 4030
spec 66 127 2614
spec 4031 17 4032
subst 4029 938 2372 4033 3951
subst 4028 938 596 3442 4034
mp 4025 4026 4035
intro 4036
mp 4016 4024 4037
mp 4012 4038 2614
mp 3424 4008 4039
* 824 1
= 4041 5
imp 4042 89
all 4043
imp 4044 89
imp 3239 4045
imp 4045 3239
imp 4047 89
imp 4046 4048
imp 4049 89
all 4050
imp 4051 89
imp 3727 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
* 703 617
* 5 4058
s 4059
+ 4060 1
= 4061 623
imp 4062 89
all 4063
imp 4064 89
+ 628 4059
= 142 4066
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 4065 4071
imp 4072 89
imp 616 4073
imp 672 4074
all 4075
all 4076
imp 4077 691
imp 4078 89
imp 4079 89
imp 595 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 3133
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4093 3397
imp 3397 4093
imp 4095 89
imp 4094 4096
imp 4097 89
all 4098
imp 4099 89
imp 3392 4100
imp 4101 89
spec 4055 59 2614
* 759 703
* 5 4104
s 4105
+ 4106 1
= 4107 623
imp 4108 89
all 4109
imp 4110 89
+ 628 4105
= 142 4112
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 4111 4117
imp 4118 89
imp 616 4119
imp 672 4120
all 4121
all 4122
imp 4123 691
imp 4124 89
imp 4125 89
imp 595 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 3234
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 291
imp 291 4139
imp 4141 89
imp 4140 4142
imp 4143 89
all 4144
imp 4145 89
imp 302 4146
imp 4147 89
= 1 703
refl 617
law 4150
subst 4149 617 2236 2614 4151
imp 1533 259
imp 1120 4153
all 4154
imp 672 980
all 4156
all 4157
imp 4158 691
imp 4159 89
imp 4160 89
imp 595 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 3133
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 2827
imp 2827 4174
imp 4176 89
imp 4175 4177
imp 4178 89
all 4179
imp 4180 89
imp 1927 4181
imp 4182 89
imp 789 3234
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4188 2866
imp 2866 4188
imp 4190 89
imp 4189 4191
imp 4192 89
all 4193
imp 4194 89
imp 2843 4195
imp 4196 89
imp 4169 3234
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
imp 4202 291
imp 291 4202
imp 4204 89
imp 4203 4205
imp 4206 89
all 4207
imp 4208 89
imp 302 4209
imp 4210 89
imp 3094 895
all 4212
= 298 3470
imp 4214 89
all 4215
imp 4216 89
* 617 17
* 4218 1
= 4219 5
imp 4220 89
all 4221
imp 4222 89
imp 4139 4223
imp 4223 4139
imp 4225 89
imp 4224 4226
imp 4227 89
all 4228
imp 4229 89
imp 4217 4230
imp 4231 89
imp 4213 4232
imp 4211 4233
imp 4197 4234
imp 1262 4235
imp 741 4236
imp 854 3291
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4242 338
imp 338 4242
imp 4244 89
imp 4243 4245
imp 4246 89
all 4247
imp 4248 89
imp 443 4249
imp 4250 89
imp 789 3291
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4256 291
imp 291 4256
imp 4258 89
imp 4257 4259
imp 4260 89
all 4261
imp 4262 89
imp 302 4263
imp 4264 89
imp 932 3291
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 943
imp 943 4270
imp 4272 89
imp 4271 4273
imp 4274 89
all 4275
imp 4276 89
imp 901 4277
imp 4278 89
imp 897 4279
imp 4265 4280
imp 4251 4281
imp 1262 4282
imp 741 4283
all 4284
imp 672 3202
all 4286
all 4287
imp 4288 691
imp 4289 89
imp 4290 89
imp 595 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
v n16
s 4300
* 4301 5
+ 17 4302
* 4301 1
+ 51 4304
= 4303 4305
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 4299 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 338
imp 338 4318
imp 4320 89
imp 4319 4321
imp 4322 89
all 4323
imp 4324 89
imp 443 4325
imp 4326 89
imp 789 4313
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 291
imp 291 4332
imp 4334 89
imp 4333 4335
imp 4336 89
all 4337
imp 4338 89
imp 302 4339
imp 4340 89
* 2844 759
* 5 4342
s 4343
+ 4344 1
= 4345 623
imp 4346 89
all 4347
imp 4348 89
+ 628 4343
= 142 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 4349 4355
imp 4356 89
imp 616 4357
imp 672 4358
all 4359
all 4360
imp 4361 691
imp 4362 89
imp 4363 89
imp 595 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 4313
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 943
imp 943 4377
imp 4379 89
imp 4378 4380
imp 4381 89
all 4382
imp 4383 89
imp 901 4384
imp 4385 89
imp 897 4386
imp 4341 4387
imp 4327 4388
imp 1262 4389
imp 741 4390
all 4391
all 4392
v n17
s 4394
* 4395 5
+ 17 4396
* 4395 1
+ 51 4398
= 4397 4399
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
imp 854 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 338
imp 338 4412
imp 4414 89
imp 4413 4415
imp 4416 89
all 4417
imp 4418 89
imp 443 4419
imp 4420 89
imp 789 4407
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 4426 291
imp 291 4426
imp 4428 89
imp 4427 4429
imp 4430 89
all 4431
imp 4432 89
imp 302 4433
imp 4434 89
imp 932 4407
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 943
imp 943 4440
imp 4442 89
imp 4441 4443
imp 4444 89
all 4445
imp 4446 89
imp 901 4447
imp 4448 89
imp 897 4449
imp 4435 4450
imp 4421 4451
imp 1262 4452
imp 741 4453
all 4454
all 4455
all 4456
spec 1977 2775 2614
spec 4457 5 4458
spec 4393 1 4459
spec 4285 142 4460
spec 4237 127 4461
mp 741 4462 2614
mp 1262 4463 2614
mp 4183 4464 2614
mp 3418 4465 2614
imp 1120 259
imp 1533 4467
all 4468
imp 1120 895
all 4470
imp 258 4467
all 4472
imp 4471 4473
spec 1983 127 2614
spec 4474 142 4475
= 3923 3613
imp 4477 89
all 4478
imp 4479 89
+ 3618 617
= 17 4481
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 4480 4486
imp 4487 89
imp 4488 89
imp 3612 4489
imp 4490 89
imp 4491 89
imp 595 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 3718 4471
imp 672 3743
all 4502
all 4503
imp 4504 691
imp 4505 89
imp 4506 89
imp 595 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4515 4213
all 4516
imp 3179 259
imp 1533 4518
all 4519
imp 3179 895
all 4521
imp 702 4522
all 4523
all 4524
imp 4471 4525
spec 2430 127 2614
spec 4526 596 4527
imp 3179 4153
all 4529
imp 3119 895
all 4531
imp 3119 259
imp 258 4533
all 4534
imp 4532 4535
spec 1983 596 2614
spec 4536 127 4537
= 857 553
imp 4539 89
all 4540
imp 4541 89
imp 260 4149
imp 3119 4543
= 250 703
imp 4545 89
all 4546
imp 4547 89
all 4544
imp 4549 89
imp 4548 4550
mp 4549 2614 2614
intro 4552
intro 4553
mp 4551 2614 4554
intro 4555
dne 4556
spec 4544 1 4557
mp 3179 4558 2614
mp 260 4559 2614
subst 1120 1 617 4560 2614
mp 4542 2614 4561
intro 4562
dne 4563
intro 4564
intro 4565
gen 4566
mp 4530 4538 4567
mp 4520 4528 4568
spec 4517 553 4569
spec 4501 142 4570
mp 4500 4571 2614
mp 4469 4476 4572
mp 4155 4466 4573
subst 4148 2236 617 4152 4574
mp 4102 4103 4575
intro 4576
mp 4057 2614 4577
intro 4578
gen 4579
mp 3420 4040 4580
intro 4581
dne 4582
mp 3409 2614 4583
intro 4584
gen 4585
mp 3018 3388 4586
intro 4587
dne 4588
mp 3007 2614 4589
intro 4590
gen 4591
mp 2881 2968 4592
intro 4593
dne 4594
intro 4595
mp 2754 2614 2614
intro 4597
intro 4598
mp 2756 2614 4599
intro 4600
dne 4601
mp 2754 4596 4602
intro 4603
mp 2753 2614 2614
intro 4605
intro 4606
mp 2756 2614 4607
intro 4608
dne 4609
mp 2753 4604 4610
intro 4611
mp 2757 2614 2614
intro 4613
intro 4614
mp 2759 2614 4615
intro 4616
dne 4617
mp 2757 4612 4618
intro 4619
mp 1010 2614 2614
intro 4621
intro 4622
mp 2759 2614 4623
intro 4624
dne 4625
mp 1010 4620 4626
intro 4627
mp 2760 4628 2614
mp 2878 2614 4629
intro 4630
gen 4631
mp 2762 2614 4632
intro 4633
dne 4634
mp 2839 2614 4635
intro 4636
gen 4637
mp 2765 2614 4638
intro 4639
dne 4640
mp 2804 2614 4641
intro 4642
gen 4643
mp 2768 2774 4644
intro 4645
dne 4646
intro 4647
mp 258 2614 2614
intro 4649
intro 4650
mp 542 2614 4651
intro 4652
dne 4653
mp 258 4648 4654
intro 4655
mp 267 2614 2614
intro 4657
intro 4658
mp 542 2614 4659
intro 4660
dne 4661
mp 267 4656 4662
intro 4663
mp 543 4664 2614
mp 2752 2614 4665
intro 4666
gen 4667
mp 545 2736 4668
intro 4669
dne 4670
mp 2675 2614 4671
intro 4672
imp 2506 2557
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 291
imp 291 4678
imp 4680 89
imp 4679 4681
imp 4682 89
all 4683
imp 4684 89
imp 302 4685
imp 4686 89
spec 2673 51 2614
imp 2506 2658
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 291
imp 291 4693
imp 4695 89
imp 4694 4696
imp 4697 89
all 4698
imp 4699 89
imp 302 4700
imp 4701 89
refl 1
law 4703
subst 261 1 51 2614 4704
spec 2530 17 2614
subst 4702 51 1 4705 4706
mp 4687 4688 4707
intro 4708
mp 2675 2614 4709
intro 4710
mp 260 4673 4711
intro 4712
dne 4713
intro 4714
intro 4715
intro 4716
imp 2792 338
imp 338 2792
imp 4719 89
imp 4718 4720
imp 4721 89
all 4722
imp 4723 89
imp 443 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 1533 4729
imp 302 4730
imp 2204 4731
spec 4732 1 2614
imp 136 201
imp 1781 4734
spec 2722 5 2723
spec 4735 17 4736
mp 317 4737 2614
= 480 6
imp 4739 89
all 4740
imp 4741 89
imp 4742 136
spec 247 5 2614
spec 4743 17 4744
mp 1287 4745 2614
mp 1540 4738 4746
mp 1580 4733 4747
intro 4748
gen 4749
mp 2692 4717 4750
intro 4751
gen 4752
intro 4753
gen 4754
mp 2701 2734 4755
mp 2680 2698 4756
intro 4757
intro 4758
intro 4759
gen 4760
mp 2581 2645 4761
intro 4762
spec 1454 0 2614
mp 2492 2614 4764
spec 97 1 2614
intro 4766
mp 2522 2614 4767
+ 51 2451
+ 51 1288
= 4769 4770
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 2477 4778
imp 4779 89
spec 2519 51 2614
spec 2477 1 2614
mp 2477 2614 4782
+ 17 1272
= 2507 4784
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
spec 2487 6 2614
spec 4791 51 4792
mp 4777 4783 4793
intro 4794
mp 4780 4781 4795
intro 4796
intro 4797
mp 2523 4768 4798
intro 4799
gen 4800
mp 2527 4765 4801
intro 4802
gen 4803
mp 2531 4763 4804
intro 4805
* 17 0
+ 5 4807
+ 5 70
= 4808 4809
imp 4810 89
all 4811
imp 4812 89
spec 2484 0 2614
* 5 0
+ 1 4815
= 4816 4816
spec 4811 0 2614
refl 4816
law 4819
mp 4817 4818 4820
intro 4821
mp 4813 4814 4822
intro 4823
gen 4824
gen 4825
mp 2488 4806 4826
intro 4827
imp 3026 2447
all 4829
all 4830
= 250 3031
imp 4832 89
all 4833
imp 4834 89
+ 3036 51
= 17 4836
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 4835 4841
imp 4842 89
imp 4843 89
imp 4831 4844
imp 4845 89
imp 4846 89
imp 595 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 2477 4855
all 4856
imp 1366 2447
all 4858
all 4859
imp 4860 1438
imp 4861 89
imp 4862 89
imp 595 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
ind 2477
spec 1449 51 2614
mp 4871 4872 4873
imp 601 2447
all 4875
all 4876
imp 4877 657
imp 4878 89
imp 4879 89
imp 595 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
spec 56 51 2614
* 127 51
s 4890
+ 4891 1
= 4892 643
imp 4893 89
all 4894
imp 4895 89
+ 648 4890
= 17 4897
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 4896 4902
imp 4903 89
imp 4904 89
imp 4877 4905
imp 4906 89
imp 4907 89
imp 595 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 2506 4916
all 4917
spec 1828 51 2614
spec 4918 1 4919
spec 4917 51 4920
mp 2477 4921 2614
subst 4888 350 51 4889 4922
intro 4923
gen 4924
mp 4857 4874 4925
mp 2478 4828 4926
intro 4927
imp 668 2425
all 4929
imp 2427 4930
all 4931
imp 1409 2418
all 4933
ind 2427
spec 1993 1 2614
imp 1366 637
all 4937
all 4938
imp 4939 2902
imp 4940 89
imp 4941 89
imp 595 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 2889 1398
imp 4951 89
imp 4952 89
imp 595 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 259
spec 1411 17 2614
spec 4962 5 4963
mp 4950 4964 2614
subst 291 5 51 4965 2614
mp 1992 4936 4966
intro 4967
intro 4968
gen 4969
intro 4970
gen 4971
mp 4934 4935 4972
= 184 2646
imp 4974 89
all 4975
imp 4976 89
imp 4977 980
all 4978
all 4979
s 554
* 4981 5
s 4982
= 480 4983
imp 4984 89
all 4985
imp 4986 89
* 1 4983
+ 4988 127
= 17 4989
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
imp 4987 4994
imp 4995 89
imp 4996 89
imp 4980 4997
imp 4998 89
imp 4999 89
imp 595 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
= 480 1172
imp 5009 89
all 5010
imp 5011 89
+ 1177 127
= 17 5013
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
imp 5012 5018
imp 5019 89
imp 5020 89
imp 1170 5021
imp 5022 89
imp 5023 89
imp 595 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
= 5 4030
imp 5033 89
imp 5032 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5008 5039
imp 601 775
all 5041
all 5042
imp 5043 657
imp 5044 89
imp 5045 89
imp 595 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 964 840
all 5055
all 5056
imp 5057 1081
imp 5058 89
imp 5059 89
imp 595 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
* 1 553
= 5 5069
imp 5070 89
imp 5068 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
imp 5054 5076
all 5077
spec 1845 17 2614
spec 5078 5 5079
spec 5040 1 5080
mp 668 5081 2614
imp 1120 1979
all 5083
imp 3094 1979
spec 5085 1 2614
mp 1120 5086 2614
imp 2366 258
imp 258 2366
imp 5089 89
imp 5088 5090
imp 3094 259
imp 258 5092
all 5093
* 127 596
= 59 5095
imp 5096 89
all 5097
imp 5098 89
imp 5099 510
imp 510 5099
imp 5101 89
imp 5100 5102
imp 5103 89
imp 5094 5104
= 59 161
imp 5106 89
all 5107
imp 5108 89
imp 5109 573
imp 573 5109
imp 5111 89
imp 5110 5112
imp 5113 89
imp 1981 5114
all 5115
spec 2415 5 2614
spec 5116 142 5117
spec 5105 1 5118
imp 3094 4467
all 5120
= 70 617
imp 5122 89
all 5123
imp 5124 89
imp 4522 897
imp 5125 5126
spec 2422 1 2614
spec 2421 553 5128
spec 5127 142 5129
mp 1120 5130 2614
mp 5121 5131 2614
mp 4473 5119 5132
mp 5088 2614 2614
intro 5134
intro 5135
mp 5091 5133 5136
intro 5137
dne 5138
* 5 142
subst 291 17 5140 2614 2614
mp 2366 5139 5141
mp 258 5087 5142
intro 5143
intro 5144
gen 5145
intro 5146
imp 5032 4213
spec 5148 1 2614
mp 1092 5149 2614
mp 4471 5147 5150
intro 5151
mp 1836 2614 2614
intro 5153
intro 5154
mp 1838 2614 5155
intro 5156
dne 5157
mp 1836 5152 5158
intro 5159
mp 1092 2614 2614
intro 5161
intro 5162
mp 1838 2614 5163
intro 5164
dne 5165
mp 1092 5160 5166
intro 5167
mp 1839 5168 2614
mp 5084 2614 5169
intro 5170
gen 5171
mp 1841 5082 5172
intro 5173
dne 5174
intro 5175
gen 5176
intro 5177
gen 5178
mp 4932 4973 5179
intro 5180
gen 5181
gen 5182
mp 2431 4928 5183
intro 5184
imp 573 1979
spec 5186 1 2614
= 70 553
imp 5188 89
all 5189
imp 5190 89
imp 1227 291
imp 5191 5192
spec 342 1 2614
spec 341 127 5194
spec 5193 17 5195
mp 573 5196 2614
mp 2167 5197 2614
mp 510 5187 5198
mp 258 5199 2614
intro 5200
intro 5201
gen 5202
intro 5203
intro 5204
gen 5205
gen 5206
gen 5207
mp 2423 5185 5208
intro 5209
* 17 51
spec 53 17 2614
= 59 163
imp 5213 89
all 5214
imp 5215 89
imp 510 1992
imp 258 5217
all 5218
imp 5219 89
imp 2391 5220
imp 5221 89
imp 5222 89
imp 97 5223
imp 5224 89
= 55 127
imp 5226 89
all 5227
imp 5228 89
imp 573 1992
imp 510 5230
all 5231
imp 5232 89
imp 5229 5233
imp 5234 89
imp 5235 89
imp 2391 5236
imp 5237 89
= 59 2236
imp 5239 89
all 5240
imp 5241 89
* 142 51
= 59 5243
imp 5244 89
all 5245
imp 5246 89
imp 5242 5247
imp 5109 5248
imp 5238 5249
= 55 142
imp 5251 89
all 5252
imp 5253 89
imp 1533 1992
imp 573 5255
all 5256
imp 5257 89
imp 5254 5258
imp 5259 89
imp 5260 89
imp 5229 5261
imp 5262 89
= 59 5211
imp 5264 89
all 5265
imp 5266 89
imp 2371 5267
imp 2376 5268
imp 5263 5269
all 5270
imp 1120 573
imp 1533 5272
all 5273
imp 5274 89
imp 2348 5275
imp 5276 89
imp 5277 89
imp 2352 5278
imp 5279 89
imp 2366 2376
imp 2371 5281
imp 5280 5282
all 5283
all 5284
spec 2383 1 2614
spec 2382 5 5286
spec 5285 51 5287
spec 5271 17 5288
spec 5250 1 5289
spec 2402 1 2614
spec 2401 5 5291
mp 1981 5292 2614
mp 5225 5290 5293
* 1 17
= 5295 70
spec 5214 17 2614
= 1 163
= 330 1835
spec 66 17 2614
spec 5299 1 5300
refl 70
law 5302
subst 5298 70 5295 5301 5303
mp 5296 5297 5304
intro 5305
mp 5216 5294 5306
mp 2407 5307 2614
subst 291 5211 17 5212 5308
intro 5309
mp 2408 2614 5310
= 70 142
imp 5312 89
all 5313
imp 5314 89
= 70 2140
imp 5316 89
all 5317
imp 5318 89
imp 5315 5319
spec 1466 1 2614
spec 1465 17 5321
spec 5320 5 5322
mp 510 5323 2614
intro 5324
mp 2409 5311 5325
intro 5326
intro 5327
gen 5328
gen 5329
gen 5330
mp 2416 5210 5331
intro 5332
spec 97 5 2614
mp 2391 2614 5334
mp 97 2614 4766
spec 2386 1 2614
spec 2385 51 5337
mp 510 5187 2614
mp 258 5339 2614
mp 259 5338 5340
intro 5341
intro 5342
gen 5343
mp 2394 5336 5344
intro 5345
mp 2397 5335 5346
intro 5347
intro 5348
gen 5349
gen 5350
mp 2403 5333 5351
intro 5352
spec 92 5 2614
subst 338 5 1 2614 5354
intro 5355
gen 5356
gen 5357
mp 2387 5353 5358
intro 5359
= 59 1799
imp 5361 89
all 5362
imp 5363 89
* 142 617
= 59 5365
imp 5366 89
all 5367
imp 5368 89
* 142 596
= 59 5370
imp 5371 89
all 5372
imp 5373 89
imp 5374 258
imp 5369 5375
all 5376
imp 5377 89
imp 5364 5378
imp 5379 89
imp 5380 89
imp 5099 5381
imp 5382 89
imp 5383 89
all 5384
* 553 703
= 59 5386
imp 5387 89
all 5388
imp 5389 89
imp 5390 2061
all 5391
imp 5392 89
imp 258 5393
imp 5394 89
imp 5395 89
imp 5369 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
* 5 127
spec 2329 5140 2614
spec 5401 5402 5403
= 70 4027
imp 5405 89
all 5406
imp 5407 89
= 330 1799
imp 5409 89
all 5410
imp 5411 89
= 330 5095
imp 5413 89
all 5414
imp 5415 89
mp 5380 2614 2614
intro 5417
intro 5418
mp 5382 2614 5419
intro 5420
dne 5421
mp 5377 2614 2614
intro 5423
intro 5424
mp 5379 5422 5425
intro 5426
dne 5427
spec 5376 17 5428
= 2362 2362
spec 5414 553 2614
refl 2362
law 5432
mp 5430 5431 5433
intro 5434
mp 5416 5429 5435
= 2367 2367
spec 5410 142 2614
refl 2367
law 5439
mp 5437 5438 5440
intro 5441
mp 5412 5436 5442
* 142 553
= 330 5444
imp 5445 89
all 5446
imp 5447 89
= 70 5444
imp 5449 89
all 5450
imp 5451 89
imp 338 2740
imp 2167 5453
spec 3375 5 3376
spec 5454 4027 5455
= 330 5370
imp 5457 89
all 5458
imp 5459 89
= 330 5365
imp 5461 89
all 5462
imp 5463 89
* 553 617
= 59 5465
imp 5466 89
all 5467
imp 5468 89
imp 5469 510
imp 5390 5470
= 70 5370
imp 5472 89
all 5473
imp 5474 89
all 5471
imp 5476 89
imp 5475 5477
= 70 5365
imp 5479 89
all 5480
imp 5481 89
imp 5478 89
imp 5483 89
imp 5482 5484
mp 5483 2614 2614
intro 5486
intro 5487
mp 5485 2614 5488
intro 5489
dne 5490
mp 5476 2614 2614
intro 5492
intro 5493
mp 5478 5491 5494
intro 5495
dne 5496
spec 5471 17 5497
mp 5464 5498 2614
mp 5460 5499 2614
mp 334 5456 5500
* 553 596
= 59 5502
imp 5503 89
all 5504
imp 5505 89
* 553 17
* 5507 1
= 5508 742
imp 5509 89
all 5510
imp 5511 89
imp 291 5512
* 596 17
* 5514 1
= 5515 3470
imp 5516 89
all 5517
imp 5518 89
imp 291 5519
all 5520
spec 2337 127 2614
spec 5521 1 5522
spec 5513 142 5523
imp 3094 1120
imp 3179 5525
= 744 596
imp 5527 89
all 5528
imp 5529 89
all 5526
imp 5531 89
imp 5530 5532
= 744 617
imp 5534 89
all 5535
imp 5536 89
imp 5533 89
imp 5538 89
imp 5537 5539
mp 5538 2614 2614
intro 5541
intro 5542
mp 5540 2614 5543
intro 5544
dne 5545
mp 5531 2614 2614
intro 5547
intro 5548
mp 5533 5546 5549
intro 5550
dne 5551
spec 5526 1 5552
* 2140 1
= 5554 5365
imp 5555 89
all 5556
imp 5557 89
imp 2289 89
imp 3868 89
imp 5512 291
imp 5560 5561
= 553 0
imp 5563 89
imp 5519 291
imp 5564 5565
all 5566
spec 2343 127 2614
spec 5567 1 5568
spec 5562 596 5569
mp 5559 5570 2614
= 1 2140
refl 330
law 5573
subst 5572 330 5 2614 5574
mp 5482 2614 2614
intro 5576
intro 5577
mp 5485 2614 5578
intro 5579
dne 5580
subst 5390 5 330 5575 5581
mp 5558 5571 5582
mp 3094 5553 5583
= 5554 5370
imp 5585 89
all 5586
imp 5587 89
spec 5562 553 5569
mp 5559 5589 2614
mp 5475 2614 2614
intro 5591
intro 5592
mp 5478 5491 5593
intro 5594
dne 5595
subst 5469 5 330 5575 5596
mp 5588 5590 5597
mp 1120 5584 5598
mp 1533 5524 5599
subst 5506 330 5 2614 5600
mp 5452 5501 5601
mp 5448 2614 5602
intro 5603
gen 5604
mp 337 5443 5605
intro 5606
dne 5607
mp 5408 2614 5608
intro 5609
gen 5610
mp 5385 5404 5611
intro 5612
dne 5613
mp 2376 2614 5614
intro 5615
* 5 17
= 1 2372
= 1835 0
refl 5
law 5620
subst 515 5 0 2614 5621
spec 49 17 2614
subst 5619 0 5 5622 5623
refl 5617
law 5625
subst 5618 5617 0 5624 5626
spec 102 1 2614
subst 291 0 5617 5627 5628
mp 2376 2614 5629
intro 5630
mp 293 5616 5631
intro 5632
dne 5633
intro 5634
intro 5635
intro 5636
gen 5637
gen 5638
gen 5639
gen 5640
gen 5641
mp 2384 5360 5642
intro 5643
spec 332 1 2614
= 142 208
imp 5646 89
all 5647
spec 213 127 2614
mp 5559 5649 2614
= 163 17
* 163 208
= 5652 235
* 161 208
* 127 208
= 5654 5655
= 161 127
imp 5656 5657
* 1861 208
= 5659 236
= 1861 5
imp 5660 5661
all 5662
spec 244 163 2614
spec 5663 17 5664
spec 5658 1 5665
* 161 1
= 5667 330
* 161 553
= 5669 1
* 2236 5
* 3443 17
= 5672 1
= 744 5069
spec 66 142 2614
spec 5674 17 5675
subst 5673 161 2367 5676 2614
* 5 4027
= 1 5672
* 4027 5
* 5444 17
= 5681 1
* 127 5140
* 142 2362
= 5684 1
* 5402 142
* 2367 1
* 17 2142
= 5687 5688
* 163 1
* 127 59
= 5690 5691
all 5692
spec 86 5 2614
spec 5693 127 5694
spec 5689 142 5695
* 163 142
= 5669 5069
spec 4031 5 4032
refl 5697
law 5700
subst 5698 163 5402 5699 5701
= 1 5669
* 142 70
= 5667 5704
* 742 1
* 553 59
= 5706 5707
all 5708
spec 86 127 2614
spec 5709 5 5710
spec 5705 142 5711
subst 5703 5697 5683 5712 5701
subst 5685 5697 5686 5702 5713
subst 5685 5686 5678 5696 5714
* 127 2140
* 142 5507
= 5717 2142
spec 5674 5 5675
refl 5716
law 5720
subst 5718 2140 5140 5719 5721
* 5444 1
* 142 744
= 5723 5724
spec 5709 142 5710
spec 5725 5 5726
subst 5682 5716 5683 5722 5727
subst 5682 5683 5678 5715 5728
= 5672 5295
spec 5674 127 5675
refl 5671
law 5732
subst 5730 2236 4027 5731 5733
subst 5673 5680 5678 5729 5734
subst 5679 5671 5678 5735 5733
subst 5670 5686 5678 5696 5702
subst 5670 5678 5671 5736 5737
subst 5670 5671 2367 5677 5738
subst 5668 142 208 2614 5739
mp 5653 5666 5740
mp 5651 2614 5741
intro 5742
gen 5743
mp 5648 5650 5744
intro 5745
dne 5746
mp 288 5645 5747
intro 5748
mp 334 2614 5749
intro 5750
gen 5751
mp 2333 2614 5752
intro 5753
dne 5754
intro 5755
intro 5756
gen 5757
gen 5758
gen 5759
mp 2344 5644 5760
intro 5761
* 2236 1
= 5763 161
imp 5764 89
all 5765
imp 5766 89
spec 5765 1 2614
= 5671 1
* 127 70
* 142 163
= 5771 2142
refl 5770
law 5773
subst 5772 70 5 2614 5774
* 1 2372
= 1 5771
= 5771 1
* 127 5295
* 142 5402
= 5780 1
* 1 938
* 5 2236
= 5783 59
refl 5782
law 5785
subst 5784 938 2372 4033 5786
* 1835 17
* 5140 1
* 5 2142
= 5789 5790
spec 86 1 2614
spec 85 127 5792
spec 5791 17 5793
* 330 17
* 2140 127
= 5796 1835
spec 4031 1 4032
refl 5795
law 5799
subst 5797 330 1835 5798 5800
= 1 5796
* 142 59
= 5554 5803
spec 5709 1 5710
spec 5804 17 5805
subst 5802 5795 5779 5806 5800
subst 5781 5795 5788 5801 5807
subst 5781 5788 5782 5794 5808
subst 5781 5782 5776 5787 5809
subst 5772 70 5295 5301 5774
subst 5778 5779 5776 5810 5811
subst 5777 5770 5776 5812 5774
* 2372 1
= 5680 1
* 17 1835
= 5683 1
* 5295 127
* 5402 1
* 5 330
= 5819 5820
spec 85 17 5792
spec 5821 127 5822
* 70 127
= 5697 4030
refl 5824
law 5826
subst 5825 70 5295 5301 5827
= 1 5697
all 5804
spec 86 17 2614
spec 5830 1 5831
spec 5692 127 5832
subst 5829 5824 5816 5833 5827
subst 5817 5824 5818 5828 5834
subst 5817 5818 5776 5823 5835
* 17 330
= 5716 330
refl 5837
law 5839
subst 5838 330 1835 5798 5840
* 4027 1
* 127 2142
= 5842 5843
spec 5830 127 5831
spec 5844 1 5845
subst 5815 5837 5816 5841 5846
subst 5815 5816 5776 5836 5847
= 5671 64
refl 939
law 5850
subst 5849 938 2372 4033 5851
subst 5769 5814 5776 5848 5852
subst 5769 5776 5770 5813 5853
subst 5769 5770 163 5775 5854
mp 2331 5768 5855
intro 5856
mp 5767 2614 5857
intro 5858
gen 5859
mp 290 2614 5860
intro 5861
dne 5862
intro 5863
gen 5864
gen 5865
gen 5866
mp 2338 5762 5867
intro 5868
= 25 17
imp 5870 89
all 5871
imp 5872 89
imp 1533 2061
all 5874
imp 5875 89
imp 258 5876
imp 5877 89
imp 5878 89
imp 573 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 3453 5884
= 25 142
imp 5886 89
all 5887
imp 5888 89
imp 5889 2324
all 5890
spec 2327 5 2614
spec 5891 5 5892
spec 5885 1 5893
spec 107 5 2614
mp 5873 5894 5895
gen 5896
gen 5897
mp 2330 5869 5898
intro 5899
= 25 394
imp 5901 89
all 5902
imp 5903 89
imp 5904 2324
all 5905
all 5906
imp 2327 5907
all 5908
= 25 0
imp 5910 89
all 5911
imp 5912 89
imp 5913 2324
all 5914
all 5915
ind 2327
imp 510 2000
all 5918
imp 5919 89
imp 92 5920
imp 5921 89
imp 5922 89
imp 258 5923
imp 5924 89
spec 2322 1 2614
= 70 17
imp 5927 89
all 5928
imp 5929 89
imp 510 510
imp 258 5931
all 5932
imp 5933 89
imp 5930 5934
imp 5935 89
imp 5936 89
imp 291 5937
imp 5938 89
spec 1998 5 2614
mp 5913 5940 2614
subst 515 5 0 5941 5621
spec 2008 1 2614
subst 5939 0 5 5942 5943
mp 5925 5926 5944
intro 5945
intro 5946
gen 5947
gen 5948
mp 5916 5917 5949
imp 2024 261
= 2026 17
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
imp 1580 5956
imp 5957 89
imp 1635 5958
imp 5959 89
imp 5951 5960
imp 5961 89
imp 5962 89
all 5963
spec 2059 1 2614
spec 2058 5 5965
imp 2315 89
all 5967
imp 5968 89
imp 2193 89
all 5970
= 25 553
imp 5972 89
all 5973
imp 5974 89
imp 5975 2324
= 25 596
imp 5977 89
all 5978
imp 5979 89
imp 5980 2324
all 5981
spec 5982 1 2614
spec 5976 17 5983
= 7 434
imp 5985 89
all 5986
imp 5987 89
spec 247 1 2614
spec 246 127 5989
= 128 434
imp 5991 89
all 5992
imp 5993 89
imp 1697 201
imp 2295 5995
spec 2722 17 2723
spec 5996 394 5997
mp 5959 2614 2614
intro 5999
intro 6000
mp 5961 2614 6001
intro 6002
dne 6003
mp 2024 2614 3998
intro 6005
mp 3971 3978 6006
mp 1635 6004 6007
mp 1580 2614 2614
intro 6009
intro 6010
mp 5957 6008 6011
intro 6012
dne 6013
mp 1580 5998 6014
mp 5994 6015 2614
mp 5988 5990 6016
mp 1096 5984 6017
imp 1120 2177
all 6019
imp 6020 89
imp 573 6021
imp 6022 89
imp 6023 89
imp 1533 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
spec 6027 1 2614
= 17 127
imp 3868 6031
+ 744 127
= 6033 142
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 2235 6038
imp 6039 89
imp 1927 6040
imp 6041 89
imp 6032 6042
imp 6043 89
imp 1120 258
imp 573 6045
all 6046
imp 6047 89
imp 1533 6048
imp 6049 89
imp 6050 89
imp 510 6051
imp 6052 89
imp 6053 6026
imp 6044 6054
= 5 142
imp 5563 6056
+ 2823 17
= 6058 553
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
imp 672 6063
imp 6064 89
imp 2843 6065
imp 6066 89
imp 6057 6067
imp 6068 89
imp 3094 258
imp 510 6070
all 6071
imp 6072 89
imp 1120 6073
imp 6074 89
imp 6075 89
imp 258 6076
imp 6077 89
imp 3094 6045
all 6079
imp 6080 89
imp 1533 6081
imp 6082 89
imp 6083 89
imp 1120 6084
imp 6085 89
imp 6078 6086
imp 6069 6087
all 6088
imp 3979 2290
+ 792 17
= 6091 127
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
imp 964 6096
imp 6097 89
imp 2972 6098
imp 6099 89
imp 6090 6100
imp 6101 89
imp 3179 258
imp 510 6103
all 6104
imp 6105 89
imp 3094 6106
imp 6107 89
imp 6108 89
imp 258 6109
imp 6110 89
imp 3179 2070
all 6112
imp 6113 89
imp 510 6114
imp 6115 89
imp 6116 89
imp 3094 6117
imp 6118 89
imp 6111 6119
imp 6102 6120
all 6121
all 6122
spec 2320 127 2614
spec 6123 17 6124
spec 6089 5 6125
spec 6055 1 6126
mp 2307 6127 2614
mp 2193 6128 2614
mp 2315 6030 6129
intro 6130
mp 6029 2614 6131
intro 6132
gen 6133
mp 5971 6018 6134
intro 6135
dne 6136
mp 5969 2614 6137
intro 6138
gen 6139
mp 5964 5966 6140
intro 6141
dne 6142
mp 2324 2614 6143
intro 6144
subst 5939 0 5 5622 5943
mp 5925 5926 6146
intro 6147
mp 2324 2614 6148
intro 6149
mp 293 6145 6150
intro 6151
dne 6152
intro 6153
gen 6154
gen 6155
intro 6156
gen 6157
mp 5909 5950 6158
mp 2328 5900 6159
intro 6160
imp 1533 6045
all 6162
imp 6163 89
imp 1533 6164
imp 6165 89
imp 6166 89
imp 573 6167
imp 6168 89
imp 6169 6026
imp 1120 2061
all 6171
imp 6172 89
imp 258 6173
imp 6174 89
imp 6175 89
imp 1533 6176
imp 6177 89
imp 510 6045
all 6179
imp 6180 89
imp 1533 6181
imp 6182 89
imp 6183 89
imp 258 6184
imp 6185 89
imp 6178 6186
all 6187
spec 2081 17 2614
spec 6188 127 6189
spec 6170 1 6190
+ 142 744
= 2118 6192
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
+ 142 3470
+ 553 2823
= 6200 6201
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6053 6169
imp 6208 6209
+ 553 790
+ 127 792
= 6211 6212
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 1533 6070
all 6220
imp 6221 89
imp 1120 6222
imp 6223 89
imp 6224 89
imp 573 6225
imp 6226 89
imp 6227 6078
imp 6219 6228
all 6229
+ 142 855
+ 127 857
= 6231 6232
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 573 6103
all 6240
imp 6241 89
imp 3094 6242
imp 6243 89
imp 6244 89
imp 510 6245
imp 6246 89
imp 6247 6111
imp 6239 6248
all 6249
all 6250
spec 2198 127 2614
spec 6251 5 6252
spec 6230 17 6253
spec 6210 1 6254
imp 3868 574
+ 744 5
= 6257 142
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
imp 2245 6262
imp 6263 89
imp 1927 6264
imp 6265 89
imp 6256 6266
imp 6267 89
+ 17 3470
= 6269 6201
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6268 6276
= 1 142
imp 292 6278
= 2044 553
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
imp 317 6284
imp 6285 89
imp 443 6286
imp 6287 89
imp 6279 6288
imp 6289 89
+ 596 330
= 2097 6291
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 6290 6298
all 6299
spec 2287 17 2614
spec 6300 127 6301
spec 6277 5 6302
mp 2307 6303 2614
mp 6199 6255 6304
mp 2193 6305 2614
mp 2185 6191 6306
intro 6307
intro 6308
gen 6309
gen 6310
gen 6311
gen 6312
mp 2321 6161 6313
intro 6314
imp 2024 206
+ 163 1
= 6317 142
imp 6318 89
imp 2204 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 1635 6324
imp 6325 89
imp 6316 6326
imp 6327 89
imp 6328 89
all 6329
= 2010 553
imp 6331 89
imp 1580 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 443 6337
imp 6338 89
imp 2222 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
spec 2230 17 2614
spec 6344 5 6345
+ 553 2142
= 2141 6347
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
spec 6352 1 2614
+ 127 4807
= 4809 6356
spec 2279 0 2614
= 2097 1
+ 163 17
= 6360 1
* 127 0
+ 142 6362
= 1 6363
= 6363 1
+ 127 0
add0 127
law 6367
= 6363 143
mul0 17
law 6370
refl 6356
law 6372
subst 6369 4807 0 6371 6373
subst 6365 6366 127 6368 6374
subst 6364 6356 127 6375 6373
= 5 127
imp 2024 6377
+ 330 17
= 6379 142
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
imp 1781 6384
imp 6385 89
imp 1635 6386
imp 6387 89
imp 6378 6388
imp 6389 89
imp 2289 292
= 162 553
imp 6392 89
imp 2245 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 1529 6398
imp 6399 89
imp 6391 6400
imp 6401 89
imp 2289 6278
+ 2142 5
= 6404 553
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
imp 2204 6409
imp 6410 89
imp 1529 6411
imp 6412 89
imp 6403 6413
imp 6414 89
imp 6415 6318
imp 6402 6416
imp 3868 292
= 7 596
imp 6419 89
all 6420
imp 6421 89
+ 5507 1
= 6423 596
imp 6424 89
imp 6422 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 1927 6430
imp 6431 89
imp 6418 6432
imp 6433 89
imp 3868 1121
= 6257 596
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
imp 2245 6440
imp 6441 89
imp 1927 6442
imp 6443 89
imp 6435 6444
imp 6445 89
imp 6446 2247
imp 6434 6447
all 6448
= 2205 617
imp 6450 89
imp 2204 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 1635 6456
imp 6457 89
imp 2200 6458
imp 6459 89
imp 2024 3095
= 2026 617
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
imp 1580 6466
imp 6467 89
imp 1635 6468
imp 6469 89
imp 6461 6470
imp 6471 89
= 2010 596
imp 6472 6473
imp 6460 6474
all 6475
all 6476
spec 2275 127 2614
spec 6477 17 6478
spec 6449 1 6479
spec 6417 5 6480
mp 6328 6481 2614
mp 6390 6482 2614
subst 6361 127 6356 6376 6483
+ 5295 5
= 1 6360
= 6360 42
refl 2044
law 6488
subst 6487 70 5295 5301 6489
subst 6486 2044 6485 6490 6489
+ 5 5295
= 25 42
spec 15 5 2614
spec 6493 5295 6494
= 2097 25
refl 4809
law 6497
subst 6496 70 5295 5301 6498
subst 6359 6492 6485 6495 6499
subst 6359 6485 2044 6491 6500
subst 6359 2044 6356 6484 6501
mp 6357 6358 6502
intro 6503
mp 2281 6355 6504
intro 6505
mp 6354 2614 6506
intro 6507
gen 6508
mp 6330 6346 6509
intro 6510
dne 6511
intro 6512
gen 6513
gen 6514
gen 6515
mp 2288 6315 6516
intro 6517
imp 2289 2024
+ 2236 1
= 6520 553
imp 6521 89
imp 2245 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 1529 6527
imp 6528 89
imp 6519 6529
imp 6530 89
imp 6415 2209
imp 6531 6532
imp 1529 6533
imp 6446 2250
imp 6434 6535
imp 1927 6536
all 6537
imp 6473 89
imp 1580 6539
imp 6540 89
imp 6472 6541
imp 6460 6542
imp 1635 6543
all 6544
all 6545
spec 2269 127 2614
spec 6546 17 6547
spec 6538 5 6548
spec 6534 1 6549
mp 1635 6550 6007
mp 2216 6551 2614
mp 2037 6552 2614
mp 2011 2614 2614
intro 6554
intro 6555
mp 2013 6553 6556
intro 6557
dne 6558
mp 2011 2614 6559
intro 6560
= 1600 1
mp 2025 2614 2614
intro 6563
intro 6564
mp 2036 2614 6565
intro 6566
dne 6567
mp 2024 6568 2614
spec 3 1 2614
= 1600 13
= 938 1
* 0 5
spec 49 5 2614
= 938 5295
refl 69
law 6576
subst 6575 17 0 2614 6577
subst 6572 6573 0 6574 6578
refl 2010
law 6580
subst 6571 69 0 6579 6581
subst 6562 2 1 6570 6582
subst 6562 1 127 6569 6583
mp 2011 2614 6584
intro 6585
mp 2339 6561 6586
intro 6587
dne 6588
intro 6589
intro 6590
gen 6591
gen 6592
gen 6593
gen 6594
mp 2276 6518 6595
intro 6596
mp 2213 2614 2614
intro 6598
intro 6599
mp 2215 2614 6600
intro 6601
dne 6602
mp 1635 6603 2614
= 1600 142
imp 6605 89
imp 2295 6606
imp 6607 89
= 2296 553
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
imp 2295 6613
imp 6614 89
imp 2235 6610
imp 6616 89
+ 3443 1
= 6618 596
imp 6619 89
imp 6422 6620
imp 6621 89
imp 2290 89
imp 1097 6623
+ 2236 5
= 6625 553
imp 6626 89
imp 1649 6627
imp 6628 89
= 480 596
imp 6630 89
all 6631
imp 6632 89
+ 3443 17
= 6634 596
imp 6635 89
imp 6633 6636
imp 6637 89
+ 742 1
= 6639 596
imp 6640 89
imp 6422 6641
imp 6642 89
= 142 5
imp 6644 2253
imp 6645 89
imp 6643 6646
imp 6638 6647
= 435 617
imp 6649 89
all 6650
imp 6651 89
* 596 553
+ 6653 127
= 6654 617
imp 6655 89
imp 6652 6656
imp 6657 89
= 7 617
imp 6659 89
all 6660
imp 6661 89
+ 3470 1
= 6663 617
imp 6664 89
imp 6662 6665
imp 6666 89
= 553 5
imp 1097 89
imp 6668 6669
imp 6670 89
imp 6667 6671
imp 6658 6672
all 6673
= 480 703
imp 6675 89
all 6676
imp 6677 89
* 617 596
+ 6679 17
= 6680 703
imp 6681 89
imp 6678 6682
imp 6683 89
+ 790 1
= 6685 703
imp 6686 89
imp 3432 6687
imp 6688 89
= 596 5
imp 6690 2253
imp 6691 89
imp 6689 6692
imp 6684 6693
all 6694
all 6695
= 480 759
imp 6697 89
all 6698
imp 6699 89
* 703 127
+ 6701 17
= 6702 759
imp 6703 89
imp 6700 6704
imp 6705 89
= 7 759
imp 6707 89
all 6708
imp 6709 89
+ 855 1
= 6711 759
imp 6712 89
imp 6710 6713
imp 6714 89
imp 6715 2255
imp 6706 6716
all 6717
all 6718
all 6719
= 2237 824
imp 6721 89
imp 2235 6722
imp 6723 89
= 2246 824
imp 6725 89
imp 2245 6726
imp 6727 89
imp 6728 2255
imp 6724 6729
all 6730
all 6731
all 6732
all 6733
spec 2262 553 2614
spec 6734 142 6735
spec 6720 127 6736
spec 6696 5 6737
spec 6674 1 6738
spec 6648 17 6739
mp 6629 6740 2614
mp 6617 6741 2614
mp 2290 2614 2614
intro 6743
intro 6744
mp 6624 6742 6745
intro 6746
dne 6747
subst 6622 5 17 6748 2614
intro 6749
mp 2235 2614 2614
mp 6609 6751 2614
intro 6752
mp 6617 6750 6753
mp 2241 2614 6754
intro 6755
gen 6756
mp 6611 2614 6757
intro 6758
dne 6759
intro 6760
mp 6612 2614 2614
intro 6762
intro 6763
mp 6614 2614 6764
intro 6765
dne 6766
mp 6612 6761 6767
intro 6768
mp 2295 2614 2614
intro 6770
intro 6771
mp 6614 2614 6772
intro 6773
dne 6774
mp 2295 6769 6775
intro 6776
imp 2289 6056
imp 1529 6615
imp 6779 89
imp 6778 6780
mp 6779 2614 2614
intro 6782
intro 6783
mp 6781 2614 6784
intro 6785
dne 6786
mp 1529 6787 2614
mp 6615 6777 6788
intro 6789
mp 2206 2614 2614
intro 6791
intro 6792
mp 2208 2614 6793
intro 6794
dne 6795
mp 2206 6790 6796
intro 6797
mp 2204 2614 2614
intro 6799
intro 6800
mp 2208 2614 6801
intro 6802
dne 6803
mp 2204 6798 6804
intro 6805
mp 2209 6806 2614
mp 6608 2614 6807
intro 6808
gen 6809
mp 2211 6604 6810
intro 6811
dne 6812
intro 6813
intro 6814
intro 6815
gen 6816
gen 6817
gen 6818
gen 6819
mp 2270 6597 6820
intro 6821
= 553 208
imp 6823 89
all 6824
spec 1509 142 2614
= 298 394
imp 6827 89
all 6828
imp 6829 89
= 298 434
imp 6831 89
all 6832
imp 6833 89
imp 3439 302
imp 6834 6835
spec 3846 183 3847
spec 6836 142 6837
imp 112 1454
spec 190 0 2614
spec 6839 17 6840
mp 3975 6841 3977
mp 6830 6838 6842
intro 6751
intro 6844
mp 2240 2614 6845
intro 6846
dne 6847
mp 2235 6843 6848
mp 1927 6826 6849
= 142 17
imp 2251 89
imp 6851 6852
imp 6853 89
= 435 6
imp 6855 89
all 6856
imp 6857 89
* 208 142
+ 6859 127
= 6860 596
imp 6861 89
imp 6858 6862
imp 6863 89
* 208 17
+ 6865 5
= 6866 596
imp 6867 89
imp 188 6868
imp 6869 89
= 128 553
imp 6871 89
all 6872
imp 6873 89
+ 553 1
= 6875 127
imp 6876 89
all 6877
imp 6878 89
= 3492 5
imp 6880 89
all 6881
imp 6882 89
= 8 596
imp 6884 89
all 6885
imp 6886 89
imp 6887 2883
imp 6883 6888
spec 229 142 2614
spec 6889 17 6890
= 480 183
imp 6892 89
all 6893
imp 6894 89
* 6 127
+ 6896 17
= 6897 617
+ 58 142
= 6899 617
imp 6900 1096
imp 6898 6901
imp 6895 6902
= 435 394
imp 6904 89
all 6905
imp 6906 89
* 183 5
+ 6908 127
= 6909 703
* 183 1
+ 6911 553
= 6912 703
imp 6913 219
imp 6910 6914
imp 6907 6915
all 6916
= 1135 434
imp 6918 89
all 6919
imp 6920 89
+ 2451 142
= 6922 759
= 1289 759
imp 6924 219
imp 6923 6925
imp 6921 6926
all 6927
all 6928
= 1270 824
= 1273 824
imp 6931 219
imp 6930 6932
imp 1269 6933
all 6934
all 6935
all 6936
= 1270 2844
= 1273 2844
imp 6939 219
imp 6938 6940
imp 1269 6941
all 6942
all 6943
all 6944
all 6945
spec 1282 596 2614
spec 6946 1 6947
spec 6937 5 6948
spec 6929 127 6949
spec 6917 17 6950
spec 6903 142 6951
mp 188 6952 2614
mp 6867 6953 2614
mp 6861 6954 2614
mp 6879 6891 6955
= 1135 183
imp 6957 89
all 6958
imp 6959 89
* 6 553
+ 6961 142
= 6962 617
+ 58 17
= 6964 617
imp 6965 6887
imp 6963 6966
imp 6960 6967
= 3328 394
imp 6969 89
all 6970
imp 6971 89
+ 6908 553
= 6973 703
+ 6911 127
= 6975 703
imp 6976 219
imp 6974 6977
imp 6972 6978
all 6979
= 3923 434
imp 6981 89
all 6982
imp 6983 89
+ 2451 596
= 6985 759
imp 6986 6925
imp 6984 6987
all 6988
all 6989
spec 6937 127 6948
spec 6990 5 6991
spec 6980 142 6992
spec 6968 17 6993
mp 6858 6994 2614
mp 6861 6995 2614
mp 6867 6996 2614
mp 6874 6956 6997
mp 6851 2614 6998
+ 6859 5
= 6860 7000
+ 1 142
= 7002 42
imp 7003 6851
+ 1 553
= 7005 13
imp 7006 6668
all 7007
spec 46 127 2614
spec 7008 5 7009
spec 7004 6859 7010
= 6962 1
= 6897 6964
refl 142
law 7014
subst 1121 142 17 6998 7015
refl 6866
law 7017
subst 7013 17 142 7016 7018
= 1 6897
subst 7020 6866 596 2614 7018
subst 3873 6866 7000 7019 7021
subst 7012 596 7000 7022 2614
mp 7001 7011 7023
mp 2251 6999 7024
intro 7025
intro 7026
mp 6867 2614 2614
intro 7028
intro 7029
mp 6869 2614 7030
intro 7031
dne 7032
mp 6867 7027 7033
intro 7034
mp 188 2614 2614
intro 7036
intro 7037
mp 6869 2614 7038
intro 7039
dne 7040
mp 188 7035 7041
intro 7042
+ 1835 17
= 7044 617
imp 7045 89
imp 2719 7046
imp 7047 89
subst 7048 553 208 2614 2614
mp 6870 7043 7049
intro 7050
mp 6861 2614 2614
intro 7052
intro 7053
mp 6863 2614 7054
intro 7055
dne 7056
mp 6861 7051 7057
intro 7058
mp 6858 2614 2614
intro 7060
intro 7061
mp 6863 2614 7062
intro 7063
dne 7064
mp 6858 7059 7065
intro 7066
= 1135 5
imp 7068 89
all 7069
imp 7070 89
+ 5069 142
= 7072 617
imp 7073 89
imp 7071 7074
imp 7075 89
subst 7076 553 208 2614 2614
mp 6864 7067 7077
mp 6854 2614 7078
intro 7079
gen 7080
mp 6825 6850 7081
intro 7082
dne 7083
intro 7084
intro 7085
gen 7086
gen 7087
gen 7088
gen 7089
gen 7090
gen 7091
mp 2263 6822 7092
intro 7093
= 2010 142
imp 7095 89
imp 1580 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
all 7102
imp 7103 89
imp 302 7104
spec 2022 5 2614
spec 7105 1 7106
spec 3863 1 3864
mp 112 7108 2727
subst 206 0 1 2614 3959
mp 206 2614 7110
intro 7111
mp 3861 7109 7112
mp 302 7107 7113
imp 6330 89
imp 2289 206
imp 2250 89
all 7117
imp 7118 89
imp 1529 7119
imp 7120 89
imp 7116 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
spec 7124 5 2614
imp 2209 6531
imp 2250 6434
all 7129
imp 6541 6460
all 7131
all 7132
spec 2220 127 2614
spec 7133 17 7134
spec 7130 5 7135
spec 7128 1 7136
mp 2014 7137 2614
mp 2216 7127 7138
intro 7139
mp 7126 2614 7140
intro 7141
gen 7142
mp 2016 2614 7143
intro 7144
dne 7145
mp 7115 2614 7146
intro 7147
gen 7148
mp 2019 7114 7149
intro 7150
dne 7151
mp 2229 2614 7152
intro 7153
= 0 0
imp 206 7155
+ 4815 1
= 7157 17
imp 7158 89
imp 317 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
imp 302 7164
imp 7165 89
imp 7156 7166
imp 7167 89
spec 2227 0 2614
intro 3959
mp 7156 2614 7170
spec 3981 1 3982
mp 302 7172 2614
subst 261 1 0 2614 4704
mp 3860 7173 7174
intro 7175
dne 7176
intro 7177
mp 7165 7171 7178
intro 7179
mp 7168 7169 7180
intro 7181
mp 2229 2614 7182
intro 7183
mp 207 7154 7184
intro 7185
dne 7186
gen 7187
gen 7188
mp 2231 7094 7189
intro 7190
spec 3981 17 3982
= 298 183
imp 7193 89
all 7194
imp 7195 89
imp 201 302
imp 7196 7197
spec 3846 208 3847
spec 7198 17 7199
spec 6839 1 6840
mp 112 7201 2727
mp 1454 7200 7202
mp 2013 2614 6011
intro 7204
dne 7205
mp 1580 7203 7206
mp 1635 7192 7207
mp 3970 7208 3991
intro 7209
dne 7210
intro 7211
mp 2200 2614 7212
spec 2210 1 2614
mp 2014 7214 2614
intro 7215
intro 7216
mp 2213 7213 7217
intro 7218
intro 7219
gen 7220
gen 7221
gen 7222
gen 7223
mp 2221 7191 7224
intro 7225
+ 127 69
+ 0 70
= 7227 7228
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
spec 2107 1 2614
spec 2106 5 7236
+ 142 69
= 7238 7228
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
+ 142 70
= 7227 7246
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
+ 142 163
+ 553 330
= 7254 7255
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
+ 553 163
= 7263 2479
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
= 7254 2479
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 7270 7277
imp 7262 7278
+ 553 2140
= 7280 2152
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
= 7280 2143
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 2150 7294
imp 7287 7295
all 7296
spec 2138 1 2614
spec 2137 5 7298
spec 7297 17 7299
spec 7279 0 7300
+ 127 70
= 7238 7302
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
= 2097 7255
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
imp 7270 7316
spec 2162 1 2614
spec 2161 17 7318
spec 7317 5 7319
+ 553 3470
+ 17 2823
= 7321 7322
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7329 7270
imp 5191 7330
+ 127 790
+ 17 792
= 7332 7333
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 7340 2150
imp 3362 7341
all 7342
spec 2172 1 2614
spec 2171 127 7344
spec 7343 17 7345
spec 7331 5 7346
mp 2182 2614 2614
intro 7348
intro 7349
mp 2184 2614 7350
intro 7351
dne 7352
mp 573 2614 2614
intro 7354
intro 7355
mp 2181 7353 7356
intro 7357
dne 7358
mp 573 7347 7359
mp 2117 7360 2614
mp 7309 7320 7361
mp 7253 7301 7362
spec 2175 1 2614
spec 2174 17 7364
mp 510 2614 2614
intro 7366
intro 7367
mp 2184 2614 7368
intro 7369
dne 7370
mp 510 7365 7371
mp 7245 7363 7372
mp 7235 7237 7373
mp 258 2614 7374
mp 573 2614 7359
imp 1120 510
imp 1533 7377
all 7378
imp 7379 89
imp 5191 7380
imp 7381 89
imp 7382 89
imp 5315 7383
mp 7382 2614 2614
intro 7385
intro 7386
mp 7384 2614 7387
intro 7388
dne 7389
mp 7379 2614 2614
intro 7391
intro 7392
mp 7381 7390 7393
intro 7394
dne 7395
spec 7378 1 7396
+ 553 69
= 7398 7228
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
spec 2106 127 7236
= 7398 7246
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
+ 596 163
= 7414 7255
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
= 7414 2479
imp 7422 89
all 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 7270 7428
imp 7421 7429
+ 617 2140
= 7431 2152
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
= 7431 2143
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 2150 7445
imp 7438 7446
all 7447
spec 2137 127 7298
spec 7448 17 7449
spec 7430 0 7450
+ 553 70
= 7238 7452
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
spec 7317 127 7319
= 70 596
imp 7461 89
all 7462
imp 7463 89
= 6211 7333
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
imp 7471 7270
imp 7464 7472
+ 127 855
+ 17 857
= 7474 7475
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
imp 7482 2150
imp 4016 7483
all 7484
spec 2171 142 7344
spec 7485 17 7486
spec 7473 127 7487
mp 1533 7488 2614
+ 142 2823
= 7321 7490
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
all 7495
imp 7496 89
+ 596 790
= 7498 7333
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
+ 596 792
= 791 7506
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 7505 7513
= 856 6232
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
all 7519
imp 7520 89
imp 7482 7521
all 7522
spec 2162 142 2614
spec 7523 127 7524
spec 7514 17 7525
mp 7497 7526 2614
mp 6208 7489 7527
mp 7459 7460 7528
mp 7413 7451 7529
mp 510 7365 2614
mp 7245 7530 7531
mp 7405 7406 7532
mp 573 7397 7533
mp 1533 7534 2614
intro 7535
intro 7536
gen 7537
mp 2187 7376 7538
intro 7539
mp 2190 7375 7540
intro 7541
intro 7542
intro 7543
gen 7544
gen 7545
gen 7546
gen 7547
mp 2199 7226 7548
intro 7549
+ 0 2142
= 2141 7551
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
+ 17 6362
= 7559 2098
imp 7560 89
all 7561
imp 7562 89
spec 7556 0 2614
= 4808 7228
spec 7561 1 2614
= 7559 1
= 163 1
+ 0 163
= 1 7569
= 7569 1
+ 0 5295
spec 3 5295 2614
= 7569 2
refl 7228
law 7575
subst 7574 70 5295 5301 7576
subst 7571 7572 5295 7573 7577
subst 7570 7228 5295 7578 7576
subst 7568 5295 7228 7579 5301
subst 5298 70 5 2614 5303
subst 2252 70 7228 7580 7581
+ 5 0
add0 5
law 7584
= 7559 25
refl 4808
law 7587
subst 7586 4807 0 6371 7588
subst 7567 7583 5 7585 7589
subst 7567 5 7228 7582 7590
mp 7565 7566 7591
intro 7592
mp 7563 7564 7593
intro 7594
mp 7558 2614 7595
intro 7596
gen 7597
mp 290 2614 7598
intro 7599
dne 7600
intro 7601
gen 7602
gen 7603
mp 2176 7550 7604
intro 7605
+ 127 2823
= 6200 7607
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
+ 142 792
= 6211 7615
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
+ 596 855
+ 553 857
= 7623 7624
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
* 617 938
+ 553 7632
= 7633 7615
imp 7634 89
all 7635
imp 7636 89
spec 7629 69 2614
* 596 69
+ 142 7639
* 596 70
+ 127 7641
= 7640 7642
spec 7635 70 2614
= 7633 1
* 5514 5
+ 142 7646
* 617 127
* 7648 17
+ 553 7649
= 7650 1
+ 553 5514
= 7652 1
= 6200 1
+ 127 5515
* 7648 5
+ 142 7656
= 7657 1
* 17 596
* 1 7659
+ 7660 127
* 617 163
+ 142 7662
= 1 7663
= 7663 1
+ 127 7660
= 143 7002
spec 15 127 2614
spec 7667 7660 7668
= 7663 143
= 7662 1
* 596 5295
* 617 5402
= 7673 1
* 1 5514
* 5 7648
= 7676 59
* 1 617
= 792 7678
spec 66 596 2614
spec 7679 17 7680
refl 7675
law 7682
subst 7677 5514 7659 7681 7683
* 1 596
* 7685 17
* 618 1
* 5 792
= 7687 7688
spec 85 596 5792
spec 7689 17 7690
* 2823 17
* 790 127
= 7693 1835
spec 7679 1 7680
refl 7692
law 7696
subst 7694 2823 7685 7695 7697
= 1 7693
* 790 1
* 617 59
= 7700 7701
* 855 1
* 703 59
= 7703 7704
all 7705
spec 86 596 2614
spec 7706 1 7707
spec 7702 17 7708
subst 7699 7692 7672 7709 7697
subst 7674 7692 7686 7698 7710
subst 7674 7686 7675 7691 7711
subst 7674 7675 7660 7684 7712
= 7662 792
refl 7641
law 7715
subst 7714 70 5295 5301 7716
subst 7671 7672 7660 7713 7717
refl 7642
law 7719
subst 7670 7641 7660 7718 7720
subst 7665 7666 7661 7669 7721
subst 7664 7642 7661 7722 7720
= 7657 143
= 7656 1
* 7659 1
* 127 617
* 7727 5
= 7728 1
* 17 7685
* 127 618
= 7731 1
* 5295 596
spec 5821 596 5822
* 70 596
* 163 617
= 7736 7678
refl 7735
law 7738
subst 7737 70 5295 5301 7739
= 1 7736
spec 5692 596 5832
subst 7741 7735 7730 7742 7739
subst 7732 7735 7733 7740 7743
subst 7732 7733 7660 7734 7744
* 17 2823
* 127 790
= 7747 330
refl 7746
law 7749
subst 7748 2823 7685 7695 7750
* 7727 1
* 127 792
= 7752 7753
spec 5830 596 5831
spec 7754 1 7755
subst 7729 7746 7730 7751 7756
subst 7729 7730 7660 7745 7757
= 7656 64
refl 5515
law 7760
subst 7759 5514 7659 7681 7761
subst 7725 7726 7660 7758 7762
refl 7655
law 7764
subst 7724 5515 7660 7763 7765
subst 7658 7666 7661 7669 7766
subst 7658 7661 7642 7723 7767
+ 142 64
= 6200 7769
= 1 7648
refl 5514
law 7772
subst 7771 5514 553 2614 7773
refl 2110
law 7775
subst 7770 553 5514 7774 7776
subst 7654 7655 7642 7768 7777
subst 7653 2110 7642 7778 2614
+ 553 5295
= 7650 7780
refl 7647
law 7782
subst 7781 5514 553 2614 7783
subst 7651 2109 7642 7779 7784
* 5 7659
+ 7786 142
= 1 7650
+ 142 7786
= 6875 7005
spec 15 142 2614
spec 7790 7786 7791
= 7650 6875
= 7649 1
* 7659 5
* 7727 17
= 7796 1
* 17 1367
* 17 617
* 127 7799
= 7800 1
* 5617 596
= 5814 5837
spec 5693 17 5694
spec 7803 596 7804
* 69 596
* 938 617
= 7807 7678
spec 5299 5 5300
refl 7806
law 7810
subst 7808 69 5617 7809 7811
= 1 7807
= 939 5770
spec 5830 5 5831
spec 7814 596 7815
subst 7813 7806 7798 7816 7811
subst 7801 7806 7802 7812 7817
subst 7801 7802 7786 7805 7818
* 17 3470
* 127 4218
= 7821 330
spec 7679 5 7680
refl 7820
law 7824
subst 7822 3470 1367 7823 7825
spec 7754 5 7755
subst 7797 7820 7798 7826 7827
subst 7797 7798 7786 7819 7828
= 7649 5295
refl 7646
law 7831
subst 7830 5514 7659 7681 7832
subst 7794 7795 7786 7829 7833
subst 7793 7646 7786 7834 7783
subst 7651 7789 7787 7792 7835
subst 7788 7647 7787 7836 7783
= 7633 6875
= 7632 1
* 596 5617
* 617 2372
= 7841 1
* 5 5514
* 17 7648
= 7844 70
refl 7843
law 7846
subst 7845 5514 7659 7681 7847
* 1367 17
* 7799 1
* 17 792
= 7850 7851
spec 5693 596 5694
spec 7852 17 7853
* 3470 17
* 4218 127
= 7856 1835
refl 7855
law 7858
subst 7857 3470 1367 7823 7859
= 1 7856
* 617 70
= 4219 7862
spec 7706 5 7707
spec 7863 17 7864
subst 7861 7855 7840 7865 7859
subst 7842 7855 7849 7860 7866
subst 7842 7849 7843 7854 7867
subst 7842 7843 7786 7848 7868
= 7632 792
refl 7639
law 7871
subst 7870 69 5617 7809 7872
subst 7839 7840 7786 7869 7873
refl 7640
law 7875
subst 7838 7639 7786 7874 7876
subst 7645 7789 7787 7792 7877
subst 7645 7787 7647 7837 7878
subst 7645 7647 7642 7785 7879
mp 7643 7644 7880
intro 7881
mp 7637 7638 7882
intro 7883
mp 7631 2614 7884
intro 7885
gen 7886
mp 2113 2614 7887
intro 7888
dne 7889
mp 7622 2614 7890
intro 7891
gen 7892
mp 2116 2614 7893
intro 7894
dne 7895
mp 7614 2614 7896
intro 7897
gen 7898
mp 2166 2614 7899
intro 7900
dne 7901
intro 7902
intro 7903
gen 7904
gen 7905
gen 7906
gen 7907
mp 2173 7606 7908
intro 7909
spec 6206 1 2614
= 2143 2141
spec 6194 5 2614
+ 142 5507
= 1 7914
refl 2141
law 7916
subst 7915 2141 2143 2614 7917
mp 7912 7913 7918
intro 7919
mp 6196 7911 7920
intro 7921
mp 6208 2614 7922
intro 7923
gen 7924
mp 2146 2614 7925
intro 7926
dne 7927
mp 6199 2614 7928
intro 7929
gen 7930
mp 2149 2614 7931
intro 7932
dne 7933
intro 7934
gen 7935
gen 7936
gen 7937
mp 2163 7910 7938
intro 7939
= 7321 7607
imp 7941 89
all 7942
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
= 7498 7615
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
+ 617 855
= 7955 7624
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
* 759 5
+ 703 7963
+ 596 3393
= 7964 7965
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
* 703 148
+ 617 7973
= 7974 7624
imp 7975 89
all 7976
imp 7977 89
spec 7970 150 2614
* 617 150
+ 596 7980
* 617 25
+ 142 7982
= 7981 7983
spec 7976 25 2614
= 7974 1
+ 596 7648
+ 7987 790
* 703 142
+ 617 7989
* 703 17
+ 7990 7991
= 7992 1
+ 553 4218
+ 7994 790
+ 596 6701
+ 7996 7991
= 7997 1
+ 6211 4218
+ 596 7991
+ 8000 6701
= 8001 1
+ 7615 4218
+ 553 855
+ 8004 6701
= 8005 1
+ 7799 142
+ 7678 8007
* 703 150
+ 553 8009
= 1 8010
= 8010 1
+ 7678 7799
+ 142 8013
* 127 703
+ 965 8015
+ 553 8016
= 8017 1
+ 142 7799
+ 7678 8019
+ 553 8015
+ 965 8021
+ 965 1
= 8022 8023
spec 7790 7799 7791
refl 8020
law 8026
subst 8024 8019 8007 8025 8027
+ 553 8023
+ 965 6875
= 8029 8030
+ 596 8
+ 5 3492
= 8032 8033
all 8034
spec 34 142 2614
spec 8035 7678 8036
spec 8031 7799 8037
subst 8018 8020 8008 8028 8038
= 8010 6875
= 8009 1
* 617 42
+ 5 127
* 703 8043
= 8044 1
+ 792 4218
+ 855 6701
= 8047 1
+ 7678 4218
+ 965 6701
= 8050 8023
* 1 703
= 857 8052
spec 66 617 2614
spec 8053 17 8054
refl 8049
law 8056
subst 8051 4218 7799 8055 8057
+ 1 6701
= 8047 8059
spec 8053 1 8054
refl 8046
law 8062
subst 8060 792 7678 8061 8063
subst 8048 8049 8013 8058 8064
* 703 8
+ 855 857
= 8066 8067
* 759 8
+ 7963 3393
= 8069 8070
all 8071
spec 74 617 2614
spec 8072 1 8073
spec 8068 17 8074
subst 8045 8046 8013 8065 8075
= 8009 857
+ 1 127
= 128 8078
spec 15 17 2614
spec 8079 1 8080
refl 7982
law 8082
subst 8077 25 42 8081 8083
subst 8041 8042 8013 8076 8084
refl 7983
law 8086
subst 8040 7982 8013 8085 8087
subst 8012 8014 8008 8039 8088
subst 8011 7983 8008 8089 8087
+ 7678 142
+ 8091 7799
+ 965 553
+ 8093 8015
= 8094 1
+ 8093 1
= 8096 8030
* 17 759
+ 8098 5
+ 8099 1
+ 8098 8
= 8100 8101
all 8102
spec 23 7678 2614
spec 8103 142 8104
spec 8097 7799 8105
subst 8095 8020 8008 8028 8106
+ 8091 4218
+ 8093 6701
= 8109 8096
refl 8108
law 8111
subst 8110 4218 7799 8055 8112
= 8005 8059
= 8004 1
+ 142 7678
spec 7790 7678 7791
= 8004 6875
refl 7615
law 8119
subst 8118 792 7678 8061 8120
subst 8115 8116 8091 8117 8121
refl 8003
law 8123
subst 8114 7615 8091 8122 8124
subst 8006 8108 8092 8113 8125
subst 8006 8092 8008 8107 8126
subst 8006 8008 7983 8090 8127
= 8001 8059
refl 7999
law 8130
subst 8129 6211 7615 2614 8131
subst 8002 8003 7983 8128 8132
+ 7799 553
+ 618 8134
= 1 8001
+ 618 553
+ 8137 7799
* 17 703
+ 8139 596
+ 8140 8015
= 8141 1
+ 553 7799
+ 618 8143
+ 596 8015
+ 8139 8145
+ 8139 1
= 8146 8147
+ 1 596
= 3492 8149
spec 15 553 2614
spec 8150 7799 8151
refl 8144
law 8153
subst 8148 8143 8134 8152 8154
+ 8140 1
+ 8139 3492
= 8156 8157
* 127 759
+ 8159 5
+ 8160 1
+ 8159 8
= 8161 8162
all 8163
spec 23 618 2614
spec 8164 553 8165
spec 8158 7799 8166
subst 8142 8144 8135 8155 8167
+ 8137 4218
+ 8140 6701
= 8170 8156
refl 8169
law 8172
subst 8171 4218 7799 8055 8173
= 8000 1
+ 553 618
spec 8150 618 8151
= 8000 3492
spec 8053 5 8054
refl 6211
law 8180
subst 8178 790 618 8179 8181
subst 8175 8176 8137 8177 8182
subst 8129 6211 8137 8183 8131
subst 8002 8169 8138 8174 8184
subst 8002 8138 8135 8168 8185
subst 8136 7999 8135 8186 8131
+ 8134 618
+ 8015 596
+ 8189 8139
= 8190 1
+ 7799 8137
+ 8015 8147
+ 8015 1
+ 8139 8194
= 8193 8195
* 142 759
+ 8197 8
+ 8197 1
+ 5 8199
= 8198 8200
all 8201
spec 34 7799 2614
spec 8202 618 8203
spec 8196 553 8204
+ 7799 8176
+ 596 8139
+ 8015 8207
= 8208 8194
refl 8206
law 8210
subst 8209 8176 8137 8177 8211
+ 8189 1
+ 8015 3492
= 8213 8214
+ 8197 5
+ 8216 1
= 8217 8198
all 8218
spec 23 7799 2614
spec 8219 553 8220
spec 8215 618 8221
subst 8191 8206 8192 8212 8222
subst 8191 8192 8135 8205 8223
+ 8134 790
+ 8189 7991
= 8226 8213
refl 8225
law 8228
subst 8227 790 618 8179 8229
+ 1 7991
= 7997 8231
= 7996 1
= 7996 3492
refl 7994
law 8235
subst 8234 4218 7799 8055 8236
subst 8233 8143 8134 8152 8237
refl 7995
law 8239
subst 8232 7994 8134 8238 8240
subst 7998 8225 8188 8230 8241
subst 7998 8188 8135 8224 8242
subst 7998 8135 7999 8187 8243
subst 7998 7999 7983 8133 8244
= 7992 8231
refl 7988
law 8247
subst 8246 7987 7994 2614 8248
subst 7993 7995 7983 8245 8249
+ 7727 596
+ 618 8251
= 1 7992
+ 8251 618
* 142 703
+ 8255 617
+ 8256 8139
= 8257 1
+ 618 596
+ 7727 8259
+ 8255 8147
+ 8255 1
+ 8139 8262
= 8261 8263
* 553 759
+ 8265 8
+ 8265 1
+ 5 8267
= 8266 8268
all 8269
spec 34 7727 2614
spec 8270 618 8271
spec 8264 596 8272
+ 596 618
+ 7727 8274
+ 617 8139
+ 8255 8276
= 8277 8262
+ 1 617
= 3497 8279
spec 15 596 2614
spec 8280 618 8281
refl 8275
law 8283
subst 8278 8274 8259 8282 8284
+ 8256 1
+ 8255 3497
= 8286 8287
+ 8265 5
+ 8289 1
= 8290 8266
all 8291
spec 23 7727 2614
spec 8292 596 8293
spec 8288 618 8294
subst 8258 8275 8260 8285 8295
subst 8258 8260 8252 8273 8296
+ 8251 790
+ 8256 7991
= 8299 8286
refl 8298
law 8301
subst 8300 790 618 8179 8302
= 7990 1
+ 596 7727
spec 8280 7727 8281
= 7990 3497
spec 8053 127 8054
refl 7987
law 8309
subst 8307 7648 7727 8308 8310
subst 8304 8305 8251 8306 8311
subst 8246 7987 8251 8312 8248
subst 7993 8298 8254 8303 8313
subst 7993 8254 8252 8297 8314
subst 8253 7988 8252 8315 8248
+ 618 7727
+ 596 8317
+ 8139 8255
+ 617 8319
= 8320 1
+ 618 8305
+ 617 8255
+ 8139 8323
= 8324 8147
refl 8322
law 8326
subst 8325 8305 8251 8306 8327
+ 617 8147
+ 8139 3497
= 8329 8330
+ 703 8
+ 703 1
+ 5 8333
= 8332 8334
all 8335
spec 34 596 2614
spec 8336 618 8337
spec 8331 7727 8338
subst 8321 8322 8252 8328 8339
= 7974 3497
= 7973 1
* 617 8043
+ 17 142
* 703 8344
= 8345 1
+ 790 7648
+ 7991 7989
= 8348 1
+ 618 7648
+ 8139 7989
= 8351 8147
refl 8350
law 8353
subst 8352 7648 7727 8308 8354
+ 1 7989
= 8348 8356
refl 8347
law 8358
subst 8357 790 618 8179 8359
subst 8349 8350 8317 8355 8360
* 703 25
+ 7991 857
= 8362 8363
spec 8072 5 8073
spec 8364 127 8365
subst 8346 8347 8317 8361 8366
= 7973 857
spec 7667 5 7668
refl 7980
law 8370
subst 8368 150 8043 8369 8371
subst 8342 8343 8317 8367 8372
refl 7981
law 8374
subst 8341 7980 8317 8373 8375
subst 7986 8318 8252 8340 8376
subst 7986 8252 7988 8316 8377
subst 7986 7988 7983 8250 8378
mp 7984 7985 8379
intro 8380
mp 7978 7979 8381
intro 8382
mp 7972 2614 8383
intro 8384
gen 8385
mp 7618 2614 8386
intro 8387
dne 8388
mp 7962 2614 8389
intro 8390
gen 8391
mp 7621 2614 8392
intro 8393
dne 8394
mp 7954 2614 8395
intro 8396
gen 8397
mp 2113 2614 8398
intro 8399
dne 8400
mp 7947 2614 8401
intro 8402
gen 8403
mp 2116 2614 8404
intro 8405
dne 8406
intro 8407
intro 8408
gen 8409
gen 8410
gen 8411
gen 8412
mp 2139 7940 8413
intro 8414
+ 127 161
= 2142 8416
imp 8417 89
all 8418
imp 8419 89
= 2142 161
imp 8421 89
all 8422
imp 8423 89
+ 142 5
= 744 8425
imp 8426 89
all 8427
imp 8428 89
= 744 142
imp 8430 89
all 8431
imp 8432 89
imp 8429 8433
imp 1227 8434
= 2823 18
imp 8436 89
all 8437
imp 8438 89
= 2823 17
imp 8440 89
all 8441
imp 8442 89
imp 8439 8443
imp 2827 8444
all 8445
spec 2095 127 2614
spec 8446 17 8447
spec 8435 163 8448
= 163 163
spec 8422 5 2614
refl 163
law 8452
mp 8450 8451 8453
intro 8454
mp 8424 8449 8455
= 330 2097
spec 8418 1 2614
= 2140 1
= 1 8416
refl 2097
law 8461
subst 8460 2097 2098 2614 8462
+ 0 2140
= 1 8464
= 8464 1
+ 0 1835
spec 3 1835 2614
= 8464 2
refl 2098
law 8470
subst 8469 330 1835 5798 8471
subst 8466 8467 1835 8468 8472
subst 8465 2098 1835 8473 8471
subst 8459 1835 2098 8474 5798
subst 8459 2098 2097 8463 8475
mp 8457 8458 8476
intro 8477
mp 8420 8456 8478
mp 2167 2614 8479
intro 8480
gen 8481
mp 2101 2614 8482
intro 8483
dne 8484
mp 334 2614 8485
intro 8486
gen 8487
mp 2104 2614 8488
intro 8489
dne 8490
intro 8491
gen 8492
gen 8493
mp 2108 8415 8494
intro 8495
+ 5 17
= 330 8497
imp 8498 89
all 8499
imp 8500 89
= 2142 17
imp 8502 89
all 8503
imp 8504 89
= 2142 18
imp 8506 89
all 8507
imp 8508 89
imp 8509 2740
imp 8505 8510
= 744 18
imp 8512 89
all 8513
imp 8514 89
imp 8515 1227
imp 3372 8516
all 8517
spec 2090 17 2614
spec 8518 1 8519
spec 8511 5 8520
mp 338 8521 2614
spec 6493 1 6494
subst 2740 8 13 8523 2614
mp 8501 8522 8524
intro 8525
intro 8526
gen 8527
gen 8528
gen 8529
mp 2096 8496 8530
intro 8531
+ 127 17
= 2142 8533
imp 8534 89
all 8535
= 744 127
imp 8537 89
all 8538
imp 8539 89
+ 142 127
+ 8541 1
= 8542 142
imp 8543 89
all 8544
imp 8545 89
spec 102 142 2614
subst 2827 0 17 3991 8547
intro 8548
= 128 0
imp 8550 89
all 8551
imp 8552 89
spec 1998 17 2614
+ 127 142
+ 8555 1
+ 0 142
= 8556 8557
imp 8558 89
all 8559
imp 8560 89
+ 8425 1
+ 0 5
= 8562 8563
imp 8564 89
all 8565
imp 8566 89
= 143 0
imp 8568 89
all 8569
imp 8570 89
imp 8567 8571
+ 1617 1
= 8573 18
imp 8574 89
all 8575
imp 8576 89
= 6875 17
imp 8578 89
all 8579
imp 8580 89
imp 8577 8581
all 8582
spec 181 17 2614
spec 8583 0 8584
spec 8572 127 8585
= 8542 8557
imp 8587 89
all 8588
imp 8589 89
= 8556 8541
imp 8591 89
all 8592
imp 8593 89
+ 142 553
+ 8595 1
+ 553 142
= 8596 8597
imp 8598 89
all 8599
imp 8600 89
+ 8597 1
= 8602 5
imp 8603 89
all 8604
imp 8605 89
= 8596 5
imp 8607 89
all 8608
imp 8609 89
imp 8606 8610
imp 8601 8611
+ 0 127
+ 553 596
+ 8614 1
= 8615 17
imp 8616 89
all 8617
imp 8618 89
= 8615 5
imp 8620 89
all 8621
imp 8622 89
imp 123 8623
imp 8619 8624
all 8625
+ 17 127
spec 140 8627 2614
spec 8626 8533 8628
spec 8612 8613 8629
= 8627 8533
= 8555 1
imp 8632 8610
spec 125 8627 2614
spec 8633 8533 8634
= 1 8541
spec 7667 17 7668
refl 8533
law 8638
subst 8636 8533 8627 8637 8639
mp 8631 8635 8640
mp 8594 8630 8641
= 143 8557
imp 8643 89
all 8644
imp 8645 89
= 8602 553
imp 8647 89
all 8648
imp 8649 89
= 6875 5
imp 8651 89
all 8652
imp 8653 89
imp 8654 8606
imp 8650 8655
+ 596 553
+ 8657 1
= 8658 17
imp 8659 89
all 8660
imp 8661 89
= 8658 5
imp 8663 89
all 8664
imp 8665 89
imp 123 8666
imp 8662 8667
all 8668
spec 140 8533 2614
spec 8669 127 8670
spec 8656 8613 8671
mp 8546 8672 2614
= 127 8613
= 142 1
imp 8675 8654
spec 125 127 2614
spec 8676 8613 8677
= 1 8557
spec 3 127 2614
refl 8613
law 8681
subst 8679 8613 127 8680 8682
mp 8674 8678 8683
mp 8646 8673 8684
mp 8590 8642 8685
mp 8561 8586 8686
mp 8553 8554 8687
mp 2024 8549 8688
intro 8689
= 6639 142
imp 8691 89
all 8692
imp 8693 89
= 8542 742
imp 8695 89
all 8696
imp 8697 89
= 8602 5514
imp 8699 89
all 8700
imp 8701 89
+ 5514 1
= 8703 5
imp 8704 89
all 8705
imp 8706 89
imp 8707 8606
imp 8702 8708
spec 8669 2142 8670
spec 8709 127 8710
= 8533 2142
= 8541 1
imp 8713 8606
spec 125 8533 2614
spec 8714 2142 8715
= 1 742
refl 2142
law 8718
subst 8717 2142 8533 2614 8719
mp 8712 8716 8720
mp 8698 8711 8721
= 6423 142
imp 8723 89
all 8724
imp 8725 89
= 6639 5507
imp 8727 89
all 8728
imp 8729 89
* 596 127
= 8703 8731
imp 8732 89
all 8733
imp 8734 89
+ 8731 1
= 8736 5
imp 8737 89
all 8738
imp 8739 89
imp 8740 8707
imp 8735 8741
+ 7648 1
= 8743 17
imp 8744 89
all 8745
imp 8746 89
= 8743 5
imp 8748 89
all 8749
imp 8750 89
imp 123 8751
imp 8747 8752
all 8753
spec 140 2142 2614
spec 8754 2140 8755
spec 8742 127 8756
= 6875 553
imp 8758 89
all 8759
imp 8760 89
= 3492 596
imp 8762 89
all 8763
imp 8764 89
= 8703 3470
imp 8766 89
all 8767
imp 8768 89
imp 123 8769
imp 8765 8770
= 3497 617
imp 8772 89
all 8773
imp 8774 89
+ 4218 1
= 8776 790
imp 8777 89
all 8778
imp 8779 89
imp 123 8780
imp 8775 8781
all 8782
= 8333 127
imp 8784 89
all 8785
imp 8786 89
+ 7991 1
= 8788 163
imp 8789 89
all 8790
imp 8791 89
imp 123 8792
imp 8787 8793
all 8794
all 8795
spec 172 142 2614
spec 8796 142 8797
spec 8783 1 8798
spec 8771 5 8799
spec 107 142 2614
mp 8761 8800 8801
imp 1475 1471
spec 221 5 2614
spec 8803 1 8804
mp 215 8805 2614
mp 219 8802 8806
mp 8730 8757 8807
= 2140 127
= 5507 1
imp 8810 8740
spec 125 2140 2614
spec 8811 127 8812
mp 8809 8813 2614
mp 8726 8808 8814
mp 8694 8722 8815
mp 8546 8690 8816
mp 8540 2614 8817
intro 8818
= 2823 142
imp 8820 89
all 8821
imp 8822 89
spec 8821 1 2614
= 6192 8541
+ 1 3470
= 8826 7002
= 3470 142
imp 8827 8828
+ 1 4218
= 8830 13
= 4218 5
imp 8831 8832
all 8833
spec 46 744 2614
spec 8834 127 8835
spec 8829 142 8836
= 7321 1
+ 5507 744
+ 8731 3470
= 8840 1
* 553 25
* 596 150
= 8843 1
= 8843 2823
refl 8842
law 8846
subst 8845 25 5 2614 8847
subst 8844 742 8541 2614 8848
= 1 8843
* 596 128
+ 8731 2823
= 8851 8852
* 617 8
+ 790 792
= 8854 8855
all 8856
spec 74 553 2614
spec 8857 17 8858
spec 8853 1 8859
subst 8850 8842 8839 8860 8847
subst 8841 8842 8541 8849 8861
= 7321 8826
= 1 8731
refl 5507
law 8865
subst 8864 5507 142 2614 8866
refl 6192
law 8868
subst 8863 142 5507 8867 8869
subst 8838 8839 8541 8862 8870
mp 8825 8837 8871
mp 8537 8824 8872
intro 8873
mp 8823 2614 8874
intro 8875
gen 8876
mp 122 2614 8877
intro 8878
dne 8879
mp 8540 2614 8880
intro 8881
mp 215 8819 8882
intro 8883
dne 8884
mp 8540 2614 8885
intro 8886
gen 8887
mp 8536 2614 8888
intro 8889
dne 8890
mp 8505 2614 8891
intro 8892
gen 8893
mp 333 2614 8894
intro 8895
dne 8896
intro 8897
intro 8898
gen 8899
gen 8900
gen 8901
mp 2091 8532 8902
intro 8903
mp 2066 2614 2614
intro 8905
intro 8906
mp 2068 2614 8907
intro 8908
dne 8909
mp 2065 8910 4651
intro 8911
dne 8912
mp 258 2614 8913
mp 2068 2614 7368
intro 8915
dne 8916
mp 510 2614 8917
imp 573 510
imp 1533 8919
= 70 127
imp 8921 89
all 8922
imp 8923 89
all 8920
imp 8925 89
imp 8924 8926
imp 8927 89
imp 8928 89
imp 5315 8929
mp 8928 2614 2614
intro 8931
intro 8932
mp 8930 2614 8933
intro 8934
dne 8935
mp 8925 2614 2614
intro 8937
intro 8938
mp 8927 8936 8939
intro 8940
dne 8941
spec 8920 1 8942
mp 573 8943 2614
mp 510 8944 2614
intro 8945
intro 8946
gen 8947
mp 2072 8918 8948
intro 8949
mp 2075 8914 8950
intro 8951
intro 8952
gen 8953
gen 8954
gen 8955
mp 2082 8904 8956
intro 8957
imp 2037 89
all 8959
imp 8960 89
imp 6415 89
all 8962
imp 8963 89
spec 8962 1 2614
imp 2209 6415
imp 2250 6446
all 8967
imp 6541 6472
all 8969
all 8970
spec 2041 127 2614
spec 8971 17 8972
spec 8968 5 8973
spec 8966 1 8974
mp 2014 8975 2614
mp 2037 8965 8976
intro 8977
mp 8964 2614 8978
intro 8979
gen 8980
mp 2016 2614 8981
intro 8982
dne 8983
mp 8961 2614 8984
intro 8985
gen 8986
mp 2019 7114 8987
intro 8988
dne 8989
mp 2058 2614 8990
intro 8991
= 5 5
imp 206 8993
+ 59 17
= 8995 17
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
imp 201 9000
imp 9001 89
imp 302 9002
imp 9003 89
imp 8994 9004
imp 9005 89
spec 2056 5 2614
intro 5621
mp 8994 2614 9008
mp 9003 9009 7178
intro 9010
mp 9006 9007 9011
intro 9012
mp 2058 2614 9013
intro 9014
mp 207 8992 9015
intro 9016
dne 9017
gen 9018
gen 9019
mp 2060 8958 9020
intro 9021
mp 2025 2614 7212
mp 1580 2614 7206
spec 2028 5 2614
mp 2013 2614 6556
intro 9026
dne 9027
mp 2011 9025 9028
intro 9029
mp 2030 9024 9030
intro 9031
intro 9032
mp 2034 9023 9033
intro 9034
intro 9035
gen 9036
gen 9037
gen 9038
gen 9039
mp 2042 9022 9040
intro 9041
spec 1509 1 2614
mp 302 9043 2614
imp 6324 89
all 9045
imp 9046 89
imp 6337 89
all 9048
imp 9049 89
subst 515 5 208 2614 5621
+ 6911 5
= 9052 142
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
imp 2688 9057
imp 9058 89
imp 9059 89
all 9060
spec 1496 1 2614
spec 1495 17 9062
+ 2451 1
= 9064 553
imp 9065 89
imp 5988 9066
imp 9067 89
imp 9068 89
all 9069
imp 9070 89
imp 9071 89
all 9072
imp 9073 89
= 7 554
imp 9075 89
all 9076
imp 9077 89
+ 676 1
= 9079 596
imp 9080 89
imp 9078 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
spec 9087 1 2614
imp 1287 9054
imp 9091 89
spec 9069 5 2614
mp 1287 2614 2614
mp 9053 9094 2614
intro 9095
mp 9092 9093 9096
intro 9097
mp 9071 9090 9098
intro 9099
mp 9089 2614 9100
intro 9101
gen 9102
mp 9055 2614 9103
intro 9104
dne 9105
intro 9106
mp 9056 2614 2614
intro 9108
intro 9109
mp 9058 2614 9110
intro 9111
dne 9112
mp 9056 9107 9113
intro 9114
mp 2688 2614 2614
intro 9116
intro 9117
mp 9058 2614 9118
intro 9119
dne 9120
mp 2688 9115 9121
intro 9122
mp 9059 9123 2614
mp 9074 2614 9124
intro 9125
gen 9126
mp 9061 9063 9127
intro 9128
dne 9129
subst 9050 208 5 9051 9130
mp 9047 2614 9131
intro 9132
gen 9133
mp 211 9044 9134
intro 9135
dne 9136
intro 9137
gen 9138
gen 9139
mp 2023 9042 9140
intro 9141
mp 102 2614 5628
mp 92 2614 2638
intro 2614
intro 9145
gen 9146
mp 2002 9144 9147
intro 9148
mp 2005 9143 9149
intro 9150
gen 9151
mp 2009 9142 9152
intro 9153
spec 229 1 2614
spec 228 0 9155
mp 1997 9156 2614
mp 112 9157 2727
intro 9158
gen 9159
mp 1999 9154 9160
intro 9161
spec 1987 1 2614
spec 1986 51 9163
mp 1992 9164 2614
mp 97 9165 4766
intro 9166
gen 9167
mp 1994 9162 9168
intro 9169
imp 1471 2252
imp 136 9171
spec 229 5 2614
spec 9172 1 9173
imp 207 136
imp 338 9175
spec 312 5 2614
spec 9176 1 9177
mp 291 9178 2614
mp 207 9179 2614
mp 123 9174 9180
spec 312 1 2614
spec 311 5 9182
mp 258 9183 2614
mp 293 9184 2614
mp 219 9181 9185
mp 119 2614 9186
intro 9187
subst 119 0 5 5622 2614
intro 9189
= 48 17
imp 9191 89
all 9192
imp 9193 89
spec 286 5 2614
subst 510 1 0 2614 2614
mp 9194 9195 9196
mp 292 9190 9197
subst 261 1 5 9198 4704
mp 119 2614 9199
intro 9200
mp 207 9188 9201
intro 9202
dne 9203
mp 119 2614 9204
intro 9205
subst 2252 0 1 7174 2614
intro 9207
spec 286 1 2614
subst 258 5 0 2614 2614
mp 285 9209 9210
mp 206 9208 9211
mp 119 2614 9212
intro 9213
mp 293 9206 9214
intro 9215
dne 9216
intro 9217
intro 9218
gen 9219
gen 9220
mp 1988 9170 9221
intro 9222
intro 5340
intro 9224
gen 9225
intro 9226
gen 9227
gen 9228
mp 1984 9223 9229
intro 9230
+ 17 7963
+ 51 3393
= 9232 9233
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
imp 4299 9241
imp 9242 89
imp 9243 89
all 9244
imp 9245 89
imp 9246 2740
imp 2740 9246
imp 9248 89
imp 9247 9249
imp 9250 89
all 9251
imp 9252 89
imp 1635 9253
imp 9254 89
imp 854 9241
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
imp 9260 291
imp 291 9260
imp 9262 89
imp 9261 9263
imp 9264 89
all 9265
imp 9266 89
imp 302 9267
imp 9268 89
= 298 163
imp 9270 89
all 9271
imp 9272 89
* 2844 824
* 5 9274
s 9275
+ 9276 1
= 9277 623
imp 9278 89
all 9279
imp 9280 89
+ 628 9275
= 142 9282
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
imp 9281 9287
imp 9288 89
imp 616 9289
imp 672 9290
all 9291
all 9292
imp 9293 691
imp 9294 89
imp 9295 89
imp 595 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
imp 9304 9241
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
= 5667 5
imp 9310 89
all 9311
imp 9312 89
imp 9309 9313
imp 9313 9309
imp 9315 89
imp 9314 9316
imp 9317 89
all 9318
imp 9319 89
imp 9273 9320
imp 9321 89
imp 2418 9322
imp 9269 9323
imp 9255 9324
imp 672 3658
all 9326
all 9327
imp 9328 691
imp 9329 89
imp 9330 89
imp 595 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
* 824 5
+ 17 9340
+ 51 4041
= 9341 9342
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
imp 9339 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
imp 9355 338
imp 338 9355
imp 9357 89
imp 9356 9358
imp 9359 89
all 9360
imp 9361 89
imp 443 9362
imp 9363 89
imp 4299 9350
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 9369 291
imp 291 9369
imp 9371 89
imp 9370 9372
imp 9373 89
all 9374
imp 9375 89
imp 302 9376
imp 9377 89
* 2973 2844
* 5 9379
s 9380
+ 9381 1
= 9382 623
imp 9383 89
all 9384
imp 9385 89
+ 628 9380
= 142 9387
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
imp 9386 9392
imp 9393 89
imp 616 9394
imp 672 9395
all 9396
all 9397
imp 9398 691
imp 9399 89
imp 9400 89
imp 595 9401
imp 9402 89
imp 9403 89
all 9404
imp 9405 89
imp 9406 89
all 9407
imp 9408 89
imp 9409 9350
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
imp 9414 943
imp 943 9414
imp 9416 89
imp 9415 9417
imp 9418 89
all 9419
imp 9420 89
imp 901 9421
imp 9422 89
imp 897 9423
imp 9378 9424
imp 9364 9425
all 9426
* 2844 5
+ 17 9428
* 2844 1
+ 51 9430
= 9429 9431
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
imp 9438 89
imp 4515 9439
imp 9440 89
imp 9441 89
all 9442
imp 9443 89
imp 9444 338
imp 338 9444
imp 9446 89
imp 9445 9447
imp 9448 89
all 9449
imp 9450 89
imp 443 9451
imp 9452 89
imp 789 9439
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
imp 9458 291
imp 291 9458
imp 9460 89
imp 9459 9461
imp 9462 89
all 9463
imp 9464 89
imp 302 9465
imp 9466 89
* 3120 759
* 5 9468
s 9469
+ 9470 1
= 9471 623
imp 9472 89
all 9473
imp 9474 89
+ 628 9469
= 142 9476
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
imp 9475 9481
imp 9482 89
imp 616 9483
imp 672 9484
all 9485
all 9486
imp 9487 691
imp 9488 89
imp 9489 89
imp 595 9490
imp 9491 89
imp 9492 89
all 9493
imp 9494 89
imp 9495 89
all 9496
imp 9497 89
imp 9498 9439
imp 9499 89
imp 9500 89
all 9501
imp 9502 89
imp 9503 943
imp 943 9503
imp 9505 89
imp 9504 9506
imp 9507 89
all 9508
imp 9509 89
imp 901 9510
imp 9511 89
imp 897 9512
imp 9467 9513
imp 9453 9514
all 9515
all 9516
* 2973 5
+ 17 9518
* 2973 1
+ 51 9520
= 9519 9521
imp 9522 89
all 9523
imp 9524 89
imp 9525 89
all 9526
imp 9527 89
imp 9528 89
imp 854 9529
imp 9530 89
imp 9531 89
all 9532
imp 9533 89
imp 9534 338
imp 338 9534
imp 9536 89
imp 9535 9537
imp 9538 89
all 9539
imp 9540 89
imp 443 9541
imp 9542 89
imp 789 9529
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
imp 9548 291
imp 291 9548
imp 9550 89
imp 9549 9551
imp 9552 89
all 9553
imp 9554 89
imp 302 9555
imp 9556 89
imp 932 9529
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 9562 943
imp 943 9562
imp 9564 89
imp 9563 9565
imp 9566 89
all 9567
imp 9568 89
imp 901 9569
imp 9570 89
imp 897 9571
imp 9557 9572
imp 9543 9573
all 9574
all 9575
all 9576
mp 1259 2614 2614
intro 9578
intro 9579
mp 1261 2614 9580
intro 9581
dne 9582
mp 960 2614 2614
intro 9584
intro 9585
mp 1258 9583 9586
intro 9587
dne 9588
spec 959 142 9589
spec 9577 127 9590
spec 9517 17 9591
spec 9427 5 9592
spec 9325 1 9593
intro 9594
intro 9595
gen 9596
gen 9597
gen 9598
gen 9599
gen 9600
mp 1978 9231 9601
intro 9602
imp 1940 1382
all 9604
all 9605
imp 9606 1959
imp 9607 89
imp 9608 89
imp 595 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
s 4027
+ 9618 1
= 9619 1945
imp 9620 89
all 9621
imp 9622 89
+ 1950 4027
= 17 9624
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
imp 9623 9629
imp 9630 89
imp 9631 89
imp 9606 9632
imp 9633 89
imp 9634 89
imp 595 9635
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
all 9641
imp 9642 89
imp 1409 9643
spec 1828 1 2614
spec 1827 0 9645
spec 9644 51 9646
spec 1449 1 2614
mp 1449 9647 9648
subst 9617 55 1 2885 9649
gen 9650
mp 1971 9603 9651
intro 9652
= 6875 142
imp 9654 89
all 9655
imp 9656 89
= 1135 3524
imp 9658 89
all 9659
imp 9660 89
+ 3529 553
= 17 9662
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
imp 9661 9667
imp 9668 89
imp 9669 89
imp 3523 9670
imp 9671 89
imp 9672 89
imp 595 9673
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
imp 1167 840
all 9682
all 9683
imp 9684 5021
imp 9685 89
imp 9686 89
imp 595 9687
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
all 9693
imp 9694 89
imp 9695 338
imp 9681 9696
imp 9657 9697
= 3492 553
imp 9699 89
all 9700
imp 9701 89
= 435 3613
imp 9703 89
all 9704
imp 9705 89
+ 3618 142
= 17 9707
imp 9708 89
all 9709
imp 9710 89
imp 9711 89
imp 9706 9712
imp 9713 89
imp 9714 89
imp 3612 9715
imp 9716 89
imp 9717 89
imp 595 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 3520 3202
all 9727
all 9728
= 480 3524
imp 9730 89
all 9731
imp 9732 89
+ 3529 127
= 17 9734
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
imp 9733 9739
imp 9740 89
imp 9741 89
imp 9729 9742
imp 9743 89
imp 9744 89
imp 595 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
imp 9753 291
imp 9726 9754
imp 9702 9755
all 9756
= 3497 127
imp 9758 89
all 9759
imp 9760 89
= 435 3693
imp 9762 89
all 9763
imp 9764 89
+ 3698 142
= 17 9766
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
imp 9765 9771
imp 9772 89
imp 9773 89
imp 3692 9774
imp 9775 89
imp 9776 89
imp 595 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
imp 964 3658
all 9786
all 9787
imp 9788 1081
imp 9789 89
imp 9790 89
imp 595 9791
imp 9792 89
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
all 9797
imp 9798 89
imp 9799 291
imp 9785 9800
imp 9761 9801
all 9802
all 9803
imp 1167 3743
all 9805
all 9806
imp 9807 1186
imp 9808 89
imp 9809 89
imp 595 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
imp 3771 291
imp 9818 9819
imp 147 9820
all 9821
all 9822
all 9823
spec 1917 142 2614
spec 9824 127 9825
spec 9804 17 9826
spec 9757 5 9827
spec 9698 1 9828
mp 147 9829 2614
mp 1197 9830 2614
mp 1910 9831 2614
mp 291 9178 9832
imp 9695 302
imp 4299 302
all 9835
spec 1922 142 2614
mp 1927 9837 2614
spec 9836 17 9838
spec 9834 1 9839
mp 1910 9840 2614
mp 302 7172 9841
mp 3860 9842 7174
intro 9843
mp 207 9833 9844
intro 9845
intro 9846
intro 9847
intro 9848
gen 9849
gen 9850
gen 9851
gen 9852
gen 9853
mp 1936 9653 9854
intro 9855
imp 668 302
all 9857
imp 1920 9858
all 9859
imp 1409 302
all 9861
ind 1920
imp 4939 1398
imp 9864 89
imp 9865 89
imp 595 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
imp 9874 259
spec 1411 5 2614
spec 9875 1 9876
mp 1409 9877 2614
subst 261 1 51 9878 4704
spec 107 51 2614
subst 302 51 1 9879 9880
intro 9881
gen 9882
mp 9862 9863 9883
subst 515 5 1835 5158 5621
spec 1458 1 2614
spec 1457 127 9886
imp 5032 302
spec 9888 1 2614
mp 1092 9889 5166
mp 302 9887 9890
mp 1529 9891 2614
subst 302 1835 5 9885 9892
mp 443 2614 9893
intro 9894
gen 9895
mp 1841 5082 9896
intro 9897
dne 9898
intro 9899
gen 9900
intro 9901
gen 9902
mp 9860 9884 9903
intro 9904
gen 9905
mp 1923 9856 9906
intro 9907
imp 4299 89
all 9909
imp 9339 89
all 9911
imp 9912 89
spec 1833 553 2614
spec 9913 1 9914
imp 9729 9670
imp 9916 89
imp 9917 89
imp 595 9918
imp 9919 89
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
s 8731
+ 9927 1
= 9928 3524
imp 9929 89
all 9930
imp 9931 89
+ 3529 8731
= 17 9933
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
imp 9932 9938
imp 9939 89
imp 9940 89
imp 9729 9941
imp 9942 89
imp 9943 89
imp 595 9944
imp 9945 89
imp 9946 89
all 9947
imp 9948 89
imp 9949 89
all 9950
imp 9951 89
imp 3609 3658
all 9953
all 9954
* 617 142
s 9956
+ 9957 1
= 9958 3613
imp 9959 89
all 9960
imp 9961 89
+ 3618 9956
= 17 9963
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
imp 9962 9968
imp 9969 89
imp 9970 89
imp 9955 9971
imp 9972 89
imp 9973 89
imp 595 9974
imp 9975 89
imp 9976 89
all 9977
imp 9978 89
imp 9979 89
all 9980
imp 9981 89
imp 9955 3627
imp 9983 89
imp 9984 89
imp 595 9985
imp 9986 89
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
all 9991
imp 9992 89
imp 9993 8459
imp 9982 9994
imp 3689 3743
all 9996
all 9997
imp 9998 9774
imp 9999 89
imp 10000 89
imp 595 10001
imp 10002 89
imp 10003 89
all 10004
imp 10005 89
imp 10006 89
all 10007
imp 10008 89
imp 9998 3707
imp 10010 89
imp 10011 89
imp 595 10012
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
imp 10020 119
imp 10009 10021
all 10022
imp 3814 999
imp 10024 89
imp 10025 89
imp 595 10026
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
imp 3825 119
imp 10034 10035
all 10036
all 10037
spec 1851 596 2614
spec 10038 142 10039
spec 10023 330 10040
spec 9995 17 10041
imp 1649 3658
all 10043
all 10044
= 9958 2452
imp 10046 89
all 10047
imp 10048 89
+ 2457 9956
= 17 10050
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
imp 10049 10055
imp 10056 89
imp 10057 89
imp 10045 10058
imp 10059 89
imp 10060 89
imp 595 10061
imp 10062 89
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
all 10067
imp 10068 89
+ 2844 617
= 184 10070
imp 10071 89
all 10072
imp 10073 89
imp 10074 3658
all 10075
all 10076
s 7648
+ 10078 1
+ 759 553
s 10080
* 10081 5
s 10082
= 10079 10083
imp 10084 89
all 10085
imp 10086 89
* 1 10083
+ 10088 7648
= 17 10089
imp 10090 89
all 10091
imp 10092 89
imp 10093 89
imp 10087 10094
imp 10095 89
imp 10096 89
imp 10077 10097
imp 10098 89
imp 10099 89
imp 595 10100
imp 10101 89
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
all 10106
imp 10107 89
imp 9799 10108
+ 2973 596
= 184 10110
imp 10111 89
all 10112
imp 10113 89
imp 10114 3743
all 10115
all 10116
s 6701
+ 10118 1
+ 824 142
s 10120
* 10121 5
s 10122
= 10119 10123
imp 10124 89
all 10125
imp 10126 89
* 1 10123
+ 10128 6701
= 17 10129
imp 10130 89
all 10131
imp 10132 89
imp 10133 89
imp 10127 10134
imp 10135 89
imp 10136 89
imp 10117 10137
imp 10138 89
imp 10139 89
imp 595 10140
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
imp 4515 10148
all 10149
= 3328 3613
imp 10151 89
all 10152
imp 10153 89
+ 3618 596
= 17 10155
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
imp 10154 10160
imp 10161 89
imp 10162 89
imp 3612 10163
imp 10164 89
imp 10165 89
imp 595 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 672 3797
all 10175
all 10176
imp 10177 691
imp 10178 89
imp 10179 89
imp 595 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
+ 3120 596
= 184 10189
imp 10190 89
all 10191
imp 10192 89
imp 10193 3797
all 10194
all 10195
+ 2844 142
s 10197
* 10198 5
s 10199
= 1863 10200
imp 10201 89
all 10202
imp 10203 89
* 1 10200
+ 10205 1861
= 17 10206
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
imp 10204 10211
imp 10212 89
imp 10213 89
imp 10196 10214
imp 10215 89
imp 10216 89
imp 595 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 10188 10225
all 10226
all 10227
imp 3718 10228
* 5 3278
s 10230
+ 10231 1
= 10232 623
imp 10233 89
all 10234
imp 10235 89
+ 628 10230
= 142 10237
imp 10238 89
all 10239
imp 10240 89
imp 10241 89
imp 10236 10242
imp 10243 89
imp 616 10244
imp 672 10245
all 10246
all 10247
imp 10248 691
imp 10249 89
imp 10250 89
imp 595 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 1857 10245
all 10260
all 10261
imp 10262 1881
imp 10263 89
imp 10264 89
imp 595 10265
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 10259 10273
all 10274
all 10275
imp 4515 10276
all 10277
spec 1898 596 2614
spec 10278 553 10279
spec 10229 127 10280
mp 10174 10281 2614
spec 10150 5 10282
spec 10109 1 10283
mp 4299 10284 2614
subst 10069 1617 142 2614 10285
mp 9952 10042 10286
mp 9926 10287 2614
= 330 330
= 2142 2140
imp 10290 89
spec 10291 1 2614
mp 10289 10292 5574
intro 10293
subst 1227 330 17 10288 10294
mp 2167 2614 10295
intro 10296
gen 10297
mp 9910 9915 10298
intro 10299
dne 10300
mp 334 2614 10301
intro 10302
gen 10303
mp 146 2614 10304
intro 10305
dne 10306
intro 10307
intro 10308
intro 10309
gen 10310
gen 10311
gen 10312
gen 10313
gen 10314
mp 1918 9908 10315
intro 10316
+ 703 597
= 184 10318
imp 10319 89
all 10320
imp 10321 89
imp 10322 775
all 10323
all 10324
+ 596 434
s 10326
* 10327 5
s 10328
= 1863 10329
imp 10330 89
all 10331
imp 10332 89
* 1 10329
+ 10334 1861
= 17 10335
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
imp 10333 10340
imp 10341 89
imp 10342 89
imp 10325 10343
imp 10344 89
imp 10345 89
imp 595 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
imp 5054 10354
all 10355
imp 1894 10356
all 10357
+ 617 0
= 184 10359
imp 10360 89
all 10361
imp 10362 89
imp 10363 980
all 10364
all 10365
s 2236
+ 10367 1
+ 553 0
s 10369
* 10370 5
s 10371
= 10368 10372
imp 10373 89
all 10374
imp 10375 89
* 1 10372
+ 10377 2236
= 17 10378
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
imp 10376 10383
imp 10384 89
imp 10385 89
imp 10366 10386
imp 10387 89
imp 10388 89
imp 595 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
imp 4961 10397
all 10398
ind 1894
+ 703 0
= 184 10401
imp 10402 89
all 10403
imp 10404 89
imp 10405 775
all 10406
all 10407
+ 596 0
s 10409
* 10410 5
s 10411
= 480 10412
imp 10413 89
all 10414
imp 10415 89
* 1 10412
+ 10417 127
= 17 10418
imp 10419 89
all 10420
imp 10421 89
imp 10422 89
imp 10416 10423
imp 10424 89
imp 10425 89
imp 10408 10426
imp 10427 89
imp 10428 89
imp 595 10429
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
all 10435
imp 10436 89
= 1 69
spec 2928 1 2929
mp 4961 10439 2614
subst 261 1 51 10440 4704
spec 53 5 2614
subst 5927 51 1 10441 10442
subst 10438 59 5 10443 2961
+ 17 0
= 1 6366
add0 17
law 10447
refl 10445
law 10449
subst 10446 10445 17 10448 10450
subst 2957 17 10445 10451 2614
subst 10437 5 59 10444 10452
intro 10453
gen 10454
mp 10399 10400 10455
imp 4977 840
all 10457
all 10458
imp 10459 4997
imp 10460 89
imp 10461 89
imp 595 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 1167 3202
all 10471
all 10472
imp 10473 5021
imp 10474 89
imp 10475 89
imp 595 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
all 10482
imp 10483 89
= 5 7685
imp 10485 89
imp 10484 10486
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
imp 10470 10491
= 5 7678
imp 10493 89
imp 9799 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 3216 10499
all 10500
spec 1845 142 2614
spec 10501 5 10502
spec 10492 1 10503
mp 5054 10504 2614
+ 759 2646
= 184 10506
imp 10507 89
all 10508
imp 10509 89
imp 10510 840
all 10511
all 10512
+ 1025 1
+ 617 554
s 10515
* 10516 5
s 10517
= 10514 10518
imp 10519 89
all 10520
imp 10521 89
* 1 10518
+ 10523 1024
= 17 10524
imp 10525 89
all 10526
imp 10527 89
imp 10528 89
imp 10522 10529
imp 10530 89
imp 10531 89
imp 10513 10532
imp 10533 89
imp 10534 89
imp 595 10535
imp 10536 89
imp 10537 89
all 10538
imp 10539 89
imp 10540 89
all 10541
imp 10542 89
+ 824 704
= 184 10544
imp 10545 89
all 10546
imp 10547 89
imp 10548 3202
all 10549
all 10550
s 10318
* 10552 5
s 10553
= 480 10554
imp 10555 89
all 10556
imp 10557 89
* 1 10554
+ 10559 127
= 17 10560
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
imp 10558 10565
imp 10566 89
imp 10567 89
imp 10551 10568
imp 10569 89
imp 10570 89
imp 595 10571
imp 10572 89
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
* 330 553
* 2140 596
= 10581 1
* 127 5069
* 142 1367
= 10584 2142
subst 515 5 5069 2614 5621
refl 10583
law 10587
subst 10585 5069 5 10586 10588
* 1 1799
= 1 10584
= 10584 1
* 1835 553
spec 5791 553 5793
= 10581 7685
refl 10580
law 10596
subst 10595 330 1835 5798 10597
= 1 10581
spec 5804 553 5805
subst 10599 10580 10583 10600 10597
subst 10592 10580 10593 10598 10601
subst 10592 10593 10590 10594 10602
subst 10591 10583 10590 10603 10588
subst 10582 10593 10590 10594 10598
subst 10582 10590 10583 10604 10605
subst 10582 10583 163 10589 10606
* 9956 759
s 10608
+ 10609 1
= 10610 2452
imp 10611 89
all 10612
imp 10613 89
+ 2457 10608
= 17 10615
imp 10616 89
all 10617
imp 10618 89
imp 10619 89
imp 10614 10620
imp 10621 89
imp 10622 89
imp 3922 10623
imp 10624 89
imp 10625 89
imp 595 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
s 148
+ 142 183
+ 553 127
s 10637
= 10638 1
+ 51 8344
+ 553 394
= 1 10641
= 10641 1
+ 51 17
+ 142 10644
+ 51 127
+ 553 10646
= 10647 1
+ 51 148
+ 51 10637
= 10650 298
spec 7790 17 7791
refl 10649
law 10653
subst 10651 148 8344 10652 10654
+ 553 298
+ 51 6875
= 10656 10657
spec 8035 51 8036
spec 10658 17 10659
subst 10648 10649 10640 10655 10660
= 10641 6875
= 394 1
+ 17 51
spec 8079 51 8080
+ 127 51
= 1 10666
= 10666 1
s 10445
s 6366
= 10670 208
refl 10669
law 10672
subst 10671 10445 17 10448 10673
addS 17 0
law 10675
subst 10668 10669 183 10674 10676
refl 10664
law 10678
subst 10667 10664 183 10677 10679
subst 10663 10664 10644 10665 10680
refl 10636
law 10682
subst 10662 183 10644 10681 10683
subst 10643 10645 10640 10661 10684
subst 10642 10636 10640 10685 10683
+ 8344 51
+ 127 553
+ 10688 51
= 10689 1
+ 51 142
+ 17 10691
+ 127 298
+ 51 128
= 10693 10694
+ 142 8
+ 5 143
= 10696 10697
all 10698
spec 34 17 2614
spec 10699 51 10700
spec 10695 142 10701
+ 142 51
+ 17 10703
+ 553 51
+ 127 10705
= 10706 128
spec 7790 51 7791
refl 10704
law 10709
subst 10707 10703 10691 10708 10710
+ 10688 1
+ 127 6875
= 10712 10713
= 8562 10696
all 10715
spec 23 17 2614
spec 10716 142 10717
spec 10714 51 10718
subst 10690 10704 10692 10711 10719
subst 10690 10692 10640 10702 10720
s 8344
= 1 10689
+ 8344 0
s 10724
+ 10688 0
s 10726
= 10727 208
add0 8344
law 10729
refl 10725
law 10731
subst 10728 10724 8344 10730 10732
addS 8344 0
law 10734
subst 10690 10725 10722 10733 10735
refl 10687
law 10737
subst 10723 10687 10722 10736 10738
= 10638 208
refl 10635
law 10741
subst 10740 148 8344 10652 10742
subst 10639 10722 10687 10739 10743
subst 10639 10687 10640 10721 10744
subst 10639 10640 10636 10686 10745
+ 759 617
= 184 10747
imp 10748 89
all 10749
imp 10750 89
imp 10751 840
all 10752
all 10753
+ 617 553
s 10755
* 10756 5
s 10757
= 9928 10758
imp 10759 89
all 10760
imp 10761 89
* 1 10758
+ 10763 8731
= 17 10764
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
imp 10762 10769
imp 10770 89
imp 10771 89
imp 10754 10772
imp 10773 89
imp 10774 89
imp 595 10775
imp 10776 89
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
+ 824 703
= 184 10784
imp 10785 89
all 10786
imp 10787 89
imp 10788 3202
all 10789
all 10790
s 1853
* 10792 5
s 10793
= 480 10794
imp 10795 89
all 10796
imp 10797 89
* 1 10794
+ 10799 127
= 17 10800
imp 10801 89
all 10802
imp 10803 89
imp 10804 89
imp 10798 10805
imp 10806 89
imp 10807 89
imp 10791 10808
imp 10809 89
imp 10810 89
imp 595 10811
imp 10812 89
imp 10813 89
all 10814
imp 10815 89
imp 10816 89
all 10817
imp 10818 89
s 10784
= 184 10820
imp 10821 89
all 10822
imp 10823 89
imp 10824 3202
all 10825
all 10826
s 8159
+ 10828 1
s 10792
* 10830 5
s 10831
= 10829 10832
imp 10833 89
all 10834
imp 10835 89
* 1 10832
+ 10837 8159
= 17 10838
imp 10839 89
all 10840
imp 10841 89
imp 10842 89
imp 10836 10843
imp 10844 89
imp 10845 89
imp 10827 10846
imp 10847 89
imp 10848 89
imp 595 10849
imp 10850 89
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
imp 10819 10857
imp 601 3658
all 10859
all 10860
* 127 824
s 10862
+ 10863 1
= 10864 643
imp 10865 89
all 10866
imp 10867 89
+ 648 10862
= 17 10869
imp 10870 89
all 10871
imp 10872 89
imp 10873 89
imp 10868 10874
imp 10875 89
imp 10876 89
imp 10861 10877
imp 10878 89
imp 10879 89
imp 595 10880
imp 10881 89
imp 10882 89
all 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
imp 9339 10888
all 10889
spec 1828 553 2614
spec 10890 148 10891
spec 10858 330 10892
= 10079 10794
imp 10894 89
all 10895
imp 10896 89
+ 10799 7648
= 17 10898
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
imp 10897 10903
imp 10904 89
imp 10905 89
imp 10791 10906
imp 10907 89
imp 10908 89
imp 595 10909
imp 10910 89
imp 10911 89
all 10912
imp 10913 89
imp 10914 89
all 10915
imp 10916 89
imp 10484 10917
spec 10918 1 2614
mp 5068 10919 2614
mp 10783 10893 10920
subst 10634 10635 10636 10746 10921
subst 10579 10580 163 10607 10922
intro 10923
mp 5070 2614 2614
intro 10925
intro 10926
mp 5072 2614 10927
intro 10928
dne 10929
mp 5070 10924 10930
intro 10931
mp 5068 2614 2614
intro 10933
intro 10934
mp 5072 2614 10935
intro 10936
dne 10937
mp 5068 10932 10938
intro 10939
mp 5073 10940 2614
mp 10543 2614 10941
intro 10942
gen 10943
mp 5075 10505 10944
intro 10945
dne 10946
intro 10947
gen 10948
intro 10949
gen 10950
mp 10358 10456 10951
intro 10952
gen 10953
gen 10954
gen 10955
mp 1899 10317 10956
intro 10957
= 435 4983
imp 10959 89
all 10960
imp 10961 89
+ 4988 142
= 17 10963
imp 10964 89
all 10965
imp 10966 89
imp 10967 89
imp 10962 10968
imp 10969 89
imp 10970 89
imp 4980 10971
imp 10972 89
imp 10973 89
imp 595 10974
imp 10975 89
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
all 10980
imp 10981 89
imp 5008 119
imp 10982 10983
all 10984
all 10985
imp 1850 10986
all 10987
imp 9874 119
imp 4950 10989
all 10990
all 10991
ind 1850
spec 4962 1 4963
mp 9874 10994 2614
subst 261 1 51 10995 4704
subst 2252 51 1 10996 4965
intro 10997
intro 10998
gen 10999
gen 11000
mp 10992 10993 11001
= 17 4030
imp 11003 89
imp 5032 11004
imp 11005 89
imp 11006 89
all 11007
= 480 1138
imp 11009 89
all 11010
imp 11011 89
+ 1143 127
= 17 11013
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
imp 11012 11018
imp 11019 89
imp 11020 89
imp 1134 11021
imp 11022 89
imp 11023 89
imp 595 11024
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 3523 9742
imp 11033 89
imp 11034 89
imp 595 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
all 11041
imp 11042 89
imp 11043 5071
imp 11044 89
imp 11045 89
all 11046
imp 11047 89
imp 11032 11048
imp 964 3202
all 11050
all 11051
imp 11052 1081
imp 11053 89
imp 11054 89
imp 595 11055
imp 11056 89
imp 11057 89
all 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
imp 11063 10486
imp 11064 89
imp 11065 89
all 11066
imp 11067 89
imp 3115 11068
all 11069
spec 1845 127 2614
spec 11070 17 11071
spec 11049 5 11072
mp 10982 11073 2614
= 17 5069
imp 11075 89
imp 11043 11076
imp 11077 89
imp 11078 89
all 11079
= 435 1138
imp 11081 89
all 11082
imp 11083 89
+ 1143 142
= 17 11085
imp 11086 89
all 11087
imp 11088 89
imp 11089 89
imp 11084 11090
imp 11091 89
imp 11092 89
imp 1134 11093
imp 11094 89
imp 11095 89
imp 595 11096
imp 11097 89
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
all 11102
imp 11103 89
= 184 2775
imp 11105 89
all 11106
imp 11107 89
imp 11108 840
all 11109
all 11110
s 2646
* 11112 5
s 11113
= 480 11114
imp 11115 89
all 11116
imp 11117 89
* 1 11114
+ 11119 127
= 17 11120
imp 11121 89
all 11122
imp 11123 89
imp 11124 89
imp 11118 11125
imp 11126 89
imp 11127 89
imp 11111 11128
imp 11129 89
imp 11130 89
imp 595 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
all 11137
imp 11138 89
imp 3638 10486
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
imp 11139 11144
spec 10501 127 10502
spec 11145 5 11146
mp 11104 11147 2614
= 127 17
= 7659 1
mp 11075 2614 2614
intro 11151
intro 11152
mp 11077 2614 11153
intro 11154
dne 11155
subst 574 17 5069 11156 3990
= 7659 7685
= 435 3524
imp 11159 89
all 11160
imp 11161 89
+ 3529 142
= 17 11163
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
imp 11162 11168
imp 11169 89
imp 11170 89
imp 3523 11171
imp 11172 89
imp 11173 89
imp 595 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
= 1135 3613
imp 11183 89
all 11184
imp 11185 89
+ 3618 553
= 17 11187
imp 11188 89
all 11189
imp 11190 89
imp 11191 89
imp 11186 11192
imp 11193 89
imp 11194 89
imp 3612 11195
imp 11196 89
imp 11197 89
imp 595 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
all 11204
imp 11205 89
imp 3638 2252
imp 11206 11207
imp 3718 119
imp 9785 11209
all 11210
spec 11211 5 2614
spec 11208 1 11212
= 127 1419
imp 11214 89
imp 11182 11215
mp 11182 2614 2614
intro 11217
intro 11218
mp 11216 2614 11219
intro 11220
dne 11221
mp 11182 11213 11222
mp 11043 2614 2614
intro 11224
intro 11225
mp 11077 2614 11226
intro 11227
dne 11228
mp 11043 11223 11229
refl 1419
law 11231
subst 11158 5 1 11230 11232
subst 11150 5069 17 11157 11233
mp 11214 2614 2614
intro 11235
intro 11236
mp 11216 2614 11237
intro 11238
dne 11239
subst 8675 1419 17 11234 11240
mp 11149 2614 11241
intro 11242
gen 11243
mp 11080 11148 11244
intro 11245
dne 11246
mp 37 2614 11247
intro 11248
gen 11249
mp 11008 11074 11250
intro 11251
dne 11252
intro 11253
intro 11254
gen 11255
gen 11256
intro 11257
gen 11258
mp 10988 11002 11259
gen 11260
mp 1852 10958 11261
intro 11262
imp 11008 89
= 127 5069
imp 11265 89
imp 11043 11266
imp 11267 89
imp 11268 89
all 11269
imp 11270 89
* 554 17
s 11272
= 7 11273
imp 11274 89
all 11275
imp 11276 89
* 1 11273
+ 11278 5
= 127 11279
imp 11280 89
all 11281
imp 11282 89
imp 11283 89
imp 11277 11284
imp 11285 89
imp 11286 89
all 11287
= 553 609
imp 11289 89
all 11290
imp 11291 89
imp 11292 89
imp 607 11293
imp 11294 89
imp 11295 89
all 11296
imp 11297 89
all 11298
spec 1507 5 2614
spec 11299 1 11300
spec 1505 127 11301
= 142 7685
imp 11303 89
imp 3638 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
spec 11307 1 2614
= 142 588
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
imp 586 11315
imp 11316 89
= 596 609
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
imp 607 11322
imp 11323 89
= 596 767
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
imp 766 11329
imp 11330 89
imp 11324 11331
imp 1167 11332
all 11333
all 11334
= 184 1172
imp 11336 89
all 11337
imp 11338 89
+ 1177 17
= 142 11340
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
imp 11339 11345
imp 11346 89
imp 11347 89
imp 11335 11348
imp 11349 89
imp 11350 89
imp 11317 11351
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
spec 11041 17 2614
= 250 3468
imp 11358 89
all 11359
imp 11360 89
* 1 3468
+ 11362 51
= 127 11363
imp 11364 89
all 11365
imp 11366 89
imp 11367 89
imp 11361 11368
imp 11369 89
* 621 142
s 11371
= 967 11372
imp 11373 89
all 11374
imp 11375 89
* 1 11372
+ 11377 965
= 553 11378
imp 11379 89
all 11380
imp 11381 89
imp 11382 89
imp 11376 11383
imp 11384 89
imp 1788 11385
imp 964 11386
all 11387
all 11388
imp 11389 11287
imp 11390 89
imp 11391 89
imp 11370 11392
imp 11393 89
spec 11354 5 2614
mp 11370 2614 2614
= 480 704
imp 11397 89
all 11398
imp 11399 89
= 7 1545
imp 11401 89
all 11402
imp 11403 89
* 1 1545
+ 11405 5
= 596 11406
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
imp 11404 11411
imp 11412 89
* 399 553
s 11414
= 762 11415
imp 11416 89
all 11417
imp 11418 89
* 1 11415
+ 11420 760
= 596 11421
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
imp 11419 11426
imp 11427 89
imp 11413 11428
imp 11400 11429
* 621 596
s 11431
= 827 11432
imp 11433 89
all 11434
imp 11435 89
* 1 11432
+ 11437 825
= 617 11438
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
imp 11436 11443
imp 11444 89
imp 1664 11445
imp 11108 11446
all 11447
spec 11448 5 2614
spec 11430 1 11449
= 3497 2646
imp 11451 89
all 11452
imp 11453 89
= 8333 5
imp 11455 89
all 11456
imp 11457 89
imp 11458 2719
imp 6678 11459
= 435 17
imp 11461 89
all 11462
imp 11463 89
imp 123 3439
imp 11464 11465
all 11466
spec 140 6 2614
spec 11467 596 11468
spec 11460 597 11469
mp 964 11470 2614
spec 117 596 2614
mp 11454 11471 11472
mp 4977 11450 11473
mp 1788 11474 2614
intro 11475
intro 11476
gen 11477
gen 11478
mp 11389 2614 11479
mp 11286 11480 2614
intro 11481
mp 11391 11396 11482
intro 11483
mp 11394 11395 11484
intro 11485
mp 11356 11357 11486
intro 11487
mp 11043 2614 11488
* 4981 17
s 11490
= 1369 11491
imp 11492 89
all 11493
imp 11494 89
* 1 11491
+ 11496 1367
= 127 11497
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
imp 11495 11502
imp 11503 89
= 435 11491
imp 11505 89
all 11506
imp 11507 89
+ 11496 142
= 127 11509
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
imp 11508 11514
imp 11515 89
* 1136 127
s 11517
= 1135 11518
imp 11519 89
all 11520
imp 11521 89
* 1 11518
+ 11523 553
= 142 11524
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
imp 11522 11529
imp 11530 89
= 7 11518
imp 11532 89
all 11533
imp 11534 89
+ 11523 5
= 142 11536
imp 11537 89
all 11538
imp 11539 89
imp 11540 89
imp 11535 11541
imp 11542 89
imp 11543 8675
imp 11531 11544
* 11112 142
s 11546
= 184 11547
imp 11548 89
all 11549
imp 11550 89
* 1 11547
+ 11552 17
= 553 11553
imp 11554 89
all 11555
imp 11556 89
imp 11557 89
imp 11551 11558
imp 11559 89
= 7 11547
imp 11561 89
all 11562
imp 11563 89
+ 11552 5
= 553 11565
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
imp 11564 11570
imp 11571 89
imp 11572 119
imp 11560 11573
all 11574
= 184 1545
imp 11576 89
all 11577
imp 11578 89
+ 11405 17
= 596 11580
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
imp 11579 11585
imp 11586 89
imp 11413 119
imp 11587 11588
all 11589
all 11590
= 617 1336
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
imp 1334 11596
imp 11597 89
= 617 1348
imp 11599 89
all 11600
imp 11601 89
imp 11602 89
imp 1347 11603
imp 11604 89
imp 11605 119
imp 11598 11606
all 11607
all 11608
all 11609
spec 1361 17 2614
spec 11610 5 11611
spec 11591 434 11612
spec 11575 127 11613
spec 11545 5069 11614
mp 11516 11615 2614
= 1135 554
imp 11617 89
all 11618
imp 11619 89
= 3328 597
imp 11621 89
all 11622
imp 11623 89
* 597 127
s 11625
= 7 11626
imp 11627 89
all 11628
imp 11629 89
* 1 11626
+ 11631 5
= 142 11632
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
imp 11630 11637
imp 11638 89
= 620 11518
imp 11640 89
all 11641
imp 11642 89
+ 11523 618
= 142 11644
imp 11645 89
all 11646
imp 11647 89
imp 11648 89
imp 11643 11649
imp 11650 89
imp 11639 11651
imp 11624 11652
imp 4977 11386
all 11654
spec 11655 142 2614
spec 11653 1 11656
spec 107 434 2614
mp 11620 11657 11658
mp 11286 11659 2614
mp 11504 11616 11660
mp 11265 11489 11661
intro 11662
mp 11268 11310 11663
intro 11664
mp 11309 2614 11665
intro 11666
gen 11667
mp 11288 11302 11668
intro 11669
dne 11670
intro 11671
mp 656 2614 2614
intro 11673
intro 11674
mp 658 2614 11675
intro 11676
dne 11677
mp 656 11672 11678
intro 11679
mp 640 2614 2614
intro 11681
intro 11682
mp 658 2614 11683
intro 11684
dne 11685
mp 640 11680 11686
intro 11687
mp 659 2614 2614
intro 11689
intro 11690
mp 661 2614 11691
intro 11692
dne 11693
mp 659 11688 11694
intro 11695
mp 595 2614 2614
intro 11697
intro 11698
mp 661 2614 11699
intro 11700
dne 11701
mp 595 11696 11702
intro 11703
mp 662 11704 2614
mp 11271 2614 11705
intro 11706
gen 11707
mp 664 2614 11708
intro 11709
dne 11710
mp 11264 2614 11711
intro 11712
gen 11713
mp 667 2614 11714
intro 11715
dne 11716
intro 11717
gen 11718
gen 11719
gen 11720
mp 1846 11263 11721
intro 11722
imp 668 89
all 11724
imp 11725 89
imp 1832 11726
all 11727
imp 1409 89
all 11729
imp 11730 89
ind 1832
spec 11729 51 2614
mp 1449 11733 9648
intro 11734
mp 11731 11732 11735
imp 5008 89
all 11737
imp 11738 89
spec 11737 5295 2614
s 5095
+ 11741 1
= 11742 4983
imp 11743 89
all 11744
imp 11745 89
+ 4988 5095
= 17 11747
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
imp 11746 11752
imp 11753 89
imp 11754 89
imp 4980 11755
imp 11756 89
imp 11757 89
imp 595 11758
imp 11759 89
imp 11760 89
all 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
imp 1092 11766
s 7727
+ 11768 1
= 11769 643
imp 11770 89
all 11771
imp 11772 89
+ 648 7727
= 17 11774
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
imp 11773 11779
imp 11780 89
imp 11781 89
imp 5043 11782
imp 11783 89
imp 11784 89
imp 595 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 789 11793
all 11794
spec 1828 17 2614
spec 11795 5 11796
spec 11767 1 11797
mp 702 11798 2614
mp 1825 11740 11799
intro 11800
mp 11739 2614 11801
intro 11802
gen 11803
mp 1831 2614 11804
intro 11805
dne 11806
intro 11807
gen 11808
mp 11728 11736 11809
gen 11810
mp 1834 11723 11811
intro 11812
s 5370
+ 11814 1
= 11815 4983
imp 11816 89
all 11817
imp 11818 89
+ 4988 5370
= 17 11820
imp 11821 89
all 11822
imp 11823 89
imp 11824 89
imp 11819 11825
imp 11826 89
imp 11827 89
imp 4980 11828
imp 11829 89
imp 11830 89
imp 595 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
s 5465
+ 11840 1
= 11841 1138
imp 11842 89
all 11843
imp 11844 89
+ 1143 5465
= 17 11846
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
imp 11845 11851
imp 11852 89
imp 11853 89
imp 1134 11854
imp 11855 89
imp 11856 89
imp 595 11857
imp 11858 89
imp 11859 89
all 11860
imp 11861 89
imp 11862 89
all 11863
imp 11864 89
= 7 1542
imp 11866 89
all 11867
imp 11868 89
* 1 1542
+ 11870 5
= 596 11871
imp 11872 89
all 11873
imp 11874 89
imp 11875 89
imp 11869 11876
imp 11877 89
imp 11878 616
imp 1131 11879
all 11880
all 11881
imp 11882 89
imp 11853 11883
imp 11884 89
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
all 11889
imp 1664 616
imp 11108 11891
all 11892
all 11893
imp 11894 89
imp 11127 11895
imp 11896 89
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
all 11901
imp 11902 89
= 759 1734
imp 11904 89
all 11905
imp 11906 89
imp 11907 89
imp 1732 11908
imp 11909 89
imp 11910 616
imp 672 11911
all 11912
all 11913
imp 11914 89
imp 690 11915
imp 11916 89
imp 11917 89
all 11918
imp 11919 89
imp 11920 89
all 11921
imp 11922 89
all 11923
all 11924
spec 1757 5 2614
spec 11925 1 11926
spec 1755 394 11927
spec 11903 2367 11928
* 596 703
s 11930
+ 11931 1
= 11932 11114
imp 11933 89
all 11934
imp 11935 89
+ 11119 11930
= 17 11937
imp 11938 89
all 11939
imp 11940 89
imp 11941 89
imp 11936 11942
imp 11943 89
imp 11944 89
imp 11111 11945
imp 11946 89
imp 11947 89
imp 595 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
all 11954
imp 11955 89
= 184 2805
imp 11957 89
all 11958
imp 11959 89
imp 11960 3202
all 11961
all 11962
* 617 759
s 11964
+ 11965 1
s 704
* 11967 5
s 11968
= 11966 11969
imp 11970 89
all 11971
imp 11972 89
* 1 11969
+ 11974 11964
= 17 11975
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
imp 11973 11980
imp 11981 89
imp 11982 89
imp 11963 11983
imp 11984 89
imp 11985 89
imp 595 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
= 127 588
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
imp 586 11999
imp 12000 89
= 553 832
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
imp 831 12006
imp 12007 89
imp 11295 12008
imp 11108 12009
all 12010
all 12011
= 127 11937
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
imp 11936 12017
imp 12018 89
imp 12019 89
imp 12012 12020
imp 12021 89
imp 12022 89
imp 12001 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
spec 11992 5 2614
spec 12026 1 2614
* 51 127
s 12031
= 250 12032
imp 12033 89
all 12034
imp 12035 89
* 1 12032
+ 12037 51
= 142 12038
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
imp 12036 12043
imp 12044 89
= 298 597
imp 12046 89
all 12047
imp 12048 89
= 298 2646
imp 12050 89
all 12051
imp 12052 89
= 7 3459
imp 12054 89
all 12055
imp 12056 89
* 1 3459
+ 12058 5
= 553 12059
imp 12060 89
all 12061
imp 12062 89
imp 12063 89
imp 12057 12064
imp 12065 89
= 7 3468
imp 12067 89
all 12068
imp 12069 89
+ 11362 5
= 127 12071
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
imp 12070 12076
imp 12077 89
imp 12066 12078
imp 12053 12079
spec 11881 0 2614
spec 12080 51 12081
spec 1454 553 2614
mp 12049 12082 12083
mp 12045 12084 2614
mp 595 2614 12085
= 5 617
imp 12087 89
* 621 553
s 12089
= 762 12090
imp 12091 89
all 12092
imp 12093 89
* 1 12090
+ 12095 760
= 596 12096
imp 12097 89
all 12098
imp 12099 89
imp 12100 89
imp 12094 12101
imp 12102 89
+ 621 1
= 12104 704
imp 12105 89
all 12106
imp 12107 89
= 400 2775
imp 12109 89
all 12110
imp 12111 89
* 399 596
s 12113
= 7 12114
imp 12115 89
all 12116
imp 12117 89
* 1 12114
+ 12119 5
= 617 12120
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
imp 12118 12125
imp 12126 89
* 399 142
s 12128
= 7 12129
imp 12130 89
all 12131
imp 12132 89
* 1 12129
+ 12134 5
= 553 12135
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
imp 12133 12140
imp 12141 89
imp 12127 12142
imp 12112 12143
imp 1741 11878
imp 11960 12145
all 12146
spec 12147 6 2614
spec 12144 8052 12148
= 400 6
imp 12150 89
all 12151
imp 12152 89
imp 2719 12153
spec 190 6 2614
spec 12154 617 12155
mp 1167 12156 2614
mp 12108 12149 12157
* 394 596
s 12159
= 7 12160
imp 12161 89
all 12162
imp 12163 89
* 1 12160
+ 12165 5
= 617 12166
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
imp 12164 12171
imp 12172 89
= 827 12114
imp 12174 89
all 12175
imp 12176 89
+ 12119 825
= 617 12178
imp 12179 89
all 12180
imp 12181 89
imp 12182 89
imp 12177 12183
imp 12184 89
imp 12173 12185
imp 6700 12186
* 621 617
s 12188
= 3189 12189
imp 12190 89
all 12191
imp 12192 89
* 1 12189
+ 12194 3187
= 703 12195
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
imp 12193 12200
imp 12201 89
imp 1741 12202
imp 3609 12203
all 12204
spec 12205 5 2614
spec 12187 1 12206
mp 1167 12207 2614
all 12147
= 184 2845
imp 12210 89
all 12211
imp 12212 89
imp 12213 1774
all 12214
all 12215
= 480 2775
imp 12217 89
all 12218
imp 12219 89
imp 1355 12173
imp 12220 12221
imp 12216 12222
= 184 2974
imp 12224 89
all 12225
imp 12226 89
* 183 759
s 12228
= 7 12229
imp 12230 89
all 12231
imp 12232 89
* 1 12229
+ 12234 5
= 824 12235
imp 12236 89
all 12237
imp 12238 89
imp 12239 89
imp 12233 12240
imp 12241 89
imp 12242 1741
imp 12227 12243
all 12244
all 12245
imp 11878 1741
imp 11960 12247
imp 12246 12248
all 12249
* 183 824
s 12251
= 7 12252
imp 12253 89
all 12254
imp 12255 89
* 1 12252
+ 12257 5
= 2844 12258
imp 12259 89
all 12260
imp 12261 89
imp 12262 89
imp 12256 12263
imp 12264 89
imp 12265 1773
imp 1649 12266
all 12267
all 12268
imp 1664 1773
imp 1781 12270
imp 12269 12271
all 12272
all 12273
* 183 2844
s 12275
= 7 12276
imp 12277 89
all 12278
imp 12279 89
* 1 12276
+ 12281 5
= 2973 12282
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
imp 12280 12287
imp 12288 89
= 824 1657
imp 12290 89
all 12291
imp 12292 89
imp 12293 89
imp 1655 12294
imp 12295 89
imp 12289 12296
imp 1649 12297
all 12298
all 12299
= 703 1705
imp 12301 89
all 12302
imp 12303 89
imp 12304 89
imp 1703 12305
imp 12306 89
imp 12307 12242
imp 1781 12308
imp 12300 12309
all 12310
all 12311
all 12312
* 183 2973
s 12314
= 7 12315
imp 12316 89
all 12317
imp 12318 89
* 1 12315
+ 12320 5
= 3120 12321
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
imp 12319 12326
imp 12327 89
imp 12328 1664
imp 1649 12329
all 12330
all 12331
imp 1788 12265
imp 1781 12333
imp 12332 12334
all 12335
all 12336
all 12337
all 12338
= 3221 1766
imp 12340 89
all 12341
imp 12342 89
imp 12343 89
imp 1764 12344
imp 12345 89
imp 12346 1664
imp 1649 12347
all 12348
all 12349
= 2973 1657
imp 12351 89
all 12352
imp 12353 89
imp 12354 89
imp 1655 12355
imp 12356 89
imp 1788 12357
imp 1781 12358
imp 12350 12359
all 12360
all 12361
all 12362
all 12363
all 12364
spec 1797 553 2614
spec 12365 142 12366
spec 12339 127 12367
spec 12313 17 12368
spec 12274 2646 12369
spec 12250 5 12370
spec 12223 1 12371
mp 12209 12372 2614
mp 1131 12373 2614
mp 616 12374 2614
mp 11878 12208 12375
mp 12103 12158 12376
intro 12377
= 25 703
imp 12379 89
all 12380
imp 12381 89
imp 2253 2719
imp 136 12383
spec 225 5 2614
spec 12384 617 12385
spec 4743 617 4744
mp 1131 12387 2614
mp 12382 12386 12388
mp 12088 12389 2614
mp 1167 12378 12390
mp 774 2614 12391
intro 12392
* 17 824
s 12394
+ 12395 1
s 6
* 12397 142
s 12398
= 12396 12399
imp 12400 89
all 12401
imp 12402 89
* 1 12399
+ 12404 12394
= 553 12405
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
imp 12403 12410
imp 12411 89
subst 515 5 617 2614 5621
s 2775
* 12414 142
s 12415
= 827 12416
imp 12417 89
all 12418
imp 12419 89
* 1 12416
+ 12421 825
= 553 12422
imp 12423 89
all 12424
imp 12425 89
imp 12426 89
imp 12420 12427
imp 12428 89
* 704 127
s 12430
= 7 12431
imp 12432 89
all 12433
imp 12434 89
* 1 12431
+ 12436 5
= 142 12437
imp 12438 89
all 12439
imp 12440 89
imp 12441 89
imp 12435 12442
imp 12443 89
= 3923 12431
imp 12445 89
all 12446
imp 12447 89
+ 12436 617
= 142 12449
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
imp 12448 12454
imp 12455 89
* 2775 142
s 12457
= 3553 12458
imp 12459 89
all 12460
imp 12461 89
* 1 12458
+ 12463 703
= 553 12464
imp 12465 89
all 12466
imp 12467 89
imp 12468 89
imp 12462 12469
imp 12470 89
= 7 12458
imp 12472 89
all 12473
imp 12474 89
+ 12463 5
= 553 12476
imp 12477 89
all 12478
imp 12479 89
imp 12480 89
imp 12475 12481
imp 12482 89
imp 12483 3873
imp 12471 12484
* 2805 553
s 12486
= 184 12487
imp 12488 89
all 12489
imp 12490 89
* 1 12487
+ 12492 17
= 596 12493
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
imp 12491 12498
imp 12499 89
= 7 12487
imp 12501 89
all 12502
imp 12503 89
+ 12492 5
= 596 12505
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
imp 12504 12510
imp 12511 89
imp 12512 119
imp 12500 12513
all 12514
= 184 12160
imp 12516 89
all 12517
imp 12518 89
+ 12165 17
= 617 12520
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
imp 12519 12525
imp 12526 89
imp 12173 119
imp 12527 12528
all 12529
all 12530
= 703 1336
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
imp 1334 12536
imp 12537 89
= 703 1348
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
imp 1347 12543
imp 12544 89
imp 12545 119
imp 12538 12546
all 12547
all 12548
all 12549
spec 1361 127 2614
spec 12550 17 12551
spec 12531 617 12552
spec 12515 596 12553
spec 12485 1 12554
* 704 553
s 12556
= 3923 12557
imp 12558 89
all 12559
imp 12560 89
* 1 12557
+ 12562 617
= 596 12563
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
imp 12561 12568
imp 12569 89
= 3553 704
imp 12571 89
all 12572
imp 12573 89
= 3581 2775
imp 12575 89
all 12576
imp 12577 89
* 2775 596
s 12579
= 7 12580
imp 12581 89
all 12582
imp 12583 89
* 1 12580
+ 12585 5
= 617 12586
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
imp 12584 12591
imp 12592 89
imp 12593 12483
imp 12578 12594
spec 12147 617 2614
spec 12595 596 12596
spec 107 2646 2614
mp 12574 12597 12598
mp 12570 12599 2614
mp 12456 12555 12600
= 184 1582
imp 12602 89
all 12603
imp 12604 89
* 1 1582
+ 12606 17
= 553 12607
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
imp 12605 12612
imp 12613 89
subst 12614 5 617 2614 2614
mp 12444 12601 12615
subst 12429 596 1 12616 2614
subst 12412 617 5 12413 12617
mp 774 2614 12618
intro 12619
mp 12088 12393 12620
intro 12621
dne 12622
intro 12623
intro 12624
gen 12625
gen 12626
mp 1134 2614 12627
mp 11853 12628 2614
intro 12629
mp 11856 12086 12630
intro 12631
mp 11859 12030 12632
intro 12633
mp 12028 12029 12634
intro 12635
intro 12636
mp 11882 2614 2614
intro 12638
intro 12639
mp 11884 2614 12640
intro 12641
dne 12642
mp 11882 12637 12643
intro 12644
mp 11853 2614 2614
intro 12646
intro 12647
mp 11884 2614 12648
intro 12649
dne 12650
mp 11853 12645 12651
intro 12652
mp 11885 12653 2614
mp 11994 2614 12654
intro 12655
gen 12656
mp 11887 2614 12657
intro 12658
dne 12659
mp 11956 2614 12660
intro 12661
gen 12662
mp 11890 11929 12663
intro 12664
dne 12665
intro 12666
mp 690 2614 2614
intro 12668
intro 12669
mp 692 2614 12670
intro 12671
dne 12672
mp 690 12667 12673
intro 12674
mp 675 2614 2614
intro 12676
intro 12677
mp 692 2614 12678
intro 12679
dne 12680
mp 675 12675 12681
intro 12682
mp 693 2614 2614
intro 12684
intro 12685
mp 695 2614 12686
intro 12687
dne 12688
mp 693 12683 12689
intro 12690
mp 695 2614 11699
intro 12692
dne 12693
mp 595 12691 12694
intro 12695
mp 696 12696 2614
mp 11865 2614 12697
intro 12698
gen 12699
mp 698 2614 12700
intro 12701
dne 12702
mp 11839 2614 12703
intro 12704
gen 12705
mp 701 2614 12706
intro 12707
dne 12708
intro 12709
gen 12710
gen 12711
gen 12712
mp 1829 11813 12713
intro 12714
* 394 617
s 12716
= 7 12717
imp 12718 89
all 12719
imp 12720 89
* 1 12717
+ 12722 5
= 703 12723
imp 12724 89
all 12725
imp 12726 89
imp 12727 89
imp 12721 12728
imp 12729 89
imp 12730 89
all 12731
imp 1773 89
all 12733
imp 12734 89
= 824 609
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
imp 607 12740
imp 12741 89
imp 12742 89
all 12743
imp 12744 89
all 12745
spec 1507 596 2614
spec 12746 553 12747
spec 12735 5 12748
= 184 12717
imp 12750 89
all 12751
imp 12752 89
+ 12722 17
= 703 12754
imp 12755 89
all 12756
imp 12757 89
imp 12758 89
imp 12753 12759
imp 12760 89
* 434 703
s 12762
= 7 12763
imp 12764 89
all 12765
imp 12766 89
* 1 12763
+ 12768 5
= 759 12769
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
imp 12767 12774
imp 12775 89
* 434 596
s 12777
= 184 12778
imp 12779 89
all 12780
imp 12781 89
* 1 12778
+ 12783 17
= 617 12784
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
imp 12782 12789
imp 12790 89
= 7 12778
imp 12792 89
all 12793
imp 12794 89
+ 12783 5
= 617 12796
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
imp 12795 12801
imp 12802 89
imp 12803 119
imp 12791 12804
* 554 617
s 12806
= 184 12807
imp 12808 89
all 12809
imp 12810 89
* 1 12807
+ 12812 17
= 703 12813
imp 12814 89
all 12815
imp 12816 89
imp 12817 89
imp 12811 12818
imp 12819 89
= 7 12807
imp 12821 89
all 12822
imp 12823 89
+ 12812 5
= 703 12825
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
imp 12824 12830
imp 12831 89
imp 12832 119
imp 12820 12833
all 12834
* 394 703
s 12836
= 184 12837
imp 12838 89
all 12839
imp 12840 89
* 1 12837
+ 12842 17
= 759 12843
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
imp 12841 12848
imp 12849 89
= 7 12837
imp 12851 89
all 12852
imp 12853 89
+ 12842 5
= 759 12855
imp 12856 89
all 12857
imp 12858 89
imp 12859 89
imp 12854 12860
imp 12861 89
imp 12862 119
imp 12850 12863
all 12864
all 12865
= 824 1336
imp 12867 89
all 12868
imp 12869 89
imp 12870 89
imp 1334 12871
imp 12872 89
= 824 1348
imp 12874 89
all 12875
imp 12876 89
imp 12877 89
imp 1347 12878
imp 12879 89
imp 12880 119
imp 12873 12881
all 12882
all 12883
all 12884
spec 1361 553 2614
spec 12885 142 12886
spec 12866 17 12887
spec 12835 1 12888
spec 12805 5 12889
= 480 142
imp 12891 89
all 12892
imp 12893 89
= 435 553
imp 12895 89
all 12896
imp 12897 89
imp 12776 12803
imp 12898 12899
imp 672 12243
all 12901
spec 12902 17 2614
spec 12900 1 12903
mp 12894 12904 2614
mp 12730 12905 2614
mp 11413 12890 12906
mp 11587 12907 2614
subst 12776 1 5 12908 2614
mp 12761 2614 12909
intro 12910
gen 12911
mp 12732 12749 12912
intro 12913
dne 12914
intro 12915
intro 12916
intro 12917
gen 12918
gen 12919
gen 12920
gen 12921
gen 12922
gen 12923
gen 12924
mp 1798 12715 12925
intro 12926
imp 1096 258
imp 302 12928
all 12929
+ 553 17
+ 12931 1
= 12932 5
imp 12933 89
all 12934
imp 12935 89
imp 12936 89
imp 12930 12937
imp 12938 89
imp 12939 89
imp 302 12940
imp 12941 89
imp 12942 89
all 12943
+ 596 127
+ 12945 1
= 12946 5
imp 12947 89
all 12948
imp 12949 89
imp 12950 89
imp 1474 12951
imp 12952 89
imp 12953 89
imp 302 12954
imp 12955 89
imp 12956 89
all 12957
imp 12958 89
spec 1484 128 2614
spec 12959 5 12960
imp 1773 616
imp 964 12962
all 12963
all 12964
imp 12965 89
imp 998 12966
imp 12967 89
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
all 12972
imp 12973 89
imp 1741 1712
imp 672 12975
all 12976
all 12977
imp 12978 89
all 12979
= 8 553
imp 12981 89
all 12982
imp 12983 89
imp 12984 258
imp 302 12985
all 12986
imp 1773 1712
imp 964 12988
all 12989
all 12990
imp 12991 89
all 12992
imp 12993 89
imp 6883 12994
imp 12987 12995
imp 302 12996
imp 12242 1712
imp 1649 12998
all 12999
all 13000
imp 13001 89
all 13002
imp 13003 89
imp 3501 13004
imp 1474 13005
imp 302 13006
all 13007
= 2844 1657
imp 13009 89
all 13010
imp 13011 89
imp 13012 89
imp 1655 13013
imp 13014 89
imp 13015 1712
imp 1649 13016
all 13017
all 13018
imp 13019 89
all 13020
imp 13021 89
imp 11458 13022
imp 1474 13023
imp 302 13024
all 13025
all 13026
spec 1725 142 2614
spec 13027 127 13028
spec 13008 17 13029
spec 12997 1 13030
mp 302 13031 2614
mp 12930 13032 2614
= 6875 12931
imp 13034 89
all 13035
imp 13036 89
= 3492 12945
imp 13038 89
all 13039
imp 13040 89
imp 12950 6883
imp 13041 13042
= 3497 17
imp 13044 89
all 13045
imp 13046 89
imp 123 3501
imp 13047 13048
all 13049
spec 140 142 2614
spec 13050 8425 13051
spec 13043 1 13052
= 8425 8425
spec 13035 5 2614
refl 8425
law 13056
mp 13054 13055 13057
intro 13058
mp 13037 13053 13059
mp 12936 13060 2614
mp 8654 13033 13061
= 1135 1172
imp 13063 89
all 13064
imp 13065 89
+ 1177 553
= 17 13067
imp 13068 89
all 13069
imp 13070 89
imp 13071 89
imp 13066 13072
imp 13073 89
imp 12242 616
imp 1167 13075
all 13076
all 13077
imp 13078 89
imp 13074 13079
imp 13080 89
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
all 13085
imp 13086 89
* 554 127
s 13088
= 435 13089
imp 13090 89
all 13091
imp 13092 89
* 1 13089
+ 13094 142
= 5 13095
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
imp 13093 13100
imp 13101 89
= 142 11871
imp 13103 89
all 13104
imp 13105 89
imp 13106 89
imp 11869 13107
imp 13108 89
= 127 11871
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
imp 11869 13114
imp 13115 89
imp 13109 13116
imp 964 13117
all 13118
all 13119
imp 13120 89
imp 13102 13121
imp 13122 89
imp 13123 89
all 13124
imp 12984 510
imp 302 13126
all 13127
imp 6887 573
imp 302 13129
all 13130
* 597 142
s 13132
= 184 13133
imp 13134 89
all 13135
imp 13136 89
* 1 13133
+ 13138 17
= 5 13139
imp 13140 89
all 13141
imp 13142 89
imp 13143 89
imp 13137 13144
imp 13145 89
= 553 1657
imp 13147 89
all 13148
imp 13149 89
imp 13150 89
imp 1655 13151
imp 13152 89
imp 13153 1671
imp 1167 13154
all 13155
all 13156
imp 13157 89
imp 13146 13158
imp 13159 89
imp 13160 89
all 13161
imp 13162 89
imp 1471 13163
imp 13131 13164
imp 1635 13165
imp 1471 1533
imp 302 13167
all 13168
= 5 11580
imp 13170 89
all 13171
imp 13172 89
imp 13173 89
imp 11579 13174
imp 13175 89
= 596 1734
imp 13177 89
all 13178
imp 13179 89
imp 13180 89
imp 1732 13181
imp 13182 89
= 127 1734
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
imp 1732 13188
imp 13189 89
imp 13183 13190
imp 1649 13191
all 13192
all 13193
imp 13194 89
imp 13176 13195
imp 13196 89
imp 13197 89
all 13198
imp 13199 89
imp 1096 13200
imp 13169 13201
imp 1529 13202
all 13203
spec 1687 1 2614
spec 1686 5 13205
spec 13204 127 13206
spec 13166 17 13207
mp 443 13208 2614
mp 13128 13209 2614
= 12946 17
imp 13211 89
all 13212
imp 13213 89
= 128 12945
imp 13215 89
all 13216
imp 13217 89
+ 617 142
= 143 13219
imp 13220 89
all 13221
imp 13222 89
+ 13219 1
= 13224 5
imp 13225 89
all 13226
imp 13227 89
imp 13228 1697
imp 13223 13229
imp 123 8654
imp 8581 13231
all 13232
spec 140 17 2614
spec 13233 12931 13234
spec 13230 5 13235
+ 17 553
= 13237 12931
spec 13216 553 2614
spec 8079 553 8080
mp 13238 13239 13240
intro 13241
mp 13218 13236 13242
mp 13214 13243 2614
mp 132 13210 13244
imp 12265 616
imp 3520 13246
all 13247
all 13248
imp 13249 89
imp 3537 13250
imp 13251 89
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
all 13256
imp 13257 89
spec 13256 1 2614
imp 1773 13116
imp 964 13260
all 13261
all 13262
imp 13263 89
imp 13102 13264
imp 13265 89
spec 13082 17 2614
mp 13102 2614 2614
= 553 12166
imp 13269 89
all 13270
imp 13271 89
imp 13272 89
imp 12164 13273
imp 13274 89
= 142 12166
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
imp 12164 13280
imp 13281 89
imp 13275 13282
imp 6678 13283
= 553 1734
imp 13285 89
all 13286
imp 13287 89
imp 13288 89
imp 1732 13289
imp 13290 89
imp 13183 13291
imp 3520 13292
all 13293
spec 13294 5 2614
spec 13284 1 13295
mp 964 13296 2614
* 394 759
s 13298
= 7 13299
imp 13300 89
all 13301
imp 13302 89
* 1 13299
+ 13304 5
= 824 13305
imp 13306 89
all 13307
imp 13308 89
imp 13309 89
imp 13303 13310
imp 13311 89
imp 13312 13275
imp 6678 13313
imp 12265 13183
imp 3520 13315
all 13316
spec 13317 5 2614
spec 13314 1 13318
mp 964 13319 2614
mp 1773 13320 2614
mp 13109 13297 13321
intro 13322
intro 13323
gen 13324
gen 13325
mp 13263 13268 13326
intro 13327
mp 13266 13267 13328
intro 13329
mp 13084 13259 13330
intro 13331
intro 13332
mp 13120 2614 2614
intro 13334
intro 13335
mp 13122 2614 13336
intro 13337
dne 13338
mp 13120 13333 13339
intro 13340
intro 13268
intro 13342
mp 13122 2614 13343
intro 13344
dne 13345
mp 13102 13341 13346
intro 13347
mp 13123 13348 2614
mp 13258 2614 13349
intro 13350
gen 13351
mp 13125 13245 13352
intro 13353
dne 13354
mp 13087 2614 13355
intro 13356
gen 13357
mp 12980 13062 13358
intro 13359
dne 13360
intro 13361
mp 12936 2614 2614
intro 13363
intro 13364
mp 12938 2614 13365
intro 13366
dne 13367
mp 12936 13362 13368
intro 13369
mp 12930 2614 2614
intro 13371
intro 13372
mp 12938 2614 13373
intro 13374
dne 13375
mp 12930 13370 13376
intro 13377
mp 12939 2614 2614
intro 13379
intro 13380
mp 12941 2614 13381
intro 13382
dne 13383
mp 12939 13378 13384
intro 13385
mp 302 2614 2614
intro 13387
intro 13388
mp 12941 2614 13389
intro 13390
dne 13391
mp 302 13386 13392
intro 13393
mp 12942 13394 2614
mp 12974 2614 13395
intro 13396
gen 13397
mp 12944 12961 13398
intro 13399
dne 13400
gen 13401
gen 13402
gen 13403
gen 13404
mp 1758 12927 13405
intro 13406
imp 1741 13116
imp 2295 13408
all 13409
all 13410
imp 13411 89
all 13412
imp 13413 89
imp 1471 13414
all 13415
spec 13415 5 2614
mp 5873 13417 5895
intro 13418
= 184 434
imp 13420 89
all 13421
imp 13422 89
imp 13423 13408
all 13424
all 13425
imp 13426 89
all 13427
imp 13428 89
imp 1580 13429
imp 13415 13430
all 13431
= 2 17
imp 13433 89
all 13434
imp 13435 89
imp 1366 1713
all 13437
all 13438
imp 13439 89
all 13440
imp 13441 89
imp 13436 13442
ind 13415
= 0 609
imp 13445 89
all 13446
imp 13447 89
imp 13448 89
imp 607 13449
imp 13450 89
imp 11878 13451
imp 1366 13452
all 13453
all 13454
spec 13440 0 2614
= 184 17
imp 13457 89
all 13458
imp 13459 89
spec 196 5 2614
= 480 0
imp 13462 89
all 13463
imp 13464 89
imp 112 2719
imp 13465 13466
spec 11467 0 11468
spec 13467 5 13468
mp 1366 13469 2614
spec 112 5 2614
mp 13436 13470 13471
mp 13460 13461 13472
intro 13473
dne 13474
intro 13475
intro 13476
gen 13477
gen 13478
mp 13455 13456 13479
intro 13480
intro 13481
mp 13443 13444 13482
mp 1471 2614 2614
imp 1773 1671
imp 3026 13485
all 13486
all 13487
imp 13488 89
all 13489
imp 13490 89
imp 12173 89
all 13492
imp 1741 89
all 13494
imp 13495 89
= 759 609
imp 13497 89
all 13498
imp 13499 89
imp 13500 89
imp 607 13501
imp 13502 89
imp 13503 89
all 13504
imp 13505 89
all 13506
spec 1507 553 2614
spec 13507 142 13508
spec 13496 5 13509
imp 12242 13190
imp 601 13511
all 13512
all 13513
imp 13514 89
all 13515
imp 13516 89
* 434 553
s 13518
= 184 13519
imp 13520 89
all 13521
imp 13522 89
* 1 13519
+ 13524 17
= 5 13525
imp 13526 89
all 13527
imp 13528 89
imp 13529 89
imp 13523 13530
imp 13531 89
imp 13291 13190
imp 672 13533
all 13534
all 13535
imp 13536 89
imp 13532 13537
imp 13538 89
imp 13539 89
all 13540
imp 12984 1120
imp 302 13542
all 13543
* 554 596
s 13545
= 184 13546
imp 13547 89
all 13548
imp 13549 89
* 1 13546
+ 13551 17
= 5 13552
imp 13553 89
all 13554
imp 13555 89
imp 13556 89
imp 13550 13557
imp 13558 89
= 596 1766
imp 13560 89
all 13561
imp 13562 89
imp 13563 89
imp 1764 13564
imp 13565 89
= 127 1766
imp 13567 89
all 13568
imp 13569 89
imp 13570 89
imp 1764 13571
imp 13572 89
imp 13566 13573
imp 964 13574
all 13575
all 13576
imp 13577 89
imp 13559 13578
imp 13579 89
imp 13580 89
all 13581
imp 13582 89
imp 12984 13583
imp 13544 13584
imp 1927 13585
imp 1471 3094
imp 302 13587
all 13588
= 5 12754
imp 13590 89
all 13591
imp 13592 89
imp 13593 89
imp 12753 13594
imp 13595 89
= 617 12235
imp 13597 89
all 13598
imp 13599 89
imp 13600 89
imp 12233 13601
imp 13602 89
= 127 12235
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
imp 12233 13608
imp 13609 89
imp 13603 13610
imp 1649 13611
all 13612
all 13613
imp 13614 89
imp 13596 13615
imp 13616 89
imp 13617 89
all 13618
imp 13619 89
imp 6887 13620
imp 13589 13621
imp 2843 13622
all 13623
= 703 1657
imp 13625 89
all 13626
imp 13627 89
imp 13628 89
imp 1655 13629
imp 13630 89
imp 13631 1671
imp 1649 13632
all 13633
all 13634
imp 13635 89
imp 1645 13636
imp 13637 89
imp 13638 89
all 13639
imp 13640 89
imp 1471 13641
imp 1638 13642
imp 1635 13643
all 13644
all 13645
spec 1687 5 2614
spec 13646 127 13647
spec 13624 17 13648
spec 13586 1 13649
mp 1529 13650 2614
= 8 617
imp 13652 89
all 13653
imp 13654 89
imp 13655 1120
imp 302 13656
spec 13657 1 2614
mp 302 13658 2614
= 143 596
imp 13660 89
all 13661
imp 13662 89
imp 8654 123
imp 5975 13664
spec 140 1 2614
spec 139 127 13666
spec 13665 553 13667
mp 1096 13668 2614
mp 13663 13669 2614
mp 6887 13659 13670
intro 13671
intro 13672
gen 13673
mp 1536 13651 13674
= 3497 142
imp 13676 89
all 13677
imp 13678 89
imp 11458 123
imp 12382 13680
spec 139 596 13666
spec 13681 127 13682
* 434 617
s 13684
= 7 13685
imp 13686 89
all 13687
imp 13688 89
* 1 13685
+ 13690 5
= 703 13691
imp 13692 89
all 13693
imp 13694 89
imp 13695 89
imp 13689 13696
imp 13697 89
= 8 703
imp 13699 89
all 13700
imp 13701 89
imp 13698 13702
= 8 759
imp 13704 89
all 13705
imp 13706 89
imp 1773 13707
all 13708
= 8 824
imp 13710 89
all 13711
imp 13712 89
imp 12742 13713
all 13714
all 13715
spec 1692 596 2614
spec 13716 553 13717
spec 13709 17 13718
spec 13703 1 13719
mp 12173 13720 2614
mp 13655 13683 13721
mp 13679 13722 2614
mp 1096 13675 13723
imp 12265 13573
imp 4977 13725
all 13726
all 13727
imp 13728 89
all 13729
imp 13730 89
spec 13729 1 2614
= 5 553
imp 13733 89
= 596 12855
imp 13735 89
all 13736
imp 13737 89
imp 13738 89
imp 12854 13739
imp 13740 89
= 142 12855
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
imp 12854 13746
imp 13747 89
imp 13741 13748
imp 3428 13749
= 553 12235
imp 13751 89
all 13752
imp 13753 89
imp 13754 89
imp 12233 13755
imp 13756 89
imp 13603 13757
imp 1167 13758
all 13759
spec 13760 5 2614
spec 13750 1 13761
mp 672 13762 2614
* 394 824
s 13764
= 7 13765
imp 13766 89
all 13767
imp 13768 89
* 1 13765
+ 13770 5
= 2844 13771
imp 13772 89
all 13773
imp 13774 89
imp 13775 89
imp 13769 13776
imp 13777 89
imp 13778 13741
imp 3428 13779
imp 12289 13603
imp 1167 13781
all 13782
spec 13783 5 2614
spec 13780 1 13784
mp 672 13785 2614
mp 12242 13786 2614
mp 13291 13763 13787
intro 13788
spec 12384 553 12385
spec 4743 553 4744
mp 601 13791 2614
mp 5980 13790 13792
mp 13734 13793 2614
mp 672 13789 13794
mp 13190 2614 13795
intro 13796
* 6 703
s 13798
= 184 13799
imp 13800 89
all 13801
imp 13802 89
* 1 13799
+ 13804 17
= 142 13805
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
imp 13803 13810
imp 13811 89
subst 515 5 553 2614 5621
* 597 759
s 13814
= 7 13815
imp 13816 89
all 13817
imp 13818 89
* 1 13815
+ 13820 5
= 824 13821
imp 13822 89
all 13823
imp 13824 89
imp 13825 89
imp 13819 13826
imp 13827 89
* 2646 703
s 13829
= 7 13830
imp 13831 89
all 13832
imp 13833 89
* 1 13830
+ 13835 5
= 142 13836
imp 13837 89
all 13838
imp 13839 89
imp 13840 89
imp 13834 13841
imp 13842 89
= 435 13815
imp 13844 89
all 13845
imp 13846 89
+ 13820 142
= 824 13848
imp 13849 89
all 13850
imp 13851 89
imp 13852 89
imp 13847 13853
imp 13854 89
* 2646 824
s 13856
= 1135 13857
imp 13858 89
all 13859
imp 13860 89
* 1 13857
+ 13862 553
= 2844 13863
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
imp 13861 13868
imp 13869 89
= 7 13857
imp 13871 89
all 13872
imp 13873 89
+ 13862 5
= 2844 13875
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
imp 13874 13880
imp 13881 89
imp 13882 8675
imp 13870 13883
* 704 2844
s 13885
= 184 13886
imp 13887 89
all 13888
imp 13889 89
* 1 13886
+ 13891 17
= 2973 13892
imp 13893 89
all 13894
imp 13895 89
imp 13896 89
imp 13890 13897
imp 13898 89
= 7 13886
imp 13900 89
all 13901
imp 13902 89
+ 13891 5
= 2973 13904
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
imp 13903 13909
imp 13910 89
imp 13911 119
imp 13899 13912
all 13913
* 394 2973
s 13915
= 184 13916
imp 13917 89
all 13918
imp 13919 89
* 1 13916
+ 13921 17
= 3120 13922
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
imp 13920 13927
imp 13928 89
= 7 13916
imp 13930 89
all 13931
imp 13932 89
+ 13921 5
= 3120 13934
imp 13935 89
all 13936
imp 13937 89
imp 13938 89
imp 13933 13939
imp 13940 89
imp 13941 119
imp 13929 13942
all 13943
all 13944
= 3221 1336
imp 13946 89
all 13947
imp 13948 89
imp 13949 89
imp 1334 13950
imp 13951 89
= 3221 1348
imp 13953 89
all 13954
imp 13955 89
imp 13956 89
imp 1347 13957
imp 13958 89
imp 13959 119
imp 13952 13960
all 13961
all 13962
all 13963
spec 1361 759 2614
spec 13964 703 13965
spec 13945 553 13966
spec 13914 127 13967
spec 13884 1 13968
mp 13855 13969 2614
mp 13828 13970 2614
subst 13843 127 1 13971 2614
intro 13972
* 6 824
s 13974
= 184 13975
imp 13976 89
all 13977
imp 13978 89
* 1 13975
+ 13980 17
= 2844 13981
imp 13982 89
all 13983
imp 13984 89
imp 13985 89
imp 13979 13986
imp 13987 89
subst 3095 553 5 13813 3382
subst 13988 5 553 13989 2614
mp 13828 13973 13990
subst 13812 553 5 13813 13991
mp 13190 2614 13992
intro 13993
mp 13734 13797 13994
intro 13995
dne 13996
intro 13997
intro 13998
gen 13999
gen 14000
mp 13514 13732 14001
intro 14002
intro 14003
mp 13536 2614 2614
intro 14005
intro 14006
mp 13538 2614 14007
intro 14008
dne 14009
mp 13536 14004 14010
intro 14011
mp 13532 2614 2614
intro 14013
intro 14014
mp 13538 2614 14015
intro 14016
dne 14017
mp 13532 14012 14018
intro 14019
mp 13539 14020 2614
mp 13731 2614 14021
intro 14022
gen 14023
mp 13541 13724 14024
intro 14025
dne 14026
mp 13517 2614 14027
intro 14028
gen 14029
mp 13493 13510 14030
intro 14031
dne 14032
mp 13491 2614 14033
intro 14034
gen 14035
mp 13413 13484 14036
intro 14037
dne 14038
intro 14039
= 25 183
imp 14041 89
all 14042
imp 14043 89
imp 201 123
imp 14044 14045
spec 139 208 13666
spec 14046 17 14047
spec 117 1 2614
mp 117 14048 14049
mp 1580 14050 2614
mp 1471 14040 14051
intro 14052
intro 14053
gen 14054
mp 13432 13483 14055
mp 13416 13419 14056
intro 14057
intro 14058
intro 14059
gen 14060
gen 14061
gen 14062
gen 14063
mp 1726 13407 14064
intro 14065
mp 613 2614 2614
intro 14067
intro 14068
mp 615 2614 14069
intro 14070
dne 14071
+ 5 608
= 14073 142
spec 5973 608 2614
* 5 1330
+ 17 14076
= 14077 1
subst 1121 142 609 2614 7015
spec 6493 608 6494
subst 14078 609 142 14079 14080
mp 14074 14075 14081
intro 14082
mp 5975 2614 14083
intro 14084
gen 14085
mp 612 14072 14086
intro 14087
dne 14088
intro 14089
gen 14090
gen 14091
gen 14092
gen 14093
mp 1693 14066 14094
intro 14095
s 6961
* 14097 1
* 13519 17
s 14099
= 14098 14100
imp 14101 89
all 14102
imp 14103 89
imp 2204 14104
all 14105
imp 14106 89
all 14107
imp 219 1533
imp 302 14109
all 14110
* 6 596
s 14112
* 14113 1
* 12160 17
s 14115
= 14114 14116
imp 14117 89
all 14118
imp 14119 89
imp 1580 14120
all 14121
imp 14122 89
all 14123
imp 14124 89
imp 14111 14125
imp 1529 14126
spec 1597 17 2614
spec 14127 5 14128
mp 1635 14129 2614
mp 1638 14130 2614
= 480 13519
imp 14132 89
all 14133
imp 14134 89
+ 13524 127
= 5 14136
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
imp 14135 14141
imp 14142 89
imp 1741 13190
imp 672 14144
all 14145
all 14146
imp 14147 89
imp 14143 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
* 1330 5
s 14154
* 1329 553
+ 14156 17
* 14155 14157
+ 553 14158
= 14159 1336
imp 14160 89
all 14161
imp 14162 89
imp 14163 89
imp 1334 14164
imp 14165 89
* 13546 127
s 14167
* 13545 617
+ 14169 142
* 14168 14170
+ 617 14171
= 14172 1657
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
imp 1655 14177
imp 14178 89
imp 1664 14179
imp 1649 14180
all 14181
all 14182
imp 14183 89
imp 14166 14184
imp 14185 89
s 1315
* 602 142
+ 14188 5
* 14187 14189
+ 142 14190
spec 14151 14191 2614
= 25 1329
imp 14193 89
all 14194
imp 14195 89
imp 136 4742
spec 190 5 2614
spec 14197 602 14198
= 143 1329
imp 14200 89
all 14201
imp 14202 89
imp 8654 136
imp 6874 14204
= 143 17
imp 14206 89
all 14207
imp 14208 89
imp 123 1697
imp 14209 14210
all 14211
spec 140 5 2614
spec 14212 127 14213
spec 14205 602 14214
mp 5889 14215 2614
+ 3458 1
= 14217 1329
imp 14218 89
all 14219
imp 14220 89
= 143 3458
imp 14222 89
all 14223
imp 14224 89
* 51 553
= 6875 14226
imp 14227 89
all 14228
imp 14229 89
+ 14226 1
= 14231 5
imp 14232 89
all 14233
imp 14234 89
imp 14235 8654
imp 14230 14236
= 3492 17
imp 14238 89
all 14239
imp 14240 89
imp 123 6883
imp 14241 14242
all 14243
spec 140 127 2614
spec 14244 12031 14245
spec 14237 602 14246
= 127 12031
spec 8676 12031 8677
= 1 3458
spec 56 127 2614
refl 12031
law 14252
subst 14250 12031 127 14251 14253
mp 14248 14249 14254
mp 14225 14247 14255
= 143 142
imp 14257 89
all 14258
imp 14259 89
= 14231 676
imp 14261 89
all 14262
imp 14263 89
imp 8654 14264
imp 6834 14265
= 298 554
imp 14267 89
all 14268
imp 14269 89
+ 3448 1
= 14271 984
imp 14272 89
all 14273
imp 14274 89
imp 123 14275
imp 14270 14276
all 14277
= 14271 163
imp 14279 89
all 14280
imp 14281 89
imp 123 14282
imp 1635 14283
all 14284
all 14285
spec 172 51 2614
spec 14286 183 14287
spec 14278 127 14288
spec 14266 127 14289
spec 1454 17 2614
mp 6830 14290 14291
spec 107 127 2614
mp 14260 14292 14293
mp 14221 14256 14294
mp 14203 14216 14295
mp 14196 14199 14296
mp 1334 2614 14297
* 1 14189
+ 14299 142
* 14300 603
+ 14301 5
= 14191 14302
spec 14161 14300 2614
s 1612
* 14305 14157
+ 553 14306
* 1 14157
+ 14308 553
* 14309 1330
+ 14310 17
= 14307 14311
* 13519 1
s 14313
* 13518 596
+ 14315 5
* 14314 14316
+ 596 14317
* 1 14316
+ 14319 596
* 14320 13519
+ 14321 5
= 14318 14322
all 14323
* 13546 1
s 14325
* 13545 17
+ 14327 5
* 14326 14328
+ 17 14329
* 1 14328
+ 14331 17
* 14332 13546
+ 14333 5
= 14330 14334
all 14335
all 14336
spec 1610 602 2614
spec 14337 142 14338
spec 14324 5 14339
spec 14312 1 14340
mp 14303 14304 14341
intro 14342
mp 14163 14298 14343
intro 14344
mp 14166 2614 14345
* 1651 1
= 14347 14171
imp 14348 89
all 14349
imp 14350 89
* 12717 1
= 14352 5
imp 14353 89
all 14354
imp 14355 89
+ 703 5
= 14357 12754
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
imp 12753 14362
imp 14363 89
imp 14356 14364
imp 12761 14365
+ 14315 127
* 14100 14367
= 184 12763
imp 14369 89
all 14370
imp 14371 89
+ 12768 17
= 759 14373
imp 14374 89
all 14375
imp 14376 89
imp 14377 89
imp 14372 14378
imp 14379 89
* 12763 1
= 14381 5
imp 14382 89
all 14383
imp 14384 89
+ 759 5
= 14386 14373
imp 14387 89
all 14388
imp 14389 89
imp 14390 89
imp 14372 14391
imp 14392 89
imp 14385 14393
imp 14380 14394
all 14395
= 184 13299
imp 14397 89
all 14398
imp 14399 89
+ 13304 17
= 824 14401
imp 14402 89
all 14403
imp 14404 89
imp 14405 89
imp 14400 14406
imp 14407 89
* 13299 1
= 14409 5
imp 14410 89
all 14411
imp 14412 89
+ 824 5
= 14414 14401
imp 14415 89
all 14416
imp 14417 89
imp 14418 89
imp 14400 14419
imp 14420 89
imp 14413 14421
imp 14408 14422
all 14423
all 14424
= 2844 1336
imp 14426 89
all 14427
imp 14428 89
imp 14429 89
imp 1334 14430
imp 14431 89
+ 2844 5
= 14433 1336
imp 14434 89
all 14435
imp 14436 89
imp 14437 89
imp 1334 14438
imp 14439 89
imp 1616 14440
imp 14432 14441
all 14442
all 14443
all 14444
spec 1630 596 2614
spec 14445 553 14446
spec 14425 5 14447
spec 14396 1 14448
spec 14366 14368 14449
mp 1664 14450 2614
= 14347 14168
imp 14452 89
all 14453
imp 14454 89
* 597 617
s 14456
* 14457 142
s 14458
= 14352 14459
imp 14460 89
all 14461
imp 14462 89
* 14459 5
= 14352 14464
imp 14465 89
all 14466
imp 14467 89
imp 14463 14468
= 14381 17
imp 14470 89
all 14471
imp 14472 89
= 14381 69
imp 14474 89
all 14475
imp 14476 89
imp 14473 14477
all 14478
spec 1466 14097 2614
spec 14479 14100 14480
spec 14469 14367 14481
* 6 617
s 14483
* 14484 1
= 14485 14459
imp 14486 89
all 14487
imp 14488 89
imp 6422 14489
spec 14490 5 2614
mp 1649 14491 2614
mp 14455 14482 14492
mp 14351 14451 14493
intro 14494
intro 14495
gen 14496
gen 14497
mp 14183 14346 14498
intro 14499
mp 14186 14192 14500
intro 14501
mp 14153 2614 14502
intro 14503
gen 14504
mp 14108 14131 14505
intro 14506
dne 14507
intro 14508
intro 14509
intro 14510
gen 14511
gen 14512
gen 14513
gen 14514
mp 1688 14096 14515
intro 14516
mp 1334 2614 2614
intro 14518
intro 14519
mp 1342 2614 14520
intro 14521
dne 14522
mp 1334 2614 14523
mp 1340 2614 2614
intro 14525
intro 14526
mp 1342 2614 14527
intro 14528
dne 14529
+ 596 17
= 14531 14136
imp 14532 89
all 14533
imp 14534 89
= 14313 17
imp 14536 89
all 14537
+ 617 127
+ 13551 142
= 14539 14540
imp 14541 89
all 14542
imp 14543 89
* 8 13519
+ 14545 127
= 14531 14546
spec 14542 8 2614
* 18 13546
+ 14549 142
= 8078 14550
* 5 13519
+ 14552 127
subst 3180 596 14553 2614 3441
* 17 13546
+ 14555 142
+ 14556 1
= 14557 14550
* 13546 5
= 1 14559
refl 14313
law 14561
subst 14560 14313 17 2614 14562
subst 574 17 14313 14563 3990
+ 14556 14559
= 14565 1
* 1 5444
* 5 5444
+ 1419 127
+ 14568 14569
+ 5 14570
+ 5069 14571
+ 14567 14572
+ 1 14573
= 1 14550
= 14550 1
+ 14568 1419
+ 5 14577
+ 5069 14578
+ 14567 14579
+ 1 14580
+ 14581 127
* 5 5502
* 17 5502
+ 14584 7659
+ 17 14585
+ 1367 14586
+ 14583 14587
+ 5 14588
+ 14589 142
= 14590 1
+ 14580 127
+ 1 14592
+ 14588 142
+ 5 14594
= 14595 8
= 14594 1
+ 14579 127
+ 14567 14598
+ 14587 142
+ 14583 14600
+ 14583 1
= 14601 14602
= 14600 1
+ 14578 127
+ 5069 14605
+ 14586 142
+ 1367 14607
+ 1367 1
= 14608 14609
= 14607 1
+ 14577 127
+ 5 14612
+ 14585 142
+ 17 14614
= 14615 25
+ 14585 1
+ 7659 1
+ 14584 14618
= 14617 14619
* 596 617
* 127 14621
+ 14622 5
+ 14623 1
+ 14622 8
= 14624 14625
all 14626
spec 23 14568 2614
spec 14627 1419 14628
spec 14620 127 14629
refl 14613
law 14631
subst 14616 14612 14570 14630 14632
+ 14586 1
+ 17 14617
= 14634 14635
+ 127 8
= 174 14637
all 14638
spec 23 5 2614
spec 14639 14577 14640
spec 14636 127 14641
subst 14611 14613 14571 14633 14642
refl 14606
law 14644
subst 14610 14605 14571 14643 14645
+ 14587 1
+ 1367 14634
= 14647 14648
+ 7799 5
+ 14650 1
+ 7799 8
= 14651 14652
all 14653
spec 23 5069 2614
spec 14654 14578 14655
spec 14649 127 14656
subst 14604 14606 14572 14646 14657
refl 14599
law 14659
subst 14603 14598 14572 14658 14660
+ 14588 1
+ 14583 14647
= 14662 14663
* 17 14621
+ 14665 5
+ 14666 1
+ 14665 8
= 14667 14668
all 14669
spec 23 14567 2614
spec 14670 14579 14671
spec 14664 127 14672
subst 14597 14599 14573 14661 14673
refl 14593
law 14675
subst 14596 14592 14573 14674 14676
+ 14589 1
+ 5 14662
= 14678 14679
spec 23 1 2614
spec 22 14580 14681
spec 14680 127 14682
subst 14591 14593 14574 14677 14683
= 14550 7002
= 14549 1
+ 5444 553
+ 51 14687
* 13 14688
+ 5502 596
+ 51 14690
* 8497 14691
= 14692 1
+ 14567 5069
+ 1 14694
+ 14695 14578
+ 14583 1367
+ 5 14697
+ 14698 14586
= 14699 1
+ 14694 14578
+ 1 14701
+ 14697 14586
+ 5 14703
= 14704 8
+ 14697 1
+ 14583 14609
= 14706 14707
spec 14670 5069 14671
spec 14708 14578 14709
refl 14702
law 14711
subst 14705 14701 14580 14710 14712
+ 14698 1
+ 5 14706
= 14714 14715
spec 22 14694 14681
spec 14716 14578 14717
subst 14700 14702 14581 14713 14718
* 1 14688
* 5 14688
+ 14720 14721
* 5 14691
* 17 14691
+ 14723 14724
= 14725 1
+ 14695 14721
+ 14698 14724
= 14728 14714
= 14724 1
* 5 14687
+ 2432 14731
* 17 14690
+ 5211 14733
= 14734 1
+ 5 14731
+ 17 14733
= 14737 25
+ 5502 1
* 17 14739
+ 14584 70
= 14740 14741
* 127 8
+ 163 330
= 14743 14744
all 14745
spec 74 5 2614
spec 14746 5444 14747
spec 14742 553 14748
refl 14736
law 14750
subst 14738 14731 14577 14749 14751
+ 1 14733
= 14734 14753
refl 14732
law 14755
subst 14754 2432 5 10442 14756
subst 14735 14736 14578 14752 14757
* 17 298
+ 5211 70
= 14759 14760
spec 14746 51 14747
spec 14761 14687 14762
subst 14730 14732 14578 14758 14763
refl 14727
law 14765
subst 14729 14721 14578 14764 14766
+ 1 14724
= 14725 14768
= 14723 1
* 1 14687
+ 52 14771
* 5 14690
+ 2432 14773
= 14774 1
+ 1 14771
+ 5 14773
= 14777 8
* 5 14739
+ 14583 59
= 14779 14780
spec 74 1 2614
spec 73 5444 14782
spec 14781 553 14783
refl 14776
law 14785
subst 14778 14771 14694 14784 14786
+ 1 14773
= 14774 14788
spec 53 1 2614
refl 14772
law 14791
subst 14789 52 1 14790 14792
subst 14775 14776 14695 14787 14793
* 5 298
+ 2432 59
= 14795 14796
spec 73 51 14782
spec 14797 14687 14798
subst 14770 14772 14695 14794 14799
refl 14722
law 14801
subst 14769 14720 14695 14800 14802
subst 14726 14727 14696 14767 14803
* 8497 1
+ 59 70
= 14805 14806
spec 80 1 2614
spec 79 5 14808
spec 14807 14688 14809
subst 14693 14722 14696 14804 14810
subst 14693 14696 14581 14719 14811
* 13 13519
* 8497 13546
= 14814 14805
= 13546 1
+ 14687 51
+ 14690 51
= 14818 1
+ 51 553
+ 5444 14820
+ 5502 298
+ 51 14739
= 14822 14823
+ 14621 8
+ 14621 1
+ 5 14826
= 14825 14827
all 14828
spec 34 5444 2614
spec 14829 51 14830
spec 14824 553 14831
+ 5444 10705
+ 596 51
+ 5502 14834
= 14835 14739
spec 8150 51 8151
refl 14833
law 14838
subst 14836 10705 14820 14837 14839
+ 14690 1
+ 5502 3492
= 14841 14842
+ 14621 5
+ 14844 1
= 14845 14825
all 14846
spec 23 5444 2614
spec 14847 553 14848
spec 14843 51 14849
subst 14819 14833 14821 14840 14850
subst 14819 14821 14688 14832 14851
s 14687
= 1 14818
+ 14687 0
s 14855
+ 14690 0
s 14857
= 14858 208
add0 14687
law 14860
refl 14856
law 14862
subst 14859 14855 14687 14861 14863
addS 14687 0
law 14865
subst 14819 14856 14853 14864 14866
refl 14817
law 14868
subst 14854 14817 14853 14867 14869
= 13546 208
= 13545 1
* 10691 553
* 14820 596
= 14874 1
+ 553 5444
spec 8150 5444 8151
+ 14226 5444
* 51 596
+ 14879 5502
+ 1 5502
= 14880 14881
spec 56 553 2614
refl 14878
law 14884
subst 14882 14226 553 14883 14885
* 14820 1
+ 55 744
= 14887 14888
+ 51 5
* 14890 1
+ 55 59
= 14891 14892
all 14893
spec 80 51 2614
spec 14894 142 14895
spec 14889 553 14896
subst 14875 14878 14876 14886 14897
subst 14875 14876 14687 14877 14898
= 13545 7685
= 554 1
= 1 10705
= 10705 1
+ 142 0
s 14904
= 10370 208
add0 142
law 14907
refl 14905
law 14909
subst 14906 14904 142 14908 14910
addS 142 0
law 14912
subst 14903 14905 434 14911 14913
refl 10703
law 14915
subst 14902 10703 434 14914 14916
subst 14901 10703 10691 10708 14917
refl 13518
law 14919
subst 14900 434 10691 14918 14920
subst 14872 14873 14687 14899 14921
refl 13519
law 14923
subst 14871 13518 14687 14922 14924
subst 14816 14853 14817 14870 14925
subst 14816 14817 14688 14852 14926
refl 14813
law 14928
subst 14815 13519 14688 14927 14929
= 14549 13551
refl 14545
law 14932
subst 14931 8 13 8523 14933
subst 14686 14813 14689 14930 14934
subst 14686 14689 14581 14812 14935
refl 14546
law 14937
subst 14685 14545 14581 14936 14938
subst 14576 14582 14574 14684 14939
subst 14575 14546 14574 14940 14938
+ 14571 14695
+ 7659 142
+ 14584 14943
+ 17 14944
+ 14945 14698
= 14946 1
+ 5069 14570
+ 14567 14948
+ 1 14949
+ 5 14950
+ 1367 14944
+ 14583 14952
+ 5 14953
+ 17 14954
= 14955 1
+ 5 14949
+ 1 14957
+ 17 14953
+ 5 14959
= 14960 8
= 14959 1
+ 5 14948
+ 14567 14963
+ 17 14952
+ 14583 14965
= 14966 14602
+ 17 14609
+ 1367 25
= 14968 14969
+ 5 128
= 14637 14971
all 14972
spec 34 5 2614
spec 14973 5069 14974
spec 14970 14570 14975
refl 14964
law 14977
subst 14967 14963 14572 14976 14978
+ 17 14602
+ 14583 25
= 14980 14981
spec 14973 14567 14974
spec 14982 14948 14983
subst 14962 14964 14573 14979 14984
refl 14958
law 14986
subst 14961 14957 14573 14985 14987
spec 14973 1 14974
spec 32 14949 14989
subst 14956 14958 14574 14988 14990
+ 14570 14695
+ 5 14992
+ 14944 14698
+ 17 14994
= 14995 25
= 14994 1
+ 5069 14569
+ 14567 14998
+ 1 14999
+ 14568 15000
+ 1367 14943
+ 14583 15002
+ 5 15003
+ 14584 15004
= 15005 1
+ 14568 14999
+ 1 15007
+ 14584 15003
+ 5 15009
= 15010 8
= 15009 1
+ 14568 14998
+ 14567 15013
+ 14584 15002
+ 14583 15015
= 15016 14602
+ 14584 14609
+ 14584 1
+ 1367 15019
= 15018 15020
+ 14622 1
+ 5 15022
= 14625 15023
all 15024
spec 34 14568 2614
spec 15025 5069 15026
spec 15021 14569 15027
refl 15014
law 15029
subst 15017 15013 14948 15028 15030
+ 14584 14602
+ 14583 15019
= 15032 15033
spec 15025 14567 15026
spec 15034 14998 15035
subst 15012 15014 14949 15031 15036
refl 15008
law 15038
subst 15011 15007 14949 15037 15039
+ 14584 8
+ 5 15019
= 15041 15042
spec 15025 1 15026
spec 15043 14999 15044
subst 15006 15008 14950 15040 15045
+ 14569 14695
+ 14568 15047
+ 14943 14698
+ 14584 15049
= 15050 15019
= 15049 1
+ 5069 127
+ 14567 15053
+ 1 15054
+ 1419 15055
+ 1367 142
+ 14583 15057
+ 5 15058
+ 7659 15059
= 15060 1
+ 1419 15054
+ 1 15062
+ 7659 15058
+ 5 15064
= 15065 8
= 15064 1
+ 1419 15053
+ 14567 15068
+ 7659 15057
+ 14583 15070
= 15071 14602
+ 7659 14609
+ 1367 14618
= 15073 15074
+ 7727 8
+ 7727 1
+ 5 15077
= 15076 15078
all 15079
spec 34 1419 2614
spec 15080 5069 15081
spec 15075 127 15082
refl 15069
law 15084
subst 15072 15068 14998 15083 15085
+ 7659 14602
+ 14583 14618
= 15087 15088
spec 15080 14567 15081
spec 15089 15053 15090
subst 15067 15069 14999 15086 15091
refl 15063
law 15093
subst 15066 15062 14999 15092 15094
+ 7659 8
+ 5 14618
= 15096 15097
spec 15080 1 15081
spec 15098 15054 15099
subst 15061 15063 15000 15095 15100
+ 127 14695
+ 1419 15102
+ 142 14698
+ 7659 15104
= 15105 14618
= 15104 1
+ 127 14694
+ 1 15108
+ 142 14697
+ 5 15110
= 15111 8
= 15110 1
+ 127 5069
+ 14567 15114
+ 142 1367
+ 14583 15116
= 15117 14602
spec 7667 5069 7668
refl 15115
law 15120
subst 15118 15114 15053 15119 15121
+ 142 14602
+ 14583 143
= 15123 15124
+ 553 8
+ 5 6875
= 15126 15127
all 15128
spec 34 127 2614
spec 15129 14567 15130
spec 15125 5069 15131
subst 15113 15115 15054 15122 15132
refl 15109
law 15134
subst 15112 15108 15054 15133 15135
spec 15129 1 15130
spec 10698 14694 15137
subst 15107 15109 15055 15136 15138
refl 15103
law 15140
subst 15106 15102 15055 15139 15141
+ 14943 1
+ 7659 143
= 15143 15144
+ 7727 5
+ 15146 1
= 15147 15076
all 15148
spec 23 1419 2614
spec 15149 127 15150
spec 15145 14695 15151
subst 15052 15103 15056 15142 15152
subst 15052 15056 15000 15101 15153
refl 15048
law 15155
subst 15051 15047 15000 15154 15156
+ 14944 1
+ 14584 15143
= 15158 15159
spec 14627 14569 14628
spec 15160 14695 15161
subst 14997 15048 15001 15157 15162
subst 14997 15001 14950 15046 15163
refl 14993
law 15165
subst 14996 14992 14950 15164 15166
+ 14945 1
+ 17 15158
= 15168 15169
spec 14639 14570 14640
spec 15170 14695 15171
subst 14947 14993 14951 15167 15172
subst 14947 14951 14574 14991 15173
+ 14571 14313
+ 14945 14559
= 15176 15168
= 14559 1
* 14688 1
* 14691 5
= 15180 1
* 14687 1
+ 55 15182
* 14690 5
+ 581 15184
= 15185 1
+ 1 15182
+ 5 15184
= 15188 8
= 15184 1
+ 5723 744
* 5502 5
+ 15192 3470
= 15193 1
+ 14567 744
+ 14583 3470
= 15196 14602
= 2823 7685
spec 66 553 2614
spec 15198 1 15199
refl 15195
law 15201
subst 15197 744 5069 15200 15202
= 15193 8826
= 15192 1
* 142 5069
* 553 1367
= 15207 1
* 4030 553
* 1419 1
* 5 744
= 15210 15211
spec 85 142 5792
spec 15212 553 15213
* 2142 553
* 742 596
= 15216 7685
spec 5674 1 5675
refl 15215
law 15219
subst 15217 2142 4030 15218 15220
= 1 15216
* 3470 1
* 596 59
= 15223 15224
all 15225
spec 86 142 2614
spec 15226 1 15227
spec 5708 553 15228
subst 15222 15215 15206 15229 15220
subst 15208 15215 15209 15221 15230
subst 15208 15209 14567 15214 15231
* 553 3470
= 15233 744
refl 5724
law 15235
subst 15234 744 5069 15200 15236
* 5502 1
* 553 2823
= 15238 15239
spec 15226 553 15227
spec 15240 1 15241
subst 15205 5724 15206 15237 15242
subst 15205 15206 14567 15232 15243
refl 15191
law 15245
subst 15204 5723 14567 15244 15246
subst 15194 15195 14694 15203 15247
* 14690 1
+ 15238 2823
= 15249 15250
* 14844 1
* 14621 1
+ 15253 59
= 15252 15254
all 15255
spec 80 5444 2614
spec 15256 553 15257
spec 15251 1 15258
subst 15190 15191 14694 15248 15259
refl 15187
law 15261
subst 15189 15182 14694 15260 15262
+ 1 15184
= 15185 15264
refl 15183
law 15266
subst 15265 55 1 2885 15267
subst 15186 15187 14695 15263 15268
* 14691 1
+ 55 15249
= 15270 15271
spec 14894 14687 14895
spec 15272 1 15273
subst 15181 15183 14695 15269 15274
= 14559 64
subst 15276 13519 14688 14927 14562
subst 15178 15179 14695 15275 15277
refl 15175
law 15279
subst 15177 14313 14695 15278 15280
+ 1 14559
= 14565 15282
= 14556 1
= 14556 7002
= 14555 1
= 14555 70
refl 14552
law 15288
subst 15287 13519 14688 14927 15289
subst 15286 14721 14578 14764 15290
refl 14553
law 15292
subst 15285 14552 14578 15291 15293
subst 15284 14605 14571 14643 15294
+ 14553 14313
refl 15296
law 15297
subst 15283 14553 14571 15295 15298
subst 14566 15175 14942 15281 15299
subst 14566 14942 14574 15174 15300
subst 14566 14574 14546 14941 15301
subst 14558 14313 17 14564 15302
subst 14551 14553 596 14554 15303
mp 14547 14548 15304
intro 15305
mp 14544 2614 15306
intro 15307
gen 15308
mp 14538 2614 15309
intro 15310
dne 15311
mp 14535 2614 15312
intro 15313
gen 15314
mp 1339 14530 15315
intro 15316
dne 15317
mp 1621 14524 15318
intro 15319
intro 15320
intro 15321
gen 15322
gen 15323
gen 15324
gen 15325
gen 15326
mp 1631 14517 15327
intro 15328
* 677 2237
+ 127 15330
= 15331 1
* 1 5402
* 127 127
* 17 15334
* 1 15335
+ 17 2372
+ 5 15337
+ 15336 15338
+ 5776 15339
+ 15333 15340
+ 64 15341
* 5 2237
+ 15343 127
* 15344 434
+ 15345 17
= 1 15346
= 15346 1
+ 15336 15337
+ 5776 15349
+ 15333 15350
+ 64 15351
+ 15352 5
* 5 2367
* 142 142
* 127 15355
* 5 15356
+ 127 4027
+ 15357 15358
+ 5678 15359
+ 15354 15360
+ 5617 15361
+ 15362 17
= 15363 1
+ 15351 5
+ 64 15365
+ 15361 17
+ 5617 15367
+ 5617 1
= 15368 15369
= 15367 1
+ 15350 5
+ 15333 15372
+ 15360 17
+ 15354 15374
+ 15354 1
= 15375 15376
= 15374 1
+ 15349 5
+ 5776 15379
+ 15359 17
+ 5678 15381
+ 5678 1
= 15382 15383
= 15381 1
+ 15337 5
+ 15336 15386
+ 15358 17
+ 15357 15388
+ 15357 1
= 15389 15390
= 15388 1
+ 5 2372
+ 17 15393
+ 127 25
+ 17 128
= 15395 15396
spec 10699 5 10700
spec 15397 2372 15398
+ 2372 5
+ 17 15400
+ 4027 17
+ 127 15402
= 15403 128
+ 4027 1
+ 1 4027
= 15405 15406
spec 15 2372 2614
spec 15407 5 15408
refl 15401
law 15410
subst 15404 15400 15393 15409 15411
+ 15358 1
+ 127 15405
= 15413 15414
spec 10716 2372 10717
spec 15415 5 15416
subst 15392 15401 15394 15412 15417
subst 15392 15394 15338 15399 15418
refl 15387
law 15420
subst 15391 15386 15338 15419 15421
+ 15359 1
+ 15357 15413
= 15423 15424
* 553 553
* 142 15426
* 17 15427
+ 15428 5
+ 15429 1
+ 15428 8
= 15430 15431
all 15432
spec 23 15336 2614
spec 15433 15337 15434
spec 15425 5 15435
subst 15385 15387 15339 15422 15436
refl 15380
law 15438
subst 15384 15379 15339 15437 15439
+ 15360 1
+ 5678 15423
= 15441 15442
* 17 5444
+ 15444 5
+ 15445 1
+ 15444 8
= 15446 15447
all 15448
spec 23 5776 2614
spec 15449 15349 15450
spec 15443 5 15451
subst 15378 15380 15340 15440 15452
refl 15373
law 15454
subst 15377 15372 15340 15453 15455
+ 15361 1
+ 15354 15441
= 15457 15458
* 17 1799
+ 15460 5
+ 15461 1
+ 15460 8
= 15462 15463
all 15464
spec 23 15333 2614
spec 15465 15350 15466
spec 15459 5 15467
subst 15371 15373 15341 15456 15468
refl 15366
law 15470
subst 15370 15365 15341 15469 15471
+ 15362 1
+ 5617 15457
= 15473 15474
+ 15400 1
+ 2372 8
= 15476 15477
all 15478
spec 23 64 2614
spec 15479 15351 15480
spec 15475 5 15481
subst 15364 15366 15342 15472 15482
= 15346 42
= 15345 1
+ 5776 17
+ 64 15486
* 15487 10646
+ 5678 127
+ 5617 15489
* 15490 10691
= 15491 1
+ 64 15333
+ 15493 15350
+ 5617 15354
+ 15495 1
+ 5617 15376
= 15496 15497
spec 15479 15333 15480
spec 15498 15350 15499
* 64 10646
* 15486 10646
+ 15501 15502
* 5617 10691
* 15489 10691
+ 15504 15505
= 15506 1
+ 15493 15502
+ 15495 15505
= 15509 15496
= 15505 1
+ 5776 15336
+ 15512 15337
+ 5678 15357
+ 15514 1
+ 5678 15390
= 15515 15516
spec 15449 15336 15450
spec 15517 15337 15518
* 5776 10646
* 17 10646
+ 15520 15521
* 5678 10691
* 127 10691
+ 15523 15524
= 15525 1
+ 15512 15521
+ 15514 15524
= 15528 15515
= 15524 1
+ 5211 2372
+ 4890 4027
= 15532 15406
refl 15531
law 15534
subst 15533 5211 17 5212 15535
* 127 298
+ 4890 330
= 15537 15538
* 142 8
+ 2140 2142
= 15540 15541
all 15542
spec 74 17 2614
spec 15543 51 15544
spec 15539 127 15545
subst 15530 15531 15337 15536 15546
refl 15527
law 15548
subst 15529 15521 15337 15547 15549
+ 1 15524
= 15525 15551
= 15523 1
* 5776 51
* 5776 127
+ 15554 15555
* 5678 51
* 5678 142
+ 15557 15558
= 15559 1
+ 5776 15555
+ 5678 15558
= 15562 15383
= 15558 1
* 2372 127
* 1 15565
* 4027 142
* 5 15567
= 15568 59
spec 5844 127 5845
refl 15566
law 15571
subst 15569 15565 15335 15570 15572
* 5678 1
* 5 5842
= 15574 15575
spec 85 2372 5792
spec 15576 127 15577
subst 15564 15566 15336 15573 15578
refl 15561
law 15580
subst 15563 15555 15336 15579 15581
+ 1 15558
= 15559 15583
spec 53 5776 2614
refl 15556
law 15586
subst 15584 15554 5776 15585 15587
subst 15560 15561 15512 15582 15588
* 5678 298
+ 15557 15574
= 15590 15591
* 15444 8
* 15444 5
* 15444 1
+ 15594 15595
= 15593 15596
all 15597
spec 74 5776 2614
spec 15598 51 15599
spec 15592 127 15600
subst 15553 15556 15512 15589 15601
refl 15522
law 15603
subst 15552 15520 15512 15602 15604
subst 15526 15527 15513 15550 15605
* 15489 1
+ 15574 330
= 15607 15608
* 15445 1
+ 15595 59
= 15610 15611
all 15612
spec 80 5776 2614
spec 15613 17 15614
spec 15609 10646 15615
subst 15511 15522 15513 15606 15616
subst 15511 15513 15350 15519 15617
refl 15508
law 15619
subst 15510 15502 15350 15618 15620
+ 1 15505
= 15506 15622
= 15504 1
* 64 51
* 64 127
+ 15625 15626
* 5617 51
* 5617 142
+ 15628 15629
= 15630 1
+ 64 15626
+ 5617 15629
= 15633 15369
* 5617 1
* 5 70
= 15635 15636
spec 85 5 5792
spec 15637 127 15638
refl 15632
law 15640
subst 15634 15626 15333 15639 15641
+ 1 15629
= 15630 15643
spec 53 64 2614
refl 15627
law 15646
subst 15644 15625 64 15645 15647
subst 15631 15632 15493 15642 15648
* 5617 298
+ 15628 15635
= 15650 15651
* 2372 8
* 2372 5
+ 15654 5814
= 15653 15655
all 15656
spec 74 64 2614
spec 15657 51 15658
spec 15652 127 15659
subst 15624 15627 15493 15649 15660
refl 15503
law 15662
subst 15623 15501 15493 15661 15663
subst 15507 15508 15494 15621 15664
* 15490 1
+ 15635 15607
= 15666 15667
* 15400 1
+ 5814 59
= 15669 15670
all 15671
spec 80 64 2614
spec 15672 15486 15673
spec 15668 10646 15674
subst 15492 15503 15494 15665 15675
subst 15492 15494 15352 15500 15676
* 15487 394
* 15490 434
= 15679 15666
= 434 1
spec 7667 51 7668
= 1 10703
= 10703 1
= 14905 208
refl 10670
law 15686
subst 15685 6366 127 6368 15687
addS 127 0
law 15689
subst 15684 10670 394 15688 15690
refl 10666
law 15692
subst 15683 10666 394 15691 15693
subst 15681 10666 10646 15682 15694
refl 15678
law 15696
subst 15680 394 10646 15695 15697
* 1 434
= 15345 15699
= 15344 1
+ 64 5776
+ 15702 17
+ 5617 5678
+ 15704 1
+ 5617 15383
= 15705 15706
spec 15479 5776 15480
spec 15707 17 15708
= 15344 8078
= 15343 1
* 1 15393
* 5 25
+ 5617 59
= 15713 15714
spec 73 5 14782
spec 15715 2372 15716
= 15343 59
= 2237 1
= 2237 42
refl 1600
law 15721
subst 15720 938 2372 4033 15722
subst 15719 15400 15393 15409 15723
refl 1603
law 15725
subst 15718 1600 15393 15724 15726
subst 15711 15712 15702 15717 15727
refl 1604
law 15729
subst 15710 1603 15702 15728 15730
subst 15701 15703 15487 15709 15731
refl 1605
law 15733
subst 15700 1604 15487 15732 15734
subst 15485 15678 15488 15698 15735
subst 15485 15488 15352 15677 15736
refl 1606
law 15738
subst 15484 1605 15352 15737 15739
subst 15348 15353 15342 15483 15740
subst 15347 1606 15342 15741 15739
+ 15336 15393
+ 5776 15743
+ 15333 15744
+ 64 15745
+ 17 15746
+ 17 4027
+ 15357 15748
+ 5678 15749
+ 15354 15750
+ 5617 15751
+ 127 15752
= 15753 1
+ 17 15745
+ 64 15755
+ 127 15751
+ 5617 15757
= 15758 15369
= 15757 1
+ 17 15744
+ 15333 15761
+ 127 15750
+ 15354 15763
= 15764 15376
= 15763 1
+ 17 15743
+ 5776 15767
+ 127 15749
+ 5678 15769
= 15770 15383
= 15769 1
+ 15336 15394
+ 127 15748
+ 15357 15774
= 15775 15390
refl 15773
law 15777
subst 15776 15394 15338 15399 15778
+ 127 15390
+ 15357 128
= 15780 15781
spec 10699 15336 10700
spec 15782 15393 15783
subst 15772 15773 15339 15779 15784
refl 15768
law 15786
subst 15771 15767 15339 15785 15787
+ 127 15383
+ 5678 128
= 15789 15790
spec 10699 5776 10700
spec 15791 15743 15792
subst 15766 15768 15340 15788 15793
refl 15762
law 15795
subst 15765 15761 15340 15794 15796
+ 127 15376
+ 15354 128
= 15798 15799
spec 10699 15333 10700
spec 15800 15744 15801
subst 15760 15762 15341 15797 15802
refl 15756
law 15804
subst 15759 15755 15341 15803 15805
+ 127 15369
+ 5617 128
= 15807 15808
spec 10699 64 10700
spec 15809 15745 15810
subst 15754 15756 15342 15806 15811
= 15331 128
= 15330 1
+ 1 1835
+ 51 15815
* 15816 15393
+ 5 5140
+ 51 15818
* 15819 15748
= 15820 1
+ 15333 15512
+ 64 15822
+ 15393 15823
+ 15354 15514
+ 5617 15825
+ 15748 15826
= 15827 1
+ 15336 2372
+ 5776 15829
+ 15333 15830
+ 64 15831
+ 5 15832
+ 15357 4027
+ 5678 15834
+ 15354 15835
+ 5617 15836
+ 17 15837
= 15838 1
+ 5 15831
+ 64 15840
+ 17 15836
+ 5617 15842
= 15843 15369
= 15842 1
+ 5 15830
+ 15333 15846
+ 17 15835
+ 15354 15848
= 15849 15376
= 15848 1
+ 5 15829
+ 5776 15852
+ 17 15834
+ 5678 15854
= 15855 15383
+ 17 15390
+ 15357 25
= 15857 15858
spec 14973 15336 14974
spec 15859 2372 15860
refl 15853
law 15862
subst 15856 15852 15743 15861 15863
+ 17 15383
+ 5678 25
= 15865 15866
spec 14973 5776 14974
spec 15867 15829 15868
subst 15851 15853 15744 15864 15869
refl 15847
law 15871
subst 15850 15846 15744 15870 15872
+ 17 15376
+ 15354 25
= 15874 15875
spec 14973 15333 14974
spec 15876 15830 15877
subst 15845 15847 15745 15873 15878
refl 15841
law 15880
subst 15844 15840 15745 15879 15881
+ 17 15369
+ 5617 25
= 15883 15884
spec 14973 64 14974
spec 15885 15831 15886
subst 15839 15841 15746 15882 15887
+ 2372 15823
+ 5 15889
+ 4027 15826
+ 17 15891
= 15892 25
= 15891 1
+ 2372 15822
+ 64 15895
+ 4027 15825
+ 5617 15897
= 15898 15369
= 15897 1
+ 2372 15512
+ 15333 15901
+ 4027 15514
+ 15354 15903
= 15904 15376
= 15903 1
+ 2372 15336
+ 5776 15907
+ 4027 15357
+ 5678 15909
= 15910 15383
spec 15407 15336 15408
refl 15908
law 15913
subst 15911 15907 15829 15912 15914
+ 4027 15383
+ 5678 15405
= 15916 15917
+ 5444 8
+ 5444 1
+ 5 15920
= 15919 15921
all 15922
spec 34 2372 2614
spec 15923 5776 15924
spec 15918 15336 15925
subst 15906 15908 15830 15915 15926
refl 15902
law 15928
subst 15905 15901 15830 15927 15929
+ 4027 15376
+ 15354 15405
= 15931 15932
spec 15923 15333 15924
spec 15933 15512 15934
subst 15900 15902 15831 15930 15935
refl 15896
law 15937
subst 15899 15895 15831 15936 15938
+ 4027 15369
+ 5617 15405
= 15940 15941
spec 15923 64 15924
spec 15942 15822 15943
subst 15894 15896 15832 15939 15944
refl 15890
law 15946
subst 15893 15889 15832 15945 15947
+ 15748 1
+ 17 15405
= 15949 15950
spec 14639 2372 14640
spec 15951 15823 15952
subst 15828 15890 15833 15948 15953
subst 15828 15833 15746 15888 15954
* 51 15393
* 15815 15393
+ 15956 15957
* 51 15748
* 15818 15748
+ 15959 15960
= 15961 1
+ 15393 15957
+ 15748 15960
= 15964 15949
= 15960 1
+ 15333 15336
+ 15702 15967
+ 15354 15357
+ 15704 15969
= 15970 1
+ 5776 15967
+ 64 15972
+ 5678 15969
+ 5617 15974
= 15975 15369
+ 5678 15376
+ 15354 15383
= 15977 15978
+ 15444 1
+ 5 15980
= 15447 15981
all 15982
spec 34 5776 2614
spec 15983 15333 15984
spec 15979 15336 15985
refl 15973
law 15987
subst 15976 15972 15822 15986 15988
spec 15707 15967 15708
subst 15971 15973 15823 15989 15990
* 1835 15393
+ 15712 15992
* 5 15748
* 5140 15748
+ 15994 15995
= 15996 1
+ 15702 15992
+ 15704 15995
= 15999 15705
= 15995 1
* 1835 5
* 1835 2372
+ 16002 16003
* 5140 17
* 5140 4027
+ 16005 16006
= 16007 1
+ 15333 16003
+ 15354 16006
= 16010 15376
= 16006 1
* 127 2372
* 1 16013
* 142 4027
* 5 16015
= 16016 59
= 16015 1
* 938 127
* 2236 142
= 16020 4030
refl 16019
law 16022
subst 16021 938 2372 4033 16023
= 1 16020
* 142 330
= 5763 16026
spec 5709 17 5710
spec 16027 127 16028
subst 16025 16019 16013 16029 16023
subst 16018 16019 15565 16024 16030
subst 16018 15565 15335 15570 16031
refl 16014
law 16033
subst 16017 16013 15335 16032 16034
spec 5791 2372 5793
subst 16012 16014 15336 16035 16036
refl 16009
law 16038
subst 16011 16003 15336 16037 16039
+ 1 16006
= 16007 16041
= 16005 1
* 1 163
* 5 161
= 16045 59
refl 16044
law 16047
subst 16046 163 5402 5699 16048
spec 5791 5 5793
subst 16043 16044 15333 16049 16050
refl 16004
law 16052
subst 16042 16002 15333 16051 16053
subst 16008 16009 15967 16040 16054
* 5140 25
+ 16005 5789
= 16056 16057
* 2362 8
* 2362 5
* 2362 1
+ 16060 16061
= 16059 16062
all 16063
spec 74 1835 2614
spec 16064 5 16065
spec 16058 2372 16066
subst 16001 16004 15967 16055 16067
refl 15998
law 16069
subst 16000 15992 15967 16068 16070
+ 1 15995
= 15996 16072
refl 15993
law 16074
subst 16073 15712 15702 15717 16075
subst 15997 15998 15968 16071 16076
* 15818 1
+ 59 5789
= 16078 16079
spec 79 1835 14808
spec 16080 15393 16081
subst 15966 15993 15968 16077 16082
subst 15966 15968 15823 15991 16083
refl 15963
law 16085
subst 15965 15957 15823 16084 16086
+ 1 15960
= 15961 16088
= 15959 1
* 51 2372
+ 581 16091
* 51 4027
+ 3448 16093
= 16094 1
+ 5 16091
+ 17 16093
= 16097 25
spec 56 2372 2614
refl 16096
law 16100
subst 16098 16091 2372 16099 16101
+ 1 16093
= 16094 16103
spec 56 5 2614
refl 16092
law 16106
subst 16104 581 5 16105 16107
subst 16095 16096 15393 16102 16108
* 51 25
+ 3448 55
= 16110 16111
* 51 8
+ 581 55
= 16113 16114
all 16115
spec 74 51 2614
spec 16116 5 16117
spec 16112 2372 16118
subst 16090 16092 15393 16109 16119
refl 15958
law 16121
subst 16089 15956 15393 16120 16122
subst 15962 15963 15824 16087 16123
* 15819 1
+ 55 16078
= 16125 16126
spec 14894 15815 14895
spec 16127 15393 16128
subst 15821 15958 15824 16124 16129
subst 15821 15824 15746 15955 16130
* 15816 1600
* 15819 2237
= 16133 16125
refl 16132
law 16135
subst 16134 1600 15393 15724 16136
* 1 2237
= 15330 16138
= 677 1
+ 15815 51
+ 15818 51
= 16142 1
+ 51 1835
+ 1 16144
+ 5 298
+ 51 8
= 16146 16147
spec 34 1 2614
spec 33 51 16149
spec 16148 1835 16150
+ 1835 51
+ 1 16152
+ 5140 51
+ 5 16154
= 16155 8
+ 5140 1
+ 1 5140
= 16157 16158
spec 15 1835 2614
spec 16159 51 16160
refl 16153
law 16162
subst 16156 16152 16144 16161 16163
+ 15818 1
+ 5 16157
= 16165 16166
spec 22 1835 14681
spec 16167 51 16168
subst 16143 16153 16145 16164 16169
subst 16143 16145 15816 16151 16170
s 15815
= 1 16142
+ 15815 0
s 16174
+ 15818 0
s 16176
= 16177 208
add0 15815
law 16179
refl 16175
law 16181
subst 16178 16174 15815 16180 16182
addS 15815 0
law 16184
subst 16143 16175 16172 16183 16185
refl 16141
law 16187
subst 16173 16141 16172 16186 16188
= 677 208
= 676 1
* 10646 1
* 10691 5
= 16193 1
+ 55 330
+ 581 2140
= 16196 1
+ 1 330
+ 5 2140
= 16199 8
refl 16198
law 16201
subst 16200 330 1835 5798 16202
+ 1 2140
= 16196 16204
refl 16195
law 16206
subst 16205 55 1 2885 16207
subst 16197 16198 15815 16203 16208
* 10691 1
+ 55 2142
= 16210 16211
spec 14894 127 14895
spec 16212 1 16213
subst 16194 16195 15815 16209 16214
= 676 64
refl 1288
law 16217
subst 16216 394 10646 15695 16218
subst 16191 16192 15815 16215 16219
refl 1599
law 16221
subst 16190 1288 15815 16220 16222
subst 16140 16172 16141 16189 16223
subst 16140 16141 15816 16171 16224
refl 1601
law 16226
subst 16139 1599 15816 16225 16227
subst 15814 16132 15817 16137 16228
subst 15814 15817 15746 16131 16229
refl 1602
law 16231
subst 15813 1601 15746 16230 16232
subst 15332 15747 15342 15812 16233
subst 15332 15342 1606 15742 16234
gen 16235
gen 16236
gen 16237
gen 16238
mp 1611 15329 16239
intro 16240
imp 1580 14104
all 16242
imp 16243 89
all 16244
imp 16245 89
imp 219 16246
all 16247
spec 16247 1 2614
spec 107 1 2614
mp 107 16249 16250
intro 16251
imp 1300 14104
all 16253
imp 16254 89
all 16255
imp 16256 89
imp 317 16257
imp 16247 16258
all 16259
imp 2705 1589
all 16261
imp 16262 89
all 16263
imp 16264 89
imp 112 16265
ind 16247
s 6896
* 16268 1
* 603 0
s 16270
= 16269 16271
imp 16272 89
all 16273
imp 16274 89
imp 2705 16275
all 16276
spec 16263 0 2614
mp 16277 16278 2733
intro 16279
intro 16280
mp 16266 16267 16281
spec 14046 5 14047
mp 117 16283 14049
mp 317 16284 2614
mp 219 2614 16285
* 13546 17
s 16287
= 14114 16288
imp 16289 89
all 16290
imp 16291 89
imp 5988 16292
all 16293
imp 16294 89
all 16295
imp 16296 89
* 1545 5
= 16298 14314
imp 16299 89
all 16300
imp 16301 89
imp 16302 89
all 16303
* 1651 5
= 16305 14326
imp 16306 89
all 16307
imp 16308 89
imp 16309 89
all 16310
imp 16311 89
imp 2204 16312
imp 14260 16313
imp 13544 16314
imp 1927 16315
imp 6887 3094
imp 302 16317
all 16318
* 1728 5
s 14352
= 16320 16321
imp 16322 89
all 16323
imp 16324 89
imp 16325 89
all 16326
imp 16327 89
imp 317 16328
imp 5975 16329
imp 16319 16330
imp 2843 16331
all 16332
imp 1096 3179
imp 302 16334
all 16335
* 1760 5
* 12837 1
s 16338
= 16337 16339
imp 16340 89
all 16341
imp 16342 89
imp 16343 89
all 16344
imp 16345 89
imp 317 16346
imp 1540 16347
imp 16336 16348
imp 2972 16349
all 16350
all 16351
spec 1561 127 2614
spec 16352 17 16353
spec 16333 17 16354
spec 16316 5 16355
mp 1529 16356 2614
mp 1536 16357 2614
mp 3453 16358 4003
mp 1781 16359 2614
* 14457 17
s 16361
= 14485 16362
imp 16363 89
all 16364
imp 16365 89
imp 9078 16366
all 16367
imp 16368 89
all 16369
imp 16370 89
= 7 597
imp 16372 89
all 16373
imp 16374 89
* 13799 1
* 13830 17
s 16377
= 16376 16378
imp 16379 89
all 16380
imp 16381 89
imp 16375 16382
all 16383
imp 16384 89
all 16385
imp 16386 89
* 142 16362
+ 16388 17
* 14457 16389
s 16390
= 14485 16391
imp 16392 89
all 16393
imp 16394 89
imp 9078 16395
all 16396
* 17 14314
+ 16398 1
spec 16385 16399 2614
* 1760 1
= 16401 5
imp 16402 89
all 16403
imp 16404 89
s 14559
* 14168 16406
* 127 16406
+ 16408 5
* 13546 16409
s 16410
= 1 16391
* 14457 1
s 16413
* 142 16414
+ 16415 1
* 14457 16416
s 16417
* 14459 16414
= 16418 16419
* 13830 1
s 16421
* 5 16422
+ 16423 1
* 13830 16424
s 16425
* 13830 5
s 16427
* 16428 16422
= 16426 16429
all 16430
spec 1572 13546 2614
spec 16431 127 16432
spec 16420 5 16433
refl 16411
law 16435
subst 16412 16411 16407 16434 16436
imp 6278 89
* 14459 16362
= 14485 16439
imp 16440 89
all 16441
imp 16442 89
* 13830 553
s 16444
= 16401 16445
imp 16446 89
all 16447
imp 16448 89
* 16445 5
= 16401 16450
imp 16451 89
all 16452
imp 16453 89
imp 16449 16454
= 14409 17
imp 16456 89
all 16457
imp 16458 89
= 14409 69
imp 16460 89
all 16461
imp 16462 89
imp 16459 16463
all 16464
* 208 596
s 16466
spec 1466 16467 2614
spec 16465 14168 16468
spec 16455 16406 16469
= 16376 16445
imp 16471 89
all 16472
imp 16473 89
imp 6422 16474
spec 16475 1 2614
spec 225 1 2614
spec 224 142 16477
spec 246 142 5989
mp 9078 16479 2614
mp 12984 16478 16480
mp 16438 16481 2614
mp 2245 16476 16482
mp 14489 16470 16483
mp 16443 2614 16484
intro 16485
* 13830 127
s 16487
* 16445 16488
= 16376 16489
imp 16490 89
all 16491
imp 16492 89
subst 261 1 142 2614 4704
* 597 703
s 16495
* 16496 1
= 16497 5
imp 16498 89
all 16499
imp 16500 89
* 16406 14168
= 1 16439
* 14459 1
* 1 14459
= 16504 16505
spec 66 14168 2614
spec 16506 16406 16507
refl 16407
law 16509
subst 16503 16407 16502 16508 16510
* 12807 1
= 16512 16362
imp 16513 89
all 16514
imp 16515 89
= 16497 16488
imp 16517 89
all 16518
imp 16519 89
* 16488 5
= 16497 16521
imp 16522 89
all 16523
imp 16524 89
imp 16520 16525
* 2646 759
s 16527
* 16528 1
= 16529 17
imp 16530 89
all 16531
imp 16532 89
= 16529 69
imp 16534 89
all 16535
imp 16536 89
imp 16533 16537
all 16538
spec 1466 12778 2614
spec 16539 16406 16540
spec 16526 14168 16541
* 12778 17
= 16543 16406
spec 16514 17 2614
mp 16544 16545 2614
intro 16546
mp 16516 16542 16547
subst 16501 16502 16407 16511 16548
subst 16493 142 1 16494 16549
mp 16443 2614 16550
intro 16551
mp 16438 16486 16552
intro 16553
dne 16554
subst 16405 16407 16411 16437 16555
intro 16556
gen 16557
mp 16397 16400 16558
intro 16559
mp 16387 2614 16560
intro 16561
gen 16562
mp 16301 2614 16563
intro 16564
dne 16565
mp 16371 2614 16566
intro 16567
gen 16568
mp 16304 16360 16569
intro 16570
dne 16571
mp 16297 2614 16572
intro 16573
gen 16574
mp 16245 16286 16575
intro 16576
dne 16577
intro 16578
intro 16579
gen 16580
mp 16260 16282 16581
mp 16248 16252 16582
intro 16583
intro 16584
gen 16585
gen 16586
mp 1598 16241 16587
intro 16588
s 163
* 17 16590
+ 16591 5
* 127 16592
s 16593
= 16594 1
* 5 470
* 1 16596
+ 5295 5617
+ 16597 16598
+ 51 16599
s 938
* 16601 16590
= 1 16602
= 16602 1
+ 51 5617
+ 51 5295
* 16605 16606
+ 51 2372
+ 51 5402
* 16608 16609
= 16610 1
+ 16597 5617
+ 16606 16612
* 5 15335
+ 16614 2372
+ 16609 16615
= 16616 1
+ 5295 16612
+ 51 16618
+ 5402 16615
+ 51 16620
= 16621 298
+ 16614 1
+ 5402 16623
+ 5402 1
+ 16614 16625
= 16624 16626
+ 2367 8
+ 2367 1
+ 5 16629
= 16628 16630
all 16631
spec 34 5295 2614
spec 16632 16597 16633
spec 16627 5617 16634
refl 16619
law 16636
subst 16622 16618 16599 16635 16637
+ 16609 1
+ 51 16625
= 16639 16640
+ 14890 1
= 16642 16147
all 16643
spec 23 51 2614
spec 16644 5295 16645
spec 16641 16612 16646
subst 16617 16619 16600 16638 16647
* 51 16606
* 5617 16606
+ 16649 16650
* 51 16609
* 2372 16609
+ 16652 16653
= 16654 1
+ 16606 16650
+ 16609 16653
= 16657 16639
= 16653 1
+ 5617 16597
+ 2372 1
+ 1 2372
= 16661 16662
spec 15 5617 2614
spec 16663 16597 16664
* 5617 5295
+ 15628 16666
* 2372 51
* 2372 5402
+ 16668 16669
= 16670 1
+ 5617 16666
+ 2372 16669
= 16673 16661
= 16669 1
* 1 470
* 5 16676
* 5 15334
* 17 16678
= 16679 1
* 64 470
spec 15637 470 15638
* 59 470
* 69 15334
* 1 15334
= 16684 16685
= 70 5295
spec 66 5 2614
spec 16687 1 16688
refl 16683
law 16690
subst 16686 59 64 16689 16691
= 1 16684
spec 5693 1 5694
spec 84 470 16694
subst 16693 16683 16677 16695 16691
subst 16680 16683 16681 16692 16696
subst 16680 16681 16597 16682 16697
* 17 5295
* 5 16699
* 127 5402
* 17 16701
= 16702 70
= 16701 1
* 5295 17
spec 5821 17 5822
* 70 17
* 163 127
= 16708 1835
refl 16707
law 16710
subst 16709 70 5295 5301 16711
= 1 16708
spec 5692 17 5832
subst 16713 16707 16699 16714 16711
subst 16704 16707 16705 16712 16715
subst 16704 16705 16676 16706 16716
refl 16700
law 16718
subst 16703 16699 16676 16717 16719
spec 7803 5295 7804
subst 16675 16700 16677 16720 16721
subst 16675 16677 16597 16698 16722
refl 16672
law 16724
subst 16674 16666 16597 16723 16725
+ 1 16669
= 16670 16727
spec 53 5617 2614
refl 16667
law 16730
subst 16728 15628 5617 16729 16731
subst 16671 16672 16660 16726 16732
* 2372 298
+ 16668 5814
= 16734 16735
* 4027 8
+ 5680 5842
= 16737 16738
all 16739
spec 74 5617 2614
spec 16740 51 16741
spec 16736 5295 16742
subst 16659 16667 16660 16733 16743
subst 16659 16660 16612 16665 16744
refl 16656
law 16746
subst 16658 16650 16612 16745 16747
+ 1 16653
= 16654 16749
= 16652 1
* 51 5295
+ 350 16752
* 51 5402
+ 350 16754
= 16755 1
+ 51 16752
+ 51 16754
= 16758 298
spec 56 5295 2614
refl 16757
law 16761
subst 16759 16752 5295 16760 16762
+ 1 16754
= 16755 16764
refl 16753
law 16766
subst 16765 350 51 4889 16767
subst 16756 16757 16606 16763 16768
* 51 298
+ 350 55
= 16770 16771
spec 16116 51 16117
spec 16772 5295 16773
subst 16751 16753 16606 16769 16774
refl 16651
law 16776
subst 16750 16649 16606 16775 16777
subst 16655 16656 16613 16748 16778
* 16608 1
+ 55 5814
= 16780 16781
spec 14894 5617 14895
spec 16782 16606 16783
subst 16611 16651 16613 16779 16784
subst 16611 16613 16600 16648 16785
* 16605 1563
* 16608 16590
= 16788 16780
= 16590 1
+ 5295 51
+ 1 5402
= 16625 16792
spec 15 5295 2614
spec 16793 51 16794
s 5295
+ 5402 51
= 1 16797
= 16797 1
+ 5295 0
s 16800
+ 5402 0
s 16802
= 16803 208
add0 5295
law 16805
refl 16801
law 16807
subst 16804 16800 5295 16806 16808
addS 5295 0
law 16810
subst 16799 16801 16796 16809 16811
refl 16791
law 16813
subst 16798 16791 16796 16812 16814
= 16590 208
refl 1563
law 16817
subst 16816 70 5295 5301 16818
subst 16790 16796 16791 16815 16819
subst 16790 16791 16606 16795 16820
refl 16787
law 16822
subst 16789 1563 16606 16821 16823
* 1 16590
= 16602 16825
= 16601 1
+ 5617 51
spec 16663 51 16664
s 5617
+ 2372 51
= 1 16831
= 16831 1
+ 5617 0
s 16834
+ 2372 0
s 16836
= 16837 208
add0 5617
law 16839
refl 16835
law 16841
subst 16838 16834 5617 16840 16842
addS 5617 0
law 16844
subst 16833 16835 16830 16843 16845
refl 16828
law 16847
subst 16832 16828 16830 16846 16848
= 16601 208
refl 1568
law 16851
subst 16850 69 5617 7809 16852
subst 16827 16830 16828 16849 16853
subst 16827 16828 16605 16829 16854
refl 1569
law 16856
subst 16826 1568 16605 16855 16857
subst 16604 16787 16607 16824 16858
subst 16604 16607 16600 16786 16859
subst 16603 1569 16600 16860 16857
+ 16599 51
+ 5402 2372
+ 16614 16863
+ 16864 51
= 16865 1
+ 51 16598
+ 16597 16867
+ 16614 298
+ 51 16623
= 16869 16870
* 17 15356
+ 16872 8
+ 16872 1
+ 5 16874
= 16873 16875
all 16876
spec 34 16597 2614
spec 16877 51 16878
spec 16871 16598 16879
+ 16598 51
+ 16597 16881
+ 16863 51
+ 16614 16883
= 16884 16623
= 16883 1
+ 5295 16605
+ 5402 298
= 16888 16640
spec 16632 51 16633
spec 16889 5617 16890
+ 5295 16828
+ 5402 16831
= 16893 16625
refl 16892
law 16895
subst 16894 16828 16605 16829 16896
+ 16863 1
+ 5402 16661
= 16898 16899
+ 2367 5
+ 16901 1
= 16902 16628
all 16903
spec 23 5295 2614
spec 16904 5617 16905
spec 16900 51 16906
subst 16886 16892 16887 16897 16907
subst 16886 16887 16867 16891 16908
refl 16882
law 16910
subst 16885 16881 16867 16909 16911
+ 16864 1
+ 16614 16898
= 16913 16914
+ 16872 5
+ 16916 1
= 16917 16873
all 16918
spec 23 16597 2614
spec 16919 16598 16920
spec 16915 51 16921
subst 16866 16882 16868 16912 16922
subst 16866 16868 16600 16880 16923
s 16599
= 1 16865
+ 16599 0
s 16927
+ 16864 0
s 16929
= 16930 208
add0 16599
law 16932
refl 16928
law 16934
subst 16931 16927 16599 16933 16935
addS 16599 0
law 16937
subst 16866 16928 16925 16936 16938
refl 16862
law 16940
subst 16926 16862 16925 16939 16941
= 16594 208
= 16593 1
* 1 5617
+ 16945 5
+ 1 16946
* 17 16947
* 5 2372
+ 16949 17
+ 5 16950
* 127 16951
= 16952 1
* 17 16946
+ 70 16954
* 127 16950
+ 163 16956
= 16957 1
+ 5295 16954
+ 5402 16956
= 16960 16625
= 16956 1
* 17 16945
+ 16963 69
* 127 16949
+ 16965 938
= 16966 1
+ 16597 69
+ 16614 938
= 16969 16623
refl 16968
law 16971
subst 16970 69 5617 7809 16972
+ 1 938
= 16966 16974
= 16965 1
* 17 5617
* 1 16977
* 5 16013
= 16979 59
= 16013 1
* 5617 17
spec 7803 17 7804
* 69 17
= 16019 1835
refl 16984
law 16986
subst 16985 69 5617 7809 16987
= 1 16019
spec 7814 17 7815
subst 16989 16984 16977 16990 16987
subst 16981 16984 16982 16988 16991
subst 16981 16982 16596 16983 16992
refl 16978
law 16994
subst 16980 16977 16596 16993 16995
* 5295 5617
spec 5821 5617 5822
* 70 5617
* 163 2372
= 17000 5776
refl 16999
law 17002
subst 17001 70 5295 5301 17003
= 1 17000
spec 5692 5617 5832
subst 17005 16999 16963 17006 17003
subst 16976 16999 16997 17004 17007
subst 16976 16997 16978 16998 17008
subst 16976 16978 16597 16996 17009
refl 16964
law 17011
subst 16975 16963 16597 17010 17012
subst 16967 16968 16612 16973 17013
+ 16949 1
* 127 17015
+ 16965 330
= 17016 17017
spec 15543 16945 15544
spec 17018 5 17019
subst 16962 16964 16612 17014 17020
refl 16959
law 17022
subst 16961 16954 16612 17021 17023
+ 1 16956
= 16957 17025
refl 16955
law 17027
subst 17026 70 5295 5301 17028
subst 16958 16959 16618 17024 17029
spec 15543 1 15544
spec 14745 16946 17031
subst 16953 16955 16618 17030 17032
subst 16953 16618 16599 16635 17033
= 16593 330
= 16592 1
+ 16946 1
+ 16950 5
= 17038 1
+ 16945 13
+ 16949 8
+ 5 17015
= 17041 17042
* 17 4027
+ 17044 8
+ 17044 1
+ 5 17046
= 17045 17047
all 17048
spec 34 16945 2614
spec 17049 1 17050
spec 17043 5 17051
+ 16945 8
+ 16949 18
= 17054 17015
refl 17053
law 17056
subst 17055 8 13 8523 17057
+ 16950 1
+ 16949 25
= 17059 17060
+ 17044 5
+ 17062 1
= 17063 17045
all 17064
spec 23 16945 2614
spec 17065 5 17066
spec 17061 1 17067
subst 17039 17053 17040 17058 17068
subst 17039 17040 16947 17052 17069
= 16592 13
= 16591 1
* 5 16606
* 17 16609
= 17074 1
+ 5 16945
spec 6493 16945 6494
* 5 5295
+ 2432 17078
* 17 5402
+ 5211 17080
= 17081 1
+ 5 17078
+ 17 17080
= 17084 25
= 17080 1
* 64 17
spec 15637 17 15638
* 59 17
* 69 127
= 17090 1835
refl 17089
law 17092
subst 17091 59 64 16689 17093
= 1 17090
spec 84 17 16694
subst 17095 17089 17078 17096 17093
subst 17086 17089 17087 17094 17097
subst 17086 17087 16945 17088 17098
refl 17083
law 17100
subst 17085 17078 16945 17099 17101
+ 1 17080
= 17081 17103
refl 17079
law 17105
subst 17104 2432 5 10442 17106
subst 17082 17083 17076 17102 17107
spec 14761 5295 14762
subst 17075 17079 17076 17108 17109
subst 17075 17076 16946 17077 17110
= 16591 70
refl 1564
law 17113
subst 17112 1563 16606 16821 17114
subst 17072 17073 16946 17111 17115
refl 1565
law 17117
subst 17071 1564 16946 17116 17118
subst 17036 17037 16947 17070 17119
refl 1566
law 17121
subst 17035 1565 16947 17120 17122
subst 16944 16948 16599 17034 17123
refl 1567
law 17125
subst 16943 1566 16599 17124 17126
subst 16595 16925 16862 16942 17127
subst 16595 16862 16600 16924 17128
subst 16595 16600 1569 16861 17129
gen 17130
gen 17131
gen 17132
mp 1573 16589 17133
intro 17134
* 12160 5
* 12778 1
s 17137
= 17136 17138
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
all 17143
imp 17144 89
= 58 553
imp 17146 89
all 17147
spec 13543 208 2614
spec 1454 1 2614
mp 1454 17149 17150
= 128 142
imp 17152 89
all 17153
imp 17154 89
spec 5996 127 5997
+ 208 5
= 17157 17
spec 1578 5 2614
+ 6 17
= 17160 1
+ 51 13
+ 183 5
= 1 17163
= 17163 1
+ 10644 5
= 17166 1
+ 51 18
= 17168 298
refl 16147
law 17170
subst 17169 8 13 8523 17171
+ 10644 1
+ 51 25
= 17173 17174
spec 16644 5 16645
spec 17175 1 17176
subst 17167 16147 17162 17172 17177
= 17163 13
= 183 1
+ 5 51
spec 6493 51 6494
= 1 10664
= 10664 1
s 7583
= 10669 208
refl 17185
law 17187
subst 17186 7583 5 7585 17188
addS 5 0
law 17190
subst 17184 17185 6 17189 17191
refl 17181
law 17193
subst 17183 17181 6 17192 17194
subst 17180 17181 14890 17182 17195
refl 7
law 17197
subst 17179 6 14890 17196 17198
subst 17165 16642 17162 17178 17199
subst 17164 7 17162 17200 17198
+ 298 5
spec 16644 1 16645
spec 16643 5 17203
= 17160 42
= 6 1
+ 1 51
spec 15 1 2614
spec 14 51 17208
= 1 17181
= 17181 1
+ 1 0
s 17212
= 17185 208
add0 1
law 17215
refl 17213
law 17217
subst 17214 17212 1 17216 17218
addS 1 0
law 17220
subst 17211 17213 208 17219 17221
refl 17207
law 17223
subst 17210 17207 208 17222 17224
subst 17206 17207 298 17209 17225
refl 17157
law 17227
subst 17205 208 298 17226 17228
subst 17161 17202 17162 17204 17229
subst 17161 17162 7 17201 17230
subst 17161 7 17 2614 17231
mp 17158 17159 17232
intro 17233
mp 1580 17156 17234
mp 17155 17235 2614
mp 2204 17151 17236
* 13685 5
s 16512
= 17238 17239
imp 17240 89
all 17241
imp 17242 89
imp 17243 89
all 17244
imp 17245 89
* 12160 1
* 12159 12159
* 12159 17248
s 17249
= 17247 17250
imp 17251 89
all 17252
= 298 12159
imp 17254 89
all 17255
imp 17256 89
spec 1517 1541 2614
= 298 676
imp 17259 89
all 17260
imp 17261 89
imp 302 17262
imp 6834 17263
spec 1458 183 2614
spec 17264 553 17265
mp 6830 17266 14291
mp 2843 17267 2614
mp 17257 17258 17268
* 554 703
s 17270
* 17271 5
s 16497
= 17272 17273
imp 17274 89
all 17275
imp 17276 89
imp 17277 89
all 17278
imp 17279 89
* 434 17
* 434 13684
* 17281 17282
+ 17283 5
* 13685 17284
= 17285 17239
imp 17286 89
all 17287
imp 17288 89
* 394 12159
* 2451 17290
+ 17291 1
spec 17278 17292 2614
* 12160 17292
* 12778 17291
s 17295
= 17294 17296
spec 17287 17291 2614
= 17285 1
* 12160 17291
+ 17300 17247
* 13685 17283
+ 17302 17238
= 17303 1
+ 17300 17250
* 13684 13684
* 13684 17306
s 17307
+ 17302 17308
= 17309 1
* 1650 17291
s 17311
+ 17300 17312
* 12716 17283
s 17314
+ 17302 17315
= 17316 1
+ 12160 1650
* 17318 17291
s 17319
+ 13685 12716
* 17321 17283
s 17322
* 1 17283
s 17324
= 17323 17325
= 1 12807
= 12807 1
+ 394 183
* 17329 596
s 17330
+ 434 394
* 17332 617
s 17333
= 17334 1
+ 12159 1650
s 17336
= 1 17321
+ 13685 1
+ 13684 1
s 17340
= 17339 17341
spec 11 12159 2614
spec 17342 1650 17343
refl 17318
law 17345
subst 17338 17318 17337 17344 17346
= 17334 208
* 17332 1
+ 1272 1288
= 17349 17350
+ 554 5
* 17352 1
+ 2583 59
= 17353 17354
all 17355
spec 80 394 2614
spec 17356 183 17357
spec 17351 596 17358
refl 17331
law 17360
subst 17348 17330 17336 17359 17361
subst 17335 17337 17318 17347 17362
s 7678
= 12807 17364
+ 394 17
s 17366
= 1 17332
addS 394 17
law 17369
refl 17329
law 17371
subst 17368 17329 17367 17370 17372
= 554 208
+ 434 127
= 1 17375
refl 17366
law 17377
subst 17376 17366 142 2614 17378
refl 434
law 17380
subst 17374 142 17366 17379 17381
subst 14901 17367 17329 17373 17382
refl 12778
law 17384
subst 17365 434 17329 17383 17385
subst 17328 17331 17318 17363 17386
subst 17327 12778 17318 17387 17385
refl 17320
law 17389
subst 17326 17318 12778 17388 17390
+ 17300 17311
s 17392
+ 17302 17314
s 17394
= 17395 208
= 1 17322
* 17321 1
* 13685 1
* 12716 1
+ 17399 17400
= 17398 17401
+ 17271 5
* 17403 1
* 17271 1
+ 17405 59
= 17404 17406
all 17407
spec 80 12160 2614
spec 17408 1650 17409
spec 17402 17291 17410
refl 17319
law 17412
subst 17397 17319 17392 17411 17413
refl 17393
law 17415
subst 17396 17392 17319 17414 17416
addS 17300 17311
law 17418
subst 17317 17393 17320 17417 17419
subst 17317 17320 17296 17391 17420
+ 17302 208
= 17309 17422
= 1 17314
= 17314 1
* 183 2451
* 596 17290
* 17426 17427
* 617 17282
* 1 17429
= 17430 17307
* 394 17281
= 1 17432
= 17432 1
* 394 6908
* 394 17
* 434 17436
= 17437 1272
refl 17435
law 17439
subst 17438 6908 596 2614 17440
+ 16949 5402
+ 5617 17442
+ 5 17443
= 1 17437
= 17437 1
+ 5 5617
* 10646 17447
* 10691 15337
= 17449 1
+ 17447 17442
+ 15337 1
+ 17 16661
= 17452 17453
spec 14639 5617 14640
spec 17454 17442 17455
* 51 17447
* 127 17447
+ 17457 17458
* 51 15337
* 142 15337
+ 17460 17461
= 17462 1
+ 17447 17458
+ 15337 17461
= 17465 17452
= 17461 1
+ 5402 16949
+ 1 2367
= 16629 17469
spec 15 5402 2614
spec 17470 16949 17471
* 127 5617
+ 163 17473
* 142 2372
+ 161 17475
= 17476 1
+ 5402 17473
+ 2367 17475
= 17479 16629
= 17475 1
* 5 938
* 17 2236
= 17483 70
refl 17482
law 17485
subst 17484 938 2372 4033 17486
* 5402 17
spec 5689 17 5695
* 163 17
* 161 127
= 17491 1835
refl 17490
law 17493
subst 17492 163 5402 5699 17494
= 1 17491
spec 5705 17 5711
subst 17496 17490 17473 17497 17494
subst 17481 17490 17488 17495 17498
subst 17481 17488 17482 17489 17499
subst 17481 17482 16949 17487 17500
refl 17478
law 17502
subst 17480 17473 16949 17501 17503
+ 1 17475
= 17476 17505
refl 17474
law 17507
subst 17506 163 5402 5699 17508
subst 17477 17478 17468 17504 17509
* 142 25
+ 161 2142
= 17511 17512
* 553 8
+ 742 744
= 17514 17515
all 17516
spec 74 127 2614
spec 17517 5 17518
spec 17513 5617 17519
subst 17467 17474 17468 17510 17520
subst 17467 17468 17442 17472 17521
refl 17464
law 17523
subst 17466 17458 17442 17522 17524
+ 1 17461
= 17462 17526
= 17460 1
* 51 5617
+ 581 17529
+ 3448 16091
= 17531 1
+ 5 17529
+ 17 16091
= 17534 25
spec 56 5617 2614
refl 17533
law 17537
subst 17535 17529 5617 17536 17538
+ 1 16091
= 17531 17540
refl 17530
law 17542
subst 17541 581 5 16105 17543
subst 17532 17533 17447 17539 17544
spec 16112 5617 16118
subst 17528 17530 17447 17545 17546
refl 17459
law 17548
subst 17527 17457 17447 17547 17549
subst 17463 17464 17451 17525 17550
spec 16212 17447 16213
subst 17450 17459 17451 17551 17552
subst 17450 17451 17444 17456 17553
* 10646 6908
* 10691 17436
= 17556 16210
= 17436 1
* 10644 5
* 10646 17
= 17560 1
+ 581 69
+ 3448 938
= 17563 1
+ 5 69
+ 17 938
= 17566 25
refl 17565
law 17568
subst 17567 69 5617 7809 17569
= 17563 16974
refl 17562
law 17572
subst 17571 581 5 16105 17573
subst 17564 17565 17447 17570 17574
= 16192 16195
spec 14894 17 14895
spec 17576 5 17577
subst 17561 17562 17447 17575 17578
= 17436 5295
refl 6908
law 17581
subst 17580 183 10644 10681 17582
subst 17558 17559 17447 17579 17583
refl 17555
law 17585
subst 17557 6908 17447 17584 17586
* 1 17436
= 17437 17588
subst 17589 394 10646 15695 17440
subst 17446 17555 17448 17587 17590
subst 17446 17448 17444 17554 17591
subst 17445 17435 17444 17592 17440
+ 5 5402
* 10644 17594
+ 17 2367
* 10646 17596
= 17597 1
+ 5617 16949
+ 17594 17599
+ 2372 17044
+ 17596 17601
= 17602 1
+ 5402 17599
+ 5 17604
+ 2367 17601
+ 17 17606
= 17607 25
= 17606 1
+ 5617 17468
+ 2367 17044
+ 2372 17611
= 17612 16661
refl 17610
law 17614
subst 17613 17468 17442 17472 17615
+ 2367 16661
+ 2372 16629
= 17617 17618
+ 1799 8
+ 1799 1
+ 5 17621
= 17620 17622
all 17623
spec 34 5402 2614
spec 17624 5617 17625
spec 17619 16949 17626
subst 17609 17610 17443 17616 17627
refl 17605
law 17629
subst 17608 17604 17443 17628 17630
+ 17596 1
+ 17 16629
= 17632 17633
spec 14639 5402 14640
spec 17634 17599 17635
subst 17603 17605 17444 17631 17636
* 51 17594
* 17 17594
+ 17638 17639
* 51 17596
* 127 17596
+ 17641 17642
= 17643 1
+ 17594 17639
+ 17596 17642
= 17646 17632
= 17642 1
+ 69 17080
* 127 2367
+ 938 17650
= 17651 1
+ 5617 17080
+ 2372 17650
= 17654 16661
= 17650 1
* 5617 127
spec 7803 127 7804
* 938 142
= 17659 4030
refl 17090
law 17661
subst 17660 69 5617 7809 17662
= 1 17659
spec 7814 127 7815
subst 17664 17090 17080 17665 17662
subst 17656 17090 17657 17663 17666
subst 17656 17657 16949 17658 17667
refl 17653
law 17669
subst 17655 17080 16949 17668 17670
+ 1 17650
= 17651 17672
refl 17649
law 17674
subst 17673 69 5617 7809 17675
subst 17652 17653 17599 17671 17676
* 127 25
+ 938 330
= 17678 17679
spec 15543 5 15544
spec 17680 5402 17681
subst 17648 17649 17599 17677 17682
refl 17645
law 17684
subst 17647 17639 17599 17683 17685
+ 1 17642
= 17643 17687
= 17641 1
+ 581 16754
* 51 2367
+ 3448 17691
= 17692 1
+ 5 16754
+ 17 17691
= 17695 25
spec 56 5402 2614
refl 17694
law 17698
subst 17696 16754 5402 17697 17699
+ 1 17691
= 17692 17701
refl 17690
law 17703
subst 17702 581 5 16105 17704
subst 17693 17694 17594 17700 17705
spec 16112 5402 16118
subst 17689 17690 17594 17706 17707
refl 17640
law 17709
subst 17688 17638 17594 17708 17710
subst 17644 17645 17600 17686 17711
spec 17576 17594 17577
subst 17598 17640 17600 17712 17713
subst 17598 17600 17444 17637 17714
* 10644 2451
* 10646 17281
= 17717 16192
= 17281 1
* 10646 5
* 10691 17
= 17721 1
+ 581 163
+ 3448 161
= 17724 1
+ 5 163
+ 17 161
= 17727 25
refl 17726
law 17729
subst 17728 163 5402 5699 17730
+ 1 161
= 17724 17732
refl 17723
law 17734
subst 17733 581 5 16105 17735
subst 17725 17726 17594 17731 17736
spec 16212 5 16213
subst 17722 17723 17594 17737 17738
= 17281 5295
refl 2451
law 17741
subst 17740 394 10646 15695 17742
subst 17719 17720 17594 17739 17743
refl 17716
law 17745
subst 17718 2451 17594 17744 17746
* 1 17281
= 17432 17748
refl 17426
law 17750
subst 17749 183 10644 10681 17751
subst 17434 17716 17595 17747 17752
subst 17434 17595 17444 17715 17753
subst 17434 17444 17435 17593 17754
subst 17434 17435 12159 17441 17755
subst 17433 17426 12159 17756 17751
* 13684 1
= 17758 17307
= 1 17429
= 17429 1
* 596 394
* 17762 12159
* 617 434
* 17764 13684
* 1 13684
= 17765 17766
spec 7679 394 7680
refl 17763
law 17769
subst 17767 17762 12159 17768 17770
= 1 17765
* 17764 1
* 617 1272
= 17773 17774
spec 7706 394 7707
spec 17775 12159 17776
subst 17772 17763 17427 17777 17770
subst 17761 17763 17248 17771 17778
refl 17427
law 17780
subst 17760 17427 17248 17779 17781
refl 17249
law 17783
subst 17759 17248 17427 17782 17784
subst 17431 12159 17426 17757 17785
* 17281 1
* 12716 17787
* 17432 792
= 17788 17789
* 12762 59
* 676 857
= 17791 17792
all 17793
* 11272 59
* 984 70
= 17795 17796
all 17797
all 17798
spec 1524 183 2614
spec 17799 596 17800
spec 17794 2451 17801
spec 17790 17290 17802
subst 17425 17428 17249 17786 17803
refl 17311
law 17805
subst 17424 17311 17249 17804 17806
refl 17305
law 17808
subst 17423 17249 17311 17807 17809
subst 17310 17313 17296 17421 17810
+ 17302 1
= 17303 17812
refl 17301
law 17814
subst 17813 17247 17250 2614 17815
subst 17304 17305 17296 17811 17816
+ 17283 1
* 13685 17818
+ 17302 17399
= 17819 17820
* 17271 8
+ 17272 17405
= 17822 17823
all 17824
spec 74 12160 2614
spec 17825 17291 17826
spec 17821 1 17827
subst 17299 17301 17296 17817 17828
mp 17297 17298 17829
intro 17830
mp 17289 17293 17831
intro 17832
mp 17280 2614 17833
intro 17834
gen 17835
mp 17253 17269 17836
intro 17837
dne 17838
mp 17246 2614 17839
intro 17840
gen 17841
mp 17148 17237 17842
intro 17843
dne 17844
mp 17145 2614 17845
intro 17846
gen 17847
mp 316 2614 17848
intro 17849
dne 17850
intro 17851
intro 17852
intro 17853
intro 17854
gen 17855
gen 17856
gen 17857
gen 17858
mp 1562 17135 17859
intro 17860
* 2236 69
= 17862 1
* 127 83
* 127 69
* 142 17865
= 17866 1
* 127 15636
* 161 163
= 1 17869
spec 5705 70 5711
refl 1520
law 17872
subst 17870 1520 17868 17871 17873
= 17866 2142
= 17865 1
* 17 163
= 1 17877
= 17877 1
= 17877 70
refl 15636
law 17881
subst 17880 70 5295 5301 17882
subst 17879 17078 16945 17099 17883
subst 17878 15636 16945 17884 17882
* 17 64
= 17473 1
* 1 69
= 17482 59
refl 17888
law 17890
subst 17889 69 5617 7809 17891
* 5295 5
spec 5821 5 5822
* 70 5
= 17490 5295
refl 17895
law 17897
subst 17896 70 5295 5301 17898
= 1 17490
spec 5692 5 5832
subst 17900 17895 17886 17901 17898
subst 17887 17895 17893 17899 17902
subst 17887 17893 17888 17894 17903
subst 17887 17888 16945 17892 17904
= 17865 330
refl 83
law 17907
subst 17906 59 64 16689 17908
subst 17876 17886 16945 17905 17909
subst 17876 16945 15636 17885 17910
refl 17864
law 17912
subst 17875 83 15636 17911 17913
subst 17867 17868 1520 17874 17914
spec 16027 59 16028
subst 17863 17864 1520 17915 17916
gen 17917
gen 17918
gen 17919
gen 17920
mp 1525 17861 17921
intro 17922
* 17 470
s 17924
= 6911 17925
imp 17926 89
all 17927
imp 17928 89
s 59
* 6 17930
= 17931 1512
spec 17927 17930 2614
s 64
* 208 17934
* 1 1
* 1 17936
s 17937
= 17935 17938
* 6 5
s 17940
* 12397 17941
= 17942 1
+ 17936 17937
+ 17936 17944
+ 17936 17945
+ 1 17946
+ 1 17947
+ 1 17948
+ 51 17949
+ 51 17950
* 208 208
* 208 17952
s 17953
* 6 368
s 17955
= 1 17956
= 17956 1
+ 17950 51
+ 365 1511
+ 365 17960
+ 365 17961
+ 5 17962
+ 5 17963
+ 5 17964
+ 51 17965
+ 17966 51
= 17967 1
+ 17949 51
+ 51 17969
+ 17965 51
+ 51 17971
= 17972 298
= 17971 1
+ 51 17948
+ 1 17975
spec 16148 17948 16150
+ 17948 51
+ 1 17978
+ 17964 51
+ 5 17980
= 17981 8
= 17980 1
+ 51 17947
+ 1 17984
spec 16148 17947 16150
+ 17947 51
+ 1 17987
+ 17963 51
+ 5 17989
= 17990 8
= 17989 1
+ 51 17946
+ 1 17993
spec 16148 17946 16150
+ 17946 51
+ 1 17996
+ 17962 51
+ 5 17998
= 17999 8
= 17998 1
+ 51 17945
+ 17936 18002
+ 365 298
+ 51 374
= 18004 18005
+ 470 8
+ 5 471
= 18007 18008
all 18009
spec 34 17936 2614
spec 18010 51 18011
spec 18006 17945 18012
+ 17945 51
+ 17936 18014
+ 17961 51
+ 365 18016
= 18017 374
= 18016 1
+ 51 17944
+ 17936 18020
spec 18006 17944 18012
+ 17944 51
+ 17936 18023
+ 17960 51
+ 365 18025
= 18026 374
= 18025 1
+ 51 17937
+ 17936 18029
spec 18006 17937 18012
+ 17937 51
+ 17936 18032
+ 1511 51
+ 365 18034
= 18035 374
+ 1511 1
+ 1 1511
= 18037 18038
spec 15 17937 2614
spec 18039 51 18040
refl 18033
law 18042
subst 18036 18032 18029 18041 18043
+ 17960 1
+ 365 18037
= 18045 18046
+ 470 5
+ 18048 1
= 18049 18007
all 18050
spec 23 17936 2614
spec 18051 17937 18052
spec 18047 51 18053
subst 18028 18033 18030 18044 18054
subst 18028 18030 18020 18031 18055
refl 18024
law 18057
subst 18027 18023 18020 18056 18058
+ 17961 1
+ 365 18045
= 18060 18061
spec 18051 17944 18052
spec 18062 51 18063
subst 18019 18024 18021 18059 18064
subst 18019 18021 18002 18022 18065
refl 18015
law 18067
subst 18018 18014 18002 18066 18068
+ 17962 1
+ 365 18060
= 18070 18071
spec 18051 17945 18052
spec 18072 51 18073
subst 18001 18015 18003 18069 18074
subst 18001 18003 17993 18013 18075
refl 17997
law 18077
subst 18000 17996 17993 18076 18078
+ 17963 1
+ 5 18070
= 18080 18081
spec 22 17946 14681
spec 18082 51 18083
subst 17992 17997 17994 18079 18084
subst 17992 17994 17984 17995 18085
refl 17988
law 18087
subst 17991 17987 17984 18086 18088
+ 17964 1
+ 5 18080
= 18090 18091
spec 22 17947 14681
spec 18092 51 18093
subst 17983 17988 17985 18089 18094
subst 17983 17985 17975 17986 18095
refl 17979
law 18097
subst 17982 17978 17975 18096 18098
+ 17965 1
+ 5 18090
= 18100 18101
spec 22 17948 14681
spec 18102 51 18103
subst 17974 17979 17976 18099 18104
subst 17974 17976 17950 17977 18105
refl 17970
law 18107
subst 17973 17969 17950 18106 18108
+ 17966 1
+ 51 18100
= 18110 18111
spec 16644 17949 16645
spec 18112 51 18113
subst 17968 17970 17951 18109 18114
s 17950
= 1 17967
+ 17950 0
s 18118
+ 17966 0
s 18120
= 18121 208
add0 17950
law 18123
refl 18119
law 18125
subst 18122 18118 17950 18124 18126
addS 17950 0
law 18128
subst 17968 18119 18116 18127 18129
refl 17959
law 18131
subst 18117 17959 18116 18130 18132
= 17956 208
= 17955 1
+ 1 17936
+ 1 18136
+ 51 18137
* 298 18138
+ 5 365
+ 5 18140
+ 51 18141
* 14890 18142
= 18143 1
+ 1 17945
+ 18138 18145
+ 5 17961
+ 18142 18147
= 18148 1
+ 18137 18145
+ 51 18150
+ 18141 18147
+ 51 18152
= 18153 298
= 18152 1
+ 18136 18145
+ 1 18156
+ 18140 18147
+ 5 18158
= 18159 8
= 18158 1
+ 17936 18145
+ 1 18162
+ 365 18147
+ 5 18164
= 18165 8
+ 365 8
+ 5 374
= 18167 18168
spec 18010 1 18011
spec 18169 17945 18170
refl 18163
law 18172
subst 18166 18162 17947 18171 18173
+ 18140 1
= 18175 18168
spec 22 17936 14681
spec 18176 18145 18177
subst 18161 18163 17948 18174 18178
refl 18157
law 18180
subst 18160 18156 17948 18179 18181
+ 18141 1
+ 5 18175
= 18183 18184
spec 22 18136 14681
spec 18185 18145 18186
subst 18155 18157 17949 18182 18187
refl 18151
law 18189
subst 18154 18150 17949 18188 18190
+ 18142 1
+ 51 18183
= 18192 18193
spec 16644 18137 16645
spec 18194 18145 18195
subst 18149 18151 17950 18191 18196
* 51 18138
* 1 18138
+ 18198 18199
* 51 18142
* 5 18142
+ 18201 18202
= 18203 1
+ 18138 18199
+ 18142 18202
= 18206 18192
= 18202 1
* 1 18137
+ 52 18209
* 5 18141
+ 2432 18211
= 18212 1
+ 1 18209
+ 5 18211
= 18215 8
= 18211 1
* 1 18136
+ 17936 18218
* 5 18140
+ 365 18220
= 18221 374
* 5 8
+ 365 59
= 18223 18224
spec 73 1 14782
spec 18225 17936 18226
refl 18219
law 18228
subst 18222 18218 17944 18227 18229
spec 18225 18136 18226
subst 18217 18219 17945 18230 18231
refl 18214
law 18233
subst 18216 18209 17945 18232 18234
+ 1 18211
= 18212 18236
refl 18210
law 18238
subst 18237 52 1 14790 18239
subst 18213 18214 18145 18235 18240
spec 14797 18137 14798
subst 18208 18210 18145 18241 18242
refl 18205
law 18244
subst 18207 18199 18145 18243 18245
+ 1 18202
= 18203 18247
= 18201 1
* 51 18137
+ 350 18250
* 51 18141
+ 350 18252
= 18253 1
+ 51 18250
+ 51 18252
= 18256 298
= 18252 1
* 51 18136
+ 55 18259
* 51 18140
+ 581 18261
= 18262 1
+ 1 18259
+ 5 18261
= 18265 8
= 18261 1
* 51 17936
+ 55 18268
* 51 365
+ 581 18270
= 18271 1
+ 1 18268
+ 5 18270
= 18274 8
spec 56 17936 2614
refl 18273
law 18277
subst 18275 18268 17936 18276 18278
+ 1 18270
= 18271 18280
refl 18269
law 18282
subst 18281 55 1 2885 18283
subst 18272 18273 18136 18279 18284
spec 16116 1 16117
spec 16115 17936 18286
subst 18267 18269 18136 18285 18287
refl 18264
law 18289
subst 18266 18259 18136 18288 18290
+ 1 18261
= 18262 18292
refl 18260
law 18294
subst 18293 55 1 2885 18295
subst 18263 18264 18137 18291 18296
spec 16115 18136 18286
subst 18258 18260 18137 18297 18298
refl 18255
law 18300
subst 18257 18250 18137 18299 18301
+ 1 18252
= 18253 18303
refl 18251
law 18305
subst 18304 350 51 4889 18306
subst 18254 18255 18138 18302 18307
spec 16772 18137 16773
subst 18249 18251 18138 18308 18309
refl 18200
law 18311
subst 18248 18198 18138 18310 18312
subst 18204 18205 18146 18246 18313
spec 14894 1 14895
spec 14893 18138 18315
subst 18144 18200 18146 18314 18316
subst 18144 18146 17950 18197 18317
* 298 17952
* 14890 368
= 18320 14891
= 368 1
* 298 298
* 14890 14890
= 18324 1
+ 298 18136
spec 16643 18136 17203
* 1 298
+ 16770 18328
* 51 14890
* 5 14890
+ 18330 18331
= 18332 1
+ 298 18328
+ 14890 18331
= 18335 16642
= 18331 1
+ 52 17936
+ 2432 365
+ 1 365
= 18339 18340
refl 18338
law 18342
subst 18341 52 1 14790 18343
spec 14797 1 14798
subst 18337 18338 18136 18344 18345
refl 18334
law 18347
subst 18336 18328 18136 18346 18348
+ 1 18331
= 18332 18350
= 18330 1
+ 350 581
= 18353 1
+ 51 55
+ 51 581
= 18356 298
refl 18355
law 18358
subst 18357 55 1 2885 18359
+ 1 581
= 18353 18361
refl 16771
law 18363
subst 18362 350 51 4889 18364
subst 18354 18355 298 18360 18365
spec 16772 1 16773
subst 18352 16771 298 18366 18367
refl 18329
law 18369
subst 18351 16770 298 18368 18370
subst 18333 18334 18326 18349 18371
spec 14893 298 18315
subst 18325 18329 18326 18372 18373
subst 18325 18326 18138 18327 18374
* 298 208
* 14890 6
= 18377 14891
refl 18376
law 18379
subst 18378 208 298 17226 18380
* 1 6
= 368 18382
refl 17952
law 18384
subst 18383 208 298 17226 18385
subst 18322 18376 18323 18381 18386
subst 18322 18323 18138 18375 18387
refl 18319
law 18389
subst 18321 17952 18138 18388 18390
* 1 368
= 17955 18392
refl 17953
law 18394
subst 18393 208 298 17226 18395
subst 18135 18319 18139 18391 18396
subst 18135 18139 17950 18318 18397
refl 17954
law 18399
subst 18134 17953 17950 18398 18400
subst 17958 18116 17959 18133 18401
subst 17958 17959 17951 18115 18402
subst 17957 17954 17951 18403 18400
+ 51 298
+ 51 18136
* 18405 18406
+ 51 14890
+ 51 18140
* 18408 18409
= 18410 1
+ 1 18145
+ 51 18412
+ 18406 18413
+ 5 18147
+ 51 18415
+ 18409 18416
= 18417 1
+ 18136 18413
+ 51 18419
+ 18140 18416
+ 51 18421
= 18422 298
= 18421 1
+ 17936 18413
+ 1 18425
+ 365 18416
+ 5 18427
= 18428 8
= 18427 1
+ 17936 18412
+ 51 18431
+ 365 18415
+ 51 18433
= 18434 298
= 18433 1
spec 18169 18145 18170
subst 18436 18163 17948 18174 18437
refl 18432
law 18439
subst 18435 18431 17948 18438 18440
spec 18006 18412 18012
subst 18430 18432 17975 18441 18442
refl 18426
law 18444
subst 18429 18425 17975 18443 18445
spec 18176 18413 18177
subst 18424 18426 17976 18446 18447
subst 18424 17976 17950 17977 18448
refl 18420
law 18450
subst 18423 18419 17950 18449 18451
+ 18409 1
+ 51 18175
= 18453 18454
spec 16644 18136 16645
spec 18455 18413 18456
subst 18418 18420 17951 18452 18457
* 51 18406
* 298 18406
+ 18459 18460
* 51 18409
* 14890 18409
+ 18462 18463
= 18464 1
+ 18406 18460
+ 18409 18463
= 18467 18453
= 18463 1
+ 1 17944
+ 18406 18470
+ 5 17960
+ 18409 18472
= 18473 1
+ 18136 18470
+ 51 18475
+ 18140 18472
+ 51 18477
= 18478 298
= 18477 1
+ 17936 18470
+ 1 18481
+ 365 18472
+ 5 18483
= 18484 8
spec 18169 17944 18170
refl 18482
law 18487
subst 18485 18481 18145 18486 18488
spec 18176 18470 18177
subst 18480 18482 18412 18489 18490
refl 18476
law 18492
subst 18479 18475 18412 18491 18493
spec 18455 18470 18456
subst 18474 18476 18413 18494 18495
* 1 18406
+ 18459 18497
* 5 18409
+ 18462 18499
= 18500 1
+ 18406 18497
+ 18409 18499
= 18503 18453
= 18499 1
+ 52 18218
+ 2432 18220
= 18507 1
+ 1 18218
+ 5 18220
= 18510 8
refl 18509
law 18512
subst 18511 18218 17944 18227 18513
+ 1 18220
= 18507 18515
refl 18506
law 18517
subst 18516 52 1 14790 18518
subst 18508 18509 18470 18514 18519
spec 14797 18136 14798
subst 18505 18506 18470 18520 18521
refl 18502
law 18523
subst 18504 18497 18470 18522 18524
+ 1 18499
= 18500 18526
= 18462 1
+ 350 18259
+ 350 18261
= 18530 1
+ 51 18259
+ 51 18261
= 18533 298
refl 18532
law 18535
subst 18534 18259 18136 18288 18536
= 18530 18292
refl 18529
law 18539
subst 18538 350 51 4889 18540
subst 18531 18532 18406 18537 18541
spec 16772 18136 16773
subst 18528 18529 18406 18542 18543
refl 18498
law 18545
subst 18527 18459 18406 18544 18546
subst 18501 18502 18471 18525 18547
spec 14893 18406 18315
subst 18469 18498 18471 18548 18549
subst 18469 18471 18413 18496 18550
refl 18466
law 18552
subst 18468 18460 18413 18551 18553
+ 1 18463
= 18464 18555
refl 18461
law 18557
subst 18556 18459 18406 18544 18558
subst 18465 18466 18414 18554 18559
* 18408 1
+ 55 14891
= 18561 18562
spec 14894 298 14895
spec 18563 18406 18564
subst 18411 18461 18414 18560 18565
subst 18411 18414 17951 18458 18566
* 208 1
s 18568
* 18405 18569
* 18408 17941
= 18571 18561
= 17941 1
+ 18136 51
+ 18140 51
= 18575 1
+ 51 17936
+ 1 18577
spec 16148 17936 16150
+ 17936 51
+ 1 18580
+ 365 51
+ 5 18582
= 18583 8
= 374 18340
spec 15 17936 2614
spec 18585 51 18586
refl 18581
law 18588
subst 18584 18580 18577 18587 18589
spec 18176 51 18177
subst 18576 18581 18578 18590 18591
subst 18576 18578 18406 18579 18592
s 18136
= 1 18575
+ 18136 0
s 18596
+ 18140 0
s 18598
= 18599 208
add0 18136
law 18601
refl 18597
law 18603
subst 18600 18596 18136 18602 18604
addS 18136 0
law 18606
subst 18576 18597 18594 18605 18607
refl 18574
law 18609
subst 18595 18574 18594 18608 18610
= 17941 208
= 17940 1
* 298 1
* 14890 5
= 18615 1
+ 55 17936
+ 581 365
= 18618 18340
refl 18617
law 18620
subst 18619 55 1 2885 18621
spec 14893 1 18315
subst 18616 18617 18136 18622 18623
= 17940 64
refl 18568
law 18626
subst 18625 208 298 17226 18627
subst 18613 18614 18136 18624 18628
refl 18569
law 18630
subst 18612 18568 18136 18629 18631
subst 18573 18594 18574 18611 18632
subst 18573 18574 18406 18593 18633
refl 18570
law 18635
subst 18572 18569 18406 18634 18636
* 1 17941
= 17942 18638
s 208
= 12397 1
+ 298 51
+ 14890 51
= 18643 1
+ 51 17207
+ 51 17181
= 18646 298
refl 18645
law 18648
subst 18647 17207 298 17209 18649
spec 16643 51 17203
subst 18644 18645 18405 18650 18651
s 298
= 1 18643
+ 298 0
s 18655
+ 14890 0
s 18657
= 18658 208
add0 298
law 18660
refl 18656
law 18662
subst 18659 18655 298 18661 18663
addS 298 0
law 18665
subst 18644 18656 18653 18664 18666
refl 18642
law 18668
subst 18654 18642 18653 18667 18669
= 12397 208
refl 18640
law 18672
subst 18671 208 298 17226 18673
subst 18641 18653 18642 18670 18674
subst 18641 18642 18405 18652 18675
* 18640 18569
refl 18677
law 18678
subst 18639 18640 18405 18676 18679
subst 17943 18570 18407 18637 18680
subst 17943 18407 17951 18567 18681
subst 17943 17951 17954 18404 18682
subst 17939 208 5 9051 18683
mp 17932 17933 18684
intro 18685
mp 17929 2614 18686
intro 18687
gen 18688
mp 211 9044 18689
intro 18690
dne 18691
intro 18692
gen 18693
mp 1518 17923 18694
intro 18695
spec 213 1 2614
mp 207 18697 7176
intro 18698
gen 18699
mp 1510 18696 18700
intro 18701
imp 1323 89
all 18703
+ 1612 5
= 18705 17
imp 18706 89
all 18707
imp 18708 89
imp 18709 89
imp 1347 18710
imp 18711 89
imp 18712 89
all 18713
imp 18714 89
* 208 5
spec 1496 18716 2614
spec 18715 17 18717
imp 1355 89
all 18719
imp 18720 89
spec 18719 1 2614
= 18705 553
imp 18723 89
all 18724
imp 18725 89
imp 18726 89
imp 1347 18727
imp 18728 89
imp 18729 1355
* 1542 1
+ 18731 5
= 18732 596
imp 18733 89
all 18734
imp 18735 89
imp 18736 89
imp 11869 18737
imp 18738 89
imp 18739 11878
all 18740
= 1316 617
imp 18742 89
all 18743
imp 18744 89
imp 18745 89
imp 607 18746
imp 18747 89
= 617 609
imp 18749 89
all 18750
imp 18751 89
imp 18752 89
imp 607 18753
imp 18754 89
imp 18748 18755
all 18756
all 18757
spec 1501 127 2614
spec 18758 17 18759
spec 18741 5 18760
spec 18730 1 18761
mp 1323 18762 2614
mp 616 18722 18763
intro 18764
mp 18721 2614 18765
intro 18766
gen 18767
mp 18704 18718 18768
intro 18769
dne 18770
gen 18771
gen 18772
gen 18773
mp 1508 18702 18774
intro 18775
mp 607 2614 2614
intro 18777
intro 18778
mp 1322 2614 18779
intro 18780
dne 18781
mp 607 2614 18782
mp 1320 2614 2614
intro 18784
intro 18785
mp 1322 2614 18786
intro 18787
dne 18788
spec 1338 1 2614
+ 14154 17
= 18791 42
= 1612 1335
spec 66 603 2614
spec 18793 1 18794
refl 1316
law 18796
subst 18792 1315 608 18795 18797
= 1 18791
subst 18799 1316 142 2614 18797
subst 2883 1316 609 18798 18800
mp 610 18790 18801
intro 18802
mp 1340 2614 18803
intro 18804
gen 18805
mp 1319 18789 18806
intro 18807
dne 18808
mp 613 18783 18809
intro 18810
intro 18811
gen 18812
gen 18813
gen 18814
gen 18815
mp 1502 18776 18816
intro 18817
= 1301 183
imp 18819 89
all 18820
imp 18821 89
imp 18822 89
imp 1300 18823
imp 18824 89
imp 18825 89
all 18826
imp 18827 89
imp 1495 18828
all 18829
= 9052 0
imp 18831 89
all 18832
imp 18833 89
imp 18834 89
imp 2688 18835
imp 18836 89
imp 18837 89
all 18838
imp 18839 89
ind 1495
+ 58 0
= 18842 0
imp 18843 89
all 18844
imp 18845 89
imp 18846 89
imp 1454 18847
imp 18848 89
spec 18838 0 2614
mp 1454 2614 17150
* 208 0
+ 18852 0
= 18853 0
spec 18844 0 2614
* 6 0
+ 18856 0
= 18857 1
mul0 208
law 18859
add0 18852
law 18861
subst 18858 18852 0 18860 18862
mp 18854 18855 18863
intro 18864
mp 18846 18851 18865
intro 18866
mp 18849 18850 18867
intro 18868
mp 18840 18841 18869
+ 1272 5
= 18871 394
imp 18872 89
all 18873
imp 18874 89
imp 18875 89
imp 5988 18876
imp 18877 89
imp 18878 89
all 18879
imp 18880 89
mp 1489 2614 2614
intro 18882
intro 18883
mp 1491 2614 18884
intro 18885
dne 18886
+ 2583 5
= 18888 434
imp 18889 89
all 18890
imp 18891 89
imp 18892 89
imp 9078 18893
imp 18894 89
imp 18895 89
all 18896
imp 18897 89
= 6 394
imp 18899 89
= 12104 434
imp 18901 89
all 18902
imp 18903 89
+ 1272 183
= 18905 394
imp 18906 89
all 18907
imp 18908 89
imp 18909 89
imp 18904 18910
imp 18911 89
spec 18896 6 2614
imp 17180 89
= 400 5
imp 18915 89
all 18916
imp 18917 89
imp 18914 18918
imp 2719 18919
spec 225 6 2614
spec 18920 394 18921
mp 13423 18922 2614
mp 18900 18923 2614
mp 18904 2614 18924
+ 1288 6
= 18926 183
spec 18907 1 2614
+ 676 183
= 18929 1
s 1301
+ 676 17
s 18932
= 18933 208
refl 18931
law 18935
subst 18934 1301 17 2614 18936
addS 1288 5
law 18938
subst 18930 18931 183 18937 18939
mp 18927 18928 18940
intro 18941
mp 18909 18925 18942
intro 18943
mp 18912 18913 18944
intro 18945
mp 18898 2614 18946
intro 18947
+ 1272 0
= 18949 394
imp 18950 89
all 18951
imp 18952 89
imp 18953 89
imp 6834 18954
imp 18955 89
spec 18896 0 2614
spec 1454 127 2614
mp 6834 2614 18958
* 394 208
+ 18960 0
= 18961 183
spec 18951 208 2614
* 434 6
+ 18964 0
= 18965 1
+ 1288 394
+ 676 434
= 18968 1
+ 64 1
+ 64 183
= 18970 18971
= 1 183
refl 6
law 18974
subst 18973 6 394 2614 18975
refl 394
law 18977
subst 559 394 6 18976 18978
+ 58 6
refl 18980
law 18981
subst 18972 6 394 18979 18982
subst 18969 18926 183 18940 18983
mulS 394 1
law 18985
add0 18960
law 18987
subst 18966 18960 18967 18986 18988
subst 18966 18967 183 18984 18989
mp 18962 18963 18990
intro 18991
mp 18953 18959 18992
intro 18993
mp 18956 18957 18994
intro 18995
mp 18898 2614 18996
intro 18997
mp 18900 18948 18998
intro 18999
dne 19000
mp 18898 2614 19001
intro 19002
gen 19003
mp 1488 18887 19004
intro 19005
dne 19006
intro 19007
mp 1300 2614 2614
intro 19009
intro 19010
mp 1491 2614 19011
intro 19012
dne 19013
mp 1300 19008 19014
mp 18881 2614 19015
intro 19016
gen 19017
mp 1494 2614 19018
intro 19019
dne 19020
intro 19021
gen 19022
mp 18830 18870 19023
gen 19024
mp 1497 18818 19025
intro 19026
= 8 394
imp 19028 89
all 19029
imp 19030 89
imp 19031 258
imp 302 19032
all 19033
imp 19034 1475
imp 19035 89
imp 19036 89
imp 302 19037
imp 19038 89
imp 19039 89
all 19040
imp 19041 89
imp 1483 19042
all 19043
imp 1997 258
imp 302 19045
all 19046
imp 19047 215
imp 19048 89
imp 19049 89
imp 302 19050
imp 19051 89
imp 19052 89
all 19053
imp 19054 89
ind 1483
imp 1997 2539
imp 302 19057
all 19058
imp 117 89
imp 19059 19060
imp 19061 89
imp 19062 89
imp 1454 19063
imp 19064 89
spec 19053 208 2614
= 298 0
imp 19067 89
all 19068
imp 19069 89
spec 196 0 2614
spec 3846 1 3847
spec 3845 0 19072
mp 302 19073 2614
mp 1997 19074 2614
mp 19070 19071 19075
intro 19076
dne 19077
intro 19078
intro 19079
gen 19080
mp 19059 2614 19081
mp 117 19082 14049
intro 19083
mp 19062 18851 19084
intro 19085
mp 19065 19066 19086
intro 19087
mp 19055 19056 19088
= 8 434
imp 19090 89
all 19091
imp 19092 89
imp 19093 258
imp 302 19094
all 19095
imp 1697 89
imp 19096 19097
imp 19098 89
imp 19099 89
imp 302 19100
imp 19101 89
imp 19102 89
all 19103
imp 19104 89
* 5 183
= 298 19106
imp 19107 89
all 19108
imp 19109 89
* 17 394
= 59 19111
imp 19112 89
all 19113
imp 19114 89
imp 19031 19115
imp 302 19116
all 19117
= 128 19106
imp 19119 89
all 19120
imp 19121 89
imp 19122 89
imp 19118 19123
imp 19124 89
imp 19125 89
imp 19110 19126
imp 19127 89
spec 19103 18382 2614
spec 1457 6 9886
mp 302 19130 2614
spec 1454 5 2614
mp 7196 19131 19132
mp 19110 2614 19133
imp 18973 89
= 70 163
imp 19136 89
all 19137
imp 19138 89
imp 8924 19139
spec 1465 5 5321
spec 19140 183 19141
imp 1096 510
imp 302 19143
spec 19144 1 2614
mp 302 19145 2614
spec 246 17 5989
spec 224 183 16477
mp 19031 19148 2614
mp 19135 19149 2614
mp 1300 19147 19150
mp 1471 19146 19151
mp 258 19142 19152
mp 19115 2614 19153
intro 19154
= 64 19106
spec 19113 5 2614
= 5295 19111
subst 261 1 183 2614 4704
* 1 394
= 1288 19160
spec 66 183 2614
spec 19161 5 19162
subst 19158 183 1 19159 19163
mp 19156 19157 19164
intro 19165
mp 19115 2614 19166
intro 19167
mp 19135 19155 19168
intro 19169
dne 19170
intro 19171
intro 19172
gen 19173
mp 19118 2614 19174
= 8 19106
imp 19176 89
all 19177
imp 19178 89
spec 13233 1 13234
spec 14211 18382 19180
mp 136 19181 2614
spec 308 1 2614
spec 307 6 19183
mp 7196 19184 19132
mp 19179 19182 19185
mp 19122 19175 19186
intro 19187
mp 19125 19134 19188
intro 19189
mp 19128 19129 19190
intro 19191
intro 19192
mp 136 2614 2614
intro 19194
intro 19195
mp 1476 2614 19196
intro 19197
dne 19198
mp 136 19193 19199
intro 19200
mp 1474 2614 2614
intro 19202
intro 19203
mp 1476 2614 19204
intro 19205
dne 19206
mp 1474 19201 19207
intro 19208
mp 1477 2614 2614
intro 19210
intro 19211
mp 1479 2614 19212
intro 19213
dne 19214
mp 1477 19209 19215
intro 19216
mp 1479 2614 13389
intro 19218
dne 19219
mp 302 19217 19220
intro 19221
mp 1480 19222 2614
mp 19105 2614 19223
intro 19224
gen 19225
mp 1482 2614 19226
intro 19227
dne 19228
intro 19229
gen 19230
mp 19044 19089 19231
gen 19232
mp 1485 19027 19233
intro 19234
= 2142 938
imp 19236 89
all 19237
imp 19238 89
* 127 64
= 19240 69
spec 19237 64 2614
* 142 5617
= 19243 1
* 330 5
* 2140 17
= 19246 5295
refl 19245
law 19248
subst 19247 330 17 2614 19249
= 1 19246
spec 5804 5 5805
subst 19251 19245 19240 19252 19249
subst 19244 19245 69 19250 19253
mp 19241 19242 19254
intro 19255
mp 19239 2614 19256
intro 19257
gen 19258
mp 333 2614 19259
intro 19260
dne 19261
intro 19262
gen 19263
gen 19264
gen 19265
mp 1467 19235 19266
intro 19267
+ 350 1
= 19269 69
imp 19270 89
all 19271
imp 19272 89
= 19269 5
imp 19274 89
all 19275
imp 19276 89
imp 19277 302
imp 354 19278
spec 3846 350 3847
spec 19279 59 19280
= 51 350
= 51 1
imp 19283 302
spec 125 51 2614
spec 19284 350 19285
= 1 350
refl 350
law 19288
subst 19287 350 51 4889 19289
mp 19282 19286 19290
mp 354 19281 19291
= 19269 163
imp 19293 89
all 19294
imp 19295 89
imp 302 19296
imp 1635 19297
= 14271 2140
imp 19299 89
all 19300
imp 19301 89
imp 123 19302
imp 1529 19303
all 19304
spec 14286 5 14287
spec 19305 51 19306
spec 19298 1 19307
mp 443 19308 2614
mp 302 19309 2614
mp 19273 19292 19310
intro 19311
intro 19312
gen 19313
gen 19314
mp 1459 19268 19315
intro 19316
gen 7202
mp 1455 19317 19318
intro 19319
= 51 588
imp 19321 89
all 19322
imp 19323 89
imp 19324 89
imp 586 19325
imp 19326 89
= 51 609
imp 19328 89
all 19329
imp 19330 89
imp 19331 89
imp 607 19332
imp 19333 89
s 5140
+ 19335 1
= 19336 623
imp 19337 89
all 19338
imp 19339 89
+ 628 5140
= 51 19341
imp 19342 89
all 19343
imp 19344 89
imp 19345 89
imp 19340 19346
imp 19347 89
imp 19334 19348
imp 1366 19349
all 19350
all 19351
imp 19327 89
imp 19352 19353
imp 19354 89
imp 19355 89
imp 19327 19356
imp 19357 89
imp 19358 89
all 19359
imp 19360 89
spec 1447 51 2614
s 350
= 250 19363
imp 19364 89
all 19365
imp 19366 89
* 1 19363
+ 19368 51
= 51 19369
imp 19370 89
all 19371
imp 19372 89
imp 19373 89
imp 19367 19374
imp 19375 89
* 183 51
s 19377
= 7 19378
imp 19379 89
all 19380
imp 19381 89
* 1 19378
+ 19383 5
= 51 19384
imp 19385 89
all 19386
imp 19387 89
imp 19388 89
imp 19382 19389
imp 19390 89
s 5402
+ 19392 1
* 621 51
s 19394
= 19393 19395
imp 19396 89
all 19397
imp 19398 89
* 1 19395
+ 19400 5402
= 51 19401
imp 19402 89
all 19403
imp 19404 89
imp 19405 89
imp 19399 19406
imp 19407 89
imp 19391 19408
imp 1366 19409
all 19410
all 19411
imp 19376 89
imp 19412 19413
imp 19414 89
imp 19415 89
imp 19376 19416
imp 19417 89
spec 19359 51 2614
+ 249 0
= 19420 19363
spec 19365 0 2614
= 19420 1
+ 51 51
= 1 19363
= 19363 1
= 1 19424
= 19424 1
+ 51 0
s 19429
= 19430 208
add0 51
law 19432
refl 19430
law 19434
subst 19431 19429 51 19433 19435
addS 51 0
law 19437
subst 19428 19430 249 19436 19438
refl 19424
law 19440
subst 19427 19424 249 19439 19441
= 19363 208
refl 19363
law 19444
subst 19443 350 51 4889 19445
subst 19426 249 19424 19442 19446
subst 19425 19363 19424 19447 19445
+ 19424 0
add0 19424
law 19450
= 19420 17212
refl 19420
law 19453
subst 19452 249 19424 19442 19454
subst 19423 19449 19424 19451 19455
subst 19423 19424 19363 19448 19456
mp 19421 19422 19457
intro 19458
mp 19367 2614 19459
* 0 19363
+ 19461 51
= 51 19462
spec 19371 0 2614
= 1 19462
= 19462 1
+ 0 51
spec 3 51 2614
= 19462 17207
= 19461 1
* 0 19424
spec 49 19424 2614
= 19461 48
refl 19461
law 19474
subst 19473 19363 19424 19447 19475
subst 19470 19471 0 19472 19476
refl 19462
law 19478
subst 19469 19461 0 19477 19479
subst 19466 19467 51 19468 19480
subst 19465 19462 51 19481 19479
mp 19463 19464 19482
intro 19483
mp 19373 19460 19484
intro 19485
mp 19376 2614 19486
mp 19412 2614 13479
mp 19376 19488 19486
intro 19489
mp 19415 19487 19490
intro 19491
mp 19418 19419 19492
intro 19493
mp 19361 19362 19494
intro 19495
gen 19496
mp 1450 19320 19497
intro 19498
= 250 554
imp 19500 89
all 19501
imp 19502 89
= 59 597
imp 19504 89
all 19505
imp 19506 89
= 1 554
imp 260 19508
imp 19507 19509
all 19510
imp 19511 89
imp 19503 19512
imp 19513 89
imp 260 6278
imp 1533 19515
all 19516
imp 19517 89
imp 3457 19518
imp 19519 89
imp 5008 4730
imp 19520 19521
imp 19514 19522
= 250 597
imp 19524 89
all 19525
imp 19526 89
= 59 2646
imp 19528 89
all 19529
imp 19530 89
= 1 597
imp 260 19532
imp 19531 19533
all 19534
imp 19535 89
imp 19527 19536
imp 19537 89
imp 2822 338
imp 338 2822
imp 19540 89
imp 19539 19541
imp 19542 89
all 19543
imp 19544 89
imp 443 19545
imp 19546 89
imp 19547 89
all 19548
imp 19549 89
imp 1120 19550
imp 5054 19551
imp 1127 19552
imp 19538 19553
all 19554
= 250 2646
imp 19556 89
all 19557
imp 19558 89
= 59 704
imp 19560 89
all 19561
imp 19562 89
= 1 2646
imp 260 19564
imp 19563 19565
all 19566
imp 19567 89
imp 19559 19568
imp 19569 89
imp 2862 338
imp 338 2862
imp 19572 89
imp 19571 19573
imp 19574 89
all 19575
imp 19576 89
imp 443 19577
imp 19578 89
imp 19579 89
all 19580
imp 19581 89
imp 3094 19582
imp 668 19583
imp 580 19584
imp 19570 19585
all 19586
all 19587
spec 740 127 2614
spec 19588 17 19589
spec 19555 5 19590
spec 19523 1 19591
intro 19592
intro 19593
gen 19594
gen 19595
gen 19596
gen 19597
mp 1418 19499 19598
intro 19599
= 17 51
= 435 3468
imp 19602 89
all 19603
imp 19604 89
+ 11362 142
= 127 19606
imp 19607 89
all 19608
imp 19609 89
imp 19610 89
imp 19605 19611
imp 19612 89
imp 12078 1097
imp 19613 19614
= 184 12032
imp 19616 89
all 19617
imp 19618 89
+ 12037 17
= 142 19620
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
imp 19619 19625
imp 19626 89
= 7 12032
imp 19628 89
all 19629
imp 19630 89
+ 12037 5
= 142 19632
imp 19633 89
all 19634
imp 19635 89
imp 19636 89
imp 19631 19637
imp 19638 89
imp 19639 119
imp 19627 19640
all 19641
= 596 1336
imp 19643 89
all 19644
imp 19645 89
imp 19646 89
imp 1334 19647
imp 19648 89
= 596 1348
imp 19650 89
all 19651
imp 19652 89
imp 19653 89
imp 1347 19654
imp 19655 89
imp 19656 119
imp 19649 19657
all 19658
all 19659
all 19660
spec 1361 5 2614
spec 19661 1 19662
spec 1359 0 19663
spec 19642 17 19664
spec 19615 51 19665
mp 1397 19666 2614
mp 595 19667 2614
intro 19668
mp 1397 2614 2614
intro 19670
intro 19671
mp 1399 2614 19672
intro 19673
dne 19674
mp 1397 19669 19675
intro 19676
mp 1385 2614 2614
intro 19678
intro 19679
mp 1399 2614 19680
intro 19681
dne 19682
mp 1385 19677 19683
intro 19684
mp 1400 2614 2614
intro 19686
intro 19687
mp 1402 2614 19688
intro 19689
dne 19690
mp 1400 19685 19691
intro 19692
mp 1402 2614 11699
intro 19694
dne 19695
mp 595 19693 19696
intro 19697
mp 1403 19698 2614
mp 19601 2614 19699
intro 19700
gen 19701
mp 1405 2614 19702
intro 19703
dne 19704
mp 418 2614 19705
intro 19706
gen 19707
mp 1408 2614 19708
intro 19709
dne 19710
intro 19711
gen 19712
gen 19713
mp 1412 19600 19714
intro 19715
+ 1612 17
= 19717 553
imp 19718 89
all 19719
imp 19720 89
imp 19721 89
imp 1334 19722
imp 19723 89
+ 14313 127
= 19725 596
imp 19726 89
all 19727
imp 19728 89
imp 19729 89
imp 14135 19730
imp 19731 89
= 7 13519
imp 19733 89
all 19734
imp 19735 89
+ 14313 5
= 19737 596
imp 19738 89
all 19739
imp 19740 89
imp 19741 89
imp 19736 19742
imp 19743 89
imp 19744 2252
imp 19732 19745
+ 14325 17
= 19747 617
imp 19748 89
all 19749
imp 19750 89
imp 19751 89
imp 13550 19752
imp 19753 89
= 7 13546
imp 19755 89
all 19756
imp 19757 89
+ 14325 5
= 19759 617
imp 19760 89
all 19761
imp 19762 89
imp 19763 89
imp 19758 19764
imp 19765 89
imp 19766 119
imp 19754 19767
all 19768
= 1289 703
imp 19770 89
all 19771
imp 19772 89
imp 19773 89
imp 1287 19774
imp 19775 89
= 1301 703
imp 19777 89
all 19778
imp 19779 89
imp 19780 89
imp 1300 19781
imp 19782 89
imp 19783 119
imp 19776 19784
all 19785
all 19786
spec 1313 142 2614
spec 19787 602 19788
spec 19769 5 19789
spec 19746 1 19790
+ 13524 5
= 596 19792
imp 19793 89
all 19794
imp 19795 89
imp 19796 89
imp 19736 19797
imp 19798 89
imp 19799 19744
+ 14347 5
= 19801 617
imp 19802 89
all 19803
imp 19804 89
imp 19805 89
imp 1655 19806
imp 19807 89
imp 1664 19808
all 19809
= 703 609
imp 19811 89
all 19812
imp 19813 89
imp 19814 89
imp 607 19815
imp 19816 89
= 1316 703
imp 19818 89
all 19819
imp 19820 89
imp 19821 89
imp 607 19822
imp 19823 89
imp 19817 19824
all 19825
all 19826
spec 1327 142 2614
spec 19827 127 19828
spec 19810 17 19829
spec 19800 5 19830
mp 1343 19831 2614
mp 19724 19791 19832
spec 19800 1 19830
mp 1355 19834 2614
mp 18729 19833 19835
intro 19836
intro 19837
gen 19838
gen 19839
gen 19840
gen 19841
gen 19842
mp 1362 19716 19843
intro 19844
mp 615 2614 18779
intro 19846
dne 19847
mp 607 2614 19848
spec 19719 1 2614
= 18791 1
subst 19851 609 142 14079 18798
mp 1317 19850 19852
intro 19853
mp 19721 2614 19854
intro 19855
gen 19856
mp 612 14072 19857
intro 19858
dne 19859
mp 1320 19849 19860
intro 19861
intro 19862
gen 19863
gen 19864
gen 19865
gen 19866
mp 1328 19845 19867
intro 19868
imp 1274 89
all 19870
= 1270 18932
= 7002 8078
= 142 127
imp 19873 19874
spec 7008 17 7009
spec 19875 676 19876
+ 11272 142
= 19878 1
= 596 1
+ 2583 127
+ 11272 127
= 19881 19882
= 480 554
imp 19884 89
all 19885
imp 19886 89
= 435 597
imp 19888 89
all 19889
imp 19890 89
+ 984 127
= 19892 596
+ 2583 142
= 19894 596
imp 19895 219
imp 19893 19896
imp 19891 19897
= 1135 2646
imp 19899 89
all 19900
imp 19901 89
+ 1171 142
= 19903 617
+ 2548 553
= 19905 617
imp 19906 219
imp 19904 19907
imp 19902 19908
all 19909
= 3328 704
imp 19911 89
all 19912
imp 19913 89
+ 2647 553
= 19915 703
+ 2649 17
= 19917 703
imp 19918 219
imp 19916 19919
imp 19914 19920
all 19921
all 19922
= 435 2775
imp 19924 89
all 19925
imp 19926 89
+ 705 127
= 19928 759
+ 707 17
= 19930 759
imp 19931 219
imp 19929 19932
imp 19927 19933
all 19934
all 19935
all 19936
all 6937
spec 1282 553 2614
spec 19938 142 19939
spec 19937 17 19940
spec 19923 127 19941
spec 19910 1 19942
spec 19898 5 19943
mp 19887 19944 2614
mp 1274 19945 2614
mp 1271 19946 2614
mp 123 9174 19947
= 1135 597
imp 19949 89
all 19950
imp 19951 89
= 19878 596
= 19881 596
imp 19954 1471
imp 19953 19955
imp 19952 19956
= 3328 2646
imp 19958 89
all 19959
imp 19960 89
+ 1171 553
= 19962 617
+ 2548 142
= 19964 617
imp 19965 219
imp 19963 19966
imp 19961 19967
all 19968
= 3923 704
imp 19970 89
all 19971
imp 19972 89
+ 2647 596
= 19974 703
imp 19975 19919
imp 19973 19976
all 19977
all 19978
spec 19937 127 19940
spec 19979 17 19980
spec 19969 5 19981
spec 19957 1 19982
mp 1269 19983 2614
mp 1271 19984 2614
mp 1274 19985 2614
mp 219 19948 19986
subst 515 5 1 19987 5621
subst 261 1 5 19988 4704
refl 18932
law 19990
subst 19883 5 1 19989 19991
= 1 19892
refl 1273
law 19994
subst 19993 1273 553 2614 19995
subst 19880 1273 18932 19992 19996
subst 19879 553 18932 19997 2614
mp 19872 19877 19998
mp 11149 2614 19999
intro 20000
gen 20001
mp 19871 2614 20002
intro 20003
dne 20004
mp 37 2614 20005
intro 20006
gen 20007
mp 1292 2614 20008
intro 20009
dne 20010
intro 20011
mp 1305 2614 2614
intro 20013
intro 20014
mp 1307 2614 20015
intro 20016
dne 20017
mp 1305 20012 20018
intro 20019
mp 1307 2614 19011
intro 20021
dne 20022
mp 1300 20020 20023
intro 20024
mp 1308 20025 2614
intro 20026
mp 1293 2614 2614
intro 20028
intro 20029
mp 1295 2614 20030
intro 20031
dne 20032
mp 1293 20027 20033
intro 20034
intro 9094
intro 20036
mp 1295 2614 20037
intro 20038
dne 20039
mp 1287 20035 20040
intro 20041
mp 1296 20042 2614
intro 20043
intro 20044
gen 20045
gen 20046
gen 20047
gen 20048
mp 1314 19869 20049
intro 20050
s 19878
+ 20052 1
= 20053 19878
imp 20054 89
all 20055
imp 20056 89
spec 196 1270 2614
+ 19892 1
= 20059 19878
imp 20060 89
all 20061
imp 20062 89
= 20053 19892
imp 20064 89
all 20065
imp 20066 89
+ 11625 553
s 20068
+ 20069 1
* 597 17
+ 20071 142
= 20070 20072
imp 20073 89
all 20074
imp 20075 89
+ 20072 1
= 20077 5
imp 20078 89
all 20079
imp 20080 89
= 20070 5
imp 20082 89
all 20083
imp 20084 89
imp 20081 20085
imp 20076 20086
* 2646 142
+ 20088 596
s 20089
+ 20090 1
= 20091 17
imp 20092 89
all 20093
imp 20094 89
= 20091 5
imp 20096 89
all 20097
imp 20098 89
imp 123 20099
imp 20095 20100
all 20101
s 1270
spec 140 20103 2614
spec 20102 1273 20104
spec 20087 1270 20105
+ 11272 554
+ 20107 1
= 20108 19892
imp 20109 89
all 20110
imp 20111 89
= 20053 20107
imp 20113 89
all 20114
imp 20115 89
+ 11625 597
= 20070 20117
imp 20118 89
all 20119
imp 20120 89
+ 20117 1
= 20122 5
imp 20123 89
all 20124
imp 20125 89
imp 20126 20085
imp 20121 20127
spec 20102 18968 20104
spec 20128 1273 20129
+ 11272 434
+ 20131 1
= 20132 20107
imp 20133 89
all 20134
imp 20135 89
= 20053 20131
imp 20137 89
all 20138
imp 20139 89
+ 11625 554
= 20070 20141
imp 20142 89
all 20143
imp 20144 89
+ 20141 1
= 20146 5
imp 20147 89
all 20148
imp 20149 89
imp 20150 20085
imp 20145 20151
+ 676 394
spec 20102 20153 20104
spec 20152 18968 20154
= 20103 20153
= 20052 1
imp 20157 20085
spec 125 20103 2614
spec 20158 20153 20159
= 1 20131
addS 676 127
law 20162
refl 20153
law 20164
subst 20161 20153 20103 20163 20165
mp 20156 20160 20166
mp 20140 20155 20167
+ 11272 1
= 20169 11272
imp 20170 89
all 20171
imp 20172 89
+ 11625 1
= 20174 11625
imp 20175 89
all 20176
imp 20177 89
+ 11625 5
= 20146 20179
imp 20180 89
all 20181
imp 20182 89
imp 7071 20183
imp 20178 20184
+ 20088 1
= 20186 20088
imp 20187 89
all 20188
imp 20189 89
+ 20088 17
+ 20191 1
+ 20088 5
= 20192 20193
imp 20194 89
all 20195
imp 20196 89
imp 123 20197
imp 20190 20198
all 20199
+ 12556 1
= 20201 127
imp 20202 89
all 20203
imp 20204 89
+ 12556 17
+ 20206 1
= 20207 150
imp 20208 89
all 20209
imp 20210 89
imp 123 20211
imp 20205 20212
all 20213
all 20214
spec 159 676 2614
spec 20215 676 20216
spec 20200 394 20217
spec 20185 434 20218
spec 107 676 2614
mp 20173 20219 20220
mp 1269 20221 2614
mp 20136 20168 20222
mp 20116 20130 20223
+ 984 1
= 20225 19892
imp 20226 89
all 20227
imp 20228 89
= 20108 984
imp 20230 89
all 20231
imp 20232 89
= 20122 20071
imp 20234 89
all 20235
imp 20236 89
+ 20071 1
= 20238 5
imp 20239 89
all 20240
imp 20241 89
imp 20242 20126
imp 20237 20243
+ 20088 2646
+ 20245 1
= 20246 17
imp 20247 89
all 20248
imp 20249 89
= 20246 5
imp 20251 89
all 20252
imp 20253 89
imp 123 20254
imp 20250 20255
all 20256
spec 140 18968 2614
spec 20257 1272 20258
spec 20244 1273 20259
* 554 183
+ 20261 1
= 20262 984
imp 20263 89
all 20264
imp 20265 89
= 20108 20261
imp 20267 89
all 20268
imp 20269 89
* 597 394
= 20122 20271
imp 20272 89
all 20273
imp 20274 89
+ 20271 1
= 20276 5
imp 20277 89
all 20278
imp 20279 89
imp 20280 20126
imp 20275 20281
spec 20257 18964 20258
spec 20282 1272 20283
= 18968 18964
= 20107 1
imp 20286 20126
spec 125 18968 2614
spec 20287 18964 20288
= 1 20261
mulS 434 5
law 20291
refl 18964
law 20293
subst 20290 18964 18968 20292 20294
mp 20285 20289 20295
mp 20270 20284 20296
= 20276 1171
imp 20298 89
all 20299
imp 20300 89
imp 2719 20301
imp 11624 20302
= 3923 2646
imp 20304 89
all 20305
imp 20306 89
* 2646 17
+ 20308 1
= 20309 2647
imp 20310 89
all 20311
imp 20312 89
imp 123 20313
imp 20307 20314
all 20315
= 3553 127
imp 20317 89
all 20318
imp 20319 89
* 704 17
+ 20321 1
= 20322 163
imp 20323 89
all 20324
imp 20325 89
imp 123 20326
imp 20320 20327
all 20328
all 20329
spec 172 434 2614
spec 20330 434 20331
spec 20316 6 20332
spec 20303 1 20333
mp 11620 20334 11658
mp 201 20335 2614
mp 20266 20297 20336
mp 20233 20260 20337
= 1273 1273
spec 20227 17 2614
mp 20339 20340 19995
intro 20341
mp 20229 20338 20342
mp 20112 20224 20343
mp 20067 20106 20344
= 1273 1270
= 19892 1
imp 20347 20081
spec 125 1273 2614
spec 20348 1270 20349
= 1 19878
refl 1270
law 20352
subst 20351 1270 553 2614 20353
subst 20347 553 1270 20354 2614
mp 20346 20350 20355
mp 20063 20345 20356
mp 20057 20058 20357
intro 20358
imp 219 89
spec 359 1 2614
spec 358 5 20361
mp 20360 20362 2614
mp 201 20359 20363
intro 20364
dne 20365
intro 20366
intro 20367
intro 20368
gen 20369
gen 20370
gen 20371
gen 20372
gen 20373
gen 20374
mp 1283 20051 20375
intro 20376
mp 1256 2614 2614
intro 20378
intro 20379
mp 1258 9583 20380
intro 20381
dne 20382
mp 1253 2614 2614
intro 20384
intro 20385
mp 1255 20383 20386
intro 20387
dne 20388
mp 1250 2614 2614
intro 20390
intro 20391
mp 1252 20389 20392
intro 20393
dne 20394
mp 1247 2614 2614
intro 20396
intro 20397
mp 1249 20395 20398
intro 20399
dne 20400
spec 1246 1 20401
intro 20402
intro 20403
gen 20404
mp 1265 20377 20405
intro 20406
imp 317 547
all 20408
all 20409
imp 2688 547
spec 20409 208 2614
spec 20411 1 20412
mp 2684 20413 2695
gen 20414
intro 20415
all 20411
imp 20409 20417
all 20418
imp 2705 547
all 20420
ind 20409
mp 20421 20422 2733
spec 328 1 2614
imp 19283 89
imp 20425 254
imp 302 20426
spec 225 51 2614
spec 20427 1 20428
mp 302 20429 7113
refl 51
law 20431
subst 259 51 1 2614 20432
mp 259 2614 20433
intro 20434
mp 20425 20430 20435
mp 254 20424 20436
mp 268 20437 2614
imp 267 511
imp 20439 89
imp 20440 89
all 20441
imp 20442 89
imp 1580 547
spec 20444 1 2614
mp 317 20445 2614
imp 254 20425
spec 204 51 2614
spec 20447 1 20448
mp 254 20449 2614
mp 19283 20450 4705
intro 20451
mp 260 20446 20452
imp 573 89
imp 267 20454
imp 20455 89
imp 20456 89
all 20457
imp 20458 89
spec 20457 1 2614
imp 338 291
imp 8924 20461
spec 341 5 5194
spec 20462 17 20463
mp 258 20464 2614
mp 8924 20465 2614
mp 510 4657 20466
intro 20467
mp 20440 20460 20468
intro 20469
intro 20470
mp 258 20471 4654
intro 20472
mp 267 20473 4662
intro 20474
mp 543 20475 2614
mp 20459 2614 20476
intro 20477
gen 20478
mp 545 20453 20479
intro 20480
dne 20481
intro 20482
mp 317 2614 2614
intro 20484
intro 20485
mp 319 2614 20486
intro 20487
dne 20488
mp 317 20483 20489
intro 20490
mp 254 2614 2614
intro 20492
intro 20493
mp 319 2614 20494
intro 20495
dne 20496
mp 254 20491 20497
intro 20498
mp 320 2614 2614
intro 20500
intro 20501
mp 322 2614 20502
intro 20503
dne 20504
mp 320 20499 20505
intro 20506
mp 322 2614 4651
intro 20508
dne 20509
mp 258 20507 20510
intro 20511
mp 323 20512 2614
mp 20443 2614 20513
intro 20514
gen 20515
mp 325 20438 20516
intro 20517
dne 20518
mp 546 2614 20519
intro 20520
imp 92 89
imp 267 20522
imp 20523 89
spec 544 1 2614
mp 92 4657 2638
intro 20526
mp 20524 20525 20527
intro 20528
mp 546 2614 20529
intro 20530
mp 268 20521 20531
intro 20532
dne 20533
mp 546 2614 20534
intro 20535
* 249 1
= 20537 5
imp 20538 89
all 20539
imp 20540 89
imp 20541 89
imp 541 20542
imp 20543 89
spec 544 249 2614
mp 541 2614 2614
spec 102 249 2614
subst 20541 0 1 7174 20547
mp 20541 20546 20548
intro 20549
mp 20544 20545 20550
intro 20551
mp 546 2614 20552
intro 20553
mp 207 20536 20554
intro 20555
dne 20556
intro 20557
intro 20558
imp 2204 547
spec 20560 1 2614
mp 1580 20561 4747
intro 20562
gen 20563
mp 20409 20559 20564
intro 20565
gen 20566
intro 20567
gen 20568
mp 20419 20423 20569
mp 20410 20416 20570
mp 548 20407 20571
intro 20572
= 8 51
imp 20574 89
all 20575
imp 20576 89
imp 534 89
imp 20577 20578
imp 254 20579
all 20580
s 249
+ 20582 1
* 249 249
= 20583 20584
imp 20585 89
all 20586
imp 20587 89
= 20583 368
imp 20589 89
all 20590
imp 20591 89
imp 219 20578
imp 254 20593
all 20594
imp 20595 541
imp 20592 20596
imp 530 20597
spec 525 249 2614
spec 20598 51 20599
= 19420 249
spec 528 0 2614
refl 249
law 20603
subst 535 249 19424 19442 20604
subst 19423 19424 249 20605 19456
mp 20601 20602 20606
intro 20607
mp 530 20600 20608
+ 20582 51
= 20610 20584
spec 20586 51 2614
= 20610 1
+ 51 19424
+ 51 20614
= 1 20584
= 20584 1
* 19424 19424
= 20618 1
+ 19424 19424
+ 19424 1
= 20621 18405
spec 16644 51 16645
spec 20622 19424 20623
* 51 19424
+ 20625 20625
= 20626 1
+ 19424 20625
= 20628 20621
= 20625 1
+ 350 350
= 20631 1
+ 51 350
= 20633 298
refl 20633
law 20635
subst 20634 350 51 4889 20636
+ 1 350
= 20631 20638
refl 20631
law 20640
subst 20639 350 51 4889 20641
subst 20632 20633 19424 20637 20642
spec 16772 51 16773
subst 20630 20631 19424 20643 20644
refl 20628
law 20646
subst 20629 20625 19424 20645 20647
+ 1 20625
= 20626 20649
refl 20626
law 20651
subst 20650 20625 19424 20645 20652
subst 20627 20628 20620 20648 20653
* 19424 1
+ 55 55
= 20655 20656
spec 14894 51 14895
spec 20657 19424 20658
subst 20619 20626 20620 20654 20659
subst 20619 20620 20615 20624 20660
* 19424 249
= 20662 20655
refl 20662
law 20664
subst 20663 249 19424 19442 20665
* 1 249
= 20584 20667
refl 20584
law 20669
subst 20668 249 19424 19442 20670
subst 20617 20662 20618 20666 20671
subst 20617 20618 20615 20661 20672
subst 20616 20584 20615 20673 20670
+ 20614 51
= 20675 1
+ 19424 51
+ 51 20677
= 20678 298
spec 20622 51 20623
refl 20678
law 20681
subst 20679 20677 20614 20680 20682
+ 20614 1
+ 51 20621
= 20684 20685
spec 16644 19424 16645
spec 20686 51 20687
subst 20676 20678 20615 20683 20688
= 20610 17207
= 20582 1
s 19424
= 1 20677
= 20677 1
s 19449
= 20695 208
refl 20695
law 20697
subst 20696 19449 19424 19451 20698
addS 19424 0
law 20700
subst 20694 20695 20692 20699 20701
refl 20677
law 20703
subst 20693 20677 20692 20702 20704
= 20582 208
refl 20582
law 20707
subst 20706 249 19424 19442 20708
subst 20691 20692 20677 20705 20709
subst 20691 20677 20614 20680 20710
refl 20610
law 20712
subst 20690 20582 20614 20711 20713
subst 20613 20675 20615 20689 20714
subst 20613 20615 20584 20674 20715
mp 20611 20612 20716
intro 20717
mp 20588 20609 20718
= 250 51
imp 20720 89
all 20721
imp 20722 89
spec 196 51 2614
spec 3506 1 3507
spec 3505 51 20725
mp 254 20726 2614
mp 20577 20727 2614
mp 20723 20724 20728
intro 20729
intro 20730
intro 20731
gen 20732
mp 20581 20719 20733
mp 541 20573 20734
intro 20735
= 374 142
imp 20737 89
all 20738
imp 20739 89
= 435 368
imp 20741 89
all 20742
imp 20743 89
imp 20744 89
imp 20740 20745
imp 20746 89
imp 20747 123
all 20748
imp 20749 511
imp 254 20750
all 20751
imp 20752 89
imp 428 20753
imp 20754 89
imp 521 20755
imp 20755 521
imp 20757 89
imp 20756 20758
spec 505 5 2614
mp 20757 2614 2614
intro 20761
intro 20762
mp 20759 20760 20763
intro 20764
dne 20765
mp 428 2614 2614
imp 1471 20454
imp 254 20768
spec 20769 1 2614
mp 254 20770 2614
imp 2719 89
imp 20772 1471
spec 363 5 2614
spec 20773 1 20774
imp 20747 89
all 20776
spec 416 17 2614
= 435 142
imp 20779 89
all 20780
imp 20781 89
spec 196 127 2614
* 394 394
+ 20784 1
= 20785 142
imp 20786 89
all 20787
imp 20788 89
= 435 20784
imp 20790 89
all 20791
imp 20792 89
* 434 434
= 1135 20794
imp 20795 89
all 20796
imp 20797 89
+ 20794 1
= 20799 5
imp 20800 89
all 20801
imp 20802 89
imp 20803 7071
imp 20798 20804
= 3328 17
imp 20806 89
all 20807
imp 20808 89
= 3328 5
imp 20810 89
all 20811
imp 20812 89
imp 123 20813
imp 20809 20814
all 20815
* 183 183
spec 140 394 2614
spec 20816 20817 20818
spec 20805 127 20819
mp 20793 20820 2614
= 20785 365
imp 20822 89
all 20823
imp 20824 89
= 20799 470
imp 20826 89
all 20827
imp 20828 89
= 471 5
imp 20830 89
all 20831
imp 20832 89
imp 20833 20803
imp 20829 20834
* 554 554
+ 20836 1
= 20837 17
imp 20838 89
all 20839
imp 20840 89
= 20837 5
imp 20842 89
all 20843
imp 20844 89
imp 123 20845
imp 20841 20846
all 20847
spec 140 20817 2614
spec 20848 17936 20849
spec 20835 127 20850
= 20799 69
imp 20852 89
all 20853
imp 20854 89
imp 3439 20855
imp 11464 20856
= 1135 127
imp 20858 89
all 20859
imp 20860 89
= 20169 163
imp 20862 89
all 20863
imp 20864 89
imp 123 20865
imp 20861 20866
all 20867
= 3328 127
imp 20869 89
all 20870
imp 20871 89
= 20238 163
imp 20873 89
all 20874
imp 20875 89
imp 123 20876
imp 20872 20877
all 20878
all 20879
spec 172 183 2614
spec 20880 1 20881
spec 20868 183 20882
spec 20857 1 20883
imp 136 3439
imp 439 20885
= 1135 17
imp 20887 89
all 20888
imp 20889 89
imp 123 7071
imp 20890 20891
all 20892
spec 140 183 2614
spec 20893 5 20894
spec 20886 1 20895
mp 2715 20896 2614
= 374 553
imp 20898 89
all 20899
imp 20900 89
= 1135 368
imp 20902 89
all 20903
imp 20904 89
imp 20905 89
imp 20901 20906
imp 20907 89
imp 20908 136
spec 20909 1 2614
mp 20747 20910 2614
mp 123 20897 20911
mp 2719 20884 20912
mp 2719 20913 20912
mp 20825 20851 20914
mp 20740 2614 2614
intro 20916
intro 20917
mp 20746 2614 20918
intro 20919
dne 20920
mp 20740 20915 20921
mp 20789 20821 20922
mp 20782 20783 20923
mp 89 2614 20924
intro 20925
gen 20926
mp 20777 20778 20927
intro 20928
dne 20929
intro 20930
mp 361 20775 20931
mp 219 20771 20932
mp 510 20933 2614
intro 20934
intro 20935
intro 20936
gen 20937
mp 20752 20767 20938
intro 20939
mp 20755 20766 20940
intro 20941
intro 20942
intro 20943
gen 20944
gen 20945
mp 526 20736 20946
intro 20947
mp 266 2614 20494
intro 20949
dne 20950
mp 254 2614 20951
imp 487 89
all 20953
spec 416 5 2614
imp 2719 268
imp 569 20956
imp 338 20957
spec 432 5 2614
spec 20958 17 20959
mp 8924 20960 2614
mp 428 20961 2614
imp 201 2719
imp 6895 20963
spec 11467 208 11468
spec 20964 17 20965
spec 14197 1 14198
imp 20747 136
spec 20968 1 2614
mp 487 20969 2614
mp 123 20967 20970
mp 188 20966 20971
imp 20747 2204
spec 468 17 2614
mp 569 2614 2614
intro 20975
intro 20976
mp 579 2614 20977
intro 20978
dne 20979
mp 569 20974 20980
spec 20973 1 20981
mp 487 20982 2614
mp 1580 20972 20983
mp 1781 20962 20984
mp 580 20985 2614
mp 89 2614 20986
intro 20987
gen 20988
mp 20954 20955 20989
intro 20990
dne 20991
intro 20992
intro 20993
intro 20994
gen 20995
mp 497 20952 20996
intro 20997
intro 20998
mp 501 2614 20999
mp 254 20424 2614
mp 268 21001 2614
imp 20908 123
all 21003
imp 21004 20454
imp 254 21005
spec 21006 1 2614
spec 296 1 2614
spec 295 17 21008
= 64 17
spec 508 5 2614
= 5617 1
subst 10438 59 64 16689 2961
subst 21012 59 17 2614 21013
mp 21010 21011 21014
intro 21015
mp 510 21009 21016
spec 3843 17 3848
mp 3841 21018 3850
mp 569 21019 2614
mp 1635 7192 21020
mp 3970 21021 3991
intro 21022
mp 2339 21017 21023
mp 206 21024 7110
intro 21025
mp 3861 7109 21026
mp 302 20429 21027
imp 2719 2253
spec 204 5 2614
spec 21029 17 21030
mp 1781 21031 2614
subst 5927 51 1 4705 10442
subst 10438 59 5 21033 2961
subst 2252 59 17 2614 21034
mp 2290 21032 21035
intro 21036
mp 259 21037 20433
intro 21038
mp 20425 21028 21039
mp 254 21007 21040
= 471 142
imp 21042 89
all 21043
imp 21044 89
+ 15334 1
= 21046 553
imp 21047 89
all 21048
imp 21049 89
imp 21050 20909
= 471 596
imp 21052 89
all 21053
imp 21054 89
= 374 596
imp 21056 89
all 21057
imp 21058 89
= 3328 368
imp 21060 89
all 21061
imp 21062 89
imp 21063 89
imp 21059 21064
imp 21065 89
imp 21066 123
imp 21055 21067
all 21068
spec 491 127 2614
spec 21069 5 21070
spec 21051 1 21071
all 2207
imp 21073 89
= 471 938
imp 21075 89
all 21076
imp 21077 89
= 21046 2236
imp 21079 89
all 21080
imp 21081 89
= 6520 5
imp 21083 89
all 21084
imp 21085 89
= 21046 5
imp 21087 89
all 21088
imp 21089 89
imp 21086 21090
imp 21082 21091
+ 15355 1
= 21093 17
imp 21094 89
all 21095
imp 21096 89
= 21093 5
imp 21098 89
all 21099
imp 21100 89
imp 123 21101
imp 21097 21102
all 21103
spec 140 365 2614
spec 21104 69 21105
spec 21092 127 21106
= 21046 2140
imp 21108 89
all 21109
imp 21110 89
imp 136 21111
imp 17155 21112
= 143 553
imp 21114 89
all 21115
imp 21116 89
= 162 742
imp 21118 89
all 21119
imp 21120 89
imp 123 21121
imp 21117 21122
all 21123
= 6423 163
imp 21125 89
all 21126
imp 21127 89
imp 123 21128
imp 6879 21129
all 21130
all 21131
spec 172 5 2614
spec 21132 17 21133
spec 21124 5 21134
spec 21113 5 21135
imp 132 89
imp 19097 1096
spec 221 17 2614
spec 21138 5 21139
mp 21137 21140 2614
mp 1540 21136 21141
mp 5873 21142 5895
mp 21078 21107 21143
= 69 127
imp 6572 21086
spec 125 69 2614
spec 21146 127 21147
mp 21145 21148 2614
mp 21074 21144 21149
mp 21045 21072 21150
mp 20747 21151 2614
intro 21152
gen 21153
mp 20749 21041 21154
mp 510 21155 21016
mp 89 2614 21156
intro 21157
all 20968
spec 21006 5 2614
mp 428 21160 2614
= 21046 142
imp 21162 89
all 21163
imp 21164 89
= 21093 553
imp 21166 89
all 21167
imp 21168 89
imp 20908 1697
imp 21169 21170
spec 21069 17 21070
spec 21171 1 21172
= 21046 938
imp 21174 89
all 21175
imp 21176 89
= 21093 2236
imp 21178 89
all 21179
imp 21180 89
imp 21086 21101
imp 21181 21182
+ 15426 1
= 21184 17
imp 21185 89
all 21186
imp 21187 89
= 21184 5
imp 21189 89
all 21190
imp 21191 89
imp 123 21192
imp 21188 21193
all 21194
spec 140 470 2614
spec 21195 69 21196
spec 21183 127 21197
= 21093 2140
imp 21199 89
all 21200
imp 21201 89
imp 1697 21202
imp 14260 21203
= 6423 742
imp 21205 89
all 21206
imp 21207 89
imp 123 21208
imp 8761 21209
all 21210
= 3492 127
imp 21212 89
all 21213
imp 21214 89
= 8703 163
imp 21216 89
all 21217
imp 21218 89
imp 123 21219
imp 21215 21220
all 21221
all 21222
spec 172 17 2614
spec 21223 17 21224
spec 21211 17 21225
spec 21204 5 21226
mp 3453 21227 4003
mp 132 21228 2614
mp 21177 21198 21229
mp 21074 21230 21149
mp 21165 21173 21231
mp 20747 21232 2614
intro 21233
gen 21234
mp 21159 21161 21235
mp 8924 21236 2614
mp 89 2614 21237
intro 21238
mp 215 21158 21239
intro 21240
dne 21241
mp 89 2614 21242
intro 21243
gen 21244
mp 257 2614 21245
intro 21246
dne 21247
intro 21248
mp 317 21249 20489
intro 21250
mp 254 21251 20497
intro 21252
mp 320 21253 20505
intro 21254
mp 258 21255 20510
intro 21256
mp 323 21257 2614
mp 89 2614 21258
intro 21259
gen 21260
mp 325 21002 21261
intro 21262
dne 21263
intro 21264
dne 21265
intro 21266
mp 497 2614 2614
intro 21268
intro 21269
mp 499 2614 21270
intro 21271
dne 21272
mp 497 21267 21273
intro 21274
mp 499 2614 20494
intro 21276
dne 21277
mp 254 21275 21278
intro 21279
mp 500 21280 2614
intro 21281
mp 502 21000 21282
intro 21283
gen 21284
mp 506 20948 21285
intro 21286
spec 363 1 2614
spec 362 5 21288
= 480 127
imp 21290 89
all 21291
imp 21292 89
spec 196 17 2614
+ 368 1
= 21295 127
imp 21296 89
all 21297
imp 21298 89
= 435 20817
imp 21300 89
all 21301
imp 21302 89
+ 20817 1
= 21304 5
imp 21305 89
all 21306
imp 21307 89
imp 21308 3439
imp 21303 21309
spec 20893 17952 20894
spec 21310 17 21311
mp 484 2614 2614
intro 21313
intro 21314
mp 486 2614 21315
intro 21316
dne 21317
mp 484 21312 21318
= 21295 470
imp 21320 89
all 21321
imp 21322 89
= 21304 15334
imp 21324 89
all 21325
imp 21326 89
imp 21090 21308
imp 21327 21328
= 20785 17
imp 21330 89
all 21331
imp 21332 89
= 20785 5
imp 21334 89
all 21335
imp 21336 89
imp 123 21337
imp 21333 21338
all 21339
spec 140 17952 2614
spec 21340 365 21341
spec 21329 17 21342
= 21304 163
imp 21344 89
all 21345
imp 21346 89
imp 201 21347
imp 1781 21348
+ 17436 1
= 21350 2140
imp 21351 89
all 21352
imp 21353 89
imp 123 21354
imp 12894 21355
all 21356
+ 17281 1
= 21358 163
imp 21359 89
all 21360
imp 21361 89
imp 123 21362
imp 439 21363
all 21364
all 21365
spec 172 208 2614
spec 21366 5 21367
spec 21357 208 21368
spec 21349 5 21369
mp 317 21370 2614
mp 317 21371 2614
mp 21323 21343 21372
mp 475 21373 2614
mp 21299 21319 21374
mp 21293 21294 21375
intro 21376
mp 318 21289 21377
intro 21378
intro 21379
gen 21380
gen 21381
gen 21382
mp 492 21287 21383
intro 21384
imp 487 1580
imp 569 21386
spec 465 5 2614
spec 21387 1 21388
mp 428 21389 2614
mp 393 21390 2614
intro 21391
gen 21392
intro 21393
gen 21394
mp 469 21385 21395
intro 21396
imp 1475 1580
spec 359 5 2614
spec 21398 1 21399
= 471 17
imp 21401 89
all 21402
imp 21403 89
= 184 470
imp 21405 89
all 21406
imp 21407 89
= 480 15334
imp 21409 89
all 21410
imp 21411 89
imp 21090 2719
imp 21412 21413
spec 11467 365 11468
spec 21414 5 21415
spec 461 5 2614
mp 428 21417 2614
mp 21408 21416 21418
= 471 365
imp 21420 89
all 21421
imp 21422 89
= 21046 470
imp 21424 89
all 21425
imp 21426 89
imp 20833 21090
imp 21427 21428
spec 21104 17936 21105
spec 21429 5 21430
= 21046 69
imp 21432 89
all 21433
imp 21434 89
imp 136 21435
imp 132 21436
spec 21132 1 21133
spec 170 5 21438
spec 21437 1 21439
mp 123 21440 2614
mp 123 21441 2614
mp 21423 21431 21442
mp 386 2614 2614
intro 21444
intro 21445
mp 392 2614 21446
intro 21447
dne 21448
mp 386 21443 21449
mp 21404 21419 21450
mp 13460 13461 21451
intro 21452
mp 215 21400 21453
intro 21454
intro 21455
gen 21456
gen 21457
mp 466 21397 21458
intro 21459
+ 582 1
= 21461 365
imp 21462 89
all 21463
imp 21464 89
= 7 582
imp 21466 89
all 21467
imp 21468 89
= 184 3468
imp 21470 89
all 21471
imp 21472 89
= 3469 5
imp 21474 89
all 21475
imp 21476 89
imp 21477 201
imp 21473 21478
s 55
spec 2722 21480 2723
spec 21479 17936 21481
= 208 21480
imp 17206 201
spec 125 208 2614
spec 21484 21480 21485
= 1 582
= 582 1
= 582 208
refl 21480
law 21490
subst 21489 55 1 2885 21491
subst 21488 208 17207 17225 21492
subst 21488 17207 298 17209 21493
subst 21487 21480 298 21494 21491
subst 17206 298 21480 21495 17226
mp 21483 21486 21496
mp 21469 21482 21497
= 3469 470
imp 21499 89
all 21500
imp 21501 89
imp 20833 21477
imp 21502 21503
+ 12032 1
= 21505 17
imp 21506 89
all 21507
imp 21508 89
= 21505 5
imp 21510 89
all 21511
imp 21512 89
imp 123 21513
imp 21509 21514
all 21515
spec 140 21480 2614
spec 21516 17936 21517
spec 21504 17936 21518
= 3469 69
imp 21520 89
all 21521
imp 21522 89
imp 123 21523
imp 443 21524
imp 428 21525
spec 3487 1 3488
spec 3486 1 21527
spec 21526 1 21528
mp 254 21529 2614
spec 3843 1 3848
mp 3841 21531 3850
mp 254 21532 2614
mp 302 21530 21533
mp 107 21534 16250
mp 21465 21519 21535
= 17936 17936
= 365 1
imp 21538 20833
spec 125 17936 2614
spec 21539 17936 21540
refl 17936
law 21542
mp 21537 21541 21543
mp 378 21536 21544
mp 21465 21498 21545
intro 21546
gen 21547
mp 462 21460 21548
intro 21549
= 445 17281
imp 21551 89
all 21552
imp 21553 89
= 1863 13088
imp 21555 89
all 21556
imp 21557 89
+ 13088 1
= 21559 5
imp 21560 89
all 21561
imp 21562 89
= 1863 5
imp 21564 89
all 21565
imp 21566 89
imp 21563 21567
imp 21558 21568
= 10514 17
imp 21570 89
all 21571
imp 21572 89
= 10514 5
imp 21574 89
all 21575
imp 21576 89
imp 123 21577
imp 21573 21578
all 21579
spec 140 16590 2614
spec 21580 2451 21581
spec 21569 70 21582
+ 161 51
+ 21584 1
= 21585 17281
imp 21586 89
all 21587
imp 21588 89
= 445 21584
imp 21590 89
all 21591
imp 21592 89
+ 1861 51
= 1863 21594
imp 21595 89
all 21596
imp 21597 89
+ 21594 1
= 21599 5
imp 21600 89
all 21601
imp 21602 89
imp 21603 21567
imp 21598 21604
+ 163 51
spec 21580 21606 21581
spec 21605 2451 21607
= 16590 21606
= 444 1
imp 21610 21567
spec 125 16590 2614
spec 21611 21606 21612
= 1 21584
= 21584 1
spec 17470 51 17471
= 21584 17207
refl 21606
law 21618
subst 21617 163 5402 5699 21619
subst 21615 16797 16609 21616 21620
subst 21614 21606 16609 21621 21619
+ 2367 51
= 1 21623
= 21623 1
+ 2367 0
s 21626
= 21627 208
add0 5402
law 21629
refl 16803
law 21631
subst 21628 16802 5402 21630 21632
addS 5402 0
law 21634
subst 21625 16803 19392 21633 21635
refl 16797
law 21637
subst 21624 16797 19392 21636 21638
= 444 208
refl 16590
law 21641
subst 21640 163 5402 5699 21642
subst 21610 19392 16797 21639 21643
subst 21610 16797 16609 21616 21644
subst 21610 16609 21606 21622 21645
mp 21609 21613 21646
mp 21593 21608 21647
+ 161 17
+ 21649 1
= 21650 17281
imp 21651 89
all 21652
imp 21653 89
= 21585 21649
imp 21655 89
all 21656
imp 21657 89
+ 1861 127
= 21599 21659
imp 21660 89
all 21661
imp 21662 89
+ 21659 1
= 21664 5
imp 21665 89
all 21666
imp 21667 89
imp 21668 21603
imp 21663 21669
+ 1024 51
+ 21671 1
= 21672 17
imp 21673 89
all 21674
imp 21675 89
= 21672 5
imp 21677 89
all 21678
imp 21679 89
imp 123 21680
imp 21676 21681
all 21682
+ 163 5
spec 140 21606 2614
spec 21683 21684 21685
spec 21670 2451 21686
= 162 161
imp 21688 89
all 21689
imp 21690 89
+ 1861 1
= 21692 1861
imp 21693 89
all 21694
imp 21695 89
+ 1861 5
= 21599 21697
imp 21698 89
all 21699
imp 21700 89
imp 302 21701
imp 21696 21702
+ 1024 1
= 21704 1024
imp 21705 89
all 21706
imp 21707 89
+ 1024 17
+ 21709 1
+ 1024 5
= 21710 21711
imp 21712 89
all 21713
imp 21714 89
imp 123 21715
imp 21708 21716
all 21717
* 617 553
+ 21719 1
= 21720 127
imp 21721 89
all 21722
imp 21723 89
+ 21719 17
+ 21725 1
= 21726 150
imp 21727 89
all 21728
imp 21729 89
imp 123 21730
imp 21724 21731
all 21732
all 21733
spec 159 163 2614
spec 21734 163 21735
spec 21718 51 21736
spec 21703 5 21737
spec 107 163 2614
mp 21691 21738 21739
mp 443 21740 2614
mp 21658 21687 21741
= 21684 2451
= 21649 1
imp 21744 21668
spec 125 21684 2614
spec 21745 2451 21746
= 1 17281
subst 21748 2451 17594 17744 17742
+ 5402 5
spec 17470 5 17471
= 21649 42
refl 21684
law 21753
subst 21752 163 5402 5699 21754
subst 21744 21750 17594 21751 21755
subst 21744 17594 2451 21749 21756
mp 21743 21747 21757
mp 21654 21742 21758
mp 21589 21648 21759
mp 21554 21583 21760
= 1135 142
imp 21762 89
all 21763
imp 21764 89
= 21559 2140
imp 21766 89
all 21767
imp 21768 89
imp 136 21769
imp 21765 21770
= 3328 553
imp 21772 89
all 21773
imp 21774 89
= 20238 742
imp 21776 89
all 21777
imp 21778 89
imp 123 21779
imp 21775 21780
all 21781
= 3923 127
imp 21783 89
all 21784
imp 21785 89
= 20309 163
imp 21787 89
all 21788
imp 21789 89
imp 123 21790
imp 21786 21791
all 21792
all 21793
spec 172 394 2614
spec 21794 17 21795
spec 21782 5 21796
spec 21771 1 21797
mp 439 21798 2614
mp 123 21799 2614
mp 21362 21761 21800
intro 21801
intro 21802
intro 21803
gen 21804
gen 21805
gen 21806
gen 21807
mp 456 21550 21808
intro 21809
imp 19601 89
imp 2253 268
imp 21811 21812
imp 338 21813
spec 423 5 2614
spec 21814 1 21815
mp 291 21816 2614
= 51 5
spec 20447 5 20448
mp 428 21819 2614
subst 515 5 51 2614 5621
mp 21818 21820 21821
intro 21822
mp 419 21817 21823
spec 21029 1 21030
mp 201 21825 2614
mp 202 21824 21826
intro 21827
intro 21828
intro 21829
gen 21830
gen 21831
mp 433 21810 21832
intro 21833
mp 264 2614 2614
intro 21835
intro 21836
mp 266 2614 21837
intro 21838
dne 21839
spec 263 5 21840
mp 291 21841 2614
mp 419 21842 2614
mp 119 2614 21843
intro 21844
intro 21845
intro 21846
intro 21847
gen 21848
gen 21849
mp 424 21834 21850
intro 21851
= 374 183
imp 21853 89
all 21854
imp 21855 89
= 12104 368
imp 21857 89
all 21858
imp 21859 89
imp 21860 89
imp 21856 21861
imp 21862 89
imp 21863 89
all 21864
imp 21865 89
imp 416 21866
all 21867
= 374 0
imp 21869 89
all 21870
imp 21871 89
= 298 368
imp 21873 89
all 21874
imp 21875 89
imp 21876 89
imp 21872 21877
imp 21878 89
imp 21879 89
all 21880
imp 21881 89
ind 416
spec 21880 0 2614
mp 357 21884 2614
intro 21885
mp 21882 21883 21886
= 374 434
imp 21888 89
all 21889
imp 21890 89
+ 641 1
= 21892 368
imp 21893 89
all 21894
imp 21895 89
imp 21896 89
imp 21891 21897
imp 21898 89
imp 21899 89
all 21900
imp 21901 89
imp 487 21902
spec 412 5 2614
spec 21903 1 21904
mp 393 21905 2614
mp 410 2614 21906
intro 21907
gen 21908
mp 415 2614 21909
intro 21910
dne 21911
intro 21912
gen 21913
mp 21868 21887 21914
mp 417 21852 21915
intro 21916
= 21295 183
imp 21918 89
all 21919
imp 21920 89
* 12397 12397
= 12104 21922
imp 21923 89
all 21924
imp 21925 89
imp 21926 89
imp 21921 21927
imp 21928 89
spec 408 208 2614
* 621 621
= 7 21931
imp 21932 89
all 21933
imp 21934 89
imp 21935 89
imp 21308 21936
imp 21937 89
= 8 20817
imp 21939 89
all 21940
imp 21941 89
imp 21942 18322
imp 21308 21943
spec 229 17952 2614
spec 21944 6 21945
imp 18918 89
imp 21947 19031
spec 363 6 2614
spec 21948 17952 21949
mp 21861 21950 2614
mp 21921 21946 21951
mp 390 2614 2614
intro 21953
intro 21954
mp 392 2614 21955
intro 21956
dne 21957
mp 390 21952 21958
spec 381 208 2614
subst 21938 17952 6 21959 21960
mp 21929 21930 21961
intro 21962
mp 410 2614 21963
intro 21964
spec 408 1 2614
imp 136 20833
imp 475 21967
= 21046 17
imp 21969 89
all 21970
imp 21971 89
imp 123 21090
imp 21972 21973
all 21974
spec 140 17936 2614
spec 21975 5 21976
spec 21968 6 21977
mp 386 21978 21449
spec 117 5 2614
mp 14044 21979 21980
mp 21856 2614 21981
mp 21860 21982 2614
intro 21983
mp 21863 21966 21984
intro 21985
mp 410 2614 21986
intro 21987
mp 21861 21965 21988
intro 21989
dne 21990
intro 21991
gen 21992
gen 21993
mp 413 21917 21994
intro 21995
spec 107 17936 2614
mp 378 2614 21997
spec 372 1 2614
mp 372 21998 21999
intro 22000
gen 22001
mp 382 21996 22002
intro 22003
s 17936
+ 1 1
+ 22005 22006
= 22007 17952
spec 370 22006 2614
+ 5 5
+ 366 22010
= 22011 1
= 1 368
subst 22013 17952 18138 18388 18385
+ 18577 22006
+ 51 365
+ 22016 22010
= 22017 1
+ 17936 22006
+ 51 22019
+ 365 22010
+ 51 22021
= 22022 298
= 22021 1
+ 17936 1
+ 1 22025
+ 365 5
+ 5 22027
= 22028 8
spec 18585 1 18586
refl 22026
law 22031
subst 22029 22025 18136 22030 22032
spec 18169 1 18170
subst 22024 22026 18137 22033 22034
refl 22020
law 22036
subst 22023 22019 18137 22035 22037
+ 22016 1
= 22039 18005
spec 16644 17936 16645
spec 22040 22006 22041
subst 22018 22020 18138 22038 22042
+ 1 22010
= 22011 22044
= 366 1
= 1 18582
= 18582 1
+ 17936 0
s 22049
+ 365 0
s 22051
= 22052 208
add0 17936
law 22054
refl 22050
law 22056
subst 22053 22049 17936 22055 22057
addS 17936 0
law 22059
subst 22048 22050 22005 22058 22060
refl 18580
law 22062
subst 22047 18580 22005 22061 22063
subst 22046 18580 18577 18587 22064
refl 22007
law 22066
subst 22045 22005 18577 22065 22067
subst 22012 22015 18138 22043 22068
subst 22012 18138 17952 22014 22069
mp 22008 22009 22070
intro 22071
gen 22072
mp 373 22004 22073
intro 22074
mp 201 2614 20363
intro 22076
dne 22077
intro 22078
gen 22079
gen 22080
mp 364 22075 22081
intro 22082
spec 224 5 16477
mp 219 22084 8806
imp 2252 136
spec 125 5 2614
spec 22086 1 22087
subst 261 1 5 2614 4704
mp 119 22088 22089
mp 123 2614 22090
intro 22091
mp 269 22085 22092
intro 22093
gen 22094
gen 22095
mp 360 22083 22096
intro 22097
+ 344 0
= 22099 0
spec 347 0 2614
= 22099 1
+ 0 0
add0 0
law 22104
= 22099 17212
mul0 0
law 22107
refl 22099
law 22109
subst 22106 344 0 22108 22110
subst 22102 22103 0 22105 22111
mp 22100 22101 22112
intro 22113
mp 349 2614 22114
= 19429 350
spec 352 0 2614
= 19429 1
subst 22118 51 350 19290 19433
mp 22116 22117 22119
intro 22120
mp 354 22115 22121
intro 22122
mp 357 22098 22123
intro 22124
= 5803 17
spec 8538 59 2614
* 553 69
= 22128 1
* 5507 5
= 22130 1
= 22130 64
refl 5554
law 22133
subst 22132 2140 127 2614 22134
subst 22131 330 17 2614 22135
= 1 22130
* 553 70
= 5508 22138
spec 15226 5 15227
spec 22139 1 22140
subst 22137 5554 5803 22141 22134
subst 22129 5554 17 22136 22142
mp 22126 22127 22143
intro 22144
mp 8540 2614 22145
intro 22146
gen 22147
mp 333 2614 22148
intro 22149
dne 22150
mp 8505 2614 22151
intro 22152
gen 22153
mp 333 2614 22154
intro 22155
dne 22156
intro 22157
intro 22158
gen 22159
gen 22160
gen 22161
mp 343 22125 22162
intro 22163
spec 280 1 2614
mp 254 22165 2614
mp 268 22166 2614
imp 1580 89
imp 254 22168
imp 22169 89
imp 22170 89
imp 510 22171
imp 22172 89
imp 22173 89
all 22174
imp 22175 89
spec 22174 1 2614
spec 295 5 21008
mp 258 22178 2614
= 0 5
spec 3981 5 3982
spec 3843 5 3848
mp 3841 22182 3850
mp 428 22183 2614
mp 443 22181 22184
mp 22180 22185 5622
intro 22186
mp 293 22179 22187
mp 206 22188 7110
intro 22189
mp 3861 7109 22190
mp 302 20429 22191
mp 20425 22192 20435
mp 254 2614 22193
mp 293 9184 22187
mp 219 22084 22195
mp 269 22196 2614
mp 317 22194 22197
intro 22198
mp 320 4649 22199
intro 22200
mp 323 22177 22201
intro 22202
intro 22203
mp 269 2614 2614
intro 22205
intro 22206
mp 271 2614 22207
intro 22208
dne 22209
mp 269 22204 22210
intro 22211
mp 260 2614 2614
intro 22213
intro 22214
mp 271 2614 22215
intro 22216
dne 22217
mp 260 22212 22218
intro 22219
mp 272 2614 2614
intro 22221
intro 22222
mp 274 2614 22223
intro 22224
dne 22225
mp 272 22220 22226
intro 22227
mp 274 2614 4651
intro 22229
dne 22230
mp 258 22228 22231
intro 22232
mp 275 22233 2614
mp 22176 2614 22234
intro 22235
gen 22236
mp 277 22167 22237
intro 22238
dne 22239
intro 22240
intro 22241
gen 22242
mp 329 22164 22243
intro 22244
= 6317 17
imp 22246 89
all 22247
imp 22248 89
= 128 163
imp 22250 89
all 22251
imp 22252 89
= 143 161
imp 22254 89
all 22255
imp 22256 89
= 162 5
imp 22258 89
all 22259
imp 22260 89
imp 22261 1697
imp 22257 22262
spec 13233 70 13234
spec 22263 5 22264
= 143 2140
imp 22266 89
all 22267
imp 22268 89
imp 302 22269
spec 308 17 2614
spec 22270 1 22271
mp 302 22272 7113
mp 22253 22265 22273
imp 7568 22261
spec 125 70 2614
spec 22275 5 22276
mp 288 22277 2614
mp 22249 22274 22278
intro 22279
= 163 330
subst 22281 1 0 2614 5303
subst 7568 4807 0 6371 22282
subst 2252 70 0 22283 7581
mp 292 2614 22284
intro 22285
mp 207 22280 22286
mp 132 2614 22287
intro 22288
gen 22289
mp 290 2614 22290
intro 22291
dne 22292
intro 22293
intro 22294
gen 22295
gen 22296
mp 313 22245 22297
intro 22298
+ 5211 1
= 22300 69
imp 22301 89
all 22302
imp 22303 89
= 25 5211
imp 22305 89
all 22306
imp 22307 89
= 128 4890
imp 22309 89
all 22310
imp 22311 89
+ 4890 1
= 22313 5
imp 22314 89
all 22315
imp 22316 89
imp 22317 136
imp 22312 22318
spec 14212 2432 14213
spec 22319 59 22320
= 5 2432
spec 22086 2432 22087
= 1 5211
refl 2432
law 22325
subst 22324 2432 5 10442 22326
mp 22322 22323 22327
mp 22308 22321 22328
= 22313 163
imp 22330 89
all 22331
imp 22332 89
imp 302 22333
imp 3453 22334
= 162 2140
imp 22336 89
all 22337
imp 22338 89
imp 123 22339
imp 14260 22340
all 22341
spec 21132 5 21133
spec 22342 51 22343
spec 22335 1 22344
mp 5873 22345 5895
mp 302 22346 2614
mp 22304 22329 22347
intro 22348
gen 22349
gen 22350
mp 309 22299 22351
intro 22352
mp 206 2614 9211
intro 22354
intro 22355
intro 22356
gen 22357
gen 22358
mp 297 22353 22359
intro 22360
spec 49 1 2614
= 1 6573
refl 48
law 22364
subst 22363 48 5 2614 22365
subst 2252 48 0 22362 22366
mp 292 2614 22367
intro 22368
gen 22369
mp 284 2614 22370
intro 22371
dne 22372
intro 22373
gen 22374
mp 287 22361 22375
intro 22376
imp 1198 89
imp 260 22378
imp 22379 89
imp 22380 89
imp 510 22381
imp 22382 89
imp 22383 89
all 22384
imp 22385 89
spec 22384 1 2614
mp 269 22213 2614
intro 22388
mp 272 4649 22389
intro 22390
mp 275 22387 22391
intro 22392
mp 22386 2614 22393
intro 22394
dne 22395
intro 22396
intro 22397
gen 22398
mp 264 20492 22399
intro 22400
mp 267 2614 22401
intro 22402
dne 22403
intro 22404
intro 22405
gen 22406
mp 281 22377 22407
intro 22408
+ 10664 1
= 22410 17181
imp 22411 89
all 22412
imp 22413 89
= 8562 18
imp 22415 89
all 22416
imp 22417 89
imp 22418 14209
all 22419
spec 181 5 2614
spec 22420 1 22421
spec 179 51 22422
= 184 17181
imp 22424 89
all 22425
imp 22426 89
= 22410 183
imp 22428 89
all 22429
imp 22430 89
+ 10666 1
= 22432 394
imp 22433 89
all 22434
imp 22435 89
= 22432 5
imp 22437 89
all 22438
imp 22439 89
imp 2719 22440
imp 22436 22441
+ 10703 1
= 22443 17
imp 22444 89
all 22445
imp 22446 89
= 22443 5
imp 22448 89
all 22449
imp 22450 89
imp 123 22451
imp 22447 22452
all 22453
spec 140 17181 2614
spec 22454 6 22455
spec 22442 17207 22456
= 17181 6
imp 17184 22440
spec 125 17181 2614
spec 22459 6 22460
subst 18973 6 14890 17196 18975
subst 17184 14890 6 22462 17182
mp 22458 22461 22463
mp 22431 22457 22464
= 7 17181
imp 22466 89
all 22467
imp 22468 89
spec 20964 17207 20965
mp 188 22470 2614
= 208 17207
spec 21484 17207 21485
subst 17210 17207 298 17209 17224
subst 17206 298 17207 22474 17226
mp 22472 22473 22475
mp 22469 22471 22476
mp 22427 22465 22477
mp 22414 22423 22478
intro 22479
gen 22480
gen 22481
mp 248 22409 22482
intro 22483
= 236 235
= 235 5655
imp 22486 6031
imp 17155 22487
= 5655 236
imp 22489 2251
imp 14209 22490
all 22491
spec 241 5 2614
spec 22492 17 22493
spec 22488 1 22494
mp 1540 22495 21141
* 127 6
= 1 22497
refl 235
law 22499
subst 22498 235 236 2614 22500
mp 22485 22496 22501
subst 515 5 17 22502 5621
mp 37 2614 22503
intro 22504
= 5655 235
imp 22506 11149
imp 147 22507
* 142 208
= 22509 236
imp 22510 6644
imp 8581 22511
all 22512
spec 241 17 2614
spec 22513 5 22514
spec 22508 1 22515
mp 132 22516 2614
mp 237 22517 2614
mp 37 2614 22518
intro 22519
mp 21137 22505 22520
intro 22521
dne 22522
intro 22523
gen 22524
gen 22525
gen 22526
mp 245 22484 22527
intro 22528
= 18382 0
= 142 143
= 1 14904
refl 6366
law 22533
subst 22532 6366 127 6368 22534
subst 22531 0 1 7174 22535
subst 8675 128 17 2614 22536
intro 22537
= 18970 0
= 15369 0
imp 22540 206
spec 233 64 2614
spec 22541 1 22542
+ 5617 5
= 22544 1
= 1 19106
mulS 1 5
law 22547
refl 18382
law 22549
subst 22546 18382 18970 22548 22550
subst 22545 18382 0 2614 22551
mp 22539 22543 22552
mp 206 22538 22553
intro 22554
+ 22497 18382
+ 22497 0
= 22556 22557
+ 1 19106
= 22559 17212
= 19106 0
imp 22560 22561
+ 1 19111
= 22563 13
= 19111 5
imp 22564 22565
all 22566
spec 46 18382 2614
spec 22567 0 22568
spec 22562 22497 22569
* 142 183
+ 22571 19106
= 22572 1
* 128 6
* 8425 183
= 22575 1
* 17 6
* 127 183
= 22578 1
+ 22571 0
= 1 22580
add0 22497
law 22582
refl 22557
law 22584
subst 22581 22557 22497 22583 22585
= 1 22571
refl 22497
law 22588
subst 22587 22497 22577 2614 22589
subst 22579 22497 22557 22586 22590
* 1 183
= 22575 22592
refl 22574
law 22594
subst 22593 128 17 2614 22595
subst 22576 22577 22557 22591 22596
+ 5402 127
+ 64 22598
+ 1 22599
= 1 22575
* 8078 14890
+ 5 142
* 22603 10644
= 22604 1
+ 1 64
+ 22606 22598
+ 17447 1
+ 5 15369
= 22608 22609
spec 22 64 14681
spec 22610 22598 22611
* 1 14890
* 127 14890
+ 22613 22614
* 5 10644
* 142 10644
+ 22616 22617
= 22618 1
+ 22606 22614
+ 17447 22617
= 22621 22608
= 22617 1
+ 127 5402
spec 7667 5402 7668
+ 4890 163
+ 5243 161
= 22627 1
+ 127 163
+ 142 161
= 22630 143
refl 22629
law 22632
subst 22631 163 5402 5699 22633
= 22627 17732
spec 53 127 2614
refl 22626
law 22637
subst 22635 4890 127 22636 22638
subst 22628 22629 22624 22634 22639
* 142 298
+ 5243 2142
= 22641 22642
spec 17517 51 17518
spec 22643 5 22644
subst 22623 22626 22624 22640 22645
subst 22623 22624 22598 22625 22646
refl 22620
law 22648
subst 22622 22614 22598 22647 22649
+ 1 22617
= 22618 22651
= 22616 1
+ 52 64
+ 2432 5617
+ 1 5617
= 22655 22656
refl 22654
law 22658
subst 22657 52 1 14790 22659
spec 14797 5 14798
subst 22653 22654 22606 22660 22661
refl 22615
law 22663
subst 22652 22613 22606 22662 22664
subst 22619 22620 22607 22650 22665
* 22603 1
+ 59 2142
= 22667 22668
spec 79 127 14808
spec 22669 14890 22670
subst 22605 22615 22607 22666 22671
subst 22605 22607 22600 22612 22672
* 8078 6
* 22603 183
= 22675 22667
refl 22674
law 22677
subst 22676 6 14890 17196 22678
spec 7667 1 7668
subst 22593 128 8078 22680 22595
subst 22576 22674 22602 22679 22681
subst 22576 22602 22600 22673 22682
subst 22601 22574 22600 22683 22595
+ 22598 22606
+ 2367 142
+ 22686 17447
= 22687 1
+ 64 127
+ 1 22689
+ 5402 22690
+ 5617 142
+ 5 22692
+ 2367 22693
= 22694 1
+ 5402 22689
+ 1 22696
+ 2367 22692
+ 5 22698
= 22699 8
+ 2367 15369
+ 5617 16629
= 22701 22702
spec 17624 64 17625
spec 22703 127 22704
refl 22697
law 22706
subst 22700 22696 22599 22705 22707
spec 17624 1 17625
spec 16631 22689 22709
subst 22695 22697 22600 22708 22710
+ 127 22606
+ 5402 22712
+ 142 17447
+ 2367 22714
= 22715 16629
= 22714 1
+ 127 64
+ 1 22718
+ 142 5617
+ 5 22720
= 22721 8
spec 7667 64 7668
refl 22719
law 22724
subst 22722 22718 22689 22723 22725
spec 10698 64 15137
subst 22717 22719 22690 22726 22727
refl 22713
law 22729
subst 22716 22712 22690 22728 22730
+ 22686 1
+ 2367 143
= 22732 22733
+ 1799 5
+ 22735 1
= 22736 17620
all 22737
spec 23 5402 2614
spec 22738 127 22739
spec 22734 22606 22740
subst 22688 22713 22691 22731 22741
subst 22688 22691 22600 22711 22742
+ 22598 18382
+ 22686 19106
= 22745 22732
= 19106 1
= 19106 59
subst 22748 6 14890 17196 22550
subst 22747 22613 22606 22662 22749
refl 22744
law 22751
subst 22746 18382 22606 22750 22752
= 22572 22559
= 22571 1
= 22571 2142
subst 22756 6 14890 17196 22589
subst 22755 22614 22598 22647 22757
refl 22556
law 22759
subst 22754 22497 22598 22758 22760
subst 22573 22744 22685 22753 22761
subst 22573 22685 22600 22743 22762
subst 22573 22600 22574 22684 22763
subst 22573 22574 22557 22597 22764
mp 22558 22570 22765
mp 22530 22555 22766
mp 11149 2614 22767
intro 22768
gen 22769
mp 131 2614 22770
intro 22771
dne 22772
intro 22773
intro 22774
gen 22775
gen 22776
gen 22777
mp 242 22529 22778
intro 22779
+ 5 208
= 22781 0
= 208 0
imp 22782 22783
imp 232 22784
all 22785
= 17212 0
imp 22787 7155
ind 232
mp 22788 22789 7170
= 9 0
nz 8
law 22792
s 18
= 22794 1
+ 17 6
= 1 22796
addS 5 1
law 22798
refl 22781
law 22800
subst 22797 22781 9 22799 22801
subst 22795 22781 0 2614 22802
mp 22791 22793 22803
intro 22804
dne 22805
intro 22806
intro 22807
gen 22808
mp 22786 22790 22809
gen 22810
mp 234 22780 22811
intro 22812
spec 11467 1 11468
spec 2721 5 22814
spec 12384 1 12385
mp 123 22816 2614
mp 202 22817 2614
mp 201 22815 22818
mp 219 22819 2614
mp 13460 13461 22820
intro 22821
dne 22822
intro 22823
intro 22824
gen 22825
gen 22826
mp 230 22813 22827
intro 22828
mp 207 18697 2614
spec 437 1 2614
+ 434 5
= 22832 1
= 1 148
refl 150
law 22835
subst 22834 150 17 2614 22836
subst 574 17 150 22837 3990
= 22832 143
+ 51 8078
+ 127 208
+ 142 6
= 1 22842
= 22842 1
+ 142 14890
= 22845 1
+ 51 8425
= 22847 298
refl 10694
law 22849
subst 22848 128 8078 22680 22850
+ 142 298
+ 51 143
= 22852 22853
spec 15129 51 15130
spec 22854 1 22855
subst 22846 10694 22840 22851 22856
= 22842 143
refl 22841
law 22859
subst 22858 208 298 17226 22860
subst 22844 10693 22840 22857 22861
subst 22843 22841 22840 22862 22860
+ 10646 1
+ 10691 5
= 22865 1
+ 10691 1
= 22867 22853
spec 16644 127 16645
spec 22868 1 22869
subst 22866 10694 22840 22851 22870
= 22832 13
refl 480
law 22873
subst 22872 394 10646 15695 22874
subst 22833 22864 22840 22871 22875
subst 22833 22840 22841 22863 22876
subst 22839 208 5 9051 22877
subst 22833 150 17 22838 22878
mp 2712 22831 22879
intro 22880
mp 439 2614 22881
intro 22882
gen 22883
mp 211 22830 22884
intro 22885
dne 22886
mp 2715 2614 22887
intro 22888
= 127 128
subst 22890 0 1 7174 10451
subst 1097 25 5 2614 22891
mp 37 2614 22892
intro 22893
dne 22894
mp 2715 2614 22895
intro 22896
mp 207 22889 22897
intro 22898
dne 22899
mp 2715 2614 22900
intro 22901
gen 22902
mp 122 2614 22903
intro 22904
dne 22905
intro 22906
intro 22907
gen 22908
gen 22909
mp 226 22829 22910
intro 22911
= 8 183
imp 22913 89
all 22914
imp 22915 89
imp 361 22916
all 22917
imp 221 22918
all 22919
imp 112 89
imp 22921 1997
all 22922
ind 221
mp 112 2614 2727
intro 22925
dne 22926
intro 22927
gen 22928
mp 22923 22924 22929
spec 190 1 2614
spec 189 17 22931
spec 21138 1 2614
imp 1697 6858
spec 190 17 2614
spec 22934 1 22935
mp 136 22936 2614
subst 3439 208 5 9051 22937
mp 2715 2614 22938
intro 22939
mp 1475 22933 22940
mp 1471 22932 22941
subst 19093 208 5 9051 22942
mp 5904 2614 22943
intro 22944
gen 22945
mp 211 22830 22946
intro 22947
dne 22948
mp 22916 2614 22949
intro 22950
spec 112 6 2614
subst 19031 0 1 7174 22952
mp 22916 2614 22953
intro 22954
mp 207 22951 22955
intro 22956
dne 22957
intro 22958
gen 22959
intro 22960
gen 22961
mp 22920 22930 22962
mp 222 22912 22963
intro 22964
imp 22783 89
= 6 208
imp 22967 89
all 22968
imp 22969 89
imp 22966 22970
imp 213 22971
all 22972
imp 7155 89
= 0 208
imp 22975 89
all 22976
imp 22977 89
imp 22974 22978
ind 213
mp 7155 2614 3959
intro 22981
dne 22982
intro 22983
mp 22979 22980 22984
= 208 208
spec 22968 1 2614
refl 208
law 22988
mp 22986 22987 22989
intro 22990
intro 22991
intro 22992
gen 22993
mp 22973 22985 22994
mp 214 22965 22995
intro 22996
mp 201 22815 2614
spec 125 1 2614
spec 124 5 22999
subst 515 5 1 2614 5621
mp 261 23000 23001
mp 219 22998 23002
mp 13460 13461 23003
intro 23004
intro 23005
gen 23006
gen 23007
mp 205 22997 23008
intro 23009
nz 1
law 23011
= 22781 7583
+ 1 6
= 23014 17212
= 6 0
imp 23015 23016
+ 1 183
= 23018 13
= 183 5
imp 23019 23020
all 23021
spec 46 208 2614
spec 23022 0 23023
spec 23017 5 23024
= 22796 1
= 1 10445
refl 7583
law 23028
subst 23027 7583 5 7585 23029
subst 17165 5 7583 23030 2614
+ 17 14890
= 23032 1
+ 17 298
= 23034 17174
spec 14973 51 14974
spec 23035 1 23036
subst 23033 16147 17162 17172 23037
= 22796 25
subst 23039 208 298 17226 22801
subst 23026 16146 17162 23038 23040
subst 23026 17162 7 17201 23041
subst 23026 7 7583 23031 23042
mp 23013 23025 23043
mp 22783 23012 23044
mp 89 2614 23045
intro 23046
gen 23047
mp 194 2614 23048
intro 23049
dne 23050
intro 23051
gen 23052
mp 197 23010 23053
intro 23054
spec 6893 1 2614
+ 394 5
= 23057 208
= 1 150
refl 25
law 23060
subst 23059 25 5 2614 23061
subst 515 5 25 23062 5621
= 23057 1
+ 51 42
s 25
s 150
= 1 23067
= 23067 1
+ 42 51
+ 8043 51
= 23071 1
+ 1 10644
spec 16148 17 16150
+ 1 10664
+ 5 10666
= 23076 8
refl 23075
law 23078
subst 23077 10664 10644 10665 23079
+ 8043 1
= 23081 14971
spec 22 17 14681
spec 23082 51 23083
subst 23072 23075 23073 23080 23084
subst 23072 23073 23065 23074 23085
s 42
= 1 23071
+ 42 0
s 23089
+ 8043 0
s 23091
= 23092 208
add0 42
law 23094
refl 23090
law 23096
subst 23093 23089 42 23095 23097
addS 42 0
law 23099
subst 23072 23090 23087 23098 23100
refl 23070
law 23102
subst 23088 23070 23087 23101 23103
= 23067 208
refl 23066
law 23106
subst 23105 25 42 8081 23107
subst 23069 23087 23070 23104 23108
subst 23069 23070 23065 23086 23109
subst 23068 23066 23065 23110 23107
+ 10646 5
= 23112 1
+ 51 150
= 23114 298
refl 17174
law 23116
subst 23115 25 42 8081 23117
= 22864 10694
spec 16644 17 16645
spec 23119 1 23120
subst 23113 17174 23065 23118 23121
= 23057 13
refl 184
law 23124
subst 23123 183 10644 10681 23125
subst 23064 17173 23065 23122 23126
subst 23064 23065 23066 23111 23127
subst 23058 25 5 23063 23128
mp 185 23056 23129
intro 23130
mp 6895 2614 23131
intro 23132
gen 23133
mp 122 2614 23134
intro 23135
dne 23136
intro 23137
gen 23138
gen 23139
mp 191 23055 23140
intro 23141
spec 145 1 2614
+ 128 5
= 23144 18
= 8562 128
= 8425 127
imp 23146 23147
= 12932 8
= 12931 5
imp 23149 23150
all 23151
spec 40 128 2614
spec 23152 17 23153
spec 23148 5 23154
+ 8425 17
= 23156 1
+ 1 8043
+ 148 5
= 1 23159
= 23159 1
+ 8344 5
= 23162 1
+ 5 8078
spec 32 127 14989
+ 17 8425
= 23166 25
refl 14971
law 23168
subst 23167 128 8078 22680 23169
+ 8344 1
+ 17 143
= 23171 23172
spec 14639 127 14640
spec 23173 1 23174
subst 23163 14971 23164 23170 23175
subst 23163 23164 23158 23165 23176
= 23159 13
refl 174
law 23179
subst 23178 150 8043 8369 23180
subst 23161 23081 23158 23177 23181
subst 23160 174 23158 23182 23180
+ 8078 5
+ 22603 17
= 23185 1
+ 1 150
+ 5 148
= 23188 8
refl 23187
law 23190
subst 23189 150 8043 8369 23191
+ 22603 1
= 23193 10697
spec 22 127 14681
spec 23194 5 23195
subst 23186 23187 23158 23192 23196
= 23156 42
refl 23144
law 23199
subst 23198 128 8078 22680 23200
subst 23157 23184 23158 23197 23201
subst 23157 23158 174 23183 23202
subst 23157 174 18 2614 23203
mp 23145 23155 23204
mp 129 23143 23205
intro 23206
mp 147 2614 23207
intro 23208
gen 23209
mp 177 2614 23210
intro 23211
dne 23212
intro 23213
gen 23214
gen 23215
gen 23216
mp 182 23142 23217
intro 23218
= 21692 161
imp 23220 89
all 23221
imp 23222 89
= 21704 1861
imp 23224 89
all 23225
imp 23226 89
+ 5402 2142
+ 1861 23228
= 23229 161
spec 23225 23228 2614
+ 2367 64
+ 1024 23232
= 23233 1835
= 1 14531
refl 1617
law 23236
subst 23235 1617 142 2614 23237
subst 1121 142 1617 23238 7015
* 14531 5
+ 2367 23240
+ 1024 23241
* 14531 1
= 23242 23243
= 1 8425
refl 128
law 23246
subst 23245 128 17 2614 23247
subst 574 17 128 23248 3990
= 23242 1
+ 5402 1799
+ 5069 23251
+ 64 23252
* 1617 128
* 14531 8425
= 1 23255
= 23255 1
+ 5 553
* 23258 8078
+ 17 596
* 23260 22603
= 23261 1
+ 64 5402
+ 5069 1799
+ 23263 23264
+ 5617 2367
+ 1367 5370
+ 23266 23267
= 23268 1
+ 5402 23264
+ 64 23270
+ 2367 23267
+ 5617 23272
= 23273 15369
+ 2367 14609
+ 1367 16629
= 23275 23276
spec 17624 5069 17625
spec 23277 1799 23278
refl 23271
law 23280
subst 23274 23270 23252 23279 23281
+ 23266 1
= 23283 22702
spec 15479 5402 15480
spec 23284 23264 23285
subst 23269 23271 23253 23282 23286
* 5 8078
* 553 8078
+ 23288 23289
* 17 22603
* 596 22603
+ 23291 23292
= 23293 1
+ 23263 23289
+ 23266 23292
= 23296 23283
= 23292 1
+ 744 1861
+ 3470 1024
= 23300 1
+ 5069 1861
+ 1367 1024
= 23303 14609
spec 15198 127 15199
refl 23302
law 23306
subst 23304 1861 1799 23305 23307
+ 1 1024
= 23300 23309
refl 23299
law 23311
subst 23310 744 5069 15200 23312
subst 23301 23302 23264 23308 23313
* 596 8
+ 3470 2823
= 23315 23316
spec 8857 1 8858
spec 23317 127 23318
subst 23298 23299 23264 23314 23319
refl 23295
law 23321
subst 23297 23289 23264 23320 23322
+ 1 23292
= 23293 23324
= 23291 1
+ 59 5402
+ 69 2367
= 23328 17469
refl 23327
law 23330
subst 23329 59 64 16689 23331
spec 14746 1 14747
spec 72 127 23333
subst 23326 23327 23263 23332 23334
refl 23290
law 23336
subst 23325 23288 23263 23335 23337
subst 23294 23295 23265 23323 23338
* 23260 1
+ 70 2823
= 23340 23341
* 150 1
+ 330 59
= 23343 23344
all 23345
spec 80 5 2614
spec 23346 553 23347
spec 23342 8078 23348
subst 23262 23290 23265 23339 23349
subst 23262 23265 23253 23287 23350
* 23258 128
* 23260 8425
= 23353 23340
refl 23352
law 23355
subst 23354 128 8078 22680 23356
* 1 8425
= 23255 23358
spec 8150 5 8151
refl 23254
law 23361
subst 23359 1617 23258 23360 23362
subst 23257 23352 23259 23357 23363
subst 23257 23259 23253 23351 23364
subst 23256 23254 23253 23365 23362
+ 5069 5402
+ 64 23367
+ 1799 23368
+ 1367 2367
+ 5617 23370
+ 5370 23371
= 23372 1
+ 1799 23367
+ 64 23374
+ 5370 23370
+ 5617 23376
= 23377 15369
= 23376 1
+ 1799 5402
+ 5069 23380
+ 5370 2367
+ 1367 23382
= 23383 14609
+ 5370 1
+ 1 5370
= 23385 23386
spec 15 1799 2614
spec 23387 5402 23388
refl 23381
law 23390
subst 23384 23380 23251 23389 23391
+ 5370 14609
+ 1367 23385
= 23393 23394
+ 5465 8
+ 5465 1
+ 5 23397
= 23396 23398
all 23399
spec 34 1799 2614
spec 23400 5069 23401
spec 23395 5402 23402
subst 23379 23381 23252 23392 23403
refl 23375
law 23405
subst 23378 23374 23252 23404 23406
+ 5370 15369
+ 5617 23385
= 23408 23409
spec 23400 64 23401
spec 23410 23367 23411
subst 23373 23375 23253 23407 23412
* 1617 1
+ 5402 23414
+ 1799 23415
+ 5370 23241
= 23417 23385
= 23241 1
+ 64 5069
+ 5402 23420
+ 5617 1367
+ 2367 23422
= 23423 1
+ 5402 5069
+ 64 23425
+ 2367 1367
+ 5617 23427
= 23428 15369
spec 17470 5069 17471
refl 23426
law 23431
subst 23429 23425 23367 23430 23432
spec 22703 5069 22704
subst 23424 23426 23368 23433 23434
= 23241 16629
= 23240 1
* 23258 1
* 23260 5
= 23439 1
+ 59 744
+ 69 3470
= 23442 1
+ 64 744
+ 5617 3470
= 23445 15369
refl 23444
law 23447
subst 23446 744 5069 15200 23448
= 23442 8826
refl 23441
law 23451
subst 23450 59 64 16689 23452
subst 23443 23444 23420 23449 23453
spec 23342 1 23348
subst 23440 23441 23420 23454 23455
= 23240 64
refl 23414
law 23458
subst 23457 1617 23258 23360 23459
subst 23437 23438 23420 23456 23460
refl 23415
law 23462
subst 23436 23414 23420 23461 23463
subst 23419 23421 23368 23435 23464
refl 23416
law 23466
subst 23418 23415 23368 23465 23467
+ 1 23241
= 23242 23469
+ 1861 23415
refl 23471
law 23472
subst 23470 1861 1799 23305 23473
subst 23250 23416 23369 23468 23474
subst 23250 23369 23253 23413 23475
subst 23250 23253 23254 23366 23476
subst 23244 128 17 23249 23477
subst 23234 1617 142 23239 23478
mp 23230 23231 23479
intro 23480
mp 23227 2614 23481
intro 23482
gen 23483
mp 131 2614 23484
intro 23485
dne 23486
mp 23223 2614 23487
intro 23488
gen 23489
mp 146 2614 23490
intro 23491
dne 23492
intro 23493
intro 23494
gen 23495
gen 23496
gen 23497
gen 23498
mp 173 23219 23499
intro 23500
+ 10637 1
= 23502 148
imp 23503 89
all 23504
imp 23505 89
+ 1864 1
= 23507 10637
imp 23508 89
all 23509
imp 23510 89
+ 10637 8
= 23512 148
spec 23509 8 2614
+ 1864 18
= 23515 8078
+ 14531 1
= 23515 23517
= 23515 1
+ 5 10688
+ 1 23520
+ 1617 128
+ 14531 8425
= 1 23523
= 23523 1
+ 23258 8078
+ 23260 22603
= 23527 1
+ 1 10688
+ 5 23529
spec 32 10688 14989
+ 553 8078
+ 5 23532
+ 596 22603
+ 17 23534
= 23535 25
= 23534 1
+ 1 10637
+ 5 1864
= 23539 8
spec 8150 127 8151
refl 23538
law 23542
subst 23540 10637 10688 23541 23543
+ 617 8
+ 5 3497
= 23545 23546
all 23547
spec 34 553 2614
spec 23548 1 23549
spec 8034 127 23550
subst 23537 23538 23529 23544 23551
refl 23533
law 23553
subst 23536 23532 23529 23552 23554
+ 23260 1
+ 17 3492
= 23556 23557
spec 14639 553 14640
spec 23558 8078 23559
subst 23528 23533 23530 23555 23560
subst 23528 23530 23521 23531 23561
+ 23258 128
+ 23260 8425
= 23564 23556
refl 23563
law 23566
subst 23565 128 8078 22680 23567
+ 1 8425
= 23523 23569
refl 23522
law 23571
subst 23570 1617 23258 23360 23572
subst 23525 23563 23526 23568 23573
subst 23525 23526 23521 23562 23574
subst 23524 23522 23521 23575 23572
+ 10688 13
+ 142 596
+ 23578 8497
= 23579 1
+ 1 23258
+ 127 23581
+ 5 23260
+ 142 23583
= 23584 1
+ 127 23258
+ 1 23586
+ 142 23260
+ 5 23588
= 23589 8
+ 142 25
= 23591 23172
spec 15129 5 15130
spec 23592 553 23593
refl 23587
law 23595
subst 23590 23586 23520 23594 23596
spec 10698 23258 15137
subst 23585 23587 23521 23597 23598
+ 553 13
+ 127 23600
+ 596 8497
+ 142 23602
= 23603 143
= 23602 1
+ 1 1617
+ 5 14531
= 23607 8
refl 23606
law 23609
subst 23608 1617 23258 23360 23610
spec 8034 5 23550
subst 23605 23606 23581 23611 23612
refl 23601
law 23614
subst 23604 23600 23581 23613 23615
+ 23578 1
+ 142 3492
= 23617 23618
= 8573 15126
all 23620
spec 23 127 2614
spec 23621 553 23622
spec 23619 13 23623
subst 23580 23601 23582 23616 23624
subst 23580 23582 23521 23599 23625
+ 10688 8
+ 23578 18
= 23628 23617
refl 23627
law 23630
subst 23629 8 13 8523 23631
+ 1 18
= 23515 23633
refl 23512
law 23635
subst 23634 10637 10688 23541 23636
subst 23519 23627 23577 23632 23637
subst 23519 23577 23521 23626 23638
subst 23519 23521 23522 23576 23639
subst 23518 128 17 23249 23640
subst 23516 1617 142 23239 23641
mp 23513 23514 23642
intro 23643
mp 23511 2614 23644
intro 23645
gen 23646
mp 131 2614 23647
intro 23648
dne 23649
mp 23506 2614 23650
intro 23651
gen 23652
mp 146 2614 23653
intro 23654
dne 23655
intro 23656
intro 23657
gen 23658
gen 23659
gen 23660
gen 23661
mp 160 23501 23662
intro 23663
= 10696 17
spec 6877 8 2614
+ 553 18
= 23667 1
= 23667 13
= 1 12931
subst 23670 8425 127 2614 13057
refl 127
law 23672
subst 6278 127 8425 23671 23673
+ 1 22603
+ 12931 5
= 1 23676
= 23676 1
+ 13237 5
= 23679 1
+ 5 7002
spec 32 142 14989
+ 17 1617
= 23683 25
spec 7790 1 7791
refl 10697
law 23686
subst 23684 143 7002 23685 23687
+ 13237 1
+ 17 6875
= 23689 23690
spec 14639 142 14640
spec 23691 1 23692
subst 23680 10697 23681 23688 23693
subst 23680 23681 23675 23682 23694
= 23676 13
spec 7790 5 7791
refl 8562
law 23698
subst 23696 8425 22603 23697 23699
subst 23678 23193 23675 23695 23700
subst 23677 8562 23675 23701 23699
+ 142 13
+ 553 8497
= 23704 1
+ 5 12931
= 23706 8
refl 23569
law 23708
subst 23707 8425 22603 23697 23709
spec 8035 1 8036
spec 15128 5 23711
subst 23705 23569 23675 23710 23712
= 23667 6875
refl 10696
law 23715
subst 23714 8 13 8523 23716
subst 23668 23703 23675 23713 23717
subst 23668 23675 8562 23702 23718
subst 23669 8425 127 23674 23719
subst 23668 128 17 23249 23720
mp 23665 23666 23721
intro 23722
mp 6879 2614 23723
intro 23724
gen 23725
mp 131 2614 23726
intro 23727
dne 23728
mp 14209 2614 23729
intro 23730
gen 23731
mp 131 2614 23732
intro 23733
dne 23734
intro 23735
intro 23736
gen 23737
gen 23738
gen 23739
mp 141 23664 23740
intro 23741
= 7583 1
spec 121 0 2614
= 10445 1
subst 23745 5 1 2614 7585
mp 23743 23744 23746
intro 23747
intro 23748
gen 23749
gen 23750
mp 126 23742 23751
intro 23752
= 17207 208
spec 115 51 2614
subst 2540 208 298 17226 22989
subst 17211 298 208 23756 17209
mp 23754 23755 23757
intro 23758
gen 23759
mp 118 23753 23760
intro 23761
spec 110 1 2614
mp 3 23763 6570
intro 23764
gen 23765
mp 113 23762 23766
intro 23767
= 17212 1
spec 105 0 2614
mp 23769 23770 17216
intro 23771
gen 23772
mp 108 23768 23773
intro 23774
* 1 0
= 23776 0
spec 100 0 2614
mul0 1
law 23779
mp 23777 23778 23780
intro 23781
gen 23782
mp 103 23775 23783
intro 23784
spec 95 1 2614
mp 56 23786 2885
intro 23787
gen 23788
mp 98 23785 23789
intro 23790
spec 90 51 2614
mp 53 23792 14790
intro 23793
gen 23794
mp 93 23791 23795
intro 23796
* 69 208
* 17 236
= 23798 23799
imp 84 23800
all 23801
* 59 0
* 5 23776
= 23803 23804
ind 84
* 69 0
= 23807 1
= 4807 70
= 1 4815
refl 23776
law 23811
subst 23810 23776 0 23780 23812
refl 4815
law 23814
subst 23809 0 23776 23813 23815
= 1 4807
mul0 5
law 23818
subst 23817 4815 0 23819 23815
subst 3860 4815 23804 23816 23820
mul0 59
law 23822
subst 23808 0 23804 23821 23823
mp 23805 23806 23824
* 938 6
= 23826 1
+ 82 69
* 938 5
+ 23829 938
= 23830 1
+ 83 69
+ 17865 938
= 23833 1
+ 59 5
* 17 23835
+ 69 17
* 127 23837
= 23838 330
= 1 22577
mulS 5 1
law 23841
refl 236
law 23843
subst 23840 236 23835 23842 23844
refl 23836
law 23846
subst 23839 23835 236 23845 23847
= 1 23838
* 127 2010
+ 17865 330
= 23850 23851
spec 15543 59 15544
spec 23852 5 23853
subst 23849 23836 23832 23854 23847
subst 23834 23836 23799 23848 23855
= 23830 16974
refl 23828
law 23858
subst 23857 82 83 2614 23859
subst 23831 23832 23799 23856 23860
mulS 69 1
law 23862
subst 23827 23828 23799 23861 23863
intro 23864
gen 23865
mp 23802 23825 23866
gen 23867
gen 23868
mp 87 23797 23869
intro 23870
* 8533 5
= 23872 1
* 1 18
* 5 8533
= 23875 1
+ 5295 64
+ 5402 5617
= 23878 1
+ 70 64
+ 163 5617
= 23881 6317
spec 66 1 2614
spec 65 5 23883
refl 23880
law 23885
subst 23882 64 59 23884 23886
= 23878 22656
spec 65 17 23883
refl 23877
law 23890
subst 23888 5295 70 23889 23891
subst 23879 23880 77 23887 23892
* 5 128
+ 5402 59
= 23894 23895
spec 73 17 14782
spec 23896 5 23897
subst 23876 23877 77 23893 23898
* 8533 1
* 1 8533
= 23900 23901
spec 66 18 2614
spec 23902 1 23903
subst 23873 23874 77 23899 23904
gen 23905
gen 23906
gen 23907
mp 81 23871 23908
intro 23909
* 17 22781
+ 69 235
= 23911 23912
imp 72 23913
all 23914
* 5 17212
+ 59 4815
= 23916 23917
ind 72
* 17 7583
= 23920 1
+ 59 0
+ 69 0
= 23923 2010
refl 23922
law 23925
subst 23924 0 4815 23820 23926
= 1 23923
add0 59
law 23929
subst 23928 23922 59 23930 23926
subst 2884 23922 23917 23927 23931
= 23920 70
refl 23916
law 23934
subst 23933 17212 1 17216 23935
subst 23921 59 23917 23932 23936
mp 23918 23919 23937
* 127 22796
= 23939 1
* 17 9
* 127 22794
= 23942 1
+ 68 17
* 127 18
+ 23945 127
= 23946 1
+ 71 17
+ 938 163
+ 23949 127
= 23950 1
+ 70 17
+ 69 23952
+ 163 127
+ 938 23954
= 23955 2205
mulS 17 1
law 23957
subst 22498 235 23952 23958 22500
refl 23953
law 23960
subst 23956 23952 235 23959 23961
+ 23949 1
+ 938 6317
= 23963 23964
+ 6625 1
+ 2236 8
= 23966 23967
all 23968
spec 23 69 2614
spec 23969 70 23970
spec 23965 17 23971
subst 23951 23953 23912 23962 23972
= 23946 8078
refl 23944
law 23975
subst 23974 68 71 2614 23976
subst 23947 23948 23912 23973 23977
mulS 17 8
law 23979
subst 23943 23944 23912 23978 23980
= 23939 330
refl 23911
law 23983
subst 23982 22781 9 22799 23984
subst 23940 23941 23912 23981 23985
intro 23986
gen 23987
mp 23915 23938 23988
gen 23989
gen 23990
mp 75 23910 23991
intro 23992
= 236 18716
imp 65 23994
all 23995
= 23776 48
ind 65
= 4815 1
subst 22363 48 0 22362 22365
subst 23999 0 48 24000 23780
mp 23997 23998 24001
= 22577 1
= 23837 1
+ 64 5
* 6 17
= 1 24006
spec 62 1 2614
spec 61 5 24008
refl 18716
law 24010
subst 24007 18716 24005 24009 24011
= 23837 42
refl 23835
law 24014
subst 24013 59 64 2614 24015
subst 24004 24005 18716 24012 24016
subst 24003 23835 18716 24017 23842
intro 24018
gen 24019
mp 23996 24002 24020
gen 24021
mp 67 23993 24022
intro 24023
* 6 208
+ 236 208
= 24025 24026
imp 61 24027
all 24028
+ 23776 0
= 18852 24030
ind 61
= 18856 1
+ 4815 0
= 1 24034
add0 23776
law 24036
refl 24030
law 24038
subst 24035 24030 23776 24037 24039
subst 3860 23776 24030 24040 23813
subst 24033 0 24030 24041 18860
mp 24031 24032 24042
* 183 6
= 24044 1
+ 6908 183
= 24046 1
+ 60 6
+ 69 5
+ 24049 183
= 24050 1
+ 60 5
s 24052
+ 24049 17
s 24054
= 24055 1
+ 23835 1
s 24057
+ 23837 5
s 24059
= 24060 1
+ 23835 208
+ 23837 6
= 24063 23014
refl 24062
law 24065
subst 24064 23835 236 23845 24066
= 1 24063
addS 23835 1
law 24069
subst 24068 24062 24058 24070 24066
subst 24061 24062 24026 24067 24071
= 24055 208
+ 24049 1
+ 2010 5
= 24074 24075
+ 1600 1
+ 2205 5
= 24077 24078
all 24079
spec 29 59 2614
spec 24080 1 24081
spec 24076 5 24082
refl 24053
law 24084
subst 24073 24052 24057 24083 24085
subst 24056 24058 24026 24072 24086
addS 60 5
law 24088
subst 24051 24053 24026 24087 24089
= 24046 23018
subst 24091 58 60 2614 18982
subst 24047 24048 24026 24090 24092
mulS 6 1
law 24094
subst 24045 18980 24026 24093 24095
intro 24096
gen 24097
mp 24029 24043 24098
gen 24099
mp 63 24024 24100
intro 24101
* 51 208
= 24103 208
imp 56 24104
all 24105
* 51 0
= 24107 0
ind 56
mul0 51
law 24110
mp 24108 24109 24111
* 51 6
= 24113 1
+ 55 51
+ 581 51
= 24116 1
+ 55 0
s 24118
+ 581 0
s 24120
= 24121 1
subst 21489 55 1 2614 21491
= 24121 208
add0 55
law 24125
refl 24119
law 24127
subst 24124 24118 55 24126 24128
subst 24122 21480 208 24123 24129
addS 55 0
law 24131
subst 24117 24119 208 24130 24132
mulS 51 1
law 24134
subst 24114 24115 208 24133 24135
intro 24136
gen 24137
mp 24106 24112 24138
mp 57 24102 24139
intro 24140
= 2432 1
+ 23776 1
+ 4815 5
= 24144 1
= 24144 13
refl 24143
law 24147
subst 24146 23776 0 23780 24148
subst 24145 2 1 6570 24149
mulS 1 0
law 24151
subst 24142 24143 1 24150 24152
gen 24153
mp 54 24141 24154
intro 24155
* 0 208
= 24157 0
imp 49 24158
all 24159
= 344 0
ind 49
mp 24161 24162 22108
* 0 6
= 24164 1
+ 48 0
+ 6573 0
= 24167 1
add0 48
law 24169
subst 24168 48 0 2614 24170
mulS 0 1
law 24172
subst 24165 24166 0 24171 24173
intro 24174
gen 24175
mp 24160 24163 24176
mp 50 24156 24177
intro 24178
= 128 25
imp 24180 11149
= 143 8
imp 24182 6644
all 24183
spec 40 17 2614
spec 24184 5 24185
spec 24181 1 24186
= 150 1
= 8043 1
spec 14 5 17208
subst 24189 13 8 24190 2614
subst 24188 42 8 24191 8081
mp 36 24187 24192
intro 24193
gen 24194
gen 24195
gen 24196
mp 47 24179 24197
intro 24198
+ 17 208
= 24200 22781
imp 24201 37
imp 38 24202
all 24203
= 7583 17212
imp 24205 119
ind 38
subst 23745 17212 1 17216 2614
subst 2252 7583 1 24208 23030
intro 24209
mp 24206 24207 24210
= 23066 9
inj 25 8
law 24213
+ 127 6
= 24215 1
subst 24216 22781 9 22799 2614
= 1 24215
addS 17 1
law 24219
refl 24200
law 24221
subst 24218 24200 23066 24220 24222
subst 23069 24200 9 24217 24223
mp 24212 24214 24224
mp 36 2614 24225
intro 24226
intro 24227
gen 24228
mp 24204 24211 24229
gen 24230
gen 24231
mp 41 24199 24232
intro 24233
+ 127 18
= 24235 1
+ 8533 5
= 24237 1
+ 8497 1
+ 8627 1
= 24240 15396
spec 14639 17 14640
spec 24241 1 24242
= 24237 13
spec 8079 5 8080
refl 19
law 24246
subst 24244 18 8497 24245 24247
subst 24238 24239 31 24243 24248
= 1 24237
+ 8533 1
= 24251 15395
spec 10716 5 10717
spec 24252 1 24253
subst 24250 19 20 24254 24247
subst 24236 19 31 24249 24255
gen 24256
gen 24257
gen 24258
mp 35 24234 24259
intro 24260
+ 17 13
+ 150 17
= 1 24263
spec 10716 1 10717
spec 14638 5 24265
refl 26
law 24267
subst 24264 26 24262 24266 24268
= 24235 128
refl 20
law 24271
subst 24270 8 13 8523 24272
subst 24236 24262 26 24269 24273
subst 24238 20 26 24274 24254
gen 24275
gen 24276
gen 24277
mp 30 24261 24278
intro 24279
+ 18 208
+ 17 22781
= 24281 24282
imp 21 24283
all 24284
+ 8 0
+ 5 17212
= 24286 24287
ind 21
+ 18 0
= 24290 1
= 18 25
= 1 7583
refl 17212
law 24294
subst 24293 17212 1 17216 24295
refl 8
law 24297
subst 24292 1 17212 24296 24298
add0 8
law 24300
subst 24291 8 24287 24299 24301
mp 24288 24289 24302
+ 8533 6
= 24304 1
s 19
s 24237
= 24307 1
s 20
s 24235
= 24310 1
+ 17 9
+ 127 22794
= 24313 128
refl 24312
law 24315
subst 24314 9 22781 22802 24316
= 1 24313
addS 17 8
law 24319
subst 24318 24312 24309 24320 24316
subst 24311 24312 24282 24317 24321
= 24307 208
refl 24306
law 24324
subst 24323 19 20 2614 24325
subst 24308 24309 24282 24322 24326
addS 18 1
law 24328
subst 24305 24306 24282 24327 24329
intro 24330
gen 24331
mp 24285 24303 24332
gen 24333
gen 24334
mp 24 24280 24335
intro 24336
= 22781 17157
imp 14 24338
all 24339
= 17212 2
ind 14
= 1 8563
refl 2
law 24344
subst 24343 2 1 6570 24345
subst 23743 1 2 24346 17216
mp 24341 24342 24347
s 13
= 1 17160
spec 11 1 2614
spec 10 5 24351
subst 24350 17157 24349 24352 17228
= 22794 208
refl 9
law 24355
subst 24354 8 13 2614 24356
subst 22795 24349 17157 24353 24357
subst 23026 9 17157 24358 22799
intro 24359
gen 24360
mp 24340 24348 24361
gen 24362
mp 16 24337 24363
intro 24364
+ 6 208
s 22781
= 24366 24367
imp 10 24368
all 24369
+ 208 0
= 24371 17213
ind 10
+ 6 0
= 24374 1
subst 22967 1 17212 24296 22989
add0 208
law 24377
subst 24375 208 17213 24376 24378
mp 24372 24373 24379
+ 183 6
= 24381 1
s 7
s 17163
= 24384 1
s 9
s 22794
= 24387 208
refl 24386
law 24389
subst 24388 9 22781 22802 24390
= 24384 208
refl 24383
law 24393
subst 24392 7 9 2614 24394
subst 24385 24386 24367 24391 24395
addS 6 1
law 24397
subst 24382 24383 24367 24396 24398
intro 24399
gen 24400
mp 24370 24380 24401
gen 24402
mp 12 24365 24403
intro 24404
+ 0 208
= 24406 208
imp 3 24407
all 24408
= 22103 0
ind 3
mp 24410 24411 22105
+ 0 6
= 24413 1
s 2
s 8563
= 24416 208
refl 24415
law 24418
subst 24417 2 1 2614 24419
addS 0 1
law 24421
subst 24414 24415 208 24420 24422
intro 24423
gen 24424
mp 24409 24412 24425
mp 4 24405 24426"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = (Nat.succ n0)) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = (Nat.succ n0))))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n2)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n4)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + ((Nat.succ n0) * n7)) = ((Nat.succ 0) + ((Nat.succ n0) * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n3 * n6) = n5) → False)) → False)) → ((((∀ n6 : Nat, (((n3 * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n4)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + ((Nat.succ n0) * n7)) = ((Nat.succ 0) + ((Nat.succ n0) * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)) → ((((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n3 * n6) = n5) → False)) → False)) → ((((∀ n6 : Nat, (((n3 * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n4 * n6) = n5) → False)) → False)) → ((((∀ n6 : Nat, (((n4 * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (n5 = (Nat.succ 0))))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n3 * n4)) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * (n1 * n2))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n1 * n2)))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((n3 * n4) * n6) = n5) → False)) → False)) → ((((∀ n6 : Nat, ((((n3 * n4) * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * (n1 * n2))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n1 * n2)))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n3)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n2 * n4)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n2 * n4)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n2 * n4)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n2 * n4)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n2 * n4)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n2 * n4)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n3)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n5))) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n1)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((n4 = n2) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False))))))))))) → ((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n1 = (n3 * n4)) → ((((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ n0)) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = (Nat.succ n0)) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = (Nat.succ n0))))) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + ((Nat.succ n0) * n4)) = ((Nat.succ 0) + ((Nat.succ n0) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False)) → ((((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + ((Nat.succ n0) * n4)) = ((Nat.succ 0) + ((Nat.succ n0) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ n0))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = (Nat.succ n0))) → (((n4 = (Nat.succ 0)) → False) → (n4 = (Nat.succ n0)))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n2))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)))))))) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n4)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n4))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + ((Nat.succ n0) * n7)) = ((Nat.succ 0) + ((Nat.succ n0) * n8))))))) → (∃ n6 : Nat, ((n3 * n6) = n5))) ∧ ((∃ n6 : Nat, ((n3 * n6) = n5)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n4)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n4))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + ((Nat.succ n0) * n7)) = ((Nat.succ 0) + ((Nat.succ n0) * n8)))))))))))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))))))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∀ n4 : Nat, (((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → (∃ n5 : Nat, ((n3 * n5) = n4))) ∧ ((∃ n5 : Nat, ((n3 * n5) = n4)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))) → (∃ n6 : Nat, ((n3 * n6) = n5))) ∧ ((∃ n6 : Nat, ((n3 * n6) = n5)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))) → (∃ n6 : Nat, ((n4 * n6) = n5))) ∧ ((∃ n6 : Nat, ((n4 * n6) = n5)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))))))) → ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → ((∃ n6 : Nat, ((n5 * n6) = n4)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n3 * n4))) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * (n1 * n2))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n1 * n2)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))) → (∃ n6 : Nat, (((n3 * n4) * n6) = n5))) ∧ ((∃ n6 : Nat, (((n3 * n4) * n6) = n5)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * (n1 * n2))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n1 * n2)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → (((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n3)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n3))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n2 * n4))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n2 * n4)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n2 * n4)) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7)))))))) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n2 * n4))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n2 * n4)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n2 * n4)) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n3)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n3))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → ((∃ n4 : Nat, ((n2 * n4) = n3)) → (∃ n4 : Nat, ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → (n2 = n5)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n1))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n2)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (((n4 = n2) → False) → (∃ n5 : Nat, ((n4 * n5) = n3)))))))))))) ∧ (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) ∧ ((n1 = (n3 * n4)) ∧ ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))))))))))) → (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ n0))) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = (Nat.succ n0))) → (((n1 = (Nat.succ 0)) → False) → (n1 = (Nat.succ n0)))))) → (∃ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + ((Nat.succ n0) * n4)) = ((Nat.succ 0) + ((Nat.succ n0) * n5))))))) → (∃ n3 : Nat, ((n0 * n3) = n2))) ∧ ((∃ n3 : Nat, ((n0 * n3) = n2)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + ((Nat.succ n0) * n4)) = ((Nat.succ 0) + ((Nat.succ n0) * n5)))))))))))))))) :=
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
