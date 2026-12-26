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
s 5
= 4 6
bot
imp 7 8
all 9
imp 10 8
v n1
* 12 3
v n3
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
+ 1 3
= 29 12
imp 30 8
all 31
imp 32 8
s 12
+ 34 3
= 35 5
imp 36 8
all 37
imp 38 8
= 29 5
imp 40 8
all 41
imp 42 8
+ 6 3
v n4
s 45
= 44 46
imp 47 8
all 48
imp 49 8
* 1 12
s 51
= 4 52
imp 53 8
all 54
imp 55 8
* 3 52
+ 57 1
= 5 58
imp 59 8
all 60
imp 61 8
imp 62 8
imp 56 63
imp 64 8
v n7
= 44 66
imp 67 8
all 68
imp 69 8
* 6 14
s 71
= 35 72
imp 73 8
all 74
imp 75 8
* 3 72
+ 77 12
= 45 78
imp 79 8
all 80
imp 81 8
imp 82 8
imp 76 83
imp 84 8
v n6
* 12 86
s 87
+ 88 3
s 6
* 90 14
s 91
= 89 92
imp 93 8
all 94
imp 95 8
* 3 92
+ 97 87
= 45 98
imp 99 8
all 100
imp 101 8
imp 102 8
imp 96 103
imp 104 8
imp 85 105
imp 70 106
all 107
all 108
+ 15 3
v n5
s 111
* 112 12
s 113
= 110 114
imp 115 8
all 116
imp 117 8
* 3 114
+ 119 14
= 5 120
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
imp 65 131
imp 132 8
imp 133 8
all 134
imp 135 8
imp 136 8
all 137
imp 138 8
+ 5 113
* 112 3
+ 1 141
= 140 142
imp 143 8
all 144
imp 145 8
imp 146 8
all 147
imp 148 8
imp 149 8
imp 150 8
imp 139 151
imp 152 8
imp 153 8
imp 50 154
imp 155 8
imp 156 8
imp 43 157
imp 158 8
imp 159 8
all 160
imp 161 8
imp 162 8
all 163
imp 164 8
imp 39 165
imp 33 166
imp 28 167
all 168
all 169
= 35 6
imp 171 8
all 172
imp 173 8
* 46 12
+ 5 175
* 46 3
+ 1 177
= 176 178
imp 179 8
all 180
imp 181 8
imp 182 8
all 183
imp 184 8
imp 185 8
imp 139 186
imp 187 8
imp 188 8
all 189
imp 190 8
imp 174 191
imp 33 192
imp 28 193
all 194
all 195
= 44 86
imp 197 8
all 198
imp 199 8
* 12 66
s 201
+ 202 3
= 203 92
imp 204 8
all 205
imp 206 8
+ 97 201
= 45 208
imp 209 8
all 210
imp 211 8
imp 212 8
imp 207 213
imp 214 8
imp 85 215
imp 200 216
all 217
all 218
s 175
= 110 220
imp 221 8
all 222
imp 223 8
* 3 220
+ 225 14
= 5 226
imp 227 8
all 228
imp 229 8
imp 230 8
imp 224 231
imp 232 8
imp 233 8
imp 219 234
imp 235 8
imp 236 8
imp 65 237
imp 238 8
imp 239 8
all 240
imp 241 8
imp 242 8
all 243
imp 244 8
* 111 12
+ 5 246
* 111 3
+ 1 248
= 247 249
imp 250 8
all 251
imp 252 8
imp 253 8
all 254
imp 255 8
imp 256 8
imp 245 257
imp 258 8
imp 259 8
all 260
imp 261 8
v n9
* 12 263
s 264
+ 265 3
= 266 92
imp 267 8
all 268
imp 269 8
+ 97 264
= 45 271
imp 272 8
all 273
imp 274 8
imp 275 8
imp 270 276
imp 277 8
imp 85 278
imp 200 279
all 280
all 281
imp 282 234
imp 283 8
imp 284 8
imp 65 285
imp 286 8
imp 287 8
all 288
imp 289 8
imp 290 8
all 291
imp 292 8
* 66 12
+ 5 294
* 66 3
+ 1 296
= 295 297
imp 298 8
all 299
imp 300 8
imp 301 8
all 302
imp 303 8
imp 304 8
imp 293 305
imp 306 8
imp 307 8
all 308
imp 309 8
* 5 3
= 311 12
imp 312 8
all 313
imp 314 8
imp 310 315
imp 315 310
imp 317 8
imp 316 318
imp 319 8
all 320
imp 321 8
imp 33 322
imp 323 8
imp 324 8
all 325
imp 326 8
imp 262 327
imp 33 328
all 329
all 330
all 331
v n10
* 12 333
s 334
+ 335 3
= 336 92
imp 337 8
all 338
imp 339 8
+ 97 334
= 45 341
imp 342 8
all 343
imp 344 8
imp 345 8
imp 340 346
imp 347 8
imp 85 348
imp 200 349
all 350
all 351
imp 352 234
imp 353 8
imp 354 8
imp 65 355
imp 356 8
imp 357 8
all 358
imp 359 8
imp 360 8
all 361
imp 362 8
v n8
* 364 12
+ 5 365
* 364 3
+ 1 367
= 366 368
imp 369 8
all 370
imp 371 8
imp 372 8
all 373
imp 374 8
imp 375 8
imp 363 376
imp 377 8
imp 378 8
all 379
imp 380 8
* 14 3
= 382 12
imp 383 8
all 384
imp 385 8
imp 381 386
imp 386 381
imp 388 8
imp 387 389
imp 390 8
all 391
imp 392 8
imp 43 393
imp 394 8
imp 293 376
imp 396 8
imp 397 8
all 398
imp 399 8
imp 400 315
imp 315 400
imp 402 8
imp 401 403
imp 404 8
all 405
imp 406 8
imp 33 407
imp 408 8
= 13 14
imp 410 8
all 411
imp 412 8
= 13 5
imp 414 8
all 415
imp 416 8
imp 417 20
imp 413 418
all 419
* 5 12
= 29 421
imp 422 8
all 423
imp 424 8
* 333 263
* 12 426
s 427
+ 428 3
= 429 92
imp 430 8
all 431
imp 432 8
+ 97 427
= 45 434
imp 435 8
all 436
imp 437 8
imp 438 8
imp 433 439
imp 440 8
imp 85 441
imp 200 442
all 443
all 444
imp 445 234
imp 446 8
imp 447 8
imp 65 448
imp 449 8
imp 450 8
all 451
imp 452 8
imp 453 8
all 454
imp 455 8
imp 456 376
imp 457 8
imp 458 8
all 459
imp 460 8
* 14 5
* 462 3
= 463 12
imp 464 8
all 465
imp 466 8
imp 461 467
imp 467 461
imp 469 8
imp 468 470
imp 471 8
all 472
imp 473 8
imp 425 474
imp 475 8
imp 420 476
imp 409 477
imp 395 478
all 479
all 480
all 481
all 482
all 483
* 12 364
s 485
+ 486 3
= 487 92
imp 488 8
all 489
imp 490 8
+ 97 485
= 45 492
imp 493 8
all 494
imp 495 8
imp 496 8
imp 491 497
imp 498 8
imp 85 499
imp 70 500
all 501
all 502
+ 46 3
= 504 114
imp 505 8
all 506
imp 507 8
+ 119 45
= 5 509
imp 510 8
all 511
imp 512 8
imp 513 8
imp 508 514
imp 515 8
imp 516 8
imp 503 517
imp 518 8
imp 519 8
imp 65 520
imp 521 8
imp 522 8
all 523
imp 524 8
imp 525 8
all 526
imp 527 8
imp 245 305
imp 529 8
imp 530 8
all 531
imp 532 8
* 364 86
= 44 534
imp 535 8
all 536
imp 537 8
imp 538 279
all 539
all 540
* 86 45
s 542
* 543 12
s 544
= 110 545
imp 546 8
all 547
imp 548 8
* 3 545
+ 550 14
= 5 551
imp 552 8
all 553
imp 554 8
imp 555 8
imp 549 556
imp 557 8
imp 558 8
imp 541 559
imp 560 8
imp 561 8
imp 65 562
imp 563 8
imp 564 8
all 565
imp 566 8
imp 567 8
all 568
imp 569 8
imp 570 305
imp 571 8
imp 572 8
all 573
imp 574 8
imp 533 575
imp 575 533
imp 577 8
imp 576 578
imp 579 8
imp 528 580
all 581
all 582
all 583
all 584
all 585
= 4 12
imp 587 8
all 588
imp 589 8
= 3 12
imp 21 591
imp 417 592
all 593
imp 594 8
imp 590 595
imp 596 8
imp 503 128
imp 598 8
imp 599 8
imp 65 600
imp 601 8
imp 602 8
all 603
imp 604 8
imp 605 8
all 606
imp 607 8
+ 12 3
= 609 45
imp 610 8
all 611
imp 612 8
= 14 3
imp 363 614
all 615
imp 616 8
imp 613 617
imp 618 8
imp 619 8
all 620
imp 621 8
imp 315 622
imp 608 623
all 624
all 625
all 626
imp 597 627
all 628
= 4 111
imp 630 8
all 631
imp 632 8
= 13 86
imp 634 8
all 635
imp 636 8
= 3 111
imp 21 638
imp 637 639
all 640
imp 641 8
imp 633 642
imp 643 8
s 364
= 44 645
imp 646 8
all 647
imp 648 8
imp 649 279
all 650
all 651
+ 112 3
s 86
s 654
* 655 12
s 656
= 653 657
imp 658 8
all 659
imp 660 8
* 3 657
+ 662 111
= 5 663
imp 664 8
all 665
imp 666 8
imp 667 8
imp 661 668
imp 669 8
imp 670 8
imp 652 671
imp 672 8
imp 673 8
imp 65 674
imp 675 8
imp 676 8
all 677
imp 678 8
imp 679 8
all 680
imp 681 8
= 44 364
imp 683 8
all 684
imp 685 8
imp 686 279
all 687
all 688
* 654 12
s 690
= 504 691
imp 692 8
all 693
imp 694 8
* 3 691
+ 696 45
= 5 697
imp 698 8
all 699
imp 700 8
imp 701 8
imp 695 702
imp 703 8
imp 704 8
imp 689 705
imp 706 8
imp 707 8
imp 65 708
imp 709 8
imp 710 8
all 711
imp 712 8
imp 713 8
all 714
imp 715 8
= 3 5
imp 717 8
imp 718 417
imp 413 719
imp 716 720
imp 682 721
imp 644 722
all 723
all 724
all 725
all 726
all 727
imp 70 279
all 729
all 730
imp 731 517
imp 732 8
imp 733 8
imp 65 734
imp 735 8
imp 736 8
all 737
imp 738 8
imp 739 8
all 740
imp 741 8
= 14 13
= 248 12
imp 744 8
all 745
imp 746 8
imp 747 8
imp 748 8
imp 743 749
imp 750 8
imp 751 8
imp 742 752
imp 753 8
imp 754 8
all 755
imp 756 8
imp 757 8
all 758
imp 759 8
imp 760 8
all 761
imp 762 8
imp 33 763
all 764
imp 597 765
all 766
imp 767 8
imp 728 768
imp 769 8
imp 770 8
imp 629 771
imp 772 8
imp 773 8
imp 586 774
imp 775 8
imp 776 8
imp 484 777
imp 778 8
imp 779 8
imp 332 780
imp 781 8
= 4 46
imp 783 8
all 784
imp 785 8
= 13 112
imp 787 8
all 788
imp 789 8
= 3 46
imp 21 791
imp 790 792
all 793
imp 794 8
imp 786 795
imp 796 8
= 4 14
imp 798 8
all 799
imp 800 8
= 13 45
imp 802 8
all 803
imp 804 8
= 3 14
imp 21 806
imp 805 807
all 808
imp 809 8
imp 801 810
imp 811 8
= 44 654
imp 813 8
all 814
imp 815 8
imp 816 216
all 817
all 818
s 46
* 820 12
s 821
= 110 822
imp 823 8
all 824
imp 825 8
* 3 822
+ 827 14
= 5 828
imp 829 8
all 830
imp 831 8
imp 832 8
imp 826 833
imp 834 8
imp 835 8
imp 819 836
imp 837 8
imp 838 8
imp 65 839
imp 840 8
imp 841 8
all 842
imp 843 8
imp 844 8
all 845
imp 846 8
* 645 12
+ 5 848
* 645 3
+ 1 850
= 849 851
imp 852 8
all 853
imp 854 8
imp 855 8
all 856
imp 857 8
imp 858 8
imp 245 859
imp 860 8
imp 861 8
all 862
imp 863 8
imp 864 386
imp 386 864
imp 866 8
imp 865 867
imp 868 8
all 869
imp 870 8
imp 43 871
imp 872 8
imp 873 8
all 874
imp 875 8
imp 805 876
imp 847 877
imp 812 878
imp 797 879
all 880
all 881
all 882
all 883
imp 782 884
imp 196 885
imp 170 886"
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
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
* 5 569
s 894
+ 895 1
= 896 258
imp 897 89
all 898
imp 899 89
+ 263 894
= 127 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 900 906
imp 907 89
imp 251 908
imp 236 909
all 910
all 911
= 722 219
imp 913 89
all 914
imp 915 89
+ 224 112
= 17 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 916 922
imp 923 89
imp 924 89
imp 912 925
imp 926 89
imp 927 89
imp 232 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 933 89
all 934
imp 935 89
= 1 51
imp 936 937
all 938
all 939
= 722 859
imp 941 89
all 942
imp 943 89
+ 864 112
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 89
imp 853 953
imp 954 89
imp 955 89
imp 232 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 169 576
imp 965 89
all 966
imp 967 89
* 5 747
s 969
+ 970 1
= 971 258
imp 972 89
all 973
imp 974 89
+ 263 969
= 127 976
imp 977 89
all 978
imp 979 89
imp 980 89
imp 975 981
imp 982 89
imp 251 983
imp 968 984
all 985
all 986
* 620 5
s 988
= 722 989
imp 990 89
all 991
imp 992 89
* 1 989
+ 994 112
= 17 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 993 1000
imp 1001 89
imp 1002 89
imp 987 1003
imp 1004 89
imp 1005 89
imp 232 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
* 1 112
= 5 1015
imp 1016 89
imp 1014 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 964 1022
all 1023
all 1024
all 1025
= 619 989
imp 1027 89
all 1028
imp 1029 89
+ 994 127
= 17 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1030 1036
imp 1037 89
imp 1038 89
imp 987 1039
imp 1040 89
imp 1041 89
imp 232 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 1014 104
imp 1050 1051
all 1052
all 1053
all 1054
all 1055
= 217 168
imp 1057 89
all 1058
imp 1059 89
= 59 356
imp 1061 89
all 1062
imp 1063 89
imp 937 89
= 1 168
imp 1065 1066
imp 1064 1067
all 1068
imp 1069 89
imp 1060 1070
imp 1071 89
= 169 618
imp 1073 89
all 1074
imp 1075 89
imp 968 909
all 1077
all 1078
imp 1079 1003
imp 1080 89
imp 1081 89
imp 232 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
+ 17 988
* 620 1
+ 51 1092
= 1091 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
imp 1101 89
imp 1090 1102
imp 1103 89
imp 1104 89
imp 1076 1105
imp 1106 89
imp 1107 89
imp 298 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 436 1116
imp 302 1117
imp 1072 1118
all 1119
all 1120
= 7 168
imp 1122 89
all 1123
imp 1124 89
+ 17 625
+ 51 628
= 1126 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
imp 1090 1135
imp 1136 89
imp 1137 89
all 1138
imp 1139 89
imp 1125 1140
imp 302 1141
imp 1072 1142
all 1143
all 1144
* 252 5
+ 17 1146
* 252 1
+ 51 1148
= 1147 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
imp 845 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
* 5 780
s 1163
+ 1164 1
= 1165 258
imp 1166 89
all 1167
imp 1168 89
+ 263 1163
= 127 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
imp 1169 1175
imp 1176 89
imp 251 1177
imp 740 1178
all 1179
all 1180
imp 1181 834
imp 1182 89
imp 1183 89
imp 232 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
* 576 5
+ 17 1193
* 576 1
+ 51 1195
= 1194 1196
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 1192 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
= 70 5
imp 1210 89
all 1211
imp 1212 89
imp 1209 1213
imp 1213 1209
imp 1215 89
imp 1214 1216
imp 1217 89
all 1218
imp 1219 89
imp 302 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1162 1225
imp 302 1226
all 1227
all 1228
all 1229
v n10
* 5 1231
s 1232
+ 1233 1
= 1234 258
imp 1235 89
all 1236
imp 1237 89
+ 263 1232
= 127 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 251 1246
imp 740 1247
all 1248
all 1249
imp 1250 834
imp 1251 89
imp 1252 89
imp 232 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
* 747 5
+ 17 1262
* 747 1
+ 51 1264
= 1263 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1261 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
= 311 5
imp 1279 89
all 1280
imp 1281 89
imp 1278 1282
imp 1282 1278
imp 1284 89
imp 1283 1285
imp 1286 89
all 1287
imp 1288 89
imp 298 1289
imp 1290 89
imp 1192 1273
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
imp 1296 1213
imp 1213 1296
imp 1298 89
imp 1297 1299
imp 1300 89
all 1301
imp 1302 89
imp 302 1303
imp 1304 89
imp 341 937
imp 473 1306
all 1307
* 1231 780
* 5 1309
s 1310
+ 1311 1
= 1312 258
imp 1313 89
all 1314
imp 1315 89
+ 263 1310
= 127 1317
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
imp 1316 1322
imp 1323 89
imp 251 1324
imp 740 1325
all 1326
all 1327
imp 1328 834
imp 1329 89
imp 1330 89
imp 232 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
imp 1339 1273
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
* 406 1
= 1345 5
imp 1346 89
all 1347
imp 1348 89
imp 1344 1349
imp 1349 1344
imp 1351 89
imp 1350 1352
imp 1353 89
all 1354
imp 1355 89
imp 306 1356
imp 1357 89
imp 1308 1358
imp 1305 1359
imp 1291 1360
all 1361
all 1362
all 1363
all 1364
all 1365
imp 845 1204
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
* 747 569
= 169 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 1178
all 1377
all 1378
* 569 127
s 1380
* 1381 5
s 1382
= 722 1383
imp 1384 89
all 1385
imp 1386 89
* 1 1383
+ 1388 112
= 17 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1387 1394
imp 1395 89
imp 1396 89
imp 1379 1397
imp 1398 89
imp 1399 89
imp 232 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 1408 1204
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1371 1413
imp 1413 1371
imp 1415 89
imp 1414 1416
imp 1417 89
imp 1050 1418
all 1419
all 1420
all 1421
all 1422
all 1423
= 217 5
imp 1425 89
all 1426
imp 1427 89
= 1 5
imp 1065 1429
imp 341 1430
all 1431
imp 1432 89
imp 1428 1433
imp 1434 89
= 112 1
imp 1261 1436
all 1437
imp 1438 89
imp 421 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1213 1444
imp 1014 1445
all 1446
all 1447
all 1448
imp 1435 1449
all 1450
= 217 252
imp 1452 89
all 1453
imp 1454 89
= 59 569
imp 1456 89
all 1457
imp 1458 89
= 1 252
imp 1065 1460
imp 1459 1461
all 1462
imp 1463 89
imp 1455 1464
imp 1465 89
s 747
= 169 1467
imp 1468 89
all 1469
imp 1470 89
imp 1471 1178
all 1472
all 1473
+ 620 1
s 846
* 1476 5
s 1477
= 1475 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 252
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
imp 1491 89
imp 1474 1492
imp 1493 89
imp 1494 89
imp 232 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 169 747
imp 1504 89
all 1505
imp 1506 89
imp 1507 1178
all 1508
all 1509
* 846 5
s 1511
= 619 1512
imp 1513 89
all 1514
imp 1515 89
* 1 1512
+ 1517 127
= 17 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1516 1523
imp 1524 89
imp 1525 89
imp 1510 1526
imp 1527 89
imp 1528 89
imp 232 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
= 1 17
imp 1538 89
imp 1539 341
imp 473 1540
imp 1537 1541
imp 1503 1542
imp 1466 1543
all 1544
all 1545
all 1546
all 1547
all 1548
imp 968 1178
all 1550
all 1551
imp 1552 1039
imp 1553 89
imp 1554 89
imp 232 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
= 112 59
= 1148 5
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 1569 89
imp 1564 1570
imp 1571 89
imp 1572 89
imp 1563 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 302 1584
all 1585
imp 1435 1586
all 1587
imp 1588 89
imp 1549 1589
imp 1590 89
imp 1591 89
imp 1451 1592
imp 1593 89
imp 1594 89
imp 1424 1595
imp 1596 89
imp 1597 89
imp 1366 1598
imp 1599 89
imp 1600 89
imp 1230 1601
imp 1602 89
imp 1603 1119
imp 1145 1604
imp 1121 1605
all 1606
all 1607
imp 845 302
all 1609
all 1610
imp 302 1611
all 1612
= 619 112
imp 1614 89
all 1615
imp 1616 89
s 146
+ 1618 1
= 1619 148
imp 1620 89
all 1621
imp 1622 89
imp 108 1623
imp 298 1624
imp 1617 1625
all 1626
all 1627
all 1628
all 1629
imp 1603 1419
imp 1145 1631
imp 1121 1632
all 1633
all 1634
all 1635
all 1636
all 1637
imp 1603 1143
imp 1145 1639
imp 1121 1640
all 1641
all 1642
imp 1603 1227
imp 1145 1644
imp 1121 1645
all 1646
all 1647
all 1648
imp 1603 1544
imp 1145 1650
imp 1121 1651
all 1652
all 1653
all 1654
all 1655
all 1656
= 217 618
imp 1658 89
all 1659
imp 1660 89
= 59 620
imp 1662 89
all 1663
imp 1664 89
= 1 618
imp 1065 1666
imp 1665 1667
all 1668
imp 1669 89
imp 1661 1670
imp 1671 89
= 217 112
imp 1673 89
all 1674
imp 1675 89
= 1 112
imp 1065 1677
imp 554 1678
all 1679
imp 1680 89
imp 1676 1681
imp 1682 89
* 1467 5
+ 17 1684
* 1467 1
+ 51 1686
= 1685 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
imp 845 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1700 1282
imp 1282 1700
imp 1702 89
imp 1701 1703
imp 1704 89
all 1705
imp 1706 89
imp 298 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 554 1712
imp 964 1713
imp 1683 1714
imp 1672 1715
imp 1603 1716
imp 1145 1717
imp 1121 1718
all 1719
all 1720
all 1721
all 1722
= 217 620
imp 1724 89
all 1725
imp 1726 89
= 59 846
imp 1728 89
all 1729
imp 1730 89
= 1 620
imp 1065 1732
imp 1731 1733
all 1734
imp 1735 89
imp 1727 1736
imp 1737 89
= 217 127
imp 1739 89
all 1740
imp 1741 89
= 1 127
imp 1065 1743
imp 425 1744
all 1745
imp 1746 89
imp 1742 1747
imp 1748 89
s 576
= 169 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 984
all 1755
all 1756
s 620
* 1758 5
s 1759
= 722 1760
imp 1761 89
all 1762
imp 1763 89
* 1 1760
+ 1765 112
= 17 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 1764 1771
imp 1772 89
imp 1773 89
imp 1757 1774
imp 1775 89
imp 1776 89
imp 232 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
s 780
* 1786 5
+ 17 1787
* 1786 1
+ 51 1789
= 1788 1790
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 845 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 1282
imp 1282 1803
imp 1805 89
imp 1804 1806
imp 1807 89
all 1808
imp 1809 89
imp 298 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 425 1815
imp 1785 1816
imp 1749 1817
imp 1738 1818
imp 1603 1819
imp 1145 1820
imp 1121 1821
= 217 846
imp 1823 89
all 1824
imp 1825 89
= 59 1750
imp 1827 89
all 1828
imp 1829 89
= 1 846
imp 1065 1831
imp 1830 1832
all 1833
imp 1834 89
imp 1826 1835
imp 1836 89
imp 850 1178
all 1838
all 1839
imp 1840 953
imp 1841 89
imp 1842 89
imp 232 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
s 1231
* 1852 5
+ 17 1853
* 1852 1
+ 51 1855
= 1854 1856
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
imp 845 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 1282
imp 1282 1869
imp 1871 89
imp 1870 1872
imp 1873 89
all 1874
imp 1875 89
imp 298 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1459 1881
imp 1851 1882
imp 1466 1883
imp 1837 1884
imp 1603 1885
imp 1145 1886
imp 1121 1887
all 1888
= 217 1750
imp 1890 89
all 1891
imp 1892 89
= 59 1467
imp 1894 89
all 1895
imp 1896 89
= 1 1750
imp 1065 1898
imp 1897 1899
all 1900
imp 1901 89
imp 1893 1902
imp 1903 89
= 59 576
imp 1905 89
all 1906
imp 1907 89
v n11
s 1909
* 1910 5
+ 17 1911
* 1910 1
+ 51 1913
= 1912 1914
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 845 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 1282
imp 1282 1927
imp 1929 89
imp 1928 1930
imp 1931 89
all 1932
imp 1933 89
imp 298 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1908 1939
imp 964 1940
imp 1683 1941
imp 1904 1942
imp 1603 1943
imp 1145 1944
imp 1121 1945
all 1946
all 1947
hyp
spec 1722 112 1949
spec 1948 17 1950
spec 1889 5 1951
spec 1822 1 1952
mp 1121 1953 1949
mp 1145 1954 1949
mp 1603 1955 1949
gen 1956
gen 1957
gen 1958
gen 1959
intro 1960
intro 1961
intro 1962
intro 1963
* 127 1
= 1965 5
imp 1966 89
all 1967
imp 1968 89
imp 1803 1969
imp 1969 1803
imp 1971 89
imp 1970 1972
imp 1973 89
all 1974
imp 1975 89
imp 550 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
= 722 1512
imp 1982 89
all 1983
imp 1984 89
+ 1517 112
= 17 1986
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
imp 1985 1991
imp 1992 89
imp 1993 89
imp 1510 1994
imp 1995 89
imp 1996 89
imp 232 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 1261 89
all 2008
imp 2009 89
spec 892 112 1949
spec 2010 17 2011
imp 1869 1568
imp 1568 1869
imp 2014 89
imp 2013 2015
imp 2016 89
all 2017
imp 2018 89
imp 417 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
* 1 127
= 17 2025
* 5 17
= 2027 252
* 576 747
= 169 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 909
all 2034
all 2035
* 252 569
s 2037
* 2038 5
s 2039
= 722 2040
imp 2041 89
all 2042
imp 2043 89
* 1 2040
+ 2045 112
= 17 2046
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
imp 2044 2051
imp 2052 89
imp 2053 89
imp 2036 2054
imp 2055 89
imp 2056 89
imp 232 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 1798 89
imp 2065 2066
imp 2067 89
imp 2068 89
imp 1471 2069
imp 2070 89
imp 2071 89
imp 298 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
s 2027
+ 2080 1
= 2081 569
imp 2082 89
all 2083
imp 2084 89
= 289 2027
imp 2086 89
all 2087
imp 2088 89
= 7 576
imp 2090 89
all 2091
imp 2092 89
= 169 1786
imp 2094 89
all 2095
imp 2096 89
imp 1864 89
imp 1090 2098
imp 2099 89
imp 2100 89
imp 2097 2101
imp 2102 89
imp 2103 89
imp 298 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2093 2112
imp 302 2113
imp 1904 2114
imp 1603 2115
imp 1145 2116
imp 1121 2117
spec 1607 252 1949
spec 2118 64 2119
mp 1121 2120 1949
mp 1145 2121 1949
mp 1603 2122 1949
mp 1837 2123 1949
spec 309 1 1949
spec 308 5 2125
= 169 780
imp 2127 89
all 2128
imp 2129 89
imp 2130 1247
all 2131
all 2132
* 1750 5
s 2134
= 722 2135
imp 2136 89
all 2137
imp 2138 89
* 1 2135
+ 2140 112
= 17 2141
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
imp 2139 2146
imp 2147 89
imp 2148 89
imp 2133 2149
imp 2150 89
imp 2151 89
imp 232 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2160 302
* 5 1909
s 2162
+ 2163 1
= 2164 258
imp 2165 89
all 2166
imp 2167 89
+ 263 2162
= 127 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 2168 2174
imp 2175 89
imp 251 2176
imp 740 2177
all 2178
all 2179
imp 2180 834
imp 2181 89
imp 2182 89
imp 232 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2191 302
all 2192
= 289 252
imp 2194 89
all 2195
imp 2196 89
spec 1612 127 1949
= 289 216
imp 2199 89
all 2200
imp 2201 89
imp 1428 302
imp 2202 2203
imp 108 302
imp 298 2205
all 2206
spec 125 51 1949
spec 2207 216 2208
spec 2204 127 2209
spec 102 51 1949
mp 2202 2210 2211
mp 1455 1949 1949
intro 2213
intro 2214
mp 1465 1949 2215
intro 2216
dne 2217
mp 1455 2212 2218
mp 2197 2198 2219
spec 2193 112 2220
spec 2161 1 2221
mp 2005 2222 1949
mp 302 2126 2223
= 0 5
imp 2225 89
= 2 17
imp 2227 89
all 2228
imp 2229 89
= 0 1
imp 2231 89
imp 2232 302
imp 97 2233
spec 210 0 1949
spec 2234 5 2235
spec 97 5 1949
mp 2230 2236 2237
= 5 0
= 252 0
= 0 252
= 289 569
imp 2242 89
all 2243
imp 2244 89
imp 302 2232
spec 189 0 1949
spec 2246 252 2247
= 217 6
imp 2249 89
all 2250
imp 2251 89
imp 2252 302
spec 325 51 1949
spec 2253 252 2254
mp 1826 1949 1949
intro 2256
intro 2257
mp 1836 1949 2258
intro 2259
dne 2260
mp 1826 2255 2261
mp 2245 2248 2262
= 1 569
refl 252
law 2265
subst 2264 252 0 1949 2266
mp 2241 2263 2267
intro 2268
= 569 1
= 311 0
refl 5
law 2272
subst 1538 5 0 1949 2273
mul0 17
law 2275
subst 2271 0 5 2274 2276
= 1 406
refl 69
law 2279
subst 2278 69 252 1949 2280
subst 2270 69 0 2277 2281
mp 2240 2269 2282
intro 2283
refl 0
law 2285
subst 191 0 5 1949 2286
mp 2239 2284 2287
intro 2288
mp 2226 2238 2289
mp 298 2224 2290
mp 2089 2124 2291
* 17 112
s 2293
+ 2294 1
= 2295 5
imp 2296 89
all 2297
imp 2298 89
* 1965 5
* 1146 17
* 1 17
= 2301 2302
= 1146 1
refl 17
law 2305
subst 1677 17 2025 1949 2306
* 1 252
= 1148 2308
spec 66 127 1949
spec 2309 1 2310
subst 2304 2025 17 2307 2311
refl 2300
law 2313
subst 2303 1965 17 2312 2314
* 127 64
* 252 2027
= 2317 1
* 5 127
* 1 2319
= 1 2301
= 2301 1
* 2025 5
* 253 17
= 2324 1
* 127 5
* 1 2326
* 252 17
* 5 2328
= 2329 59
spec 2309 5 2310
refl 2327
law 2332
subst 2330 2326 2319 2331 2333
* 253 1
* 5 1148
= 2335 2336
spec 86 1 1949
spec 85 127 2338
spec 2337 5 2339
subst 2325 2327 2320 2334 2340
subst 2303 1965 2025 2311 2314
subst 2322 2323 2320 2341 2342
subst 2321 2300 2320 2343 2314
* 1146 1
* 252 59
= 2345 2346
* 569 5
* 2348 1
* 569 59
= 2349 2350
all 2351
spec 86 127 1949
spec 2352 1 2353
spec 2347 5 2354
subst 2321 2300 2316 2355 2314
subst 2318 2300 2323 2342 2356
subst 2318 2323 2327 2340 2357
subst 2318 2327 2320 2334 2358
subst 2318 2320 2300 2344 2359
* 569 2293
= 7 2361
imp 2362 89
all 2363
imp 2364 89
* 51 64
spec 56 64 1949
+ 2027 1
= 2368 2027
imp 2369 89
all 2370
imp 2371 89
= 217 569
imp 2373 89
all 2374
imp 2375 89
= 289 2293
imp 2377 89
all 2378
imp 2379 89
+ 2293 1
= 2381 5
imp 2382 89
all 2383
imp 2384 89
* 51 2293
s 2386
+ 2387 1
= 2388 2348
imp 2389 89
all 2390
imp 2391 89
imp 2385 2392
imp 2380 2393
imp 2376 2394
= 217 576
imp 2396 89
all 2397
imp 2398 89
* 51 17
s 2400
+ 2401 1
= 2402 1193
imp 2403 89
all 2404
imp 2405 89
imp 108 2406
imp 298 2407
imp 2399 2408
all 2409
= 2402 148
imp 2411 89
all 2412
imp 2413 89
imp 108 2414
imp 298 2415
imp 1676 2416
all 2417
all 2418
spec 1629 51 1949
spec 2419 127 2420
spec 2410 64 2421
spec 2395 64 2422
mp 1455 2423 2218
mp 2089 2424 2291
spec 92 64 1949
mp 2372 2425 2426
subst 2365 2366 64 2367 2427
subst 2299 2316 2300 2360 2428
subst 2299 2300 69 2315 2429
subst 2299 69 252 1949 2430
mp 2085 2292 2431
* 569 1
= 2433 5
imp 2434 89
all 2435
imp 2436 89
imp 1927 2437
imp 2437 1927
imp 2439 89
imp 2438 2440
imp 2441 89
all 2442
imp 2443 89
imp 2197 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
v n12
s 2450
* 2451 5
+ 17 2452
* 2451 1
+ 51 2454
= 2453 2455
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
imp 845 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
= 1195 5
imp 2469 89
all 2470
imp 2471 89
imp 2468 2472
imp 2472 2468
imp 2474 89
imp 2473 2475
imp 2476 89
all 2477
imp 2478 89
imp 2245 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2130 830
all 2485
all 2486
imp 2487 2149
imp 2488 89
imp 2489 89
imp 232 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 740 984
all 2501
all 2502
imp 2503 834
imp 2504 89
imp 2505 89
imp 232 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
spec 892 5 1949
spec 2517 112 2518
= 289 576
imp 2520 89
all 2521
imp 2522 89
v n13
s 2524
* 2525 5
+ 17 2526
* 2525 1
+ 51 2528
= 2527 2529
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 845 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
= 1264 5
imp 2543 89
all 2544
imp 2545 89
imp 2542 2546
imp 2546 2542
imp 2548 89
imp 2547 2549
imp 2550 89
all 2551
imp 2552 89
imp 2523 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
= 169 1909
imp 2559 89
all 2560
imp 2561 89
imp 2562 909
all 2563
all 2564
s 1787
= 722 2566
imp 2567 89
all 2568
imp 2569 89
* 1 2566
+ 2571 112
= 17 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 2570 2577
imp 2578 89
imp 2579 89
imp 2565 2580
imp 2581 89
imp 2582 89
imp 232 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 1922
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2130 909
all 2597
all 2598
imp 2599 2149
imp 2600 89
imp 2601 89
imp 232 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 1922
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2514 2537
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 1213
imp 1213 2621
imp 2623 89
imp 2622 2624
imp 2625 89
all 2626
imp 2627 89
imp 302 2628
imp 2629 89
imp 2630 89
all 2631
v n14
s 2633
* 2634 5
+ 17 2635
* 2634 1
+ 51 2637
= 2636 2638
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 1192 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 2651 1213
imp 1213 2651
imp 2653 89
imp 2652 2654
imp 2655 89
all 2656
imp 2657 89
imp 302 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2468 2663
imp 302 2664
imp 1603 2665
imp 1145 2666
imp 1121 2667
v n15
s 2669
* 2670 5
+ 17 2671
* 2670 1
+ 51 2673
= 2672 2674
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 1192 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 1213
imp 1213 2687
imp 2689 89
imp 2688 2690
imp 2691 89
all 2692
imp 2693 89
imp 302 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2542 2699
imp 302 2700
imp 1603 2701
imp 1145 2702
imp 1121 2703
all 2704
spec 1648 1467 1949
spec 2705 1 2706
spec 2668 252 2707
mp 1121 2708 1949
mp 1145 2709 1949
mp 1603 2710 1949
= 169 1910
imp 2712 89
all 2713
imp 2714 89
* 5 2450
s 2716
+ 2717 1
= 2718 258
imp 2719 89
all 2720
imp 2721 89
+ 263 2716
= 127 2723
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
imp 2722 2728
imp 2729 89
imp 251 2730
imp 2715 2731
all 2732
all 2733
+ 1467 1
s 1786
* 2736 5
s 2737
= 2735 2738
imp 2739 89
all 2740
imp 2741 89
* 1 2738
+ 2743 747
= 17 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 2742 2749
imp 2750 89
imp 2751 89
imp 2734 2752
imp 2753 89
imp 2754 89
imp 232 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
= 169 2451
imp 2764 89
all 2765
imp 2766 89
* 5 2524
s 2768
+ 2769 1
= 2770 258
imp 2771 89
all 2772
imp 2773 89
+ 263 2768
= 127 2775
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
imp 2774 2780
imp 2781 89
imp 251 2782
imp 2767 2783
all 2784
all 2785
s 1852
* 2787 5
s 2788
= 722 2789
imp 2790 89
all 2791
imp 2792 89
* 1 2789
+ 2794 112
= 17 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2793 2800
imp 2801 89
imp 2802 89
imp 2786 2803
imp 2804 89
imp 2805 89
imp 232 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 302
* 5 2633
s 2816
+ 2817 1
= 2818 258
imp 2819 89
all 2820
imp 2821 89
+ 263 2816
= 127 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2822 2828
imp 2829 89
imp 251 2830
imp 740 2831
all 2832
all 2833
imp 2834 834
imp 2835 89
imp 2836 89
imp 232 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2845 302
all 2846
= 289 747
imp 2848 89
all 2849
imp 2850 89
spec 1612 576 1949
= 217 747
imp 2853 89
all 2854
imp 2855 89
spec 2204 576 2209
mp 2202 2857 2211
= 59 780
imp 2859 89
all 2860
imp 2861 89
= 1 747
imp 1065 2863
imp 2862 2864
all 2865
imp 2866 89
imp 2856 2867
mp 2856 1949 1949
intro 2869
intro 2870
mp 2868 1949 2871
intro 2872
dne 2873
mp 2856 2858 2874
mp 2851 2852 2875
spec 2847 846 2876
spec 2815 252 2877
mp 2763 2878 1949
mp 2245 2711 2879
mp 2596 2880 1949
imp 845 2646
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
* 780 1
= 2887 5
imp 2888 89
all 2889
imp 2890 89
imp 2886 2891
imp 2891 2886
imp 2893 89
imp 2892 2894
imp 2895 89
all 2896
imp 2897 89
imp 2851 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2621 2546
imp 2546 2621
imp 2905 89
imp 2904 2906
imp 2907 89
all 2908
imp 2909 89
imp 2523 2910
imp 2911 89
spec 2901 5 1949
subst 2660 1 569 1949 1949
mp 2912 2913 2914
intro 2915
intro 2916
imp 2264 89
= 169 1231
imp 2919 89
all 2920
imp 2921 89
imp 2922 830
all 2923
all 2924
s 1684
= 722 2926
imp 2927 89
all 2928
imp 2929 89
* 1 2926
+ 2931 112
= 17 2932
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 2930 2937
imp 2938 89
imp 2939 89
imp 2925 2940
imp 2941 89
imp 2942 89
imp 232 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 2463
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 425
imp 425 2956
imp 2958 89
imp 2957 2959
mp 2627 1949 1949
intro 2961
intro 2962
mp 2629 1949 2963
intro 2964
dne 2965
spec 2626 127 2966
mp 2958 1949 1949
intro 2968
intro 2969
mp 2960 2967 2970
intro 2971
dne 2972
= 169 2450
imp 2974 89
all 2975
imp 2976 89
imp 2977 2783
all 2978
all 2979
+ 1750 1
s 1853
= 2981 2982
imp 2983 89
all 2984
imp 2985 89
* 1 2982
+ 2987 576
= 17 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
imp 2986 2993
imp 2994 89
imp 2995 89
imp 2980 2996
imp 2997 89
imp 2998 89
imp 232 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
+ 1786 1
= 3008 2789
imp 3009 89
all 3010
imp 3011 89
+ 2794 780
= 17 3013
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 3012 3018
imp 3019 89
imp 3020 89
imp 2786 3021
imp 3022 89
imp 3023 89
imp 232 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
= 217 780
imp 3033 89
all 3034
imp 3035 89
= 59 1231
imp 3037 89
all 3038
imp 3039 89
= 1 780
imp 1065 3041
imp 3040 3042
all 3043
imp 3044 89
imp 3036 3045
imp 3046 89
= 217 1231
imp 3048 89
all 3049
imp 3050 89
= 59 1909
imp 3052 89
all 3053
imp 3054 89
= 1 1231
imp 1065 3056
imp 3055 3057
all 3058
imp 3059 89
imp 3051 3060
imp 3061 89
= 169 2525
imp 3063 89
all 3064
imp 3065 89
imp 3066 2831
all 3067
all 3068
+ 1852 1
s 1910
* 3071 5
s 3072
= 3070 3073
imp 3074 89
all 3075
imp 3076 89
* 1 3073
+ 3078 1231
= 17 3079
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
imp 3077 3084
imp 3085 89
imp 3086 89
imp 3069 3087
imp 3088 89
imp 3089 89
imp 232 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
= 169 2524
imp 3099 89
all 3100
imp 3101 89
imp 3102 2831
all 3103
all 3104
s 1911
= 2735 3106
imp 3107 89
all 3108
imp 3109 89
* 1 3106
+ 3111 747
= 17 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3110 3117
imp 3118 89
imp 3119 89
imp 3105 3120
imp 3121 89
imp 3122 89
imp 232 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
= 59 747
imp 3132 89
all 3133
imp 3134 89
= 1 576
imp 3136 89
imp 3137 1459
imp 3135 3138
imp 3131 3139
imp 3098 3140
imp 3062 3141
imp 1603 3142
imp 1145 3143
imp 1121 3144
= 217 1909
imp 3146 89
all 3147
imp 3148 89
= 59 2450
imp 3150 89
all 3151
imp 3152 89
= 1 1909
imp 1065 3154
imp 3153 3155
all 3156
imp 3157 89
imp 3149 3158
imp 3159 89
= 169 2634
imp 3161 89
all 3162
imp 3163 89
* 5 2669
s 3165
+ 3166 1
= 3167 258
imp 3168 89
all 3169
imp 3170 89
+ 263 3165
= 127 3172
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 3171 3177
imp 3178 89
imp 251 3179
imp 3164 3180
all 3181
all 3182
+ 1910 1
s 2451
* 3185 5
s 3186
= 3184 3187
imp 3188 89
all 3189
imp 3190 89
* 1 3187
+ 3192 1909
= 17 3193
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
imp 3191 3198
imp 3199 89
imp 3200 89
imp 3183 3201
imp 3202 89
imp 3203 89
imp 232 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
= 169 2633
imp 3213 89
all 3214
imp 3215 89
imp 3216 3180
all 3217
all 3218
s 2452
= 619 3220
imp 3221 89
all 3222
imp 3223 89
* 1 3220
+ 3225 127
= 17 3226
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 3224 3231
imp 3232 89
imp 3233 89
imp 3219 3234
imp 3235 89
imp 3236 89
imp 232 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 2863 89
imp 3246 341
imp 2862 3247
imp 3245 3248
imp 3212 3249
imp 3160 3250
imp 1603 3251
imp 1145 3252
imp 1121 3253
all 3254
= 217 2450
imp 3256 89
all 3257
imp 3258 89
= 59 2524
imp 3260 89
all 3261
imp 3262 89
= 1 2450
imp 1065 3264
imp 3263 3265
all 3266
imp 3267 89
imp 3259 3268
imp 3269 89
= 169 2670
imp 3271 89
all 3272
imp 3273 89
v n16
* 5 3275
s 3276
+ 3277 1
= 3278 258
imp 3279 89
all 3280
imp 3281 89
+ 263 3276
= 127 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
imp 3282 3288
imp 3289 89
imp 251 3290
imp 3274 3291
all 3292
all 3293
s 2525
* 3295 5
s 3296
= 1475 3297
imp 3298 89
all 3299
imp 3300 89
* 1 3297
+ 3302 252
= 17 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 3301 3308
imp 3309 89
imp 3310 89
imp 3294 3311
imp 3312 89
imp 3313 89
imp 232 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
= 169 2669
imp 3323 89
all 3324
imp 3325 89
imp 3326 3291
all 3327
all 3328
s 2526
= 619 3330
imp 3331 89
all 3332
imp 3333 89
* 1 3330
+ 3335 127
= 17 3336
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
imp 3334 3341
imp 3342 89
imp 3343 89
imp 3329 3344
imp 3345 89
imp 3346 89
imp 232 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3355 1541
imp 3322 3356
imp 3270 3357
imp 1603 3358
imp 1145 3359
imp 1121 3360
all 3361
all 3362
= 217 2524
imp 3364 89
all 3365
imp 3366 89
= 59 2633
imp 3368 89
all 3369
imp 3370 89
= 1 2524
imp 1065 3372
imp 3371 3373
all 3374
imp 3375 89
imp 3367 3376
imp 3377 89
v n17
* 5 3379
s 3380
+ 3381 1
= 3382 258
imp 3383 89
all 3384
imp 3385 89
+ 263 3380
= 127 3387
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 3386 3392
imp 3393 89
imp 251 3394
imp 1471 3395
all 3396
all 3397
imp 3398 1492
imp 3399 89
imp 3400 89
imp 232 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 1507 3395
all 3410
all 3411
imp 3412 1526
imp 3413 89
imp 3414 89
imp 232 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 1541
imp 3409 3424
imp 3378 3425
imp 1603 3426
imp 1145 3427
imp 1121 3428
all 3429
all 3430
all 3431
spec 1656 747 1949
spec 3432 576 3433
spec 3363 569 3434
spec 3255 127 3435
spec 3145 1 3436
mp 1121 3437 1949
mp 1145 3438 1949
mp 1603 3439 1949
mp 3047 3440 1949
mp 3032 3441 1949
mp 3007 3442 1949
imp 2977 830
all 3444
all 3445
= 722 2982
imp 3447 89
all 3448
imp 3449 89
+ 2987 112
= 17 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 3450 3456
imp 3457 89
imp 3458 89
imp 3446 3459
imp 3460 89
imp 3461 89
imp 232 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3470 2463
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 1908
imp 1908 3475
imp 3477 89
imp 3476 3478
spec 2626 569 2966
mp 3476 1949 1949
intro 3481
intro 3482
mp 3479 3480 3483
intro 3484
dne 3485
mp 3475 3486 1949
mp 1908 3443 3487
mp 2918 3488 1949
mp 425 2973 3489
mp 2956 1949 3490
intro 3491
dne 3492
mp 2264 1949 3493
intro 3494
mp 2264 1949 1949
intro 3496
mp 2918 3495 3497
intro 3498
dne 3499
mp 2264 2917 3500
mp 2903 1949 3501
intro 3502
gen 3503
mp 2632 2881 3504
intro 3505
dne 3506
intro 3507
+ 112 1853
= 3509 1856
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
* 780 1231
= 169 3517
imp 3518 89
all 3519
imp 3520 89
imp 3521 984
all 3522
all 3523
s 2029
* 3525 5
s 3526
= 722 3527
imp 3528 89
all 3529
imp 3530 89
* 1 3527
+ 3532 112
= 17 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
imp 3531 3538
imp 3539 89
imp 3540 89
imp 3524 3541
imp 3542 89
imp 3543 89
imp 232 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3552 1922
imp 3553 89
imp 3554 89
all 3555
imp 1192 2463
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
* 127 112
* 112 127
spec 2309 112 2310
= 169 1309
imp 3565 89
all 3566
imp 3567 89
imp 3568 984
all 3569
all 3570
* 747 576
s 3572
* 3573 5
s 3574
= 722 3575
imp 3576 89
all 3577
imp 3578 89
* 1 3575
+ 3580 112
= 17 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 3579 3586
imp 3587 89
imp 3588 89
imp 3571 3589
imp 3590 89
imp 3591 89
imp 232 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3600 1922
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 2615 3605
imp 3605 2615
imp 3607 89
imp 3606 3608
imp 2922 984
all 3610
all 3611
= 619 2926
imp 3613 89
all 3614
imp 3615 89
+ 2931 127
= 17 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 3616 3622
imp 3623 89
imp 3624 89
imp 3612 3625
imp 3626 89
imp 3627 89
imp 232 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
* 1909 569
= 169 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 1178
all 3642
all 3643
* 780 127
s 3645
* 3646 5
s 3647
= 722 3648
imp 3649 89
all 3650
imp 3651 89
* 1 3648
+ 3653 112
= 17 3654
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 3652 3659
imp 3660 89
imp 3661 89
imp 3644 3662
imp 3663 89
imp 3664 89
imp 232 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 2463
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 2468 3678
imp 3678 2468
imp 3680 89
imp 3679 3681
imp 3682 89
imp 3636 3683
imp 1603 3684
imp 1145 3685
imp 1121 3686
imp 2562 1178
all 3688
all 3689
= 619 2566
imp 3691 89
all 3692
imp 3693 89
+ 2571 127
= 17 3695
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
imp 3694 3700
imp 3701 89
imp 3702 89
imp 3690 3703
imp 3704 89
imp 3705 89
imp 232 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
* 2450 569
= 169 3715
imp 3716 89
all 3717
imp 3718 89
imp 3719 1247
all 3720
all 3721
* 1231 127
s 3723
* 3724 5
s 3725
= 722 3726
imp 3727 89
all 3728
imp 3729 89
* 1 3726
+ 3731 112
= 17 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3730 3737
imp 3738 89
imp 3739 89
imp 3722 3740
imp 3741 89
imp 3742 89
imp 232 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 2537
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 2542 3756
imp 3756 2542
imp 3758 89
imp 3757 3759
imp 3760 89
imp 3714 3761
imp 1603 3762
imp 1145 3763
imp 1121 3764
all 3765
imp 968 1247
all 3767
all 3768
imp 3769 1039
imp 3770 89
imp 3771 89
imp 232 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 1376 2177
all 3781
all 3782
imp 3783 1397
imp 3784 89
imp 3785 89
imp 232 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 2646
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 2886 3799
imp 3799 2886
imp 3801 89
imp 3800 3802
imp 3803 89
imp 3780 3804
imp 1603 3805
imp 1145 3806
imp 1121 3807
all 3808
all 3809
imp 845 2682
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 1408 2682
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3815 3820
imp 3820 3815
imp 3822 89
imp 3821 3823
imp 3824 89
imp 1050 3825
imp 1603 3826
imp 1145 3827
imp 1121 3828
all 3829
all 3830
all 3831
spec 1637 1467 1949
spec 3832 17 3833
spec 3810 127 3834
spec 3766 1 3835
spec 3687 112 3836
mp 1121 3837 1949
mp 1145 3838 1949
mp 1603 3839 1949
mp 2498 3840 1949
mp 3606 1949 1949
intro 3842
intro 3843
mp 3609 3841 3844
intro 3845
dne 3846
mp 2615 3847 1949
subst 3561 3562 3563 3564 3848
+ 127 1911
= 3850 1914
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
= 1475 3527
imp 3858 89
all 3859
imp 3860 89
+ 3532 252
= 17 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3861 3867
imp 3868 89
imp 3869 89
imp 3524 3870
imp 3871 89
imp 3872 89
imp 232 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
* 1231 1909
= 169 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 1178
all 3887
all 3888
* 747 780
s 3890
* 3891 5
s 3892
= 619 3893
imp 3894 89
all 3895
imp 3896 89
* 1 3893
+ 3898 127
= 17 3899
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 3897 3904
imp 3905 89
imp 3906 89
imp 3889 3907
imp 3908 89
imp 3909 89
imp 232 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
= 722 3893
imp 3919 89
all 3920
imp 3921 89
+ 3898 112
= 17 3923
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
imp 3922 3928
imp 3929 89
imp 3930 89
imp 3889 3931
imp 3932 89
imp 3933 89
imp 232 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3942 104
imp 3918 3943
* 1909 2450
= 169 3945
imp 3946 89
all 3947
imp 3948 89
imp 3949 1247
all 3950
all 3951
s 3517
* 3953 5
s 3954
= 619 3955
imp 3956 89
all 3957
imp 3958 89
* 1 3955
+ 3960 127
= 17 3961
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
imp 3959 3966
imp 3967 89
imp 3968 89
imp 3952 3969
imp 3970 89
imp 3971 89
imp 232 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
= 722 3955
imp 3981 89
all 3982
imp 3983 89
+ 3960 112
= 17 3985
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
imp 3984 3990
imp 3991 89
imp 3992 89
imp 3952 3993
imp 3994 89
imp 3995 89
imp 232 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 104
imp 3980 4005
all 4006
imp 968 2177
all 4008
all 4009
imp 4010 1039
imp 4011 89
imp 4012 89
imp 232 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4010 1003
imp 4022 89
imp 4023 89
imp 232 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 104
imp 4021 4033
all 4034
all 4035
* 127 252
spec 1055 112 1949
spec 4036 4037 4038
spec 4007 1 4039
spec 3944 17 4040
mp 3552 4041 1949
mp 3881 4042 1949
subst 2462 1 17 4043 1949
intro 4044
mp 1921 1949 1949
intro 4046
intro 4047
mp 3553 1949 4048
intro 4049
dne 4050
mp 1921 4045 4051
intro 4052
mp 3552 1949 1949
intro 4054
intro 4055
mp 3553 1949 4056
intro 4057
dne 4058
mp 3552 4053 4059
intro 4060
mp 3554 4061 1949
mp 3857 1949 4062
intro 4063
gen 4064
mp 3556 3849 4065
intro 4066
dne 4067
mp 3516 1949 4068
intro 4069
mp 2616 3508 4070
intro 4071
imp 3886 984
all 4073
all 4074
imp 4075 3931
imp 4076 89
imp 4077 89
imp 232 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 1922
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 2596 4091
imp 4091 2596
imp 4093 89
imp 4092 4094
spec 3687 252 3836
mp 1121 4096 1949
mp 1145 4097 1949
mp 1603 4098 1949
mp 2498 4099 1949
mp 4093 1949 1949
intro 4101
intro 4102
mp 4095 4100 4103
intro 4104
dne 4105
= 1 2037
refl 4037
law 4108
subst 4107 4037 747 1949 4109
= 722 1786
imp 4111 89
all 4112
imp 4113 89
= 217 1786
imp 4115 89
all 4116
imp 4117 89
= 59 1852
imp 4119 89
all 4120
imp 4121 89
= 1 1786
imp 1065 4123
imp 4122 4124
all 4125
imp 4126 89
imp 4118 4127
imp 4128 89
= 217 1852
imp 4130 89
all 4131
imp 4132 89
= 59 1910
imp 4134 89
all 4135
imp 4136 89
= 1 1852
imp 1065 4138
imp 4137 4139
all 4140
imp 4141 89
imp 4133 4142
imp 4143 89
= 7 1852
imp 4145 89
all 4146
imp 4147 89
imp 3326 909
all 4149
all 4150
= 722 3330
imp 4152 89
all 4153
imp 4154 89
+ 3335 112
= 17 4156
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 4155 4161
imp 4162 89
imp 4163 89
imp 4151 4164
imp 4165 89
imp 4166 89
imp 232 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 2463
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4148 4180
imp 302 4181
imp 4144 4182
imp 1603 4183
imp 1145 4184
imp 1121 4185
spec 1642 747 1949
spec 4186 17 4187
mp 1121 4188 1949
mp 1145 4189 1949
mp 1603 4190 1949
mp 4129 4191 1949
mp 550 4192 1949
mp 4114 4193 1949
subst 3561 747 4037 4110 4194
mp 4091 4106 4195
mp 2596 4072 4196
mp 2558 1949 4197
intro 4198
gen 4199
mp 2500 2519 4200
intro 4201
dne 4202
intro 4203
mp 1798 1949 1949
intro 4205
intro 4206
mp 2067 1949 4207
intro 4208
dne 4209
mp 1798 4204 4210
intro 4211
mp 2065 1949 1949
intro 4213
intro 4214
mp 2067 1949 4215
intro 4216
dne 4217
mp 2065 4212 4218
intro 4219
mp 2068 1949 1949
intro 4221
intro 4222
mp 2070 1949 4223
intro 4224
dne 4225
mp 2068 4220 4226
intro 4227
mp 1471 1949 1949
intro 4229
intro 4230
mp 2070 1949 4231
intro 4232
dne 4233
mp 1471 4228 4234
intro 4235
mp 2071 1949 1949
intro 4237
intro 4238
mp 2073 1949 4239
intro 4240
dne 4241
mp 2071 4236 4242
intro 4243
mp 298 1949 1949
intro 4245
intro 4246
mp 2073 1949 4247
intro 4248
dne 4249
mp 298 4244 4250
intro 4251
mp 2074 4252 1949
mp 2484 1949 4253
intro 4254
gen 4255
mp 2076 1949 4256
intro 4257
dne 4258
mp 2449 1949 4259
intro 4260
gen 4261
mp 2079 2432 4262
intro 4263
dne 4264
intro 4265
= 2293 1
= 311 1015
spec 66 17 1949
spec 4268 5 4269
subst 2278 69 2027 4270 2280
subst 4267 69 252 1949 4271
mp 2028 4266 4272
intro 4273
* 112 576
s 4275
+ 4276 1
= 4277 1478
imp 4278 89
all 4279
imp 4280 89
+ 1483 4275
= 17 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 4281 4287
imp 4288 89
imp 4289 89
imp 1474 4290
imp 4291 89
imp 4292 89
imp 232 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 2097 1247
all 4302
all 4303
+ 846 1
s 1750
* 4306 5
s 4307
= 4305 4308
imp 4309 89
all 4310
imp 4311 89
* 1 4308
+ 4313 569
= 17 4314
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
imp 4312 4319
imp 4320 89
imp 4321 89
imp 4304 4322
imp 4323 89
imp 4324 89
imp 232 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
= 722 4308
imp 4334 89
all 4335
imp 4336 89
+ 4313 112
= 17 4338
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
imp 4337 4343
imp 4344 89
imp 4345 89
imp 4304 4346
imp 4347 89
imp 4348 89
imp 232 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4357 1436
imp 4333 4358
= 169 1852
imp 4360 89
all 4361
imp 4362 89
imp 4363 2177
all 4364
all 4365
s 1467
* 4367 5
s 4368
= 619 4369
imp 4370 89
all 4371
imp 4372 89
* 1 4369
+ 4374 127
= 17 4375
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
imp 4373 4380
imp 4381 89
imp 4382 89
imp 4366 4383
imp 4384 89
imp 4385 89
imp 232 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
= 722 4369
imp 4395 89
all 4396
imp 4397 89
+ 4374 112
= 17 4399
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 4398 4404
imp 4405 89
imp 4406 89
imp 4366 4407
imp 4408 89
imp 4409 89
imp 232 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 104
imp 4394 4419
all 4420
imp 968 2731
all 4422
all 4423
imp 4424 1039
imp 4425 89
imp 4426 89
imp 232 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4424 1003
imp 4436 89
imp 4437 89
imp 232 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 104
imp 4435 4447
all 4448
all 4449
spec 1055 127 1949
spec 4450 356 4451
spec 4421 17 4452
spec 4359 2025 4453
mp 1503 4454 1949
* 112 747
s 4456
+ 4457 1
= 4458 4308
imp 4459 89
all 4460
imp 4461 89
+ 4313 4456
= 17 4463
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
imp 4462 4468
imp 4469 89
imp 4470 89
imp 4304 4471
imp 4472 89
imp 4473 89
imp 232 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 2160 4482
imp 850 2177
all 4484
all 4485
* 112 780
s 4487
+ 4488 1
= 4489 859
imp 4490 89
all 4491
imp 4492 89
+ 864 4487
= 17 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 4493 4499
imp 4500 89
imp 4501 89
imp 4486 4502
imp 4503 89
imp 4504 89
imp 232 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 2191 4513
all 4514
spec 887 127 1949
spec 4515 112 4516
spec 4483 1 4517
mp 2005 4518 1949
mp 4301 4455 4519
mp 2026 4274 4520
mp 2024 1949 4521
intro 4522
gen 4523
mp 2007 2012 4524
intro 4525
dne 4526
mp 1981 1949 4527
intro 4528
gen 4529
mp 553 1949 4530
intro 4531
dne 4532
intro 4533
intro 4534
intro 4535
intro 4536
intro 4537
intro 4538
intro 4539
gen 4540
gen 4541
gen 4542
gen 4543
mp 1723 1964 4544
intro 4545
imp 1065 2264
imp 1908 4547
all 4548
imp 4549 89
imp 2376 4550
imp 4551 89
= 1475 2135
imp 4553 89
all 4554
imp 4555 89
+ 2140 252
= 17 4557
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 4556 4562
imp 4563 89
imp 4564 89
imp 2133 4565
imp 4566 89
imp 4567 89
imp 232 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 1677 89
imp 4577 473
imp 554 4578
imp 4576 4579
imp 4333 4580
imp 4552 4581
imp 1065 3136
imp 3135 4583
all 4584
imp 4585 89
imp 2399 4586
imp 4587 89
= 2981 4369
imp 4589 89
all 4590
imp 4591 89
+ 4374 576
= 17 4593
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
imp 4592 4598
imp 4599 89
imp 4600 89
imp 4366 4601
imp 4602 89
imp 4603 89
imp 232 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 2922 2177
all 4613
all 4614
imp 4615 3625
imp 4616 89
imp 4617 89
imp 232 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 1743 89
imp 4627 341
imp 425 4628
imp 4626 4629
imp 4612 4630
imp 4588 4631
all 4632
imp 2868 89
= 1475 2738
imp 4635 89
all 4636
imp 4637 89
+ 2743 252
= 17 4639
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 4638 4644
imp 4645 89
imp 4646 89
imp 2734 4647
imp 4648 89
imp 4649 89
imp 232 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 2562 2731
all 4659
all 4660
imp 4661 3703
imp 4662 89
imp 4663 89
imp 232 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4672 1541
imp 4658 4673
imp 4634 4674
all 4675
all 4676
imp 1471 2783
all 4678
all 4679
imp 4680 1492
imp 4681 89
imp 4682 89
imp 232 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 1507 2783
all 4692
all 4693
imp 4694 1526
imp 4695 89
imp 4696 89
imp 232 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4705 1541
imp 4691 4706
imp 3047 4707
all 4708
all 4709
all 4710
mp 1600 1949 1949
intro 4712
intro 4713
mp 1602 1949 4714
intro 4715
dne 4716
mp 1597 1949 1949
intro 4718
intro 4719
mp 1599 4717 4720
intro 4721
dne 4722
mp 1594 1949 1949
intro 4724
intro 4725
mp 1596 4723 4726
intro 4727
dne 4728
mp 1591 1949 1949
intro 4730
intro 4731
mp 1593 4729 4732
intro 4733
dne 4734
mp 1549 1949 1949
intro 4736
intro 4737
mp 1590 4735 4738
intro 4739
dne 4740
spec 1548 127 4741
spec 4711 112 4742
spec 4677 17 4743
spec 4633 5 4744
spec 4582 1 4745
intro 4746
intro 4747
intro 4748
gen 4749
gen 4750
gen 4751
gen 4752
gen 4753
mp 1657 4546 4754
intro 4755
+ 17 2348
+ 51 2433
= 4757 4758
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 2514 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 1278 1213
imp 1213 1278
imp 4773 89
imp 4772 4774
imp 4775 89
all 4776
imp 4777 89
imp 302 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4771 4783
imp 302 4784
* 780 5
+ 17 4786
+ 51 2887
= 4787 4788
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
imp 1192 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 1213
imp 1213 4801
imp 4803 89
imp 4802 4804
imp 4805 89
all 4806
imp 4807 89
imp 302 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 1371 4813
imp 302 4814
all 4815
mp 1230 1949 1949
intro 4817
intro 4818
mp 1602 1949 4819
intro 4820
dne 4821
spec 1229 17 4822
spec 4816 5 4823
spec 4785 1 4824
intro 4825
intro 4826
intro 4827
gen 4828
gen 4829
gen 4830
mp 1649 4756 4831
intro 4832
= 217 356
imp 4834 89
all 4835
imp 4836 89
= 59 618
imp 4838 89
all 4839
imp 4840 89
= 1 356
imp 1065 4842
imp 4841 4843
all 4844
imp 4845 89
imp 4837 4846
imp 4847 89
imp 1507 909
all 4849
all 4850
imp 4851 1994
imp 4852 89
imp 4853 89
imp 232 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4862 1101
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 360 4867
imp 302 4868
imp 4848 4869
spec 1144 5 1949
spec 4870 1 4871
intro 4872
intro 4873
intro 4874
gen 4875
gen 4876
mp 1643 4833 4877
intro 4878
= 1475 1512
imp 4880 89
all 4881
imp 4882 89
+ 1517 252
= 17 4884
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 4883 4889
imp 4890 89
imp 4891 89
imp 1510 4892
imp 4893 89
imp 4894 89
imp 232 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 2514 1273
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
* 780 569
= 169 4909
imp 4910 89
all 4911
imp 4912 89
imp 4913 1247
all 4914
all 4915
* 576 127
s 4917
* 4918 5
s 4919
= 722 4920
imp 4921 89
all 4922
imp 4923 89
* 1 4920
+ 4925 112
= 17 4926
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 4924 4931
imp 4932 89
imp 4933 89
imp 4916 4934
imp 4935 89
imp 4936 89
imp 232 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4945 1273
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4908 4950
imp 4950 4908
imp 4952 89
imp 4951 4953
imp 4954 89
imp 4903 4955
= 619 2135
imp 4957 89
all 4958
imp 4959 89
+ 2140 127
= 17 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 4960 4966
imp 4967 89
imp 4968 89
imp 2133 4969
imp 4970 89
imp 4971 89
imp 232 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 845 4796
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
* 1231 569
= 169 4986
imp 4987 89
all 4988
imp 4989 89
imp 4990 2177
all 4991
all 4992
* 747 127
s 4994
* 4995 5
s 4996
= 722 4997
imp 4998 89
all 4999
imp 5000 89
* 1 4997
+ 5002 112
= 17 5003
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
imp 5001 5008
imp 5009 89
imp 5010 89
imp 4993 5011
imp 5012 89
imp 5013 89
imp 232 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 4796
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 4985 5027
imp 5027 4985
imp 5029 89
imp 5028 5030
imp 5031 89
imp 4980 5032
all 5033
* 1231 5
+ 17 5035
* 1231 1
+ 51 5037
= 5036 5038
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
imp 845 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 1376 2731
all 5052
all 5053
imp 5054 1397
imp 5055 89
imp 5056 89
imp 232 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 5046
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5051 5070
imp 5070 5051
imp 5072 89
imp 5071 5073
imp 5074 89
imp 4021 5075
all 5076
all 5077
* 1909 5
+ 17 5079
* 1909 1
+ 51 5081
= 5080 5082
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 845 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 1408 5090
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5095 5100
imp 5100 5095
imp 5102 89
imp 5101 5103
imp 5104 89
imp 1050 5105
all 5106
all 5107
all 5108
mp 1424 1949 1949
intro 5110
intro 5111
mp 1596 4723 5112
intro 5113
dne 5114
spec 1423 127 5115
spec 5109 112 5116
spec 5078 17 5117
spec 5034 5 5118
spec 4956 1 5119
intro 5120
intro 5121
intro 5122
gen 5123
gen 5124
gen 5125
gen 5126
gen 5127
mp 1638 4879 5128
intro 5129
* 618 17
+ 5131 1
= 5132 148
imp 5133 89
all 5134
imp 5135 89
= 1619 5131
imp 5137 89
all 5138
imp 5139 89
* 252 112
s 5141
+ 5142 1
* 620 112
= 5143 5144
imp 5145 89
all 5146
imp 5147 89
+ 5144 1
= 5149 5
imp 5150 89
all 5151
imp 5152 89
= 5143 5
imp 5154 89
all 5155
imp 5156 89
imp 5153 5157
imp 5148 5158
+ 1381 1
= 5160 17
imp 5161 89
all 5162
imp 5163 89
= 5160 5
imp 5165 89
all 5166
imp 5167 89
imp 108 5168
imp 5164 5169
all 5170
* 356 5
s 148
spec 125 5173 1949
spec 5171 5172 5174
spec 5159 70 5175
+ 146 51
+ 5177 1
= 5178 5131
imp 5179 89
all 5180
imp 5181 89
= 1619 5177
imp 5183 89
all 5184
imp 5185 89
+ 5141 51
= 5143 5187
imp 5188 89
all 5189
imp 5190 89
+ 5187 1
= 5192 5
imp 5193 89
all 5194
imp 5195 89
imp 5196 5157
imp 5191 5197
+ 148 51
spec 5171 5199 5174
spec 5198 5172 5200
= 5173 5199
= 1618 1
imp 5203 5157
spec 110 5173 1949
spec 5204 5199 5205
* 5 112
+ 51 5207
= 1 5177
= 5177 1
+ 5207 51
* 17 127
+ 5212 1
+ 1 5212
= 5213 5214
spec 15 5207 1949
spec 5215 51 5216
+ 1 51
= 5177 5218
= 1965 2025
spec 66 112 1949
spec 5220 5 5221
refl 5199
law 5223
subst 5219 148 5207 5222 5224
subst 5210 5211 5208 5217 5225
subst 5209 5199 5208 5226 5224
s 5207
+ 5212 51
= 1 5229
= 5229 1
+ 5207 0
s 5232
+ 5212 0
s 5234
= 5235 193
add0 5207
law 5237
refl 5233
law 5239
subst 5236 5232 5207 5238 5240
addS 5207 0
law 5242
subst 5231 5233 5228 5241 5243
refl 5211
law 5245
subst 5230 5211 5228 5244 5246
= 1618 193
refl 5173
law 5249
subst 5248 148 5207 5222 5250
subst 5203 5228 5211 5247 5251
subst 5203 5211 5208 5217 5252
subst 5203 5208 5199 5227 5253
mp 5202 5206 5254
mp 5186 5201 5255
+ 146 17
+ 5257 1
= 5258 5131
imp 5259 89
all 5260
imp 5261 89
= 5178 5257
imp 5263 89
all 5264
imp 5265 89
+ 5141 112
= 5192 5267
imp 5268 89
all 5269
imp 5270 89
+ 5267 1
= 5272 5
imp 5273 89
all 5274
imp 5275 89
imp 5276 5196
imp 5271 5277
+ 1380 51
+ 5279 1
= 5280 17
imp 5281 89
all 5282
imp 5283 89
= 5280 5
imp 5285 89
all 5286
imp 5287 89
imp 108 5288
imp 5284 5289
all 5290
+ 148 5
spec 125 5199 1949
spec 5291 5292 5293
spec 5278 5172 5294
= 147 146
imp 5296 89
all 5297
imp 5298 89
+ 5141 1
= 5300 5141
imp 5301 89
all 5302
imp 5303 89
+ 5141 5
= 5192 5305
imp 5306 89
all 5307
imp 5308 89
imp 302 5309
imp 5304 5310
+ 1380 1
= 5312 1380
imp 5313 89
all 5314
imp 5315 89
+ 1380 17
+ 5317 1
+ 1380 5
= 5318 5319
imp 5320 89
all 5321
imp 5322 89
imp 108 5323
imp 5316 5324
all 5325
* 576 252
+ 5327 1
= 5328 112
imp 5329 89
all 5330
imp 5331 89
+ 5327 17
+ 5333 1
= 5334 135
imp 5335 89
all 5336
imp 5337 89
imp 108 5338
imp 5332 5339
all 5340
all 5341
spec 144 148 1949
spec 5342 148 5343
spec 5326 51 5344
spec 5311 5 5345
spec 92 148 1949
mp 5299 5346 5347
mp 298 5348 1949
mp 5266 5295 5349
= 5292 5172
= 5257 1
imp 5352 5276
spec 110 5292 1949
spec 5353 5172 5354
+ 5 5207
= 1 5131
= 5131 1
+ 51 112
* 5359 5
+ 51 127
* 5361 17
= 5362 1
+ 218 148
+ 2400 146
= 5365 1
+ 5 148
+ 17 146
= 5368 25
refl 5367
law 5370
subst 5369 148 5207 5222 5371
+ 1 146
= 5365 5373
spec 56 5 1949
refl 5364
law 5376
subst 5374 218 5 5375 5377
subst 5366 5367 5356 5372 5378
* 5361 1
+ 55 1965
= 5380 5381
+ 51 5
* 5383 1
+ 55 59
= 5384 5385
all 5386
spec 80 51 1949
spec 5387 112 5388
spec 5382 5 5389
subst 5363 5364 5356 5379 5390
= 5131 2302
= 618 1
+ 112 51
+ 1 127
= 128 5395
spec 15 112 1949
spec 5396 51 5397
+ 127 51
= 1 5399
= 5399 1
+ 112 0
s 5402
+ 127 0
s 5404
= 5405 193
add0 112
law 5407
refl 5403
law 5409
subst 5406 5402 112 5408 5410
addS 112 0
law 5412
subst 5401 5403 356 5411 5413
refl 5394
law 5415
subst 5400 5394 356 5414 5416
subst 5393 5394 5359 5398 5417
refl 5172
law 5419
subst 5392 356 5359 5418 5420
subst 5358 5360 5356 5391 5421
subst 5357 5172 5356 5422 5420
+ 5207 5
spec 5215 5 5216
= 5257 42
refl 5292
law 5427
subst 5426 148 5207 5222 5428
subst 5352 5424 5356 5425 5429
subst 5352 5356 5172 5423 5430
mp 5351 5355 5431
mp 5262 5350 5432
mp 5182 5256 5433
mp 5140 5176 5434
= 1475 127
imp 5436 89
all 5437
imp 5438 89
= 5149 2326
imp 5440 89
all 5441
imp 5442 89
imp 121 5443
imp 5439 5444
= 4305 252
imp 5446 89
all 5447
imp 5448 89
* 846 17
+ 5450 1
= 5451 1146
imp 5452 89
all 5453
imp 5454 89
imp 108 5455
imp 5449 5456
all 5457
= 2981 112
imp 5459 89
all 5460
imp 5461 89
* 1750 17
+ 5463 1
= 5464 148
imp 5465 89
all 5466
imp 5467 89
imp 108 5468
imp 5462 5469
all 5470
all 5471
spec 157 356 1949
spec 5472 17 5473
spec 5458 5 5474
spec 5445 1 5475
mp 1617 5476 1949
mp 108 5477 1949
mp 5136 5435 5478
intro 5479
intro 5480
intro 5481
gen 5482
gen 5483
gen 5484
gen 5485
mp 1630 5130 5486
intro 5487
imp 964 302
all 5489
imp 1610 5490
all 5491
imp 936 302
all 5493
ind 1610
imp 236 830
all 5496
all 5497
imp 5498 925
imp 5499 89
imp 5500 89
imp 232 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 5509 937
spec 939 5 1949
spec 5510 1 5511
mp 936 5512 1949
refl 1
law 5514
subst 1429 1 51 5513 5515
spec 92 51 1949
subst 302 51 1 5516 5517
intro 5518
gen 5519
mp 5494 5495 5520
= 5 2025
imp 5522 89
imp 2005 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 1785 5528
imp 3769 1003
imp 5530 89
imp 5531 89
imp 232 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
= 5 2308
imp 5541 89
imp 5540 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 1851 5547
all 5548
spec 1025 17 1949
spec 5549 5 5550
spec 5529 1 5551
mp 964 5552 1949
mp 1016 1949 1949
intro 5554
intro 5555
mp 1018 1949 5556
intro 5557
dne 5558
subst 1538 5 1015 5559 2273
spec 308 112 2125
imp 2005 302
spec 5562 1 1949
mp 1014 1949 1949
intro 5564
intro 5565
mp 1018 1949 5566
intro 5567
dne 5568
mp 1014 5563 5569
mp 302 5561 5570
mp 417 5571 1949
subst 302 1015 5 5560 5572
mp 298 1949 5573
intro 5574
gen 5575
mp 1021 5553 5576
intro 5577
dne 5578
intro 5579
gen 5580
intro 5581
gen 5582
mp 5492 5521 5583
intro 5584
gen 5585
mp 1613 5488 5586
intro 5587
= 169 620
imp 5589 89
all 5590
imp 5591 89
+ 17 1511
* 846 1
+ 51 5594
= 5593 5595
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
imp 5603 89
imp 1090 5604
imp 5605 89
imp 5606 89
imp 5592 5607
imp 5608 89
imp 5609 89
imp 298 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 480 5618
imp 302 5619
imp 4848 5620
spec 1120 5 1949
spec 5621 1 5622
intro 5623
intro 5624
intro 5625
gen 5626
gen 5627
mp 1608 5588 5628
intro 5629
= 619 1760
imp 5631 89
all 5632
imp 5633 89
+ 1765 127
= 17 5635
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
imp 5634 5640
imp 5641 89
imp 5642 89
imp 1757 5643
imp 5644 89
imp 5645 89
imp 232 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 1785 104
imp 5654 5655
all 5656
all 5657
imp 1054 5658
all 5659
= 619 219
imp 5661 89
all 5662
imp 5663 89
+ 224 127
= 17 5665
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
imp 5664 5670
imp 5671 89
imp 5672 89
imp 5498 5673
imp 5674 89
imp 5675 89
imp 232 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5509 104
imp 5684 5685
all 5686
all 5687
ind 1054
= 17 1
imp 236 984
all 5691
all 5692
imp 5693 925
imp 5694 89
imp 5695 89
imp 232 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 937
spec 939 17 1949
spec 5705 1 5706
mp 5509 5707 1949
subst 1429 1 51 5708 5515
spec 5705 5 5706
mp 5684 5710 1949
subst 5690 51 1 5709 5711
intro 5712
intro 5713
gen 5714
gen 5715
mp 5688 5689 5716
imp 2026 89
imp 2005 5718
imp 5719 89
imp 5720 89
all 5721
= 722 1478
imp 5723 89
all 5724
imp 5725 89
+ 1483 112
= 17 5727
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
imp 5726 5732
imp 5733 89
imp 5734 89
imp 1474 5735
imp 5736 89
imp 5737 89
imp 232 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 2160 5542
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5746 5751
imp 850 1247
all 5753
all 5754
imp 5755 953
imp 5756 89
imp 5757 89
imp 232 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
* 1 569
= 5 5767
imp 5768 89
imp 4032 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5766 5774
all 5775
spec 1025 112 1949
spec 5776 17 5777
spec 5752 5 5778
mp 5654 5779 1949
= 17 2308
imp 5781 89
imp 2160 5782
imp 5783 89
imp 5784 89
all 5785
= 619 1478
imp 5787 89
all 5788
imp 5789 89
+ 1483 127
= 17 5791
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
imp 5790 5796
imp 5797 89
imp 5798 89
imp 1474 5799
imp 5800 89
imp 5801 89
imp 232 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 4615 2940
imp 5811 89
imp 5812 89
imp 232 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 5821 5769
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 4357 5826
imp 4486 953
imp 5828 89
imp 5829 89
imp 232 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
* 1 576
= 5 5839
imp 5840 89
imp 4446 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5838 5846
all 5847
spec 1025 127 1949
spec 5848 112 5849
spec 5827 5 5850
mp 5810 5851 1949
= 112 17
= 127 1
* 17 569
= 5855 1
mp 5781 1949 1949
intro 5857
intro 5858
mp 5783 1949 5859
intro 5860
dne 5861
subst 1677 17 2308 5862 2306
= 5855 5767
= 1475 2926
imp 5865 89
all 5866
imp 5867 89
+ 2931 252
= 17 5869
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
imp 5868 5874
imp 5875 89
imp 5876 89
imp 4615 5877
imp 5878 89
imp 5879 89
imp 232 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5821 5690
imp 5888 5889
imp 4661 2580
imp 5891 89
imp 5892 89
imp 232 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5901 104
imp 4672 5902
all 5903
spec 5904 5 1949
spec 5890 1 5905
= 112 253
imp 5907 89
imp 4980 5908
mp 4980 1949 1949
intro 5910
intro 5911
mp 5909 1949 5912
intro 5913
dne 5914
mp 4980 5906 5915
mp 2160 1949 1949
intro 5917
intro 5918
mp 5783 1949 5919
intro 5920
dne 5921
mp 2160 5916 5922
refl 253
law 5924
subst 5864 5 1 5923 5925
subst 5856 2308 17 5863 5926
mp 5907 1949 1949
intro 5928
intro 5929
mp 5909 1949 5930
intro 5931
dne 5932
subst 5854 253 17 5927 5933
mp 5853 1949 5934
intro 5935
gen 5936
mp 5786 5852 5937
intro 5938
dne 5939
mp 37 1949 5940
intro 5941
gen 5942
mp 5722 5780 5943
intro 5944
dne 5945
intro 5946
intro 5947
gen 5948
gen 5949
intro 5950
gen 5951
mp 5660 5717 5952
gen 5953
mp 1056 5630 5954
intro 5955
imp 5722 89
= 112 2308
imp 5958 89
imp 2160 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
* 620 17
s 5965
= 7 5966
imp 5967 89
all 5968
imp 5969 89
* 1 5966
+ 5971 5
= 112 5972
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
imp 5970 5977
imp 5978 89
imp 5979 89
all 5980
= 252 244
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
imp 242 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
all 5991
spec 393 5 1949
spec 5992 1 5993
spec 391 112 5994
= 127 5767
imp 5996 89
imp 5821 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
spec 6000 1 1949
= 127 225
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 223 6008
imp 6009 89
= 569 244
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
imp 242 6015
imp 6016 89
= 569 1170
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
imp 1169 6022
imp 6023 89
imp 6017 6024
imp 1507 6025
all 6026
all 6027
= 169 1512
imp 6029 89
all 6030
imp 6031 89
+ 1517 17
= 127 6033
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 6032 6038
imp 6039 89
imp 6040 89
imp 6028 6041
imp 6042 89
imp 6043 89
imp 6010 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
spec 2158 17 1949
= 217 2401
imp 6051 89
all 6052
imp 6053 89
* 1 2401
+ 6055 51
= 112 6056
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
imp 6054 6061
imp 6062 89
* 256 127
s 6064
= 971 6065
imp 6066 89
all 6067
imp 6068 89
* 1 6065
+ 6070 969
= 252 6071
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 6069 6076
imp 6077 89
imp 804 6078
imp 968 6079
all 6080
all 6081
imp 6082 5980
imp 6083 89
imp 6084 89
imp 6063 6085
imp 6086 89
spec 6047 5 1949
mp 6063 1949 1949
= 722 1467
imp 6090 89
all 6091
imp 6092 89
= 7 441
imp 6094 89
all 6095
imp 6096 89
* 1 441
+ 6098 5
= 569 6099
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
imp 6097 6104
imp 6105 89
s 356
* 6107 252
s 6108
= 1165 6109
imp 6110 89
all 6111
imp 6112 89
* 1 6109
+ 6114 1163
= 569 6115
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
imp 6113 6120
imp 6121 89
imp 6106 6122
imp 6093 6123
* 256 569
s 6125
= 1234 6126
imp 6127 89
all 6128
imp 6129 89
* 1 6126
+ 6131 1232
= 576 6132
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
imp 6130 6137
imp 6138 89
imp 585 6139
imp 2097 6140
all 6141
spec 6142 5 1949
spec 6124 1 6143
+ 576 1
= 6145 1750
imp 6146 89
all 6147
imp 6148 89
= 722 747
imp 6150 89
all 6151
imp 6152 89
+ 747 1
= 6154 5
imp 6155 89
all 6156
imp 6157 89
= 722 5
imp 6159 89
all 6160
imp 6161 89
imp 6158 6162
imp 6153 6163
= 619 17
imp 6165 89
all 6166
imp 6167 89
= 619 5
imp 6169 89
all 6170
imp 6171 89
imp 108 6172
imp 6168 6173
all 6174
spec 125 6 1949
spec 6175 569 6176
spec 6164 846 6177
mp 968 6178 1949
spec 102 569 1949
mp 6149 6179 6180
mp 1754 6144 6181
mp 804 6182 1949
intro 6183
intro 6184
gen 6185
gen 6186
mp 6082 1949 6187
mp 5979 6188 1949
intro 6189
mp 6084 6089 6190
intro 6191
mp 6087 6088 6192
intro 6193
mp 6049 6050 6194
intro 6195
mp 2160 1949 6196
* 1758 17
s 6198
= 896 6199
imp 6200 89
all 6201
imp 6202 89
* 1 6199
+ 6204 894
= 112 6205
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
imp 6203 6210
imp 6211 89
= 619 6199
imp 6213 89
all 6214
imp 6215 89
+ 6204 127
= 112 6217
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
imp 6216 6222
imp 6223 89
* 1476 112
s 6225
= 1475 6226
imp 6227 89
all 6228
imp 6229 89
* 1 6226
+ 6231 252
= 127 6232
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
imp 6230 6237
imp 6238 89
= 7 6226
imp 6240 89
all 6241
imp 6242 89
+ 6231 5
= 127 6244
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
imp 6243 6249
imp 6250 89
imp 6251 5854
imp 6239 6252
* 4306 127
s 6254
= 169 6255
imp 6256 89
all 6257
imp 6258 89
* 1 6255
+ 6260 17
= 252 6261
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
imp 6259 6266
imp 6267 89
= 7 6255
imp 6269 89
all 6270
imp 6271 89
+ 6260 5
= 252 6273
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
imp 6272 6278
imp 6279 89
imp 6280 104
imp 6268 6281
all 6282
= 169 441
imp 6284 89
all 6285
imp 6286 89
+ 6098 17
= 569 6288
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 6287 6293
imp 6294 89
imp 6106 104
imp 6295 6296
all 6297
all 6298
= 576 519
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
imp 517 6304
imp 6305 89
= 576 674
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
imp 673 6311
imp 6312 89
imp 6313 104
imp 6306 6314
all 6315
all 6316
all 6317
spec 687 17 1949
spec 6318 5 6319
spec 6299 618 6320
spec 6283 112 6321
spec 6253 2308 6322
mp 6224 6323 1949
= 1475 620
imp 6325 89
all 6326
imp 6327 89
= 4305 846
imp 6329 89
all 6330
imp 6331 89
* 846 112
s 6333
= 7 6334
imp 6335 89
all 6336
imp 6337 89
* 1 6334
+ 6339 5
= 127 6340
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 6338 6345
imp 6346 89
= 817 6226
imp 6348 89
all 6349
imp 6350 89
+ 6231 815
= 127 6352
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 6351 6357
imp 6358 89
imp 6347 6359
imp 6332 6360
imp 1754 6079
all 6362
spec 6363 127 1949
spec 6361 1 6364
spec 92 618 1949
mp 6328 6365 6366
mp 5979 6367 1949
mp 6212 6324 6368
mp 5958 6197 6369
intro 6370
mp 5961 6003 6371
intro 6372
mp 6002 1949 6373
intro 6374
gen 6375
mp 5981 5995 6376
intro 6377
dne 6378
intro 6379
mp 952 1949 1949
intro 6381
intro 6382
mp 954 1949 6383
intro 6384
dne 6385
mp 952 6380 6386
intro 6387
mp 853 1949 1949
intro 6389
intro 6390
mp 954 1949 6391
intro 6392
dne 6393
mp 853 6388 6394
intro 6395
mp 955 1949 1949
intro 6397
intro 6398
mp 957 1949 6399
intro 6400
dne 6401
mp 955 6396 6402
intro 6403
mp 232 1949 1949
intro 6405
intro 6406
mp 957 1949 6407
intro 6408
dne 6409
mp 232 6404 6410
intro 6411
mp 958 6412 1949
mp 5964 1949 6413
intro 6414
gen 6415
mp 960 1949 6416
intro 6417
dne 6418
mp 5957 1949 6419
intro 6420
gen 6421
mp 963 1949 6422
intro 6423
dne 6424
intro 6425
gen 6426
gen 6427
gen 6428
mp 1026 5956 6429
intro 6430
= 5 51
= 17 51
= 619 2401
imp 6434 89
all 6435
imp 6436 89
+ 6055 127
= 112 6438
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
imp 6437 6443
imp 6444 89
= 7 2401
imp 6446 89
all 6447
imp 6448 89
+ 6055 5
= 112 6450
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
imp 6449 6455
imp 6456 89
imp 6457 1436
imp 6445 6458
* 51 112
s 6460
= 169 6461
imp 6462 89
all 6463
imp 6464 89
* 1 6461
+ 6466 17
= 127 6467
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
imp 6465 6472
imp 6473 89
= 7 6461
imp 6475 89
all 6476
imp 6477 89
+ 6466 5
= 127 6479
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
imp 6478 6484
imp 6485 89
imp 6486 104
imp 6474 6487
all 6488
= 569 519
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
imp 517 6494
imp 6495 89
= 569 674
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
imp 673 6501
imp 6502 89
imp 6503 104
imp 6496 6504
all 6505
all 6506
all 6507
spec 687 5 1949
spec 6508 1 6509
spec 685 0 6510
spec 6489 17 6511
spec 6459 51 6512
mp 924 6513 1949
mp 232 6514 1949
intro 6515
mp 924 1949 1949
intro 6517
intro 6518
mp 926 1949 6519
intro 6520
dne 6521
mp 924 6516 6522
intro 6523
mp 912 1949 1949
intro 6525
intro 6526
mp 926 1949 6527
intro 6528
dne 6529
mp 912 6524 6530
intro 6531
mp 927 1949 1949
intro 6533
intro 6534
mp 929 1949 6535
intro 6536
dne 6537
mp 927 6532 6538
intro 6539
mp 929 1949 6407
intro 6541
dne 6542
mp 232 6540 6543
intro 6544
mp 930 6545 1949
mp 6433 1949 6546
intro 6547
gen 6548
mp 932 1949 6549
intro 6550
dne 6551
mp 6432 1949 6552
intro 6553
gen 6554
mp 935 1949 6555
intro 6556
dne 6557
intro 6558
gen 6559
gen 6560
mp 940 6431 6561
intro 6562
imp 964 89
all 6564
imp 6565 89
imp 891 6566
all 6567
imp 936 89
all 6569
imp 6570 89
ind 891
spec 6569 51 1949
spec 287 1 1949
mp 287 6573 6574
intro 6575
mp 6571 6572 6576
imp 1785 89
all 6578
imp 6579 89
spec 6578 2302 1949
* 112 569
s 6582
+ 6583 1
= 6584 1760
imp 6585 89
all 6586
imp 6587 89
+ 1765 6582
= 17 6589
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 6588 6594
imp 6595 89
imp 6596 89
imp 1757 6597
imp 6598 89
imp 6599 89
imp 232 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 1014 6608
= 4277 859
imp 6610 89
all 6611
imp 6612 89
+ 864 4275
= 17 6614
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
imp 6613 6619
imp 6620 89
imp 6621 89
imp 1840 6622
imp 6623 89
imp 6624 89
imp 232 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 1192 6633
all 6634
spec 887 17 1949
spec 6635 5 6636
spec 6609 1 6637
mp 845 6638 1949
mp 884 6581 6639
intro 6640
mp 6580 1949 6641
intro 6642
gen 6643
mp 890 1949 6644
intro 6645
dne 6646
intro 6647
gen 6648
mp 6568 6577 6649
gen 6650
mp 893 6563 6651
intro 6652
* 127 569
s 6654
+ 6655 1
= 6656 1760
imp 6657 89
all 6658
imp 6659 89
+ 1765 6654
= 17 6661
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
imp 6660 6666
imp 6667 89
imp 6668 89
imp 1757 6669
imp 6670 89
imp 6671 89
imp 232 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
* 252 576
s 6681
+ 6682 1
= 6683 1478
imp 6684 89
all 6685
imp 6686 89
+ 1483 6681
= 17 6688
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 6687 6693
imp 6694 89
imp 6695 89
imp 1474 6696
imp 6697 89
imp 6698 89
imp 232 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
= 7 438
imp 6708 89
all 6709
imp 6710 89
* 1 438
+ 6712 5
= 569 6713
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
imp 6711 6718
imp 6719 89
imp 6720 251
imp 1471 6721
all 6722
all 6723
imp 6724 89
imp 6695 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
all 6731
imp 585 251
imp 2097 6733
all 6734
all 6735
imp 6736 89
imp 4345 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
= 780 749
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
imp 746 6750
imp 6751 89
imp 6752 251
imp 740 6753
all 6754
all 6755
imp 6756 89
imp 736 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
all 6763
imp 6764 89
all 6765
all 6766
spec 772 5 1949
spec 6767 1 6768
spec 770 356 6769
spec 6745 5212 6770
* 569 747
s 6772
+ 6773 1
= 6774 4308
imp 6775 89
all 6776
imp 6777 89
+ 4313 6772
= 17 6779
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
imp 6778 6784
imp 6785 89
imp 6786 89
imp 4304 6787
imp 6788 89
imp 6789 89
imp 232 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
* 576 780
s 6799
+ 6800 1
= 6801 4369
imp 6802 89
all 6803
imp 6804 89
+ 4374 6799
= 17 6806
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
imp 6805 6811
imp 6812 89
imp 6813 89
imp 4366 6814
imp 6815 89
imp 6816 89
imp 232 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
= 112 225
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
imp 223 6830
imp 6831 89
= 252 1239
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
imp 1238 6837
imp 6838 89
imp 5988 6839
imp 2097 6840
all 6841
all 6842
= 112 6779
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
imp 6778 6848
imp 6849 89
imp 6850 89
imp 6843 6851
imp 6852 89
imp 6853 89
imp 6832 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
spec 6823 5 1949
spec 6857 1 1949
= 217 6461
imp 6862 89
all 6863
imp 6864 89
+ 6466 51
= 127 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 6865 6871
imp 6872 89
= 289 846
imp 6874 89
all 6875
imp 6876 89
= 289 1750
imp 6878 89
all 6879
imp 6880 89
* 51 127
s 6882
= 7 6883
imp 6884 89
all 6885
imp 6886 89
* 1 6883
+ 6888 5
= 252 6889
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
imp 6887 6894
imp 6895 89
imp 6896 6457
imp 6881 6897
spec 6723 0 1949
spec 6898 51 6899
spec 293 252 1949
mp 6877 6900 6901
mp 6873 6902 1949
mp 232 1949 6903
= 5 576
imp 6905 89
* 256 252
s 6907
= 1165 6908
imp 6909 89
all 6910
imp 6911 89
* 1 6908
+ 6913 1163
= 569 6914
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
imp 6912 6919
imp 6920 89
+ 256 1
= 6922 1467
imp 6923 89
all 6924
imp 6925 89
+ 6107 1
= 6927 1786
imp 6928 89
all 6929
imp 6930 89
* 6107 569
s 6932
= 7 6933
imp 6934 89
all 6935
imp 6936 89
* 1 6933
+ 6938 5
= 576 6939
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
imp 6937 6944
imp 6945 89
* 6107 127
s 6947
= 7 6948
imp 6949 89
all 6950
imp 6951 89
* 1 6948
+ 6953 5
= 252 6954
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 6952 6959
imp 6960 89
imp 6946 6961
imp 6931 6962
* 1 747
imp 756 6720
imp 4363 6965
all 6966
spec 6967 6 1949
spec 6963 6964 6968
= 6927 6
imp 6970 89
all 6971
imp 6972 89
imp 6162 6973
spec 175 6 1949
spec 6974 576 6975
mp 1507 6976 1949
mp 6926 6969 6977
= 722 780
imp 6979 89
all 6980
imp 6981 89
* 356 569
s 6983
= 7 6984
imp 6985 89
all 6986
imp 6987 89
* 1 6984
+ 6989 5
= 576 6990
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
imp 6988 6995
imp 6996 89
= 1234 6933
imp 6998 89
all 6999
imp 7000 89
+ 6938 1232
= 576 7002
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
imp 7001 7007
imp 7008 89
imp 6997 7009
imp 6982 7010
* 256 576
s 7012
= 2164 7013
imp 7014 89
all 7015
imp 7016 89
* 1 7013
+ 7018 2162
= 747 7019
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
imp 7017 7024
imp 7025 89
imp 756 7026
imp 2922 7027
all 7028
spec 7029 5 1949
spec 7011 1 7030
mp 1507 7031 1949
all 6967
imp 2715 790
all 7034
all 7035
imp 681 6997
imp 4114 7037
imp 7036 7038
* 168 780
s 7040
= 7 7041
imp 7042 89
all 7043
imp 7044 89
* 1 7041
+ 7046 5
= 1231 7047
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
imp 7045 7052
imp 7053 89
imp 7054 756
imp 2767 7055
all 7056
all 7057
imp 6720 756
imp 4363 7059
imp 7058 7060
all 7061
* 168 1231
s 7063
= 7 7064
imp 7065 89
all 7066
imp 7067 89
* 1 7064
+ 7069 5
= 1909 7070
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
imp 7068 7075
imp 7076 89
imp 7077 789
imp 568 7078
all 7079
all 7080
imp 585 789
imp 797 7082
imp 7081 7083
all 7084
all 7085
* 168 1909
s 7087
= 7 7088
imp 7089 89
all 7090
imp 7091 89
* 1 7088
+ 7093 5
= 2450 7094
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 7092 7099
imp 7100 89
= 1231 578
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
imp 575 7106
imp 7107 89
imp 7101 7108
imp 568 7109
all 7110
all 7111
= 747 700
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
imp 698 7117
imp 7118 89
imp 7119 7054
imp 797 7120
imp 7112 7121
all 7122
all 7123
all 7124
* 168 2450
s 7126
= 7 7127
imp 7128 89
all 7129
imp 7130 89
* 1 7127
+ 7132 5
= 2524 7133
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
imp 7131 7138
imp 7139 89
imp 7140 585
imp 568 7141
all 7142
all 7143
imp 804 7077
imp 797 7145
imp 7144 7146
all 7147
all 7148
all 7149
all 7150
= 2633 782
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
imp 779 7156
imp 7157 89
imp 7158 585
imp 568 7159
all 7160
all 7161
= 2450 578
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
imp 575 7167
imp 7168 89
imp 804 7169
imp 797 7170
imp 7162 7171
all 7172
all 7173
all 7174
all 7175
all 7176
spec 813 252 1949
spec 7177 127 7178
spec 7151 112 7179
spec 7125 17 7180
spec 7086 1750 7181
spec 7062 5 7182
spec 7039 1 7183
mp 7033 7184 1949
mp 1471 7185 1949
mp 251 7186 1949
mp 6720 7032 7187
mp 6921 6978 7188
intro 7189
= 25 747
imp 7191 89
all 7192
imp 7193 89
imp 5690 89
imp 7195 6162
imp 121 7196
spec 210 5 1949
spec 7197 576 7198
= 722 6
imp 7200 89
all 7201
imp 7202 89
imp 7203 121
spec 325 5 1949
spec 7204 576 7205
mp 1471 7206 1949
mp 7194 7199 7207
mp 6906 7208 1949
mp 1507 7190 7209
mp 1177 1949 7210
intro 7211
* 17 1231
s 7213
+ 7214 1
s 6
* 7216 127
s 7217
= 7215 7218
imp 7219 89
all 7220
imp 7221 89
* 1 7218
+ 7223 7213
= 252 7224
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
imp 7222 7229
imp 7230 89
subst 1538 5 576 1949 2273
* 2736 127
s 7233
= 1234 7234
imp 7235 89
all 7236
imp 7237 89
* 1 7234
+ 7239 1232
= 252 7240
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
imp 7238 7245
imp 7246 89
* 1467 112
s 7248
= 7 7249
imp 7250 89
all 7251
imp 7252 89
* 1 7249
+ 7254 5
= 127 7255
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
imp 7253 7260
imp 7261 89
= 2981 7249
imp 7263 89
all 7264
imp 7265 89
+ 7254 576
= 127 7267
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 7266 7272
imp 7273 89
* 1786 127
s 7275
= 2735 7276
imp 7277 89
all 7278
imp 7279 89
* 1 7276
+ 7281 747
= 252 7282
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
imp 7280 7287
imp 7288 89
= 7 7276
imp 7290 89
all 7291
imp 7292 89
+ 7281 5
= 252 7294
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
imp 7293 7299
imp 7300 89
= 576 1
imp 7301 7302
imp 7289 7303
* 1852 252
s 7305
= 169 7306
imp 7307 89
all 7308
imp 7309 89
* 1 7306
+ 7311 17
= 569 7312
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 7310 7317
imp 7318 89
= 7 7306
imp 7320 89
all 7321
imp 7322 89
+ 7311 5
= 569 7324
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
imp 7323 7329
imp 7330 89
imp 7331 104
imp 7319 7332
all 7333
= 169 6984
imp 7335 89
all 7336
imp 7337 89
+ 6989 17
= 576 7339
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
imp 7338 7344
imp 7345 89
imp 6997 104
imp 7346 7347
all 7348
all 7349
= 747 519
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
imp 517 7355
imp 7356 89
= 747 674
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
imp 673 7362
imp 7363 89
imp 7364 104
imp 7357 7365
all 7366
all 7367
all 7368
spec 687 112 1949
spec 7369 17 7370
spec 7350 576 7371
spec 7334 569 7372
spec 7304 1 7373
* 1467 252
s 7375
= 2981 7376
imp 7377 89
all 7378
imp 7379 89
* 1 7376
+ 7381 576
= 569 7382
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
imp 7380 7387
imp 7388 89
= 2735 1467
imp 7390 89
all 7391
imp 7392 89
= 3008 1786
imp 7394 89
all 7395
imp 7396 89
* 1786 569
s 7398
= 7 7399
imp 7400 89
all 7401
imp 7402 89
* 1 7399
+ 7404 5
= 576 7405
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
imp 7403 7410
imp 7411 89
imp 7412 7301
imp 7397 7413
spec 6967 576 1949
spec 7414 569 7415
spec 92 1750 1949
mp 7393 7416 7417
mp 7389 7418 1949
mp 7274 7374 7419
= 169 482
imp 7421 89
all 7422
imp 7423 89
* 1 482
+ 7425 17
= 252 7426
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
imp 7424 7431
imp 7432 89
subst 7433 5 576 1949 1949
mp 7262 7420 7434
subst 7247 569 1 7435 1949
subst 7231 576 5 7232 7436
mp 1177 1949 7437
intro 7438
mp 6906 7212 7439
intro 7440
dne 7441
intro 7442
intro 7443
gen 7444
gen 7445
mp 1474 1949 7446
mp 6695 7447 1949
intro 7448
mp 6698 6904 7449
intro 7450
mp 6701 6861 7451
intro 7452
mp 6859 6860 7453
intro 7454
intro 7455
mp 6724 1949 1949
intro 7457
intro 7458
mp 6726 1949 7459
intro 7460
dne 7461
mp 6724 7456 7462
intro 7463
mp 6695 1949 1949
intro 7465
intro 7466
mp 6726 1949 7467
intro 7468
dne 7469
mp 6695 7464 7470
intro 7471
mp 6727 7472 1949
mp 6825 1949 7473
intro 7474
gen 7475
mp 6729 1949 7476
intro 7477
dne 7478
mp 6798 1949 7479
intro 7480
gen 7481
mp 6732 6771 7482
intro 7483
dne 7484
intro 7485
mp 736 1949 1949
intro 7487
intro 7488
mp 835 1949 7489
intro 7490
dne 7491
mp 736 7486 7492
intro 7493
mp 833 1949 1949
intro 7495
intro 7496
mp 835 1949 7497
intro 7498
dne 7499
mp 833 7494 7500
intro 7501
mp 836 1949 1949
intro 7503
intro 7504
mp 838 1949 7505
intro 7506
dne 7507
mp 836 7502 7508
intro 7509
mp 838 1949 6407
intro 7511
dne 7512
mp 232 7510 7513
intro 7514
mp 839 7515 1949
mp 6707 1949 7516
intro 7517
gen 7518
mp 841 1949 7519
intro 7520
dne 7521
mp 6680 1949 7522
intro 7523
gen 7524
mp 844 1949 7525
intro 7526
dne 7527
intro 7528
gen 7529
gen 7530
gen 7531
mp 888 6653 7532
intro 7533
* 356 576
s 7535
= 7 7536
imp 7537 89
all 7538
imp 7539 89
* 1 7536
+ 7541 5
= 747 7542
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 7540 7547
imp 7548 89
imp 7549 89
all 7550
imp 789 89
all 7552
imp 7553 89
= 1231 244
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
imp 242 7559
imp 7560 89
imp 7561 89
all 7562
imp 7563 89
all 7564
spec 393 569 1949
spec 7565 252 7566
spec 7554 5 7567
= 169 7536
imp 7569 89
all 7570
imp 7571 89
+ 7541 17
= 747 7573
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
imp 7572 7578
imp 7579 89
* 618 747
s 7581
= 7 7582
imp 7583 89
all 7584
imp 7585 89
* 1 7582
+ 7587 5
= 780 7588
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
imp 7586 7593
imp 7594 89
* 618 569
s 7596
= 169 7597
imp 7598 89
all 7599
imp 7600 89
* 1 7597
+ 7602 17
= 576 7603
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
imp 7601 7608
imp 7609 89
= 7 7597
imp 7611 89
all 7612
imp 7613 89
+ 7602 5
= 576 7615
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
imp 7614 7620
imp 7621 89
imp 7622 104
imp 7610 7623
* 620 576
s 7625
= 169 7626
imp 7627 89
all 7628
imp 7629 89
* 1 7626
+ 7631 17
= 747 7632
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
imp 7630 7637
imp 7638 89
= 7 7626
imp 7640 89
all 7641
imp 7642 89
+ 7631 5
= 747 7644
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
imp 7643 7649
imp 7650 89
imp 7651 104
imp 7639 7652
all 7653
* 356 747
s 7655
= 169 7656
imp 7657 89
all 7658
imp 7659 89
* 1 7656
+ 7661 17
= 780 7662
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
imp 7660 7667
imp 7668 89
= 7 7656
imp 7670 89
all 7671
imp 7672 89
+ 7661 5
= 780 7674
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 7673 7679
imp 7680 89
imp 7681 104
imp 7669 7682
all 7683
all 7684
= 1231 519
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
imp 517 7690
imp 7691 89
= 1231 674
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
imp 673 7697
imp 7698 89
imp 7699 104
imp 7692 7700
all 7701
all 7702
all 7703
spec 687 252 1949
spec 7704 127 7705
spec 7685 17 7706
spec 7654 1 7707
spec 7624 5 7708
= 722 127
imp 7710 89
all 7711
imp 7712 89
= 619 252
imp 7714 89
all 7715
imp 7716 89
imp 7595 7622
imp 7717 7718
imp 740 7055
all 7720
spec 7721 17 1949
spec 7719 1 7722
mp 7713 7723 1949
mp 7549 7724 1949
mp 6106 7709 7725
mp 6295 7726 1949
subst 7595 1 5 7727 1949
mp 7580 1949 7728
intro 7729
gen 7730
mp 7551 7568 7731
intro 7732
dne 7733
intro 7734
intro 7735
intro 7736
gen 7737
gen 7738
gen 7739
gen 7740
gen 7741
gen 7742
gen 7743
mp 814 7534 7744
intro 7745
imp 421 341
imp 302 7747
all 7748
+ 252 17
+ 7750 1
= 7751 5
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
imp 7749 7756
imp 7757 89
imp 7758 89
imp 302 7759
imp 7760 89
imp 7761 89
all 7762
+ 569 112
+ 7764 1
= 7765 5
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
imp 344 7770
imp 7771 89
imp 7772 89
imp 302 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
spec 354 113 1949
spec 7778 5 7779
imp 789 251
imp 968 7781
all 7782
all 7783
imp 7784 89
imp 1038 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
imp 756 707
imp 740 7794
all 7795
all 7796
imp 7797 89
all 7798
+ 252 1
= 7800 5
imp 7801 89
all 7802
imp 7803 89
= 8 252
imp 7805 89
all 7806
imp 7807 89
imp 7808 341
imp 302 7809
all 7810
+ 569 1
= 7812 5
imp 7813 89
all 7814
imp 7815 89
imp 789 707
imp 968 7817
all 7818
all 7819
imp 7820 89
all 7821
imp 7822 89
imp 7816 7823
imp 7811 7824
imp 302 7825
= 6145 5
imp 7827 89
all 7828
imp 7829 89
imp 7054 707
imp 568 7831
all 7832
all 7833
imp 7834 89
all 7835
imp 7836 89
imp 7830 7837
imp 344 7838
imp 302 7839
all 7840
= 1909 578
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
imp 575 7846
imp 7847 89
imp 7848 707
imp 568 7849
all 7850
all 7851
imp 7852 89
all 7853
imp 7854 89
imp 6158 7855
imp 344 7856
imp 302 7857
all 7858
all 7859
spec 720 127 1949
spec 7860 112 7861
spec 7841 17 7862
spec 7826 1 7863
mp 302 7864 1949
mp 7749 7865 1949
= 7800 7750
imp 7867 89
all 7868
imp 7869 89
= 7812 7764
imp 7871 89
all 7872
imp 7873 89
imp 7769 7816
imp 7874 7875
= 6145 17
imp 7877 89
all 7878
imp 7879 89
imp 108 7830
imp 7880 7881
all 7882
+ 127 5
spec 125 127 1949
spec 7883 7884 7885
spec 7876 1 7886
= 7884 7884
spec 7868 5 1949
refl 7884
law 7890
mp 7888 7889 7891
intro 7892
mp 7870 7887 7893
mp 7755 7894 1949
mp 7804 7866 7895
imp 7054 251
imp 1507 7897
all 7898
all 7899
imp 7900 89
imp 4891 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
s 5144
= 619 7910
imp 7911 89
all 7912
imp 7913 89
* 1 7910
+ 7915 127
= 5 7916
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 7914 7921
imp 7922 89
= 127 6713
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
imp 6711 7928
imp 7929 89
= 112 6713
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
imp 6711 7935
imp 7936 89
imp 7930 7937
imp 968 7938
all 7939
all 7940
imp 7941 89
imp 7923 7942
imp 7943 89
imp 7944 89
all 7945
imp 7808 473
imp 302 7947
all 7948
= 8 569
imp 7950 89
all 7951
imp 7952 89
imp 7953 554
imp 302 7954
all 7955
* 846 127
s 7957
= 169 7958
imp 7959 89
all 7960
imp 7961 89
* 1 7958
+ 7963 17
= 5 7964
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
imp 7962 7969
imp 7970 89
= 252 578
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
imp 575 7976
imp 7977 89
imp 7978 592
imp 1507 7979
all 7980
all 7981
imp 7982 89
imp 7971 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
imp 337 7988
imp 7956 7989
imp 550 7990
imp 337 425
imp 302 7992
all 7993
= 5 6288
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
imp 6287 7999
imp 8000 89
= 569 749
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
imp 746 8006
imp 8007 89
= 112 749
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
imp 746 8013
imp 8014 89
imp 8008 8015
imp 568 8016
all 8017
all 8018
imp 8019 89
imp 8001 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
imp 421 8025
imp 7994 8026
imp 417 8027
all 8028
spec 608 1 1949
spec 607 5 8030
spec 8029 112 8031
spec 7991 17 8032
mp 298 8033 1949
mp 7949 8034 1949
= 7765 17
imp 8036 89
all 8037
imp 8038 89
= 113 7764
imp 8040 89
all 8041
imp 8042 89
+ 576 127
= 128 8044
imp 8045 89
all 8046
imp 8047 89
+ 8044 1
= 8049 5
imp 8050 89
all 8051
imp 8052 89
imp 8053 692
imp 8048 8054
= 7800 17
imp 8056 89
all 8057
imp 8058 89
imp 108 7804
imp 8059 8060
all 8061
spec 125 17 1949
spec 8062 7750 8063
spec 8055 5 8064
+ 17 252
= 8066 7750
spec 8041 252 1949
+ 1 112
= 113 8069
spec 15 17 1949
spec 8070 252 8071
mp 8067 8068 8072
intro 8073
mp 8043 8065 8074
mp 8039 8075 1949
mp 117 8035 8076
= 4305 2135
imp 8078 89
all 8079
imp 8080 89
+ 2140 569
= 17 8082
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
imp 8081 8087
imp 8088 89
imp 7077 251
imp 2130 8090
all 8091
all 8092
imp 8093 89
imp 8089 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
spec 8100 1 1949
imp 789 7937
imp 968 8104
all 8105
all 8106
imp 8107 89
imp 7923 8108
imp 8109 89
spec 7904 17 1949
mp 7923 1949 1949
= 252 6990
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
imp 6988 8117
imp 8118 89
= 127 6990
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 6988 8124
imp 8125 89
imp 8119 8126
imp 6153 8127
= 252 749
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
imp 746 8133
imp 8134 89
imp 8008 8135
imp 2130 8136
all 8137
spec 8138 5 1949
spec 8128 1 8139
mp 968 8140 1949
* 356 780
s 8142
= 7 8143
imp 8144 89
all 8145
imp 8146 89
* 1 8143
+ 8148 5
= 1231 8149
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
imp 8147 8154
imp 8155 89
imp 8156 8119
imp 6153 8157
imp 7077 8008
imp 2130 8159
all 8160
spec 8161 5 1949
spec 8158 1 8162
mp 968 8163 1949
mp 789 8164 1949
mp 7930 8141 8165
intro 8166
intro 8167
gen 8168
gen 8169
mp 8107 8112 8170
intro 8171
mp 8110 8111 8172
intro 8173
mp 7906 8103 8174
intro 8175
intro 8176
mp 7941 1949 1949
intro 8178
intro 8179
mp 7943 1949 8180
intro 8181
dne 8182
mp 7941 8177 8183
intro 8184
intro 8112
intro 8186
mp 7943 1949 8187
intro 8188
dne 8189
mp 7923 8185 8190
intro 8191
mp 7944 8192 1949
mp 8102 1949 8193
intro 8194
gen 8195
mp 7946 8077 8196
intro 8197
dne 8198
mp 7909 1949 8199
intro 8200
gen 8201
mp 7799 7896 8202
intro 8203
dne 8204
intro 8205
mp 7755 1949 1949
intro 8207
intro 8208
mp 7757 1949 8209
intro 8210
dne 8211
mp 7755 8206 8212
intro 8213
mp 7749 1949 1949
intro 8215
intro 8216
mp 7757 1949 8217
intro 8218
dne 8219
mp 7749 8214 8220
intro 8221
mp 7758 1949 1949
intro 8223
intro 8224
mp 7760 1949 8225
intro 8226
dne 8227
mp 7758 8222 8228
intro 8229
mp 302 1949 1949
intro 8231
intro 8232
mp 7760 1949 8233
intro 8234
dne 8235
mp 302 8230 8236
intro 8237
mp 7761 8238 1949
mp 7793 1949 8239
intro 8240
gen 8241
mp 7763 7780 8242
intro 8243
dne 8244
gen 8245
gen 8246
gen 8247
gen 8248
mp 773 7746 8249
intro 8250
= 169 127
imp 8252 89
all 8253
imp 8254 89
imp 756 7937
imp 8255 8256
all 8257
all 8258
imp 8259 89
all 8260
imp 8261 89
imp 337 8262
all 8263
= 25 17
imp 8265 89
all 8266
imp 8267 89
spec 8263 5 1949
spec 92 5 1949
mp 8268 8269 8270
intro 8271
imp 1076 8256
all 8273
all 8274
imp 8275 89
all 8276
imp 8277 89
imp 480 8278
imp 8263 8279
all 8280
imp 236 708
all 8282
all 8283
imp 8284 89
all 8285
imp 8286 89
imp 2230 8287
ind 8263
= 0 244
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
imp 242 8294
imp 8295 89
imp 6720 8296
imp 236 8297
all 8298
all 8299
spec 8285 0 1949
= 169 17
imp 8302 89
all 8303
imp 8304 89
spec 181 5 1949
= 722 0
imp 8307 89
all 8308
imp 8309 89
imp 97 6162
imp 8310 8311
spec 6175 0 6176
spec 8312 5 8313
mp 236 8314 1949
mp 2230 8315 2237
mp 8305 8306 8316
intro 8317
dne 8318
intro 8319
intro 8320
gen 8321
gen 8322
mp 8300 8301 8323
intro 8324
intro 8325
mp 8288 8289 8326
mp 337 1949 1949
imp 789 592
imp 5592 8329
all 8330
all 8331
imp 8332 89
all 8333
imp 8334 89
imp 6997 89
all 8336
imp 756 89
all 8338
imp 8339 89
= 780 244
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
imp 242 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
all 8350
spec 393 252 1949
spec 8351 127 8352
spec 8340 5 8353
imp 7054 8015
imp 850 8355
all 8356
all 8357
imp 8358 89
all 8359
imp 8360 89
* 618 252
s 8362
= 169 8363
imp 8364 89
all 8365
imp 8366 89
* 1 8363
+ 8368 17
= 5 8369
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
imp 8367 8374
imp 8375 89
imp 8135 8015
imp 740 8377
all 8378
all 8379
imp 8380 89
imp 8376 8381
imp 8382 89
imp 8383 89
all 8384
imp 7808 1459
imp 302 8386
all 8387
* 620 569
s 8389
= 169 8390
imp 8391 89
all 8392
imp 8393 89
* 1 8390
+ 8395 17
= 5 8396
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
imp 8394 8401
imp 8402 89
= 569 782
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
imp 779 8408
imp 8409 89
= 112 782
imp 8411 89
all 8412
imp 8413 89
imp 8414 89
imp 779 8415
imp 8416 89
imp 8410 8417
imp 968 8418
all 8419
all 8420
imp 8421 89
imp 8403 8422
imp 8423 89
imp 8424 89
all 8425
imp 8426 89
imp 7808 8427
imp 8388 8428
imp 2197 8429
imp 337 1908
imp 302 8431
all 8432
= 5 7573
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
imp 7572 8438
imp 8439 89
= 576 7047
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
imp 7045 8445
imp 8446 89
= 112 7047
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
imp 7045 8452
imp 8453 89
imp 8447 8454
imp 568 8455
all 8456
all 8457
imp 8458 89
imp 8440 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 7953 8464
imp 8433 8465
imp 2245 8466
all 8467
= 747 578
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
imp 575 8473
imp 8474 89
imp 8475 592
imp 568 8476
all 8477
all 8478
imp 8479 89
imp 564 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 337 8485
imp 557 8486
imp 550 8487
all 8488
all 8489
spec 608 5 1949
spec 8490 112 8491
spec 8468 17 8492
spec 8430 1 8493
mp 417 8494 1949
= 8 576
imp 8496 89
all 8497
imp 8498 89
imp 8499 1459
imp 302 8500
spec 8501 1 1949
mp 302 8502 1949
= 128 569
imp 8504 89
all 8505
imp 8506 89
= 25 252
imp 8508 89
all 8509
imp 8510 89
imp 7804 108
imp 8511 8512
spec 125 1 1949
spec 124 112 8514
spec 8513 252 8515
mp 421 8516 1949
mp 8507 8517 1949
mp 7953 8503 8518
intro 8519
intro 8520
gen 8521
mp 428 8495 8522
= 6145 127
imp 8524 89
all 8525
imp 8526 89
imp 6158 108
imp 7194 8528
spec 124 569 8514
spec 8529 112 8530
* 618 576
s 8532
= 7 8533
imp 8534 89
all 8535
imp 8536 89
* 1 8533
+ 8538 5
= 747 8539
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
imp 8537 8544
imp 8545 89
= 8 747
imp 8547 89
all 8548
imp 8549 89
imp 8546 8550
= 8 780
imp 8552 89
all 8553
imp 8554 89
imp 789 8555
all 8556
= 8 1231
imp 8558 89
all 8559
imp 8560 89
imp 7561 8561
all 8562
all 8563
spec 613 569 1949
spec 8564 252 8565
spec 8557 17 8566
spec 8551 1 8567
mp 6997 8568 1949
mp 8499 8531 8569
mp 8527 8570 1949
mp 421 8523 8571
imp 7077 8417
imp 1754 8573
all 8574
all 8575
imp 8576 89
all 8577
imp 8578 89
spec 8577 1 1949
= 5 252
imp 8581 89
= 722 576
imp 8583 89
all 8584
imp 8585 89
= 569 7674
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
imp 7673 8591
imp 8592 89
= 127 7674
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
imp 7673 8598
imp 8599 89
imp 8593 8600
imp 8586 8601
= 252 7047
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
imp 7045 8607
imp 8608 89
imp 8447 8609
imp 1507 8610
all 8611
spec 8612 5 1949
spec 8602 1 8613
mp 740 8614 1949
* 356 1231
s 8616
= 7 8617
imp 8618 89
all 8619
imp 8620 89
* 1 8617
+ 8622 5
= 1909 8623
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
imp 8621 8628
imp 8629 89
imp 8630 8593
imp 8586 8631
imp 7101 8447
imp 1507 8633
all 8634
spec 8635 5 1949
spec 8632 1 8636
mp 740 8637 1949
mp 7054 8638 1949
mp 8135 8615 8639
intro 8640
= 25 569
imp 8642 89
all 8643
imp 8644 89
spec 7197 252 7198
spec 7204 252 7205
mp 850 8647 1949
mp 8645 8646 8648
mp 8582 8649 1949
mp 740 8641 8650
mp 8015 1949 8651
intro 8652
* 6 747
s 8654
= 169 8655
imp 8656 89
all 8657
imp 8658 89
* 1 8655
+ 8660 17
= 127 8661
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
imp 8659 8666
imp 8667 89
subst 1538 5 252 1949 2273
* 846 780
s 8670
= 7 8671
imp 8672 89
all 8673
imp 8674 89
* 1 8671
+ 8676 5
= 1231 8677
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
imp 8675 8682
imp 8683 89
* 1750 747
s 8685
= 7 8686
imp 8687 89
all 8688
imp 8689 89
* 1 8686
+ 8691 5
= 127 8692
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
imp 8690 8697
imp 8698 89
= 619 8671
imp 8700 89
all 8701
imp 8702 89
+ 8676 127
= 1231 8704
imp 8705 89
all 8706
imp 8707 89
imp 8708 89
imp 8703 8709
imp 8710 89
* 1750 1231
s 8712
= 1475 8713
imp 8714 89
all 8715
imp 8716 89
* 1 8713
+ 8718 252
= 1909 8719
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
imp 8717 8724
imp 8725 89
= 7 8713
imp 8727 89
all 8728
imp 8729 89
+ 8718 5
= 1909 8731
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
imp 8730 8736
imp 8737 89
imp 8738 5854
imp 8726 8739
* 1467 1909
s 8741
= 169 8742
imp 8743 89
all 8744
imp 8745 89
* 1 8742
+ 8747 17
= 2450 8748
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
imp 8746 8753
imp 8754 89
= 7 8742
imp 8756 89
all 8757
imp 8758 89
+ 8747 5
= 2450 8760
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
imp 8759 8765
imp 8766 89
imp 8767 104
imp 8755 8768
all 8769
* 356 2450
s 8771
= 169 8772
imp 8773 89
all 8774
imp 8775 89
* 1 8772
+ 8777 17
= 2524 8778
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
imp 8776 8783
imp 8784 89
= 7 8772
imp 8786 89
all 8787
imp 8788 89
+ 8777 5
= 2524 8790
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
imp 8789 8795
imp 8796 89
imp 8797 104
imp 8785 8798
all 8799
all 8800
= 2633 519
imp 8802 89
all 8803
imp 8804 89
imp 8805 89
imp 517 8806
imp 8807 89
= 2633 674
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 673 8813
imp 8814 89
imp 8815 104
imp 8808 8816
all 8817
all 8818
all 8819
spec 687 780 1949
spec 8820 747 8821
spec 8801 252 8822
spec 8770 112 8823
spec 8740 1 8824
mp 8711 8825 1949
mp 8684 8826 1949
subst 8699 112 1 8827 1949
intro 8828
* 6 1231
s 8830
= 169 8831
imp 8832 89
all 8833
imp 8834 89
* 1 8831
+ 8836 17
= 1909 8837
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
imp 8835 8842
imp 8843 89
subst 2264 252 5 8669 2266
subst 8844 5 252 8845 1949
mp 8684 8829 8846
subst 8668 252 5 8669 8847
mp 8015 1949 8848
intro 8849
mp 8582 8653 8850
intro 8851
dne 8852
intro 8853
intro 8854
gen 8855
gen 8856
mp 8358 8580 8857
intro 8858
intro 8859
mp 8380 1949 1949
intro 8861
intro 8862
mp 8382 1949 8863
intro 8864
dne 8865
mp 8380 8860 8866
intro 8867
mp 8376 1949 1949
intro 8869
intro 8870
mp 8382 1949 8871
intro 8872
dne 8873
mp 8376 8868 8874
intro 8875
mp 8383 8876 1949
mp 8579 1949 8877
intro 8878
gen 8879
mp 8385 8572 8880
intro 8881
dne 8882
mp 8361 1949 8883
intro 8884
gen 8885
mp 8337 8354 8886
intro 8887
dne 8888
mp 8335 1949 8889
intro 8890
gen 8891
mp 8261 8328 8892
intro 8893
dne 8894
intro 8895
= 25 168
imp 8897 89
all 8898
imp 8899 89
imp 186 108
imp 8900 8901
spec 124 193 8514
spec 8902 17 8903
spec 102 1 1949
mp 102 8904 8905
mp 480 8906 1949
mp 337 8896 8907
intro 8908
intro 8909
gen 8910
mp 8281 8327 8911
mp 8264 8272 8912
intro 8913
intro 8914
intro 8915
gen 8916
gen 8917
gen 8918
gen 8919
mp 721 8251 8920
intro 8921
+ 527 5
= 8923 252
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
imp 673 8928
imp 8929 89
+ 527 17
= 8931 252
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
imp 517 8936
imp 8937 89
= 722 8363
imp 8939 89
all 8940
imp 8941 89
* 8363 1
+ 8943 112
= 8944 569
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
imp 8942 8949
imp 8950 89
= 7 8363
imp 8952 89
all 8953
imp 8954 89
+ 8943 5
= 8956 569
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
imp 8955 8961
imp 8962 89
imp 8963 5690
imp 8951 8964
* 8390 1
+ 8966 17
= 8967 576
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
imp 8394 8972
imp 8973 89
= 7 8390
imp 8975 89
all 8976
imp 8977 89
+ 8966 5
= 8979 576
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
imp 8978 8984
imp 8985 89
imp 8986 104
imp 8974 8987
all 8988
= 644 747
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
imp 643 8994
imp 8995 89
= 362 747
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
imp 360 9001
imp 9002 89
imp 9003 104
imp 8996 9004
all 9005
all 9006
spec 663 127 1949
spec 9007 237 9008
spec 8989 5 9009
spec 8965 1 9010
+ 8368 5
= 569 9012
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
imp 8955 9017
imp 9018 89
imp 9019 8963
* 571 1
+ 9021 5
= 9022 576
imp 9023 89
all 9024
imp 9025 89
imp 9026 89
imp 575 9027
imp 9028 89
imp 585 9029
all 9030
= 747 244
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
imp 242 9036
imp 9037 89
= 376 747
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
imp 242 9043
imp 9044 89
imp 9038 9045
all 9046
all 9047
spec 668 127 1949
spec 9048 112 9049
spec 9031 17 9050
spec 9020 5 9051
mp 526 9052 1949
mp 8938 9011 9053
spec 9020 1 9051
mp 681 9055 1949
mp 8930 9054 9056
intro 9057
intro 9058
gen 9059
gen 9060
gen 9061
gen 9062
gen 9063
mp 688 8922 9064
intro 9065
mp 242 1949 1949
intro 9067
intro 9068
mp 250 1949 9069
intro 9070
dne 9071
mp 242 1949 9072
mp 248 1949 1949
intro 9074
intro 9075
mp 250 1949 9076
intro 9077
dne 9078
spec 8933 1 1949
* 485 5
+ 9081 17
= 9082 1
refl 127
law 9084
subst 1460 127 244 1949 9085
= 9082 42
= 527 518
spec 66 238 1949
spec 9088 1 9089
refl 376
law 9091
subst 9087 375 243 9090 9092
subst 9083 244 127 9086 9093
mp 377 9080 9094
intro 9095
mp 8935 1949 9096
intro 9097
gen 9098
mp 247 9079 9099
intro 9100
dne 9101
mp 380 9073 9102
intro 9103
intro 9104
gen 9105
gen 9106
gen 9107
gen 9108
mp 669 9066 9109
intro 9110
imp 630 89
all 9112
+ 625 17
= 626 9114
= 5395 8069
= 127 112
imp 9116 9117
+ 1 252
= 9119 13
= 252 5
imp 9120 9121
all 9122
spec 46 112 1949
spec 9123 17 9124
spec 9118 625 9125
+ 5965 127
= 9127 1
+ 1092 112
+ 5965 112
= 9129 9130
imp 337 5690
imp 121 9132
spec 214 5 1949
spec 9133 1 9134
= 722 620
imp 9136 89
all 9137
imp 9138 89
= 619 846
imp 9140 89
all 9141
imp 9142 89
+ 988 112
= 9144 569
+ 1092 127
= 9146 569
imp 9147 204
imp 9145 9148
imp 9143 9149
= 1475 1750
imp 9151 89
all 9152
imp 9153 89
+ 1511 127
= 9155 576
+ 5594 252
= 9157 576
imp 9158 204
imp 9156 9159
imp 9154 9160
all 9161
= 4305 1467
imp 9163 89
all 9164
imp 9165 89
+ 2134 252
= 9167 747
* 1750 1
+ 9169 17
= 9170 747
imp 9171 204
imp 9168 9172
imp 9166 9173
all 9174
all 9175
= 619 1786
imp 9177 89
all 9178
imp 9179 89
+ 1684 112
= 9181 780
+ 1686 17
= 9183 780
imp 9184 204
imp 9182 9185
imp 9180 9186
all 9187
all 9188
all 9189
= 626 1231
= 629 1231
imp 9192 204
imp 9191 9193
imp 624 9194
all 9195
all 9196
all 9197
all 9198
spec 638 252 1949
spec 9199 127 9200
spec 9190 17 9201
spec 9176 112 9202
spec 9162 1 9203
spec 9150 5 9204
mp 9139 9205 1949
mp 630 9206 1949
mp 627 9207 1949
mp 108 9135 9208
= 1475 846
imp 9210 89
all 9211
imp 9212 89
= 9127 569
= 9129 569
imp 9215 337
imp 9214 9216
imp 9213 9217
= 4305 1750
imp 9219 89
all 9220
imp 9221 89
+ 1511 252
= 9223 576
+ 5594 127
= 9225 576
imp 9226 204
imp 9224 9227
imp 9222 9228
all 9229
= 2981 1467
imp 9231 89
all 9232
imp 9233 89
+ 2134 569
= 9235 747
imp 9236 9172
imp 9234 9237
all 9238
all 9239
spec 9190 112 9201
spec 9240 17 9241
spec 9230 5 9242
spec 9218 1 9243
mp 624 9244 1949
mp 627 9245 1949
mp 630 9246 1949
mp 204 9209 9247
subst 1538 5 1 9248 2273
subst 1429 1 5 9249 5515
refl 9114
law 9251
subst 9131 5 1 9250 9252
= 1 9144
refl 629
law 9255
subst 9254 629 252 1949 9256
subst 2270 629 9114 9253 9257
subst 9128 252 9114 9258 1949
mp 9115 9126 9259
mp 5853 1949 9260
intro 9261
gen 9262
mp 9113 1949 9263
intro 9264
dne 9265
mp 37 1949 9266
intro 9267
gen 9268
mp 647 1949 9269
intro 9270
dne 9271
intro 9272
mp 655 1949 1949
intro 9274
intro 9275
mp 657 1949 9276
intro 9277
dne 9278
mp 655 9273 9279
intro 9280
mp 360 1949 1949
intro 9282
intro 9283
mp 657 1949 9284
intro 9285
dne 9286
mp 360 9281 9287
intro 9288
mp 658 9289 1949
intro 9290
mp 648 1949 1949
intro 9292
intro 9293
mp 650 1949 9294
intro 9295
dne 9296
mp 648 9291 9297
intro 9298
mp 643 1949 1949
intro 9300
intro 9301
mp 650 1949 9302
intro 9303
dne 9304
mp 643 9299 9305
intro 9306
mp 651 9307 1949
intro 9308
intro 9309
gen 9310
gen 9311
gen 9312
gen 9313
mp 664 9111 9314
intro 9315
s 9127
+ 9317 1
= 9318 9127
imp 9319 89
all 9320
imp 9321 89
spec 181 626 1949
+ 9144 1
= 9324 9127
imp 9325 89
all 9326
imp 9327 89
= 9318 9144
imp 9329 89
all 9330
imp 9331 89
+ 6333 252
s 9333
+ 9334 1
+ 5450 127
= 9335 9336
imp 9337 89
all 9338
imp 9339 89
+ 9336 1
= 9341 5
imp 9342 89
all 9343
imp 9344 89
= 9335 5
imp 9346 89
all 9347
imp 9348 89
imp 9345 9349
imp 9340 9350
* 1750 127
+ 9352 569
s 9353
+ 9354 1
= 9355 17
imp 9356 89
all 9357
imp 9358 89
= 9355 5
imp 9360 89
all 9361
imp 9362 89
imp 108 9363
imp 9359 9364
all 9365
s 626
spec 125 9367 1949
spec 9366 629 9368
spec 9351 626 9369
+ 5965 620
+ 9371 1
= 9372 9144
imp 9373 89
all 9374
imp 9375 89
= 9318 9371
imp 9377 89
all 9378
imp 9379 89
+ 6333 846
= 9335 9381
imp 9382 89
all 9383
imp 9384 89
+ 9381 1
= 9386 5
imp 9387 89
all 9388
imp 9389 89
imp 9390 9349
imp 9385 9391
+ 625 618
spec 9366 9393 9368
spec 9392 629 9394
+ 5965 618
+ 9396 1
= 9397 9371
imp 9398 89
all 9399
imp 9400 89
= 9318 9396
imp 9402 89
all 9403
imp 9404 89
+ 6333 620
= 9335 9406
imp 9407 89
all 9408
imp 9409 89
+ 9406 1
= 9411 5
imp 9412 89
all 9413
imp 9414 89
imp 9415 9349
imp 9410 9416
+ 625 356
spec 9366 9418 9368
spec 9417 9393 9419
= 9367 9418
= 9317 1
imp 9422 9349
spec 110 9367 1949
spec 9423 9418 9424
= 1 9396
addS 625 112
law 9427
refl 9418
law 9429
subst 9426 9418 9367 9428 9430
mp 9421 9425 9431
mp 9405 9420 9432
+ 5965 1
= 9434 5965
imp 9435 89
all 9436
imp 9437 89
+ 6333 1
= 9439 6333
imp 9440 89
all 9441
imp 9442 89
= 1475 5
imp 9444 89
all 9445
imp 9446 89
+ 6333 5
= 9411 9448
imp 9449 89
all 9450
imp 9451 89
imp 9447 9452
imp 9443 9453
+ 9352 1
= 9455 9352
imp 9456 89
all 9457
imp 9458 89
+ 9352 17
+ 9460 1
+ 9352 5
= 9461 9462
imp 9463 89
all 9464
imp 9465 89
imp 108 9466
imp 9459 9467
all 9468
+ 7375 1
= 9470 112
imp 9471 89
all 9472
imp 9473 89
+ 7375 17
+ 9475 1
= 9476 135
imp 9477 89
all 9478
imp 9479 89
imp 108 9480
imp 9474 9481
all 9482
all 9483
spec 144 625 1949
spec 9484 625 9485
spec 9469 356 9486
spec 9454 618 9487
spec 92 625 1949
mp 9438 9488 9489
mp 624 9490 1949
mp 9401 9433 9491
mp 9380 9395 9492
+ 988 1
= 9494 9144
imp 9495 89
all 9496
imp 9497 89
= 9372 988
imp 9499 89
all 9500
imp 9501 89
= 9386 5450
imp 9503 89
all 9504
imp 9505 89
= 5451 5
imp 9507 89
all 9508
imp 9509 89
imp 9510 9390
imp 9506 9511
+ 9352 1750
+ 9513 1
= 9514 17
imp 9515 89
all 9516
imp 9517 89
= 9514 5
imp 9519 89
all 9520
imp 9521 89
imp 108 9522
imp 9518 9523
all 9524
spec 125 9393 1949
spec 9525 628 9526
spec 9512 629 9527
* 620 168
+ 9529 1
= 9530 988
imp 9531 89
all 9532
imp 9533 89
= 9372 9529
imp 9535 89
all 9536
imp 9537 89
* 846 356
= 9386 9539
imp 9540 89
all 9541
imp 9542 89
+ 9539 1
= 9544 5
imp 9545 89
all 9546
imp 9547 89
imp 9548 9390
imp 9543 9549
* 618 6
spec 9525 9551 9526
spec 9550 628 9552
= 9393 9551
= 9371 1
imp 9555 9390
spec 110 9393 1949
spec 9556 9551 9557
= 1 9529
mulS 618 5
law 9560
refl 9551
law 9562
subst 9559 9551 9393 9561 9563
mp 9554 9558 9564
mp 9538 9553 9565
= 9544 1511
imp 9567 89
all 9568
imp 9569 89
imp 6162 9570
imp 6332 9571
= 2981 1750
imp 9573 89
all 9574
imp 9575 89
= 5464 2134
imp 9577 89
all 9578
imp 9579 89
imp 108 9580
imp 9576 9581
all 9582
= 2735 112
imp 9584 89
all 9585
imp 9586 89
* 1467 17
+ 9588 1
= 9589 148
imp 9590 89
all 9591
imp 9592 89
imp 108 9593
imp 9587 9594
all 9595
all 9596
spec 157 618 1949
spec 9597 618 9598
spec 9583 6 9599
spec 9572 1 9600
mp 6328 9601 6366
mp 186 9602 1949
mp 9534 9566 9603
mp 9502 9528 9604
= 629 629
spec 9496 17 1949
mp 9606 9607 9256
intro 9608
mp 9498 9605 9609
mp 9376 9493 9610
mp 9332 9370 9611
= 629 626
= 9144 1
imp 9614 9345
spec 110 629 1949
spec 9615 626 9616
= 1 9127
refl 626
law 9619
subst 9618 626 252 1949 9620
subst 9614 252 626 9621 1949
mp 9613 9617 9622
mp 9328 9612 9623
mp 9322 9323 9624
intro 9625
imp 204 89
spec 616 1 1949
spec 615 5 9628
mp 9627 9629 1949
mp 186 9626 9630
intro 9631
dne 9632
intro 9633
intro 9634
intro 9635
gen 9636
gen 9637
gen 9638
gen 9639
gen 9640
gen 9641
mp 639 9316 9642
intro 9643
imp 1429 89
spec 210 1 1949
spec 209 5 9646
imp 345 337
spec 206 5 1949
spec 9648 1 9649
mp 200 9650 1949
mp 204 9647 9651
imp 5690 121
spec 110 5 1949
spec 9653 1 9654
subst 1429 1 5 1949 5515
mp 104 9655 9656
mp 108 1949 9657
intro 9658
mp 9645 9652 9659
intro 9660
gen 9661
gen 9662
mp 617 9644 9663
intro 9664
+ 5 243
= 9666 127
spec 8509 243 1949
* 5 485
+ 17 9669
= 9670 1
= 25 42
spec 15 5 1949
spec 9672 243 9673
subst 9671 244 127 9086 9674
mp 9667 9668 9675
intro 9676
mp 8511 1949 9677
intro 9678
gen 9679
mp 247 9079 9680
intro 9681
dne 9682
intro 9683
gen 9684
gen 9685
gen 9686
gen 9687
mp 614 9665 9688
intro 9689
= 7 127
imp 9691 89
all 9692
imp 9693 89
* 6 252
s 9695
* 9696 1
* 8363 17
s 9698
= 9697 9699
imp 9700 89
all 9701
imp 9702 89
imp 9694 9703
all 9704
imp 9705 89
all 9706
imp 204 425
imp 302 9708
all 9709
* 6 569
s 9711
* 9712 1
* 6984 17
s 9714
= 9713 9715
imp 9716 89
all 9717
imp 9718 89
imp 480 9719
all 9720
imp 9721 89
all 9722
imp 9723 89
imp 9710 9724
imp 417 9725
spec 499 17 1949
spec 9726 5 9727
mp 550 9728 1949
mp 557 9729 1949
+ 8368 112
= 5 9731
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
imp 8942 9736
imp 9737 89
imp 756 8015
imp 740 9739
all 9740
all 9741
imp 9742 89
imp 9738 9743
imp 9744 89
imp 9745 89
all 9746
imp 9747 89
s 9081
* 484 252
+ 9750 17
* 9749 9751
+ 252 9752
= 9753 519
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
imp 517 9758
imp 9759 89
* 8390 112
s 9761
* 8389 576
+ 9763 127
* 9762 9764
+ 576 9765
= 9766 578
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
imp 575 9771
imp 9772 89
imp 585 9773
imp 568 9774
all 9775
all 9776
imp 9777 89
imp 9760 9778
imp 9779 89
s 375
* 237 127
+ 9782 5
* 9781 9783
+ 127 9784
spec 9746 9785 1949
= 25 484
imp 9787 89
all 9788
imp 9789 89
imp 121 7203
spec 175 5 1949
spec 9791 237 9792
= 128 484
imp 9794 89
all 9795
imp 9796 89
= 25 127
imp 9798 89
all 9799
imp 9800 89
= 113 252
imp 9802 89
all 9803
imp 9804 89
imp 7804 121
imp 9805 9806
= 128 17
imp 9808 89
all 9809
imp 9810 89
imp 108 692
imp 9811 9812
all 9813
spec 125 5 1949
spec 9814 112 9815
spec 9807 237 9816
mp 9801 9817 1949
+ 6882 1
= 9819 484
imp 9820 89
all 9821
imp 9822 89
= 128 6882
imp 9824 89
all 9825
imp 9826 89
* 51 252
= 7800 9828
imp 9829 89
all 9830
imp 9831 89
+ 9828 1
= 9833 5
imp 9834 89
all 9835
imp 9836 89
imp 9837 7804
imp 9832 9838
= 7812 17
imp 9840 89
all 9841
imp 9842 89
imp 108 7816
imp 9843 9844
all 9845
spec 125 112 1949
spec 9846 6460 9847
spec 9839 237 9848
= 112 6460
imp 5854 7804
spec 110 112 1949
spec 9851 6460 9852
= 1 6882
spec 56 112 1949
refl 6460
law 9856
subst 9854 6460 112 9855 9857
mp 9850 9853 9858
mp 9827 9849 9859
= 128 127
imp 9861 89
all 9862
imp 9863 89
= 289 356
imp 9865 89
all 9866
imp 9867 89
= 289 618
imp 9869 89
all 9870
imp 9871 89
= 9833 625
imp 9873 89
all 9874
imp 9875 89
imp 7804 9876
imp 9872 9877
= 289 620
imp 9879 89
all 9880
imp 9881 89
+ 2400 1
= 9883 988
imp 9884 89
all 9885
imp 9886 89
imp 108 9887
imp 9882 9888
all 9889
= 9883 148
imp 9891 89
all 9892
imp 9893 89
imp 108 9894
imp 550 9895
all 9896
all 9897
spec 157 51 1949
spec 9898 168 9899
spec 9890 112 9900
spec 9878 112 9901
spec 293 17 1949
mp 9868 9902 9903
spec 92 112 1949
mp 9864 9904 9905
mp 9823 9860 9906
mp 9797 9818 9907
mp 9790 9793 9908
mp 517 1949 9909
* 1 9783
+ 9911 127
* 9912 238
+ 9913 5
= 9785 9914
spec 9755 9912 1949
s 527
* 9917 9751
+ 252 9918
* 1 9751
+ 9920 252
* 9921 485
+ 9922 17
= 9919 9923
s 8943
* 8362 569
+ 9926 5
* 9925 9927
+ 569 9928
* 1 9927
+ 9930 569
* 9931 8363
+ 9932 5
= 9929 9933
all 9934
s 8966
* 8389 17
+ 9937 5
* 9936 9938
+ 17 9939
* 1 9938
+ 9941 17
* 9942 8390
+ 9943 5
= 9940 9944
all 9945
all 9946
spec 512 237 1949
spec 9947 127 9948
spec 9935 5 9949
spec 9924 1 9950
mp 9915 9916 9951
intro 9952
mp 9757 9910 9953
intro 9954
mp 9760 1949 9955
= 9021 9765
imp 9957 89
all 9958
imp 9959 89
* 7536 1
= 9961 5
imp 9962 89
all 9963
imp 9964 89
+ 747 5
= 9966 7573
imp 9967 89
all 9968
imp 9969 89
imp 9970 89
imp 7572 9971
imp 9972 89
imp 9965 9973
imp 7580 9974
+ 9926 112
* 9699 9976
= 169 7582
imp 9978 89
all 9979
imp 9980 89
+ 7587 17
= 780 9982
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
imp 9981 9987
imp 9988 89
* 7582 1
= 9990 5
imp 9991 89
all 9992
imp 9993 89
+ 780 5
= 9995 9982
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
imp 9981 10000
imp 10001 89
imp 9994 10002
imp 9989 10003
all 10004
= 169 8143
imp 10006 89
all 10007
imp 10008 89
+ 8148 17
= 1231 10010
imp 10011 89
all 10012
imp 10013 89
imp 10014 89
imp 10009 10015
imp 10016 89
* 8143 1
= 10018 5
imp 10019 89
all 10020
imp 10021 89
+ 1231 5
= 10023 10010
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
imp 10009 10028
imp 10029 89
imp 10022 10030
imp 10017 10031
all 10032
all 10033
= 1909 519
imp 10035 89
all 10036
imp 10037 89
imp 10038 89
imp 517 10039
imp 10040 89
+ 1909 5
= 10042 519
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
imp 517 10047
imp 10048 89
imp 531 10049
imp 10041 10050
all 10051
all 10052
all 10053
spec 545 569 1949
spec 10054 252 10055
spec 10034 5 10056
spec 10005 1 10057
spec 9975 9977 10058
mp 585 10059 1949
= 9021 9762
imp 10061 89
all 10062
imp 10063 89
* 846 576
s 10065
* 10066 127
s 10067
= 9961 10068
imp 10069 89
all 10070
imp 10071 89
* 10068 5
= 9961 10073
imp 10074 89
all 10075
imp 10076 89
imp 10072 10077
= 9990 17
imp 10079 89
all 10080
imp 10081 89
= 9990 69
imp 10083 89
all 10084
imp 10085 89
imp 10082 10086
all 10087
spec 322 9696 1949
spec 10088 9699 10089
spec 10078 9976 10090
= 7 569
imp 10092 89
all 10093
imp 10094 89
* 6 576
s 10096
* 10097 1
= 10098 10068
imp 10099 89
all 10100
imp 10101 89
imp 10095 10102
spec 10103 5 1949
mp 568 10104 1949
mp 10064 10091 10105
mp 9960 10060 10106
intro 10107
intro 10108
gen 10109
gen 10110
mp 9777 9956 10111
intro 10112
mp 9780 9786 10113
intro 10114
mp 9748 1949 10115
intro 10116
gen 10117
mp 9707 9730 10118
intro 10119
dne 10120
intro 10121
intro 10122
intro 10123
gen 10124
gen 10125
gen 10126
gen 10127
mp 609 9690 10128
intro 10129
mp 517 1949 1949
intro 10131
intro 10132
mp 525 1949 10133
intro 10134
dne 10135
mp 517 1949 10136
mp 523 1949 1949
intro 10138
intro 10139
mp 525 1949 10140
intro 10141
dne 10142
+ 569 17
= 10144 9731
imp 10145 89
all 10146
imp 10147 89
= 8943 17
imp 10149 89
all 10150
+ 576 112
+ 8395 127
= 10152 10153
imp 10154 89
all 10155
imp 10156 89
* 8 8363
+ 10158 112
= 10144 10159
spec 10155 8 1949
* 18 8390
+ 10162 127
= 8069 10163
* 5 8363
+ 10165 112
refl 569
law 10167
subst 3136 569 10166 1949 10168
* 17 8390
+ 10170 127
+ 10171 1
= 10172 10163
* 8390 5
= 1 10174
refl 8943
law 10176
subst 10175 8943 17 1949 10177
subst 1677 17 8943 10178 2306
+ 10171 10174
= 10180 1
* 1 4037
* 5 4037
+ 253 112
+ 10183 10184
+ 5 10185
+ 2308 10186
+ 10182 10187
+ 1 10188
= 1 10163
= 10163 1
+ 10183 253
+ 5 10192
+ 2308 10193
+ 10182 10194
+ 1 10195
+ 10196 112
* 5 2037
* 17 2037
+ 10199 5855
+ 17 10200
+ 894 10201
+ 10198 10202
+ 5 10203
+ 10204 127
= 10205 1
+ 10195 112
+ 1 10207
+ 10203 127
+ 5 10209
= 10210 8
= 10209 1
+ 10194 112
+ 10182 10213
+ 10202 127
+ 10198 10215
+ 10198 1
= 10216 10217
= 10215 1
+ 10193 112
+ 2308 10220
+ 10201 127
+ 894 10222
+ 894 1
= 10223 10224
= 10222 1
+ 10192 112
+ 5 10227
+ 10200 127
+ 17 10229
= 10230 25
+ 10200 1
+ 5855 1
+ 10199 10233
= 10232 10234
* 569 576
* 112 10236
+ 10237 5
+ 10238 1
+ 10237 8
= 10239 10240
all 10241
spec 23 10183 1949
spec 10242 253 10243
spec 10235 112 10244
refl 10228
law 10246
subst 10231 10227 10185 10245 10247
+ 10201 1
+ 17 10232
= 10249 10250
+ 112 8
= 159 10252
all 10253
spec 23 5 1949
spec 10254 10192 10255
spec 10251 112 10256
subst 10226 10228 10186 10248 10257
refl 10221
law 10259
subst 10225 10220 10186 10258 10260
+ 10202 1
+ 894 10249
= 10262 10263
* 17 576
+ 10265 5
+ 10266 1
+ 10265 8
= 10267 10268
all 10269
spec 23 2308 1949
spec 10270 10193 10271
spec 10264 112 10272
subst 10219 10221 10187 10261 10273
refl 10214
law 10275
subst 10218 10213 10187 10274 10276
+ 10203 1
+ 10198 10262
= 10278 10279
* 17 10236
+ 10281 5
+ 10282 1
+ 10281 8
= 10283 10284
all 10285
spec 23 10182 1949
spec 10286 10194 10287
spec 10280 112 10288
subst 10212 10214 10188 10277 10289
refl 10208
law 10291
subst 10211 10207 10188 10290 10292
+ 10204 1
+ 5 10278
= 10294 10295
spec 23 1 1949
spec 22 10195 10297
spec 10296 112 10298
subst 10206 10208 10189 10293 10299
= 10163 5395
= 10162 1
+ 4037 252
+ 51 10303
* 13 10304
+ 5 17
+ 2037 569
+ 51 10307
* 10306 10308
= 10309 1
+ 10182 2308
+ 1 10311
+ 10312 10193
+ 10198 894
+ 5 10314
+ 10315 10201
= 10316 1
+ 10311 10193
+ 1 10318
+ 10314 10201
+ 5 10320
= 10321 8
+ 10314 1
+ 10198 10224
= 10323 10324
spec 10286 2308 10287
spec 10325 10193 10326
refl 10319
law 10328
subst 10322 10318 10195 10327 10329
+ 10315 1
+ 5 10323
= 10331 10332
spec 22 10311 10297
spec 10333 10193 10334
subst 10317 10319 10196 10330 10335
* 1 10304
* 5 10304
+ 10337 10338
* 5 10308
* 17 10308
+ 10340 10341
= 10342 1
+ 10312 10338
+ 10315 10341
= 10345 10331
= 10341 1
* 5 51
* 5 10303
+ 10348 10349
* 17 51
* 17 10307
+ 10351 10352
= 10353 1
+ 5 10349
+ 17 10352
= 10356 25
+ 2037 1
* 17 10358
+ 10199 70
= 10359 10360
* 112 8
+ 148 311
= 10362 10363
all 10364
spec 74 5 1949
spec 10365 4037 10366
spec 10361 252 10367
refl 10355
law 10369
subst 10357 10349 10192 10368 10370
+ 1 10352
= 10353 10372
spec 53 5 1949
refl 10350
law 10375
subst 10373 10348 5 10374 10376
subst 10354 10355 10193 10371 10377
* 17 289
+ 10351 70
= 10379 10380
spec 10365 51 10366
spec 10381 10303 10382
subst 10347 10350 10193 10378 10383
refl 10344
law 10385
subst 10346 10338 10193 10384 10386
+ 1 10341
= 10342 10388
= 10340 1
* 1 10303
+ 52 10391
* 5 10307
+ 10348 10393
= 10394 1
+ 1 10391
+ 5 10393
= 10397 8
* 5 10358
+ 10198 59
= 10399 10400
spec 74 1 1949
spec 73 4037 10402
spec 10401 252 10403
refl 10396
law 10405
subst 10398 10391 10311 10404 10406
+ 1 10393
= 10394 10408
spec 53 1 1949
refl 10392
law 10411
subst 10409 52 1 10410 10412
subst 10395 10396 10312 10407 10413
* 5 289
+ 10348 59
= 10415 10416
spec 73 51 10402
spec 10417 10303 10418
subst 10390 10392 10312 10414 10419
refl 10339
law 10421
subst 10389 10337 10312 10420 10422
subst 10343 10344 10313 10387 10423
* 10306 1
+ 59 70
= 10425 10426
spec 80 1 1949
spec 79 5 10428
spec 10427 10304 10429
subst 10310 10339 10313 10424 10430
subst 10310 10313 10196 10336 10431
* 13 8363
* 10306 8390
= 10434 10425
= 8390 1
+ 10303 51
+ 10307 51
= 10438 1
+ 51 252
+ 4037 10440
+ 2037 289
+ 51 10358
= 10442 10443
+ 10236 8
+ 10236 1
+ 5 10446
= 10445 10447
all 10448
spec 34 4037 1949
spec 10449 51 10450
spec 10444 252 10451
+ 252 51
+ 4037 10453
+ 569 51
+ 2037 10455
= 10456 10358
+ 1 569
= 7812 10458
spec 15 252 1949
spec 10459 51 10460
refl 10454
law 10462
subst 10457 10453 10440 10461 10463
+ 10307 1
+ 2037 7812
= 10465 10466
+ 10236 5
+ 10468 1
= 10469 10445
all 10470
spec 23 4037 1949
spec 10471 252 10472
spec 10467 51 10473
subst 10439 10454 10441 10464 10474
subst 10439 10441 10304 10452 10475
s 10303
= 1 10438
+ 10303 0
s 10479
+ 10307 0
s 10481
= 10482 193
add0 10303
law 10484
refl 10480
law 10486
subst 10483 10479 10303 10485 10487
addS 10303 0
law 10489
subst 10439 10480 10477 10488 10490
refl 10437
law 10492
subst 10478 10437 10477 10491 10493
= 8390 193
= 8389 1
* 5361 252
* 10440 569
= 10498 1
+ 252 4037
spec 10459 4037 10460
+ 9828 4037
* 51 569
+ 10503 2037
+ 1 2037
= 10504 10505
spec 56 252 1949
refl 10502
law 10508
subst 10506 9828 252 10507 10509
* 10440 1
+ 55 1148
= 10511 10512
spec 5387 127 5388
spec 10513 252 10514
subst 10499 10502 10500 10510 10515
subst 10499 10500 10303 10501 10516
= 8389 5767
= 620 1
= 7800 9119
spec 15 127 1949
spec 10520 51 10521
= 1 10453
= 10453 1
+ 252 0
s 10525
= 10526 193
add0 127
law 10528
refl 5405
law 10530
subst 10527 5404 127 10529 10531
addS 127 0
law 10533
subst 10524 5405 618 10532 10534
refl 5399
law 10536
subst 10523 5399 618 10535 10537
subst 10519 5399 5361 10522 10538
refl 8362
law 10540
subst 10518 618 5361 10539 10541
subst 10496 10497 10303 10517 10542
refl 8363
law 10544
subst 10495 8362 10303 10543 10545
subst 10436 10477 10437 10494 10546
subst 10436 10437 10304 10476 10547
refl 10433
law 10549
subst 10435 8363 10304 10548 10550
= 10162 8395
spec 9672 1 9673
refl 10158
law 10554
subst 10552 8 13 10553 10555
subst 10302 10433 10305 10551 10556
subst 10302 10305 10196 10432 10557
refl 10159
law 10559
subst 10301 10158 10196 10558 10560
subst 10191 10197 10189 10300 10561
subst 10190 10159 10189 10562 10560
+ 10186 10312
+ 5855 127
+ 10199 10565
+ 17 10566
+ 10567 10315
= 10568 1
+ 2308 10185
+ 10182 10570
+ 1 10571
+ 5 10572
+ 894 10566
+ 10198 10574
+ 5 10575
+ 17 10576
= 10577 1
+ 5 10571
+ 1 10579
+ 17 10575
+ 5 10581
= 10582 8
= 10581 1
+ 5 10570
+ 10182 10585
+ 17 10574
+ 10198 10587
= 10588 10217
+ 17 10224
+ 894 25
= 10590 10591
+ 5 113
= 10252 10593
all 10594
spec 34 5 1949
spec 10595 2308 10596
spec 10592 10185 10597
refl 10586
law 10599
subst 10589 10585 10187 10598 10600
+ 17 10217
+ 10198 25
= 10602 10603
spec 10595 10182 10596
spec 10604 10570 10605
subst 10584 10586 10188 10601 10606
refl 10580
law 10608
subst 10583 10579 10188 10607 10609
spec 10595 1 10596
spec 32 10571 10611
subst 10578 10580 10189 10610 10612
+ 10185 10312
+ 5 10614
+ 10566 10315
+ 17 10616
= 10617 25
= 10616 1
+ 2308 10184
+ 10182 10620
+ 1 10621
+ 10183 10622
+ 894 10565
+ 10198 10624
+ 5 10625
+ 10199 10626
= 10627 1
+ 10183 10621
+ 1 10629
+ 10199 10625
+ 5 10631
= 10632 8
= 10631 1
+ 10183 10620
+ 10182 10635
+ 10199 10624
+ 10198 10637
= 10638 10217
+ 10199 10224
+ 10199 1
+ 894 10641
= 10640 10642
+ 10237 1
+ 5 10644
= 10240 10645
all 10646
spec 34 10183 1949
spec 10647 2308 10648
spec 10643 10184 10649
refl 10636
law 10651
subst 10639 10635 10570 10650 10652
+ 10199 10217
+ 10198 10641
= 10654 10655
spec 10647 10182 10648
spec 10656 10620 10657
subst 10634 10636 10571 10653 10658
refl 10630
law 10660
subst 10633 10629 10571 10659 10661
+ 10199 8
+ 5 10641
= 10663 10664
spec 10647 1 10648
spec 10665 10621 10666
subst 10628 10630 10572 10662 10667
+ 10184 10312
+ 10183 10669
+ 10565 10315
+ 10199 10671
= 10672 10641
= 10671 1
+ 2308 112
+ 10182 10675
+ 1 10676
+ 253 10677
+ 894 127
+ 10198 10679
+ 5 10680
+ 5855 10681
= 10682 1
+ 253 10676
+ 1 10684
+ 5855 10680
+ 5 10686
= 10687 8
= 10686 1
+ 253 10675
+ 10182 10690
+ 5855 10679
+ 10198 10692
= 10693 10217
+ 5855 10224
+ 894 10233
= 10695 10696
+ 4275 8
+ 4275 1
+ 5 10699
= 10698 10700
all 10701
spec 34 253 1949
spec 10702 2308 10703
spec 10697 112 10704
refl 10691
law 10706
subst 10694 10690 10620 10705 10707
+ 5855 10217
+ 10198 10233
= 10709 10710
spec 10702 10182 10703
spec 10711 10675 10712
subst 10689 10691 10621 10708 10713
refl 10685
law 10715
subst 10688 10684 10621 10714 10716
+ 5855 8
+ 5 10233
= 10718 10719
spec 10702 1 10703
spec 10720 10676 10721
subst 10683 10685 10622 10717 10722
+ 112 10312
+ 253 10724
+ 127 10315
+ 5855 10726
= 10727 10233
= 10726 1
+ 112 10311
+ 1 10730
+ 127 10314
+ 5 10732
= 10733 8
= 10732 1
+ 112 2308
+ 10182 10736
+ 127 894
+ 10198 10738
= 10739 10217
spec 5396 2308 5397
refl 10737
law 10742
subst 10740 10736 10675 10741 10743
+ 127 10217
+ 10198 128
= 10745 10746
+ 252 8
+ 5 7800
= 10748 10749
all 10750
spec 34 112 1949
spec 10751 10182 10752
spec 10747 2308 10753
subst 10735 10737 10676 10744 10754
refl 10731
law 10756
subst 10734 10730 10676 10755 10757
+ 127 8
+ 5 128
= 10759 10760
spec 10751 1 10752
spec 10761 10311 10762
subst 10729 10731 10677 10758 10763
refl 10725
law 10765
subst 10728 10724 10677 10764 10766
+ 10565 1
+ 5855 128
= 10768 10769
+ 4275 5
+ 10771 1
= 10772 10698
all 10773
spec 23 253 1949
spec 10774 112 10775
spec 10770 10312 10776
subst 10674 10725 10678 10767 10777
subst 10674 10678 10622 10723 10778
refl 10670
law 10780
subst 10673 10669 10622 10779 10781
+ 10566 1
+ 10199 10768
= 10783 10784
spec 10242 10184 10243
spec 10785 10312 10786
subst 10619 10670 10623 10782 10787
subst 10619 10623 10572 10668 10788
refl 10615
law 10790
subst 10618 10614 10572 10789 10791
+ 10567 1
+ 17 10783
= 10793 10794
spec 10254 10185 10255
spec 10795 10312 10796
subst 10569 10615 10573 10792 10797
subst 10569 10573 10189 10613 10798
+ 10186 8943
+ 10567 10174
= 10801 10793
= 10174 1
* 10304 1
* 10308 5
= 10805 1
* 10303 1
+ 55 10807
* 10307 5
+ 218 10809
= 10810 1
+ 1 10807
+ 5 10809
= 10813 8
= 10809 1
* 4037 1
+ 10816 1148
* 2037 5
+ 10818 2348
= 10819 1
+ 10182 1148
+ 10198 2348
= 10822 10217
= 2433 5767
spec 66 252 1949
spec 10824 1 10825
refl 10821
law 10827
subst 10823 1148 2308 10826 10828
+ 1 2348
= 10819 10830
= 10818 1
* 127 2308
* 252 894
= 10834 1
* 2025 252
spec 2337 252 2339
* 1965 252
* 1146 569
= 10839 5767
refl 10838
law 10841
subst 10840 1965 2025 2311 10842
= 1 10839
spec 2347 252 2354
subst 10844 10838 10833 10845 10842
subst 10835 10838 10836 10843 10846
subst 10835 10836 10182 10837 10847
* 127 1148
* 252 2348
= 10850 1148
refl 10849
law 10852
subst 10851 1148 2308 10826 10853
* 2037 1
* 252 2433
= 10855 10856
spec 2352 252 2353
spec 10857 1 10858
subst 10832 10849 10833 10854 10859
subst 10832 10833 10182 10848 10860
refl 10817
law 10862
subst 10831 10816 10182 10861 10863
subst 10820 10821 10311 10829 10864
* 10307 1
+ 10855 2433
= 10866 10867
* 10468 1
* 10236 1
+ 10870 59
= 10869 10871
all 10872
spec 80 4037 1949
spec 10873 252 10874
spec 10868 1 10875
subst 10815 10817 10311 10865 10876
refl 10812
law 10878
subst 10814 10807 10311 10877 10879
+ 1 10809
= 10810 10881
spec 56 1 1949
refl 10808
law 10884
subst 10882 55 1 10883 10885
subst 10811 10812 10312 10880 10886
* 10308 1
+ 55 10866
= 10888 10889
spec 5387 10303 5388
spec 10890 1 10891
subst 10806 10808 10312 10887 10892
= 10174 64
subst 10894 8363 10304 10548 10177
subst 10803 10804 10312 10893 10895
refl 10800
law 10897
subst 10802 8943 10312 10896 10898
+ 1 10174
= 10180 10900
= 10171 1
= 10171 5395
= 10170 1
= 10170 70
refl 10165
law 10906
subst 10905 8363 10304 10548 10907
subst 10904 10338 10193 10384 10908
refl 10166
law 10910
subst 10903 10165 10193 10909 10911
subst 10902 10220 10186 10258 10912
+ 10166 8943
refl 10914
law 10915
subst 10901 10166 10186 10913 10916
subst 10181 10800 10564 10899 10917
subst 10181 10564 10189 10799 10918
subst 10181 10189 10159 10563 10919
subst 10173 8943 17 10179 10920
subst 10164 10166 569 10169 10921
mp 10160 10161 10922
intro 10923
mp 10157 1949 10924
intro 10925
gen 10926
mp 10151 1949 10927
intro 10928
dne 10929
mp 10148 1949 10930
intro 10931
gen 10932
mp 522 10143 10933
intro 10934
dne 10935
mp 536 10137 10936
intro 10937
intro 10938
intro 10939
gen 10940
gen 10941
gen 10942
gen 10943
gen 10944
mp 546 10130 10945
intro 10946
+ 3562 17
* 723 10948
+ 112 10949
= 10950 1
* 1 5207
* 1 2293
* 112 112
* 17 10954
* 1 10955
+ 17 2293
+ 5 10957
+ 10956 10958
+ 10953 10959
+ 10952 10960
+ 64 10961
* 5 10948
+ 10963 112
* 10964 618
+ 10965 17
= 1 10966
= 10966 1
+ 10956 10957
+ 10953 10969
+ 10952 10970
+ 64 10971
+ 10972 5
* 5 5212
* 5 3563
* 127 127
* 112 10976
* 5 10977
+ 112 3563
+ 10978 10979
+ 10975 10980
+ 10974 10981
+ 2027 10982
+ 10983 17
= 10984 1
+ 10971 5
+ 64 10986
+ 10982 17
+ 2027 10988
= 10989 2368
= 10988 1
+ 10970 5
+ 10952 10992
+ 10981 17
+ 10974 10994
+ 10974 1
= 10995 10996
= 10994 1
+ 10969 5
+ 10953 10999
+ 10980 17
+ 10975 11001
+ 10975 1
= 11002 11003
= 11001 1
+ 10957 5
+ 10956 11006
+ 10979 17
+ 10978 11008
+ 10978 1
= 11009 11010
= 11008 1
+ 5 2293
+ 17 11013
+ 112 25
+ 17 113
= 11015 11016
all 10761
spec 34 17 1949
spec 11018 5 11019
spec 11017 2293 11020
+ 2293 5
+ 17 11022
+ 3563 17
+ 112 11024
= 11025 113
+ 3563 1
+ 1 3563
= 11027 11028
spec 15 2293 1949
spec 11029 5 11030
refl 11023
law 11032
subst 11026 11022 11013 11031 11033
+ 10979 1
+ 112 11027
= 11035 11036
+ 7884 1
= 11038 10759
all 11039
spec 23 17 1949
spec 11040 2293 11041
spec 11037 5 11042
subst 11012 11023 11014 11034 11043
subst 11012 11014 10958 11021 11044
refl 11007
law 11046
subst 11011 11006 10958 11045 11047
+ 10980 1
+ 10978 11035
= 11049 11050
* 252 252
* 127 11052
* 17 11053
+ 11054 5
+ 11055 1
+ 11054 8
= 11056 11057
all 11058
spec 23 10956 1949
spec 11059 10957 11060
spec 11051 5 11061
subst 11005 11007 10959 11048 11062
refl 11000
law 11064
subst 11004 10999 10959 11063 11065
+ 10981 1
+ 10975 11049
= 11067 11068
* 17 4037
+ 11070 5
+ 11071 1
+ 11070 8
= 11072 11073
all 11074
spec 23 10953 1949
spec 11075 10969 11076
spec 11069 5 11077
subst 10998 11000 10960 11066 11078
refl 10993
law 11080
subst 10997 10992 10960 11079 11081
+ 10982 1
+ 10974 11067
= 11083 11084
* 17 854
+ 11086 5
+ 11087 1
+ 11086 8
= 11088 11089
all 11090
spec 23 10952 1949
spec 11091 10970 11092
spec 11085 5 11093
subst 10991 10993 10961 11082 11094
refl 10987
law 11096
subst 10990 10986 10961 11095 11097
+ 10983 1
+ 2027 11083
= 11099 11100
+ 11022 1
+ 2293 8
= 11102 11103
all 11104
spec 23 64 1949
spec 11105 10971 11106
spec 11101 5 11107
subst 10985 10987 10962 11098 11108
= 10966 42
= 10965 1
+ 10953 17
+ 64 11112
* 11113 5359
+ 10975 112
+ 2027 11115
* 11116 5361
= 11117 1
+ 64 10952
+ 11119 10970
+ 2027 10974
+ 11121 1
+ 2027 10996
= 11122 11123
spec 11105 10952 11106
spec 11124 10970 11125
* 64 5359
* 11112 5359
+ 11127 11128
* 2027 5361
* 11115 5361
+ 11130 11131
= 11132 1
+ 11119 11128
+ 11121 11131
= 11135 11122
= 11131 1
+ 10953 10956
+ 11138 10957
+ 10975 10978
+ 11140 1
+ 10975 11010
= 11141 11142
spec 11075 10956 11076
spec 11143 10957 11144
* 10953 5359
* 17 5359
+ 11146 11147
* 10975 5361
* 112 5361
+ 11149 11150
= 11151 1
+ 11138 11147
+ 11140 11150
= 11154 11141
= 11150 1
+ 10351 2293
* 112 51
+ 11158 3563
= 11159 11028
spec 53 17 1949
refl 11157
law 11162
subst 11160 10351 17 11161 11163
* 112 289
+ 11158 311
= 11165 11166
* 127 8
+ 2326 1965
= 11168 11169
all 11170
spec 74 17 1949
spec 11171 51 11172
spec 11167 112 11173
subst 11156 11157 10957 11164 11174
refl 11153
law 11176
subst 11155 11147 10957 11175 11177
+ 1 11150
= 11151 11179
= 11149 1
* 10953 51
* 10953 112
+ 11182 11183
* 10975 51
* 10975 127
+ 11185 11186
= 11187 1
+ 10953 11183
+ 10975 11186
= 11190 11003
= 11186 1
* 2293 112
* 1 11193
* 3563 127
* 5 11195
= 11196 59
* 3563 1
* 112 1965
= 11198 11199
* 2326 1
* 127 59
= 11201 11202
all 11203
spec 86 17 1949
spec 11204 112 11205
spec 11200 112 11206
refl 11194
law 11208
subst 11197 11193 10955 11207 11209
* 10975 1
* 5 11198
= 11211 11212
spec 85 2293 2338
spec 11213 112 11214
subst 11192 11194 10956 11210 11215
refl 11189
law 11217
subst 11191 11183 10956 11216 11218
+ 1 11186
= 11187 11220
spec 53 10953 1949
refl 11184
law 11223
subst 11221 11182 10953 11222 11224
subst 11188 11189 11138 11219 11225
* 10975 289
+ 11185 11211
= 11227 11228
* 11070 8
* 11070 5
* 11070 1
+ 11231 11232
= 11230 11233
all 11234
spec 74 10953 1949
spec 11235 51 11236
spec 11229 112 11237
subst 11181 11184 11138 11226 11238
refl 11148
law 11240
subst 11180 11146 11138 11239 11241
subst 11152 11153 11139 11178 11242
* 11115 1
+ 11211 311
= 11244 11245
* 11071 1
+ 11232 59
= 11247 11248
all 11249
spec 80 10953 1949
spec 11250 17 11251
spec 11246 5359 11252
subst 11137 11148 11139 11243 11253
subst 11137 11139 10970 11145 11254
refl 11134
law 11256
subst 11136 11128 10970 11255 11257
+ 1 11131
= 11132 11259
= 11130 1
* 64 51
* 64 112
+ 11262 11263
* 2027 51
* 2027 127
+ 11265 11266
= 11267 1
+ 64 11263
+ 2027 11266
= 11270 2368
* 2027 1
* 5 70
= 11272 11273
spec 85 5 2338
spec 11274 112 11275
refl 11269
law 11277
subst 11271 11263 10952 11276 11278
+ 1 11266
= 11267 11280
spec 53 64 1949
refl 11264
law 11283
subst 11281 11262 64 11282 11284
subst 11268 11269 11119 11279 11285
* 2027 289
+ 11265 11272
= 11287 11288
* 2293 8
* 2293 5
* 2293 1
+ 11291 11292
= 11290 11293
all 11294
spec 74 64 1949
spec 11295 51 11296
spec 11289 112 11297
subst 11261 11264 11119 11286 11298
refl 11129
law 11300
subst 11260 11127 11119 11299 11301
subst 11133 11134 11120 11258 11302
* 11116 1
+ 11272 11244
= 11304 11305
* 11022 1
+ 11292 59
= 11307 11308
all 11309
spec 80 64 1949
spec 11310 11112 11311
spec 11306 5359 11312
subst 11118 11129 11120 11303 11313
subst 11118 11120 10972 11126 11314
* 11113 356
* 11116 618
= 11317 11304
refl 11316
law 11319
subst 11318 356 5359 5418 11320
* 1 618
= 10965 11322
= 10964 1
+ 64 10953
+ 11325 17
+ 2027 10975
+ 11327 1
+ 2027 11003
= 11328 11329
spec 11105 10953 11106
spec 11330 17 11331
= 10964 8069
= 10963 1
* 1 11013
* 5 25
+ 2027 59
= 11336 11337
spec 73 5 10402
spec 11338 2293 11339
= 10963 59
= 10948 1
= 10948 42
spec 5220 17 5221
refl 502
law 11345
subst 11343 406 2293 11344 11346
subst 11342 11022 11013 11031 11347
refl 505
law 11349
subst 11341 502 11013 11348 11350
subst 11334 11335 11325 11340 11351
refl 506
law 11353
subst 11333 505 11325 11352 11354
subst 11324 11326 11113 11332 11355
refl 507
law 11357
subst 11323 506 11113 11356 11358
subst 11111 11316 11114 11321 11359
subst 11111 11114 10972 11315 11360
refl 508
law 11362
subst 11110 507 10972 11361 11363
subst 10968 10973 10962 11109 11364
subst 10967 508 10962 11365 11363
+ 10956 11013
+ 10953 11367
+ 10952 11368
+ 64 11369
+ 17 11370
+ 17 3563
+ 10978 11372
+ 10975 11373
+ 10974 11374
+ 2027 11375
+ 112 11376
= 11377 1
+ 17 11369
+ 64 11379
+ 112 11375
+ 2027 11381
= 11382 2368
= 11381 1
+ 17 11368
+ 10952 11385
+ 112 11374
+ 10974 11387
= 11388 10996
= 11387 1
+ 17 11367
+ 10953 11391
+ 112 11373
+ 10975 11393
= 11394 11003
= 11393 1
+ 10956 11014
+ 112 11372
+ 10978 11398
= 11399 11010
refl 11397
law 11401
subst 11400 11014 10958 11021 11402
+ 112 11010
+ 10978 113
= 11404 11405
spec 11018 10956 11019
spec 11406 11013 11407
subst 11396 11397 10959 11403 11408
refl 11392
law 11410
subst 11395 11391 10959 11409 11411
+ 112 11003
+ 10975 113
= 11413 11414
spec 11018 10953 11019
spec 11415 11367 11416
subst 11390 11392 10960 11412 11417
refl 11386
law 11419
subst 11389 11385 10960 11418 11420
+ 112 10996
+ 10974 113
= 11422 11423
spec 11018 10952 11019
spec 11424 11368 11425
subst 11384 11386 10961 11421 11426
refl 11380
law 11428
subst 11383 11379 10961 11427 11429
+ 112 2368
+ 2027 113
= 11431 11432
spec 11018 64 11019
spec 11433 11369 11434
subst 11378 11380 10962 11430 11435
= 10950 113
= 10949 1
+ 1 1015
+ 51 11439
* 11440 11013
+ 5 2319
+ 51 11442
* 11443 11372
= 11444 1
+ 10952 11138
+ 64 11446
+ 11013 11447
+ 10974 11140
+ 2027 11449
+ 11372 11450
= 11451 1
+ 10956 2293
+ 10953 11453
+ 10952 11454
+ 64 11455
+ 5 11456
+ 10978 3563
+ 10975 11458
+ 10974 11459
+ 2027 11460
+ 17 11461
= 11462 1
+ 5 11455
+ 64 11464
+ 17 11460
+ 2027 11466
= 11467 2368
= 11466 1
+ 5 11454
+ 10952 11470
+ 17 11459
+ 10974 11472
= 11473 10996
= 11472 1
+ 5 11453
+ 10953 11476
+ 17 11458
+ 10975 11478
= 11479 11003
+ 17 11010
+ 10978 25
= 11481 11482
spec 10595 10956 10596
spec 11483 2293 11484
refl 11477
law 11486
subst 11480 11476 11367 11485 11487
+ 17 11003
+ 10975 25
= 11489 11490
spec 10595 10953 10596
spec 11491 11453 11492
subst 11475 11477 11368 11488 11493
refl 11471
law 11495
subst 11474 11470 11368 11494 11496
+ 17 10996
+ 10974 25
= 11498 11499
spec 10595 10952 10596
spec 11500 11454 11501
subst 11469 11471 11369 11497 11502
refl 11465
law 11504
subst 11468 11464 11369 11503 11505
+ 17 2368
+ 2027 25
= 11507 11508
spec 10595 64 10596
spec 11509 11455 11510
subst 11463 11465 11370 11506 11511
+ 2293 11447
+ 5 11513
+ 3563 11450
+ 17 11515
= 11516 25
= 11515 1
+ 2293 11446
+ 64 11519
+ 3563 11449
+ 2027 11521
= 11522 2368
= 11521 1
+ 2293 11138
+ 10952 11525
+ 3563 11140
+ 10974 11527
= 11528 10996
= 11527 1
+ 2293 10956
+ 10953 11531
+ 3563 10978
+ 10975 11533
= 11534 11003
spec 11029 10956 11030
refl 11532
law 11537
subst 11535 11531 11453 11536 11538
+ 3563 11003
+ 10975 11027
= 11540 11541
+ 4037 8
+ 4037 1
+ 5 11544
= 11543 11545
all 11546
spec 34 2293 1949
spec 11547 10953 11548
spec 11542 10956 11549
subst 11530 11532 11454 11539 11550
refl 11526
law 11552
subst 11529 11525 11454 11551 11553
+ 3563 10996
+ 10974 11027
= 11555 11556
spec 11547 10952 11548
spec 11557 11138 11558
subst 11524 11526 11455 11554 11559
refl 11520
law 11561
subst 11523 11519 11455 11560 11562
+ 3563 2368
+ 2027 11027
= 11564 11565
spec 11547 64 11548
spec 11566 11446 11567
subst 11518 11520 11456 11563 11568
refl 11514
law 11570
subst 11517 11513 11456 11569 11571
+ 11372 1
+ 17 11027
= 11573 11574
spec 10254 2293 10255
spec 11575 11447 11576
subst 11452 11514 11457 11572 11577
subst 11452 11457 11370 11512 11578
* 51 11013
* 11439 11013
+ 11580 11581
* 51 11372
* 11442 11372
+ 11583 11584
= 11585 1
+ 11013 11581
+ 11372 11584
= 11588 11573
= 11584 1
+ 10952 10956
+ 11325 11591
+ 10974 10978
+ 11327 11593
= 11594 1
+ 10953 11591
+ 64 11596
+ 10975 11593
+ 2027 11598
= 11599 2368
+ 10975 10996
+ 10974 11003
= 11601 11602
+ 11070 1
+ 5 11604
= 11073 11605
all 11606
spec 34 10953 1949
spec 11607 10952 11608
spec 11603 10956 11609
refl 11597
law 11611
subst 11600 11596 11446 11610 11612
spec 11330 11591 11331
subst 11595 11597 11447 11613 11614
* 1015 11013
+ 11335 11616
* 5 11372
* 2319 11372
+ 11618 11619
= 11620 1
+ 11325 11616
+ 11327 11619
= 11623 11328
= 11619 1
* 1015 5
* 1015 2293
+ 11626 11627
* 2319 17
* 2319 3563
+ 11629 11630
= 11631 1
+ 10952 11627
+ 10974 11630
= 11634 10996
= 11630 1
* 112 2293
* 1 11637
* 127 3563
* 5 11639
= 11640 59
= 11639 1
* 406 112
* 3562 127
= 11644 2025
refl 11643
law 11646
subst 11645 406 2293 11344 11647
= 1 11644
* 3562 1
* 127 311
= 11650 11651
all 2347
spec 86 112 1949
spec 11653 17 11654
spec 11652 112 11655
subst 11649 11643 11637 11656 11647
subst 11642 11643 11193 11648 11657
subst 11642 11193 10955 11207 11658
refl 11638
law 11660
subst 11641 11637 10955 11659 11661
* 2319 1
* 5 1965
= 11663 11664
spec 85 112 2338
spec 11665 2293 11666
subst 11636 11638 10956 11662 11667
refl 11633
law 11669
subst 11635 11627 10956 11668 11670
+ 1 11630
= 11631 11672
= 11629 1
* 1 148
* 5 146
= 11676 59
refl 11675
law 11678
subst 11677 148 5207 5222 11679
spec 11665 5 11666
subst 11674 11675 10952 11680 11681
refl 11628
law 11683
subst 11673 11626 10952 11682 11684
subst 11632 11633 11591 11671 11685
* 2319 25
+ 11629 11663
= 11687 11688
* 17 252
* 11690 8
* 11690 5
* 11690 1
+ 11692 11693
= 11691 11694
all 11695
spec 74 1015 1949
spec 11696 5 11697
spec 11689 2293 11698
subst 11625 11628 11591 11686 11699
refl 11622
law 11701
subst 11624 11616 11591 11700 11702
+ 1 11619
= 11620 11704
refl 11617
law 11706
subst 11705 11335 11325 11340 11707
subst 11621 11622 11592 11703 11708
* 11442 1
+ 59 11663
= 11710 11711
spec 79 1015 10428
spec 11712 11013 11713
subst 11590 11617 11592 11709 11714
subst 11590 11592 11447 11615 11715
refl 11587
law 11717
subst 11589 11581 11447 11716 11718
+ 1 11584
= 11585 11720
= 11583 1
+ 218 2386
* 51 3563
+ 2400 11724
= 11725 1
+ 5 2386
+ 17 11724
= 11728 25
spec 56 2293 1949
refl 11727
law 11731
subst 11729 2386 2293 11730 11732
+ 1 11724
= 11725 11734
refl 11723
law 11736
subst 11735 218 5 5375 11737
subst 11726 11727 11013 11733 11738
* 51 25
+ 2400 55
= 11740 11741
* 51 8
+ 218 55
= 11743 11744
all 11745
spec 74 51 1949
spec 11746 5 11747
spec 11742 2293 11748
subst 11722 11723 11013 11739 11749
refl 11582
law 11751
subst 11721 11580 11013 11750 11752
subst 11586 11587 11448 11719 11753
* 11443 1
+ 55 11710
= 11755 11756
spec 5387 11439 5388
spec 11757 11013 11758
subst 11445 11582 11448 11754 11759
subst 11445 11448 11370 11579 11760
* 11440 502
* 11443 10948
= 11763 11755
refl 11762
law 11765
subst 11764 502 11013 11348 11766
* 1 10948
= 10949 11768
= 723 1
+ 11439 51
+ 11442 51
= 11772 1
+ 51 1015
+ 1 11774
+ 5 289
+ 51 8
= 11776 11777
spec 34 1 1949
spec 33 51 11779
spec 11778 1015 11780
+ 1015 51
+ 1 11782
+ 2319 51
+ 5 11784
= 11785 8
+ 2319 1
+ 1 2319
= 11787 11788
spec 15 1015 1949
spec 11789 51 11790
refl 11783
law 11792
subst 11786 11782 11774 11791 11793
+ 11442 1
+ 5 11787
= 11795 11796
spec 22 1015 10297
spec 11797 51 11798
subst 11773 11783 11775 11794 11799
subst 11773 11775 11440 11781 11800
s 11439
= 1 11772
+ 11439 0
s 11804
+ 11442 0
s 11806
= 11807 193
add0 11439
law 11809
refl 11805
law 11811
subst 11808 11804 11439 11810 11812
addS 11439 0
law 11814
subst 11773 11805 11802 11813 11815
refl 11771
law 11817
subst 11803 11771 11802 11816 11818
= 723 193
= 625 1
* 5359 1
* 5361 5
= 11823 1
+ 55 311
+ 218 2326
= 11826 1
+ 1 311
+ 5 2326
= 11829 8
spec 5220 1 5221
refl 11828
law 11832
subst 11830 311 1015 11831 11833
+ 1 2326
= 11826 11835
refl 11825
law 11837
subst 11836 55 1 10883 11838
subst 11827 11828 11439 11834 11839
spec 5382 1 5389
subst 11824 11825 11439 11840 11841
= 625 64
refl 361
law 11844
subst 11843 356 5359 5418 11845
subst 11821 11822 11439 11842 11846
refl 501
law 11848
subst 11820 361 11439 11847 11849
subst 11770 11802 11771 11819 11850
subst 11770 11771 11440 11801 11851
refl 503
law 11853
subst 11769 501 11440 11852 11854
subst 11438 11762 11441 11767 11855
subst 11438 11441 11370 11761 11856
refl 504
law 11858
subst 11437 503 11370 11857 11859
subst 10951 11371 10962 11436 11860
subst 10951 10962 508 11366 11861
gen 11862
gen 11863
gen 11864
gen 11865
mp 513 10947 11866
intro 11867
imp 480 9703
all 11869
imp 11870 89
all 11871
imp 11872 89
imp 204 11873
all 11874
spec 11874 1 1949
spec 92 1 1949
mp 92 11876 11877
intro 11878
imp 360 9703
all 11880
imp 11881 89
all 11882
imp 11883 89
imp 436 11884
imp 11874 11885
all 11886
= 7 0
imp 11888 89
all 11889
imp 11890 89
imp 11891 491
all 11892
imp 11893 89
all 11894
imp 11895 89
imp 97 11896
ind 11874
* 6 112
s 11899
* 11900 1
* 238 0
s 11902
= 11901 11903
imp 11904 89
all 11905
imp 11906 89
imp 11891 11907
all 11908
spec 11894 0 1949
spec 181 1 1949
imp 97 186
imp 236 11912
= 722 17
imp 11914 89
all 11915
imp 11916 89
imp 108 6162
imp 11917 11918
all 11919
spec 125 193 1949
spec 11920 0 11921
spec 11913 1 11922
mp 11891 11923 1949
spec 97 1 1949
mp 97 11924 11925
mp 180 11911 11926
intro 11927
dne 11928
intro 11929
gen 11930
mp 11909 11910 11931
intro 11932
intro 11933
mp 11897 11898 11934
spec 8902 5 8903
mp 102 11936 8905
mp 436 11937 1949
mp 204 1949 11938
= 7 618
imp 11940 89
all 11941
imp 11942 89
* 8390 17
s 11944
= 9713 11945
imp 11946 89
all 11947
imp 11948 89
imp 11943 11949
all 11950
imp 11951 89
all 11952
imp 11953 89
* 441 5
= 11955 9925
imp 11956 89
all 11957
imp 11958 89
imp 11959 89
all 11960
= 113 112
imp 11962 89
all 11963
imp 11964 89
* 571 5
= 11966 9936
imp 11967 89
all 11968
imp 11969 89
imp 11970 89
all 11971
imp 11972 89
imp 9694 11973
imp 9864 11974
imp 8388 11975
imp 2197 11976
imp 7953 1908
imp 302 11978
all 11979
* 742 5
s 9961
= 11981 11982
imp 11983 89
all 11984
imp 11985 89
imp 11986 89
all 11987
imp 11988 89
imp 436 11989
imp 8511 11990
imp 11980 11991
imp 2245 11992
all 11993
imp 421 3135
imp 302 11995
all 11996
* 775 5
* 7656 1
s 11999
= 11998 12000
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
all 12005
imp 12006 89
imp 436 12007
imp 432 12008
imp 11997 12009
imp 2523 12010
all 12011
all 12012
spec 457 112 1949
spec 12013 17 12014
spec 11994 17 12015
spec 11977 5 12016
mp 417 12017 1949
mp 428 12018 1949
spec 92 17 1949
mp 11965 12019 12020
mp 797 12021 1949
= 7 620
imp 12023 89
all 12024
imp 12025 89
* 10066 17
s 12027
= 10098 12028
imp 12029 89
all 12030
imp 12031 89
imp 12026 12032
all 12033
imp 12034 89
all 12035
imp 12036 89
= 7 846
imp 12038 89
all 12039
imp 12040 89
* 8655 1
* 8686 17
s 12043
= 12042 12044
imp 12045 89
all 12046
imp 12047 89
imp 12041 12048
all 12049
imp 12050 89
all 12051
imp 12052 89
* 127 12028
+ 12054 17
* 10066 12055
s 12056
= 10098 12057
imp 12058 89
all 12059
imp 12060 89
imp 12026 12061
all 12062
* 17 9925
+ 12064 1
spec 12051 12065 1949
* 775 1
= 12067 5
imp 12068 89
all 12069
imp 12070 89
s 10174
* 9762 12072
* 112 12072
+ 12074 5
* 8390 12075
s 12076
= 1 12057
* 10066 1
s 12079
* 127 12080
+ 12081 1
* 10066 12082
s 12083
* 10068 12080
= 12084 12085
* 8686 1
s 12087
* 5 12088
+ 12089 1
* 8686 12090
s 12091
* 8686 5
s 12093
* 12094 12088
= 12092 12095
all 12096
spec 468 8390 1949
spec 12097 112 12098
spec 12086 5 12099
refl 12077
law 12101
subst 12078 12077 12073 12100 12102
* 10068 12028
= 10098 12104
imp 12105 89
all 12106
imp 12107 89
* 8686 252
s 12109
= 12067 12110
imp 12111 89
all 12112
imp 12113 89
* 12110 5
= 12067 12115
imp 12116 89
all 12117
imp 12118 89
imp 12114 12119
= 10018 17
imp 12121 89
all 12122
imp 12123 89
= 10018 69
imp 12125 89
all 12126
imp 12127 89
imp 12124 12128
all 12129
* 193 569
s 12131
spec 322 12132 1949
spec 12130 9762 12133
spec 12120 12072 12134
= 7 252
imp 12136 89
all 12137
imp 12138 89
= 12042 12110
imp 12140 89
all 12141
imp 12142 89
imp 10095 12143
spec 12144 1 1949
spec 209 127 9646
spec 325 1 1949
spec 324 127 12147
mp 12026 12148 1949
mp 7808 12146 12149
mp 4627 12150 1949
mp 12139 12145 12151
mp 10102 12135 12152
mp 12108 1949 12153
intro 12154
* 8686 112
s 12156
* 12110 12157
= 12042 12158
imp 12159 89
all 12160
imp 12161 89
subst 1429 1 127 1949 5515
* 846 747
s 12164
* 12165 1
= 12166 5
imp 12167 89
all 12168
imp 12169 89
* 12072 9762
= 1 12104
* 10068 1
* 1 10068
= 12173 12174
spec 66 9762 1949
spec 12175 12072 12176
refl 12073
law 12178
subst 12172 12073 12171 12177 12179
* 7626 1
= 12181 12028
imp 12182 89
all 12183
imp 12184 89
= 12166 12157
imp 12186 89
all 12187
imp 12188 89
* 12157 5
= 12166 12190
imp 12191 89
all 12192
imp 12193 89
imp 12189 12194
* 1750 780
s 12196
* 12197 1
= 12198 17
imp 12199 89
all 12200
imp 12201 89
= 12198 69
imp 12203 89
all 12204
imp 12205 89
imp 12202 12206
all 12207
spec 322 7597 1949
spec 12208 12072 12209
spec 12195 9762 12210
* 7597 17
= 12212 12072
spec 12183 17 1949
mp 12213 12214 1949
intro 12215
mp 12185 12211 12216
subst 12170 12171 12073 12180 12217
subst 12162 127 1 12163 12218
mp 12108 1949 12219
intro 12220
mp 4627 12155 12221
intro 12222
dne 12223
subst 12071 12073 12077 12103 12224
intro 12225
gen 12226
mp 12063 12066 12227
intro 12228
mp 12053 1949 12229
intro 12230
gen 12231
mp 11958 1949 12232
intro 12233
dne 12234
mp 12037 1949 12235
intro 12236
gen 12237
mp 11961 12022 12238
intro 12239
dne 12240
mp 11954 1949 12241
intro 12242
gen 12243
mp 11872 11939 12244
intro 12245
dne 12246
intro 12247
intro 12248
gen 12249
mp 11887 11935 12250
mp 11875 11879 12251
intro 12252
intro 12253
gen 12254
gen 12255
mp 500 11868 12256
intro 12257
* 17 5173
+ 12259 5
* 112 12260
s 12261
= 12262 1
* 17 17
* 5 12264
* 1 12265
+ 2302 2027
+ 12266 12267
+ 51 12268
s 406
* 12270 5173
= 1 12271
= 12271 1
+ 51 2027
+ 51 2302
* 12274 12275
+ 51 2293
* 12277 5208
= 12278 1
+ 12266 2027
+ 12275 12280
* 5 10955
+ 12282 2293
+ 5208 12283
= 12284 1
+ 2302 12280
+ 51 12286
+ 5207 12283
+ 51 12288
= 12289 289
+ 12282 1
+ 5207 12291
+ 5207 1
+ 12282 12293
= 12292 12294
+ 5212 8
+ 5 5213
= 12296 12297
all 12298
spec 34 2302 1949
spec 12299 12266 12300
spec 12295 2027 12301
refl 12287
law 12303
subst 12290 12286 12268 12302 12304
+ 5208 1
+ 51 12293
= 12306 12307
+ 5383 1
= 12309 11777
all 12310
spec 23 51 1949
spec 12311 2302 12312
spec 12308 12280 12313
subst 12285 12287 12269 12305 12314
* 51 12275
* 2027 12275
+ 12316 12317
* 51 5208
* 2293 5208
+ 12319 12320
= 12321 1
+ 12275 12317
+ 5208 12320
= 12324 12306
= 12320 1
+ 2027 12266
+ 1 2293
= 2381 12328
spec 15 2027 1949
spec 12329 12266 12330
* 2027 2302
+ 11265 12332
* 2293 51
* 2293 5207
+ 12334 12335
= 12336 1
+ 2027 12332
+ 2293 12335
= 12339 2381
= 12335 1
* 1 12264
* 5 12342
* 5 10954
* 17 12344
= 12345 1
* 64 12264
spec 11274 12264 11275
* 59 12264
* 69 10954
* 1 10954
= 12350 12351
= 70 2302
spec 66 5 1949
spec 12353 1 12354
refl 12349
law 12356
subst 12352 59 64 12355 12357
= 1 12350
* 148 1
* 112 59
= 12360 12361
all 12362
spec 86 5 1949
spec 12363 1 12364
spec 84 12264 12365
subst 12359 12349 12343 12366 12357
subst 12346 12349 12347 12358 12367
subst 12346 12347 12266 12348 12368
* 17 2302
* 5 12370
* 112 5207
* 17 12372
= 12373 70
= 12372 1
* 2302 17
* 5207 1
* 5 311
= 12377 12378
spec 85 17 2338
spec 12379 17 12380
* 70 17
* 148 112
= 12383 1015
spec 4268 1 4269
refl 12382
law 12386
subst 12384 70 2302 12385 12387
= 1 12383
spec 11204 1 11205
spec 12362 17 12390
subst 12389 12382 12370 12391 12387
subst 12375 12382 12376 12388 12392
subst 12375 12376 12342 12381 12393
refl 12371
law 12395
subst 12374 12370 12342 12394 12396
* 17 311
= 11292 12398
spec 12363 17 12364
spec 12399 2302 12400
subst 12341 12371 12343 12397 12401
subst 12341 12343 12266 12369 12402
refl 12338
law 12404
subst 12340 12332 12266 12403 12405
+ 1 12335
= 12336 12407
spec 53 2027 1949
refl 12333
law 12410
subst 12408 11265 2027 12409 12411
subst 12337 12338 12327 12406 12412
* 2293 289
+ 12334 11292
= 12414 12415
* 3563 8
* 3563 5
+ 12418 11198
= 12417 12419
all 12420
spec 74 2027 1949
spec 12421 51 12422
spec 12416 2302 12423
subst 12326 12333 12327 12413 12424
subst 12326 12327 12280 12331 12425
refl 12323
law 12427
subst 12325 12317 12280 12426 12428
+ 1 12320
= 12321 12430
= 12319 1
* 51 51
* 51 2302
+ 12433 12434
* 51 5207
+ 12433 12436
= 12437 1
+ 51 12434
+ 51 12436
= 12440 289
spec 56 2302 1949
refl 12439
law 12443
subst 12441 12434 2302 12442 12444
+ 1 12436
= 12437 12446
spec 56 51 1949
refl 12435
law 12449
subst 12447 12433 51 12448 12450
subst 12438 12439 12275 12445 12451
* 51 289
+ 12433 55
= 12453 12454
spec 11746 51 11747
spec 12455 2302 12456
subst 12432 12435 12275 12452 12457
refl 12318
law 12459
subst 12431 12316 12275 12458 12460
subst 12322 12323 12281 12429 12461
* 12277 1
+ 55 11292
= 12463 12464
spec 5387 2027 5388
spec 12465 12275 12466
subst 12279 12318 12281 12462 12467
subst 12279 12281 12269 12315 12468
* 12274 459
* 12277 5173
= 12471 12463
= 5173 1
+ 2302 51
+ 1 5207
= 12293 12475
spec 15 2302 1949
spec 12476 51 12477
s 2302
= 1 5211
= 5211 1
+ 2302 0
s 12482
= 5233 193
add0 2302
law 12485
refl 12483
law 12487
subst 12484 12482 2302 12486 12488
addS 2302 0
law 12490
subst 12481 12483 12479 12489 12491
refl 12474
law 12493
subst 12480 12474 12479 12492 12494
= 5173 193
refl 459
law 12497
subst 12496 70 2302 12385 12498
subst 12473 12479 12474 12495 12499
subst 12473 12474 12275 12478 12500
refl 12470
law 12502
subst 12472 459 12275 12501 12503
* 1 5173
= 12271 12505
= 12270 1
+ 2027 51
spec 12329 51 12330
+ 2293 51
= 1 12510
= 12510 1
+ 2027 0
s 12513
+ 2293 0
s 12515
= 12516 193
add0 2027
law 12518
refl 12514
law 12520
subst 12517 12513 2027 12519 12521
addS 2027 0
law 12523
subst 12512 12514 2080 12522 12524
refl 12508
law 12526
subst 12511 12508 2080 12525 12527
= 12270 193
refl 464
law 12530
subst 12529 69 2027 4270 12531
subst 12507 2080 12508 12528 12532
subst 12507 12508 12274 12509 12533
refl 465
law 12535
subst 12506 464 12274 12534 12536
subst 12273 12470 12276 12504 12537
subst 12273 12276 12269 12469 12538
subst 12272 465 12269 12539 12536
+ 12268 51
+ 5207 2293
+ 12282 12542
+ 12543 51
= 12544 1
+ 51 12267
+ 12266 12546
+ 12282 289
+ 51 12291
= 12548 12549
* 17 10977
+ 12551 8
+ 12551 1
+ 5 12553
= 12552 12554
all 12555
spec 34 12266 1949
spec 12556 51 12557
spec 12550 12267 12558
+ 12267 51
+ 12266 12560
+ 12542 51
+ 12282 12562
= 12563 12291
= 12562 1
+ 2302 12274
+ 5207 289
= 12567 12307
spec 12299 51 12300
spec 12568 2027 12569
+ 2302 12508
+ 5207 12510
= 12572 12293
refl 12571
law 12574
subst 12573 12508 12274 12509 12575
+ 12542 1
+ 5207 2381
= 12577 12578
+ 5212 5
+ 12580 1
= 12581 12296
all 12582
spec 23 2302 1949
spec 12583 2027 12584
spec 12579 51 12585
subst 12565 12571 12566 12576 12586
subst 12565 12566 12546 12570 12587
refl 12561
law 12589
subst 12564 12560 12546 12588 12590
+ 12543 1
+ 12282 12577
= 12592 12593
+ 12551 5
+ 12595 1
= 12596 12552
all 12597
spec 23 12266 1949
spec 12598 12267 12599
spec 12594 51 12600
subst 12545 12561 12547 12591 12601
subst 12545 12547 12269 12559 12602
s 12268
= 1 12544
+ 12268 0
s 12606
+ 12543 0
s 12608
= 12609 193
add0 12268
law 12611
refl 12607
law 12613
subst 12610 12606 12268 12612 12614
addS 12268 0
law 12616
subst 12545 12607 12604 12615 12617
refl 12541
law 12619
subst 12605 12541 12604 12618 12620
= 12262 193
= 12261 1
* 1 2027
+ 12624 5
+ 1 12625
* 17 12626
* 5 2293
+ 12628 17
+ 5 12629
* 112 12630
= 12631 1
* 17 12625
+ 70 12633
* 112 12629
+ 148 12635
= 12636 1
+ 2302 12633
+ 5207 12635
= 12639 12293
= 12635 1
* 17 12624
+ 12642 69
* 112 12628
+ 12644 406
= 12645 1
+ 12266 69
+ 12282 406
= 12648 12291
refl 12647
law 12650
subst 12649 69 2027 4270 12651
+ 1 406
= 12645 12653
= 12644 1
* 17 2027
* 1 12656
* 5 11637
= 12658 59
= 11637 1
* 2027 17
spec 12399 17 12400
* 69 17
= 11643 1015
refl 12663
law 12665
subst 12664 69 2027 4270 12666
= 1 11643
* 112 70
= 1345 12669
spec 11204 5 11205
spec 12670 17 12671
subst 12668 12663 12656 12672 12666
subst 12660 12663 12661 12667 12673
subst 12660 12661 12265 12662 12674
refl 12657
law 12676
subst 12659 12656 12265 12675 12677
* 2302 2027
spec 12379 2027 12380
* 70 2027
* 148 2293
= 12682 10953
refl 12681
law 12684
subst 12683 70 2302 12385 12685
= 1 12682
spec 12362 2027 12390
subst 12687 12681 12642 12688 12685
subst 12655 12681 12679 12686 12689
subst 12655 12679 12657 12680 12690
subst 12655 12657 12266 12678 12691
refl 12643
law 12693
subst 12654 12642 12266 12692 12694
subst 12646 12647 12280 12652 12695
+ 12628 1
* 112 12697
+ 12644 311
= 12698 12699
spec 11171 12624 11172
spec 12700 5 12701
subst 12641 12643 12280 12696 12702
refl 12638
law 12704
subst 12640 12633 12280 12703 12705
+ 1 12635
= 12636 12707
refl 12634
law 12709
subst 12708 70 2302 12385 12710
subst 12637 12638 12286 12706 12711
spec 11171 1 11172
spec 10364 12625 12713
subst 12632 12634 12286 12712 12714
subst 12632 12286 12268 12302 12715
= 12261 311
= 12260 1
+ 12625 1
+ 12629 5
= 12720 1
+ 12624 13
+ 12628 8
+ 5 12697
= 12723 12724
* 17 3563
+ 12726 8
+ 12726 1
+ 5 12728
= 12727 12729
all 12730
spec 34 12624 1949
spec 12731 1 12732
spec 12725 5 12733
+ 12624 8
+ 12628 18
= 12736 12697
refl 12735
law 12738
subst 12737 8 13 10553 12739
+ 12629 1
+ 12628 25
= 12741 12742
+ 12726 5
+ 12744 1
= 12745 12727
all 12746
spec 23 12624 1949
spec 12747 5 12748
spec 12743 1 12749
subst 12721 12735 12722 12740 12750
subst 12721 12722 12626 12734 12751
= 12260 13
= 12259 1
* 5 12275
* 17 5208
= 12756 1
+ 5 12624
spec 9672 12624 9673
* 5 2302
+ 10348 12760
* 17 5207
+ 10351 12762
= 12763 1
+ 5 12760
+ 17 12762
= 12766 25
= 12762 1
* 64 17
spec 11274 17 11275
* 59 17
* 69 112
= 12772 1015
refl 12771
law 12774
subst 12773 59 64 12355 12775
= 1 12772
spec 84 17 12365
subst 12777 12771 12760 12778 12775
subst 12768 12771 12769 12776 12779
subst 12768 12769 12624 12770 12780
refl 12765
law 12782
subst 12767 12760 12624 12781 12783
+ 1 12762
= 12763 12785
refl 12761
law 12787
subst 12786 10348 5 10374 12788
subst 12764 12765 12758 12784 12789
spec 10381 2302 10382
subst 12757 12761 12758 12790 12791
subst 12757 12758 12625 12759 12792
= 12259 70
refl 460
law 12795
subst 12794 459 12275 12501 12796
subst 12754 12755 12625 12793 12797
refl 461
law 12799
subst 12753 460 12625 12798 12800
subst 12718 12719 12626 12752 12801
refl 462
law 12803
subst 12717 461 12626 12802 12804
subst 12623 12627 12268 12716 12805
refl 463
law 12807
subst 12622 462 12268 12806 12808
subst 12263 12604 12541 12621 12809
subst 12263 12541 12269 12603 12810
subst 12263 12269 465 12540 12811
gen 12812
gen 12813
gen 12814
mp 469 12258 12815
intro 12816
* 6984 5
* 7597 1
s 12819
= 12818 12820
imp 12821 89
all 12822
imp 12823 89
imp 12824 89
all 12825
imp 12826 89
= 58 252
imp 12828 89
all 12829
spec 8387 193 1949
spec 293 1 1949
mp 293 12831 12832
= 113 127
imp 12834 89
all 12835
imp 12836 89
imp 692 186
imp 8255 12838
spec 11920 17 11921
spec 12839 112 12840
+ 193 5
= 12842 17
spec 478 5 1949
+ 6 17
= 12845 1
+ 51 13
+ 168 5
= 1 12848
= 12848 1
+ 51 17
+ 12851 5
= 12852 1
+ 51 18
= 12854 289
refl 11777
law 12856
subst 12855 8 13 10553 12857
+ 12851 1
+ 51 25
= 12859 12860
spec 12311 5 12312
spec 12861 1 12862
subst 12853 11777 12847 12858 12863
= 12848 13
= 168 1
+ 5 51
spec 9672 51 9673
+ 17 51
= 1 12869
= 12869 1
+ 5 0
s 12872
+ 17 0
s 12874
= 12875 193
add0 5
law 12877
refl 12873
law 12879
subst 12876 12872 5 12878 12880
addS 5 0
law 12882
subst 12871 12873 6 12881 12883
refl 12867
law 12885
subst 12870 12867 6 12884 12886
subst 12866 12867 5383 12868 12887
refl 7
law 12889
subst 12865 6 5383 12888 12890
subst 12850 12309 12847 12864 12891
subst 12849 7 12847 12892 12890
+ 289 5
spec 12311 1 12312
spec 12310 5 12895
= 12845 42
= 6 1
spec 15 1 1949
spec 14 51 12899
= 1 12867
= 12867 1
+ 1 0
s 12903
= 12873 193
add0 1
law 12906
refl 12904
law 12908
subst 12905 12903 1 12907 12909
addS 1 0
law 12911
subst 12902 12904 193 12910 12912
refl 5218
law 12914
subst 12901 5218 193 12913 12915
subst 12898 5218 289 12900 12916
refl 12842
law 12918
subst 12897 193 289 12917 12919
subst 12846 12894 12847 12896 12920
subst 12846 12847 7 12893 12921
subst 12846 7 17 1949 12922
mp 12843 12844 12923
intro 12924
mp 480 12841 12925
mp 12837 12926 1949
mp 9694 12833 12927
* 8533 5
s 12181
= 12929 12930
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
all 12935
imp 12936 89
* 6984 1
* 6983 6983
* 6983 12939
s 12940
= 12938 12941
imp 12942 89
all 12943
= 289 6983
imp 12945 89
all 12946
imp 12947 89
spec 404 437 1949
= 289 625
imp 12950 89
all 12951
imp 12952 89
imp 302 12953
imp 9872 12954
spec 309 168 1949
spec 12955 252 12956
mp 9868 12957 9903
mp 2245 12958 1949
mp 12948 12949 12959
* 620 747
s 12961
* 12962 5
s 12166
= 12963 12964
imp 12965 89
all 12966
imp 12967 89
imp 12968 89
all 12969
imp 12970 89
* 618 8532
* 5131 12972
+ 12973 5
* 8533 12974
= 12975 12930
imp 12976 89
all 12977
imp 12978 89
* 356 6983
* 5172 12980
+ 12981 1
spec 12969 12982 1949
* 6984 12982
* 7597 12981
s 12985
= 12984 12986
spec 12977 12981 1949
= 12975 1
* 6984 12981
+ 12990 12938
* 8533 12973
+ 12992 12929
= 12993 1
+ 12990 12941
* 8532 8532
* 8532 12996
s 12997
+ 12992 12998
= 12999 1
* 570 12981
s 13001
+ 12990 13002
* 7535 12973
s 13004
+ 12992 13005
= 13006 1
+ 6984 570
* 13008 12981
s 13009
+ 8533 7535
* 13011 12973
s 13012
* 1 12973
s 13014
= 13013 13015
= 1 7626
= 7626 1
+ 356 168
* 13019 569
s 13020
+ 618 356
* 13022 576
s 13023
= 13024 1
+ 6983 570
s 13026
= 1 13011
+ 8533 1
+ 8532 1
s 13030
= 13029 13031
spec 11 6983 1949
spec 13032 570 13033
refl 13008
law 13035
subst 13028 13008 13027 13034 13036
= 13024 193
* 13022 1
+ 628 361
= 13039 13040
+ 620 5
* 13042 1
+ 1092 59
= 13043 13044
all 13045
spec 80 356 1949
spec 13046 168 13047
spec 13041 569 13048
refl 13021
law 13050
subst 13038 13020 13026 13049 13051
subst 13025 13027 13008 13037 13052
s 5839
= 7626 13054
+ 356 17
s 13056
= 1 13022
addS 356 17
law 13059
refl 13019
law 13061
subst 13058 13019 13057 13060 13062
= 620 193
+ 618 112
= 1 13065
refl 13056
law 13067
subst 13066 13056 127 1949 13068
refl 618
law 13070
subst 13064 127 13056 13069 13071
subst 10519 13057 13019 13063 13072
refl 7597
law 13074
subst 13055 618 13019 13073 13075
subst 13018 13021 13008 13053 13076
subst 13017 7597 13008 13077 13075
refl 13010
law 13079
subst 13016 13008 7597 13078 13080
+ 12990 13001
s 13082
+ 12992 13004
s 13084
= 13085 193
= 1 13012
* 13011 1
* 8533 1
* 7535 1
+ 13089 13090
= 13088 13091
+ 12962 5
* 13093 1
* 12962 1
+ 13095 59
= 13094 13096
all 13097
spec 80 6984 1949
spec 13098 570 13099
spec 13092 12981 13100
refl 13009
law 13102
subst 13087 13009 13082 13101 13103
refl 13083
law 13105
subst 13086 13082 13009 13104 13106
addS 12990 13001
law 13108
subst 13007 13083 13010 13107 13109
subst 13007 13010 12986 13081 13110
+ 12992 193
= 12999 13112
= 1 13004
= 13004 1
* 168 5172
* 569 12980
* 13116 13117
* 576 12972
* 1 13119
= 13120 12997
* 356 5131
= 1 13122
= 13122 1
* 168 5
* 356 13125
* 356 17
* 618 13127
= 13128 628
refl 13126
law 13130
subst 13129 13125 569 1949 13131
+ 12628 5207
+ 2027 13133
+ 5 13134
= 1 13128
= 13128 1
+ 5 2027
* 5359 13138
* 5361 10957
= 13140 1
+ 13138 13133
+ 10957 1
+ 17 2381
= 13143 13144
spec 10254 2027 10255
spec 13145 13133 13146
* 51 13138
* 112 13138
+ 13148 13149
* 51 10957
* 127 10957
+ 13151 13152
= 13153 1
+ 13138 13149
+ 10957 13152
= 13156 13143
= 13152 1
+ 5207 12628
spec 5215 12628 5216
* 112 2027
+ 148 13161
* 127 2293
+ 146 13163
= 13164 1
+ 5207 13161
+ 5212 13163
= 13167 5213
= 13163 1
* 5 406
* 17 3562
= 13171 70
refl 13170
law 13173
subst 13172 406 2293 11344 13174
* 5207 17
* 5212 1
* 17 1965
= 13177 13178
spec 12363 112 12364
spec 13179 17 13180
* 148 17
* 146 112
= 13183 1015
refl 13182
law 13185
subst 13184 148 5207 5222 13186
= 1 13183
* 146 1
* 127 70
= 13189 13190
spec 11653 5 11654
spec 13191 17 13192
subst 13188 13182 13161 13193 13186
subst 13169 13182 13176 13187 13194
subst 13169 13176 13170 13181 13195
subst 13169 13170 12628 13175 13196
refl 13166
law 13198
subst 13168 13161 12628 13197 13199
+ 1 13163
= 13164 13201
refl 13162
law 13203
subst 13202 148 5207 5222 13204
subst 13165 13166 13159 13200 13205
* 127 25
+ 146 1965
= 13207 13208
* 252 8
+ 1146 1148
= 13210 13211
all 13212
spec 74 112 1949
spec 13213 5 13214
spec 13209 2027 13215
subst 13158 13162 13159 13206 13216
subst 13158 13159 13133 13160 13217
refl 13155
law 13219
subst 13157 13149 13133 13218 13220
+ 1 13152
= 13153 13222
= 13151 1
* 51 2027
+ 218 13225
+ 2400 2386
= 13227 1
+ 5 13225
+ 17 2386
= 13230 25
spec 56 2027 1949
refl 13229
law 13233
subst 13231 13225 2027 13232 13234
+ 1 2386
= 13227 13236
refl 13226
law 13238
subst 13237 218 5 5375 13239
subst 13228 13229 13138 13235 13240
spec 11742 2027 11748
subst 13224 13226 13138 13241 13242
refl 13150
law 13244
subst 13223 13148 13138 13243 13245
subst 13154 13155 13142 13221 13246
spec 5382 13138 5389
subst 13141 13150 13142 13247 13248
subst 13141 13142 13135 13147 13249
* 5359 13125
* 5361 13127
= 13252 5380
= 13127 1
* 12851 5
* 5359 17
= 13256 1
+ 218 69
+ 2400 406
= 13259 1
+ 5 69
+ 17 406
= 13262 25
refl 13261
law 13264
subst 13263 69 2027 4270 13265
= 13259 12653
refl 13258
law 13268
subst 13267 218 5 5375 13269
subst 13260 13261 13138 13266 13270
= 11822 11825
spec 5387 17 5388
spec 13272 5 13273
subst 13257 13258 13138 13271 13274
= 13127 2302
= 356 1
spec 8070 51 8071
= 1 5394
= 5394 1
= 5403 193
add0 17
law 13282
refl 12875
law 13284
subst 13281 12874 17 13283 13285
addS 17 0
law 13287
subst 13280 12875 168 13286 13288
refl 12869
law 13290
subst 13279 12869 168 13289 13291
subst 13277 12869 12851 13278 13292
refl 13125
law 13294
subst 13276 168 12851 13293 13295
subst 13254 13255 13138 13275 13296
refl 13251
law 13298
subst 13253 13125 13138 13297 13299
* 1 13127
= 13128 13301
subst 13302 356 5359 5418 13131
subst 13137 13251 13139 13300 13303
subst 13137 13139 13135 13250 13304
subst 13136 13126 13135 13305 13131
* 12851 5356
+ 17 5212
* 5359 13308
= 13309 1
+ 2027 12628
+ 5356 13311
+ 2293 12726
+ 13308 13313
= 13314 1
+ 5207 13311
+ 5 13316
+ 5212 13313
+ 17 13318
= 13319 25
= 13318 1
+ 2027 13159
+ 5212 12726
+ 2293 13323
= 13324 2381
refl 13322
law 13326
subst 13325 13159 13133 13160 13327
+ 5212 2381
+ 2293 5213
= 13329 13330
+ 854 8
+ 854 1
+ 5 13333
= 13332 13334
all 13335
spec 34 5207 1949
spec 13336 2027 13337
spec 13331 12628 13338
subst 13321 13322 13134 13328 13339
refl 13317
law 13341
subst 13320 13316 13134 13340 13342
+ 13308 1
+ 17 5213
= 13344 13345
spec 10254 5207 10255
spec 13346 13311 13347
subst 13315 13317 13135 13343 13348
* 51 5356
* 17 5356
+ 13350 13351
* 51 13308
* 112 13308
+ 13353 13354
= 13355 1
+ 5356 13351
+ 13308 13354
= 13358 13344
= 13354 1
+ 69 12762
* 112 5212
+ 406 13362
= 13363 1
+ 2027 12762
+ 2293 13362
= 13366 2381
= 13362 1
* 2027 112
spec 12399 112 12400
* 406 127
= 13371 2025
refl 12772
law 13373
subst 13372 69 2027 4270 13374
= 1 13371
spec 12670 112 12671
subst 13376 12772 12762 13377 13374
subst 13368 12772 13369 13375 13378
subst 13368 13369 12628 13370 13379
refl 13365
law 13381
subst 13367 12762 12628 13380 13382
+ 1 13362
= 13363 13384
refl 13361
law 13386
subst 13385 69 2027 4270 13387
subst 13364 13365 13311 13383 13388
* 112 25
+ 406 311
= 13390 13391
spec 11171 5 11172
spec 13392 5207 13393
subst 13360 13361 13311 13389 13394
refl 13357
law 13396
subst 13359 13351 13311 13395 13397
+ 1 13354
= 13355 13399
= 13353 1
+ 218 12436
* 51 5212
+ 2400 13403
= 13404 1
+ 5 12436
+ 17 13403
= 13407 25
spec 56 5207 1949
refl 13406
law 13410
subst 13408 12436 5207 13409 13411
+ 1 13403
= 13404 13413
refl 13402
law 13415
subst 13414 218 5 5375 13416
subst 13405 13406 5356 13412 13417
spec 11742 5207 11748
subst 13401 13402 5356 13418 13419
refl 13352
law 13421
subst 13400 13350 5356 13420 13422
subst 13356 13357 13312 13398 13423
spec 13272 5356 13273
subst 13310 13352 13312 13424 13425
subst 13310 13312 13135 13349 13426
* 12851 5172
* 5359 5131
= 13429 11822
refl 13428
law 13431
subst 13430 5172 5356 5422 13432
* 1 5131
= 13122 13434
refl 13116
law 13436
subst 13435 168 12851 13293 13437
subst 13124 13428 13307 13433 13438
subst 13124 13307 13135 13427 13439
subst 13124 13135 13126 13306 13440
subst 13124 13126 6983 13132 13441
subst 13123 13116 6983 13442 13437
* 8532 1
= 13444 12997
= 1 13119
= 13119 1
* 569 356
* 13448 6983
* 576 618
* 13450 8532
* 1 8532
= 13451 13452
= 1195 5839
spec 66 569 1949
spec 13454 356 13455
refl 13449
law 13457
subst 13453 13448 6983 13456 13458
= 1 13451
* 13450 1
* 576 628
= 13461 13462
* 1262 1
* 747 59
= 13464 13465
all 13466
spec 86 569 1949
spec 13467 356 13468
spec 13463 6983 13469
subst 13460 13449 13117 13470 13458
subst 13447 13449 12939 13459 13471
refl 13117
law 13473
subst 13446 13117 12939 13472 13474
refl 12940
law 13476
subst 13445 12939 13117 13475 13477
subst 13121 6983 13116 13443 13478
* 5131 1
* 7535 13480
* 13122 1195
= 13481 13482
* 7581 59
* 625 1264
= 13484 13485
all 13486
* 5965 59
* 988 70
= 13488 13489
all 13490
all 13491
spec 412 168 1949
spec 13492 569 13493
spec 13487 5172 13494
spec 13483 12980 13495
subst 13115 13118 12940 13479 13496
refl 13001
law 13498
subst 13114 13001 12940 13497 13499
refl 12995
law 13501
subst 13113 12940 13001 13500 13502
subst 13000 13003 12986 13111 13503
+ 12992 1
= 12993 13505
refl 12991
law 13507
subst 13506 12938 12941 1949 13508
subst 12994 12995 12986 13504 13509
+ 12973 1
* 8533 13511
+ 12992 13089
= 13512 13513
* 12962 8
+ 12963 13095
= 13515 13516
all 13517
spec 74 6984 1949
spec 13518 12981 13519
spec 13514 1 13520
subst 12989 12991 12986 13510 13521
mp 12987 12988 13522
intro 13523
mp 12979 12983 13524
intro 13525
mp 12971 1949 13526
intro 13527
gen 13528
mp 12944 12960 13529
intro 13530
dne 13531
mp 12937 1949 13532
intro 13533
gen 13534
mp 12830 12928 13535
intro 13536
dne 13537
mp 12827 1949 13538
intro 13539
gen 13540
mp 435 1949 13541
intro 13542
dne 13543
intro 13544
intro 13545
intro 13546
intro 13547
gen 13548
gen 13549
gen 13550
gen 13551
mp 458 12817 13552
intro 13553
* 3562 69
= 13555 1
* 112 83
* 112 69
* 127 13558
= 13559 1
* 112 11273
* 146 148
= 1 13562
spec 13191 70 13192
refl 408
law 13565
subst 13563 408 13561 13564 13566
= 13559 1965
= 13558 1
* 17 148
= 1 13570
= 13570 1
= 13570 70
refl 11273
law 13574
subst 13573 70 2302 12385 13575
subst 13572 12760 12624 12781 13576
subst 13571 11273 12624 13577 13575
* 17 64
= 13161 1
* 1 69
= 13170 59
refl 13581
law 13583
subst 13582 69 2027 4270 13584
* 2302 5
spec 12379 5 12380
* 70 5
= 13182 2302
refl 13588
law 13590
subst 13589 70 2302 12385 13591
= 1 13182
spec 12362 5 12390
subst 13593 13588 13579 13594 13591
subst 13580 13588 13586 13592 13595
subst 13580 13586 13581 13587 13596
subst 13580 13581 12624 13585 13597
= 13558 311
refl 83
law 13600
subst 13599 59 64 12355 13601
subst 13569 13579 12624 13598 13602
subst 13569 12624 11273 13578 13603
refl 13557
law 13605
subst 13568 83 11273 13604 13606
subst 13560 13561 408 13567 13607
spec 11652 59 11655
subst 13556 13557 408 13608 13609
gen 13610
gen 13611
gen 13612
gen 13613
mp 413 13554 13614
intro 13615
spec 395 1 1949
mp 302 13617 1949
* 168 1
* 17 12264
s 13620
= 13619 13621
imp 13622 89
all 13623
imp 13624 89
s 59
* 6 13626
= 13627 399
spec 13623 13626 1949
s 64
* 193 13630
* 1 1
* 1 13632
s 13633
= 13631 13634
subst 1538 5 193 1949 2273
* 6 5
s 13637
* 7216 13638
= 13639 1
+ 13632 13633
+ 13632 13641
+ 13632 13642
+ 1 13643
+ 1 13644
+ 1 13645
+ 51 13646
+ 51 13647
* 193 193
* 193 13649
s 13650
* 6 6
* 6 13652
s 13653
= 1 13654
= 13654 1
+ 13647 51
+ 397 398
+ 397 13658
+ 397 13659
+ 5 13660
+ 5 13661
+ 5 13662
+ 51 13663
+ 13664 51
= 13665 1
+ 13646 51
+ 51 13667
+ 13663 51
+ 51 13669
= 13670 289
= 13669 1
+ 51 13645
+ 1 13673
spec 11778 13645 11780
+ 13645 51
+ 1 13676
+ 13662 51
+ 5 13678
= 13679 8
= 13678 1
+ 51 13644
+ 1 13682
spec 11778 13644 11780
+ 13644 51
+ 1 13685
+ 13661 51
+ 5 13687
= 13688 8
= 13687 1
+ 51 13643
+ 1 13691
spec 11778 13643 11780
+ 13643 51
+ 1 13694
+ 13660 51
+ 5 13696
= 13697 8
= 13696 1
+ 51 13642
+ 13632 13700
+ 397 289
+ 397 1
+ 51 13703
= 13702 13704
+ 12264 8
+ 12264 1
+ 5 13707
= 13706 13708
all 13709
spec 34 13632 1949
spec 13710 51 13711
spec 13705 13642 13712
+ 13642 51
+ 13632 13714
+ 13659 51
+ 397 13716
= 13717 13703
= 13716 1
+ 51 13641
+ 13632 13720
spec 13705 13641 13712
+ 13641 51
+ 13632 13723
+ 13658 51
+ 397 13725
= 13726 13703
= 13725 1
+ 51 13633
+ 13632 13729
spec 13705 13633 13712
+ 13633 51
+ 13632 13732
+ 398 51
+ 397 13734
= 13735 13703
+ 398 1
+ 1 398
= 13737 13738
spec 15 13633 1949
spec 13739 51 13740
refl 13733
law 13742
subst 13736 13732 13729 13741 13743
+ 13658 1
+ 397 13737
= 13745 13746
+ 12264 5
+ 13748 1
= 13749 13706
all 13750
spec 23 13632 1949
spec 13751 13633 13752
spec 13747 51 13753
subst 13728 13733 13730 13744 13754
subst 13728 13730 13720 13731 13755
refl 13724
law 13757
subst 13727 13723 13720 13756 13758
+ 13659 1
+ 397 13745
= 13760 13761
spec 13751 13641 13752
spec 13762 51 13763
subst 13719 13724 13721 13759 13764
subst 13719 13721 13700 13722 13765
refl 13715
law 13767
subst 13718 13714 13700 13766 13768
+ 13660 1
+ 397 13760
= 13770 13771
spec 13751 13642 13752
spec 13772 51 13773
subst 13699 13715 13701 13769 13774
subst 13699 13701 13691 13713 13775
refl 13695
law 13777
subst 13698 13694 13691 13776 13778
+ 13661 1
+ 5 13770
= 13780 13781
spec 22 13643 10297
spec 13782 51 13783
subst 13690 13695 13692 13779 13784
subst 13690 13692 13682 13693 13785
refl 13686
law 13787
subst 13689 13685 13682 13786 13788
+ 13662 1
+ 5 13780
= 13790 13791
spec 22 13644 10297
spec 13792 51 13793
subst 13681 13686 13683 13789 13794
subst 13681 13683 13673 13684 13795
refl 13677
law 13797
subst 13680 13676 13673 13796 13798
+ 13663 1
+ 5 13790
= 13800 13801
spec 22 13645 10297
spec 13802 51 13803
subst 13672 13677 13674 13799 13804
subst 13672 13674 13647 13675 13805
refl 13668
law 13807
subst 13671 13667 13647 13806 13808
+ 13664 1
+ 51 13800
= 13810 13811
spec 12311 13646 12312
spec 13812 51 13813
subst 13666 13668 13648 13809 13814
s 13647
= 1 13665
+ 13647 0
s 13818
+ 13664 0
s 13820
= 13821 193
add0 13647
law 13823
refl 13819
law 13825
subst 13822 13818 13647 13824 13826
addS 13647 0
law 13828
subst 13666 13819 13816 13827 13829
refl 13657
law 13831
subst 13817 13657 13816 13830 13832
= 13654 193
= 13653 1
+ 1 13632
+ 1 13836
+ 51 13837
* 289 13838
+ 5 397
+ 5 13840
+ 51 13841
* 5383 13842
= 13843 1
+ 1 13642
+ 13838 13845
+ 5 13659
+ 13842 13847
= 13848 1
+ 13837 13845
+ 51 13850
+ 13841 13847
+ 51 13852
= 13853 289
= 13852 1
+ 13836 13845
+ 1 13856
+ 13840 13847
+ 5 13858
= 13859 8
= 13858 1
+ 13632 13845
+ 1 13862
+ 397 13847
+ 5 13864
= 13865 8
+ 397 8
+ 5 13703
= 13867 13868
spec 13710 1 13711
spec 13869 13642 13870
refl 13863
law 13872
subst 13866 13862 13644 13871 13873
+ 13840 1
= 13875 13868
spec 22 13632 10297
spec 13876 13845 13877
subst 13861 13863 13645 13874 13878
refl 13857
law 13880
subst 13860 13856 13645 13879 13881
+ 13841 1
+ 5 13875
= 13883 13884
spec 22 13836 10297
spec 13885 13845 13886
subst 13855 13857 13646 13882 13887
refl 13851
law 13889
subst 13854 13850 13646 13888 13890
+ 13842 1
+ 51 13883
= 13892 13893
spec 12311 13837 12312
spec 13894 13845 13895
subst 13849 13851 13647 13891 13896
* 51 13838
* 1 13838
+ 13898 13899
* 51 13842
* 5 13842
+ 13901 13902
= 13903 1
+ 13838 13899
+ 13842 13902
= 13906 13892
= 13902 1
* 1 13837
+ 52 13909
* 5 13841
+ 10348 13911
= 13912 1
+ 1 13909
+ 5 13911
= 13915 8
= 13911 1
* 1 13836
+ 13632 13918
* 5 13840
+ 397 13920
= 13921 13703
* 5 8
+ 397 59
= 13923 13924
spec 73 1 10402
spec 13925 13632 13926
refl 13919
law 13928
subst 13922 13918 13641 13927 13929
spec 13925 13836 13926
subst 13917 13919 13642 13930 13931
refl 13914
law 13933
subst 13916 13909 13642 13932 13934
+ 1 13911
= 13912 13936
refl 13910
law 13938
subst 13937 52 1 10410 13939
subst 13913 13914 13845 13935 13940
spec 10417 13837 10418
subst 13908 13910 13845 13941 13942
refl 13905
law 13944
subst 13907 13899 13845 13943 13945
+ 1 13902
= 13903 13947
= 13901 1
* 51 13837
+ 12433 13950
* 51 13841
+ 12433 13952
= 13953 1
+ 51 13950
+ 51 13952
= 13956 289
= 13952 1
* 51 13836
+ 55 13959
* 51 13840
+ 218 13961
= 13962 1
+ 1 13959
+ 5 13961
= 13965 8
= 13961 1
* 51 13632
+ 55 13968
* 51 397
+ 218 13970
= 13971 1
+ 1 13968
+ 5 13970
= 13974 8
spec 56 13632 1949
refl 13973
law 13977
subst 13975 13968 13632 13976 13978
+ 1 13970
= 13971 13980
refl 13969
law 13982
subst 13981 55 1 10883 13983
subst 13972 13973 13836 13979 13984
spec 11746 1 11747
spec 11745 13632 13986
subst 13967 13969 13836 13985 13987
refl 13964
law 13989
subst 13966 13959 13836 13988 13990
+ 1 13961
= 13962 13992
refl 13960
law 13994
subst 13993 55 1 10883 13995
subst 13963 13964 13837 13991 13996
spec 11745 13836 13986
subst 13958 13960 13837 13997 13998
refl 13955
law 14000
subst 13957 13950 13837 13999 14001
+ 1 13952
= 13953 14003
refl 13951
law 14005
subst 14004 12433 51 12448 14006
subst 13954 13955 13838 14002 14007
spec 12455 13837 12456
subst 13949 13951 13838 14008 14009
refl 13900
law 14011
subst 13948 13898 13838 14010 14012
subst 13904 13905 13846 13946 14013
spec 5387 1 5388
spec 5386 13838 14015
subst 13844 13900 13846 14014 14016
subst 13844 13846 13647 13897 14017
* 289 13649
* 5383 13652
= 14020 5384
= 13652 1
* 289 289
* 5383 5383
= 14024 1
+ 289 13836
spec 12310 13836 12895
* 1 289
+ 12453 14028
* 51 5383
* 5 5383
+ 14030 14031
= 14032 1
+ 289 14028
+ 5383 14031
= 14035 12309
= 14031 1
+ 52 13632
+ 10348 397
+ 1 397
= 14039 14040
refl 14038
law 14042
subst 14041 52 1 10410 14043
spec 10417 1 10418
subst 14037 14038 13836 14044 14045
refl 14034
law 14047
subst 14036 14028 13836 14046 14048
+ 1 14031
= 14032 14050
= 14030 1
+ 12433 218
= 14053 1
+ 51 55
+ 51 218
= 14056 289
refl 14055
law 14058
subst 14057 55 1 10883 14059
+ 1 218
= 14053 14061
refl 12454
law 14063
subst 14062 12433 51 12448 14064
subst 14054 14055 289 14060 14065
spec 12455 1 12456
subst 14052 12454 289 14066 14067
refl 14029
law 14069
subst 14051 12453 289 14068 14070
subst 14033 14034 14026 14049 14071
spec 5386 289 14015
subst 14025 14029 14026 14072 14073
subst 14025 14026 13838 14027 14074
* 289 193
* 5383 6
= 14077 5384
refl 14076
law 14079
subst 14078 193 289 12917 14080
* 1 6
= 13652 14082
refl 13649
law 14084
subst 14083 193 289 12917 14085
subst 14022 14076 14023 14081 14086
subst 14022 14023 13838 14075 14087
refl 14019
law 14089
subst 14021 13649 13838 14088 14090
* 1 13652
= 13653 14092
refl 13650
law 14094
subst 14093 193 289 12917 14095
subst 13835 14019 13839 14091 14096
subst 13835 13839 13647 14018 14097
refl 13651
law 14099
subst 13834 13650 13647 14098 14100
subst 13656 13816 13657 13833 14101
subst 13656 13657 13648 13815 14102
subst 13655 13651 13648 14103 14100
+ 51 289
+ 51 13836
* 14105 14106
+ 51 5383
+ 51 13840
* 14108 14109
= 14110 1
+ 1 13845
+ 51 14112
+ 14106 14113
+ 5 13847
+ 51 14115
+ 14109 14116
= 14117 1
+ 13836 14113
+ 51 14119
+ 13840 14116
+ 51 14121
= 14122 289
= 14121 1
+ 13632 14113
+ 1 14125
+ 397 14116
+ 5 14127
= 14128 8
= 14127 1
+ 13632 14112
+ 51 14131
+ 397 14115
+ 51 14133
= 14134 289
= 14133 1
spec 13869 13845 13870
subst 14136 13863 13645 13874 14137
refl 14132
law 14139
subst 14135 14131 13645 14138 14140
spec 13705 14112 13712
subst 14130 14132 13673 14141 14142
refl 14126
law 14144
subst 14129 14125 13673 14143 14145
spec 13876 14113 13877
subst 14124 14126 13674 14146 14147
subst 14124 13674 13647 13675 14148
refl 14120
law 14150
subst 14123 14119 13647 14149 14151
+ 14109 1
+ 51 13875
= 14153 14154
spec 12311 13836 12312
spec 14155 14113 14156
subst 14118 14120 13648 14152 14157
* 51 14106
* 289 14106
+ 14159 14160
* 51 14109
* 5383 14109
+ 14162 14163
= 14164 1
+ 14106 14160
+ 14109 14163
= 14167 14153
= 14163 1
+ 1 13641
+ 14106 14170
+ 5 13658
+ 14109 14172
= 14173 1
+ 13836 14170
+ 51 14175
+ 13840 14172
+ 51 14177
= 14178 289
= 14177 1
+ 13632 14170
+ 1 14181
+ 397 14172
+ 5 14183
= 14184 8
spec 13869 13641 13870
refl 14182
law 14187
subst 14185 14181 13845 14186 14188
spec 13876 14170 13877
subst 14180 14182 14112 14189 14190
refl 14176
law 14192
subst 14179 14175 14112 14191 14193
spec 14155 14170 14156
subst 14174 14176 14113 14194 14195
* 1 14106
+ 14159 14197
* 5 14109
+ 14162 14199
= 14200 1
+ 14106 14197
+ 14109 14199
= 14203 14153
= 14199 1
+ 52 13918
+ 10348 13920
= 14207 1
+ 1 13918
+ 5 13920
= 14210 8
refl 14209
law 14212
subst 14211 13918 13641 13927 14213
+ 1 13920
= 14207 14215
refl 14206
law 14217
subst 14216 52 1 10410 14218
subst 14208 14209 14170 14214 14219
spec 10417 13836 10418
subst 14205 14206 14170 14220 14221
refl 14202
law 14223
subst 14204 14197 14170 14222 14224
+ 1 14199
= 14200 14226
= 14162 1
+ 12433 13959
+ 12433 13961
= 14230 1
+ 51 13959
+ 51 13961
= 14233 289
refl 14232
law 14235
subst 14234 13959 13836 13988 14236
= 14230 13992
refl 14229
law 14239
subst 14238 12433 51 12448 14240
subst 14231 14232 14106 14237 14241
spec 12455 13836 12456
subst 14228 14229 14106 14242 14243
refl 14198
law 14245
subst 14227 14159 14106 14244 14246
subst 14201 14202 14171 14225 14247
spec 5386 14106 14015
subst 14169 14198 14171 14248 14249
subst 14169 14171 14113 14196 14250
refl 14166
law 14252
subst 14168 14160 14113 14251 14253
+ 1 14163
= 14164 14255
refl 14161
law 14257
subst 14256 14159 14106 14244 14258
subst 14165 14166 14114 14254 14259
* 14108 1
+ 55 5384
= 14261 14262
spec 5387 289 5388
spec 14263 14106 14264
subst 14111 14161 14114 14260 14265
subst 14111 14114 13648 14158 14266
* 193 1
s 14268
* 14105 14269
* 14108 13638
= 14271 14261
= 13638 1
+ 13836 51
+ 13840 51
= 14275 1
+ 51 13632
+ 1 14277
spec 11778 13632 11780
+ 13632 51
+ 1 14280
+ 397 51
+ 5 14282
= 14283 8
= 13703 14040
spec 15 13632 1949
spec 14285 51 14286
refl 14281
law 14288
subst 14284 14280 14277 14287 14289
spec 13876 51 13877
subst 14276 14281 14278 14290 14291
subst 14276 14278 14106 14279 14292
s 13836
= 1 14275
+ 13836 0
s 14296
+ 13840 0
s 14298
= 14299 193
add0 13836
law 14301
refl 14297
law 14303
subst 14300 14296 13836 14302 14304
addS 13836 0
law 14306
subst 14276 14297 14294 14305 14307
refl 14274
law 14309
subst 14295 14274 14294 14308 14310
= 13638 193
= 13637 1
* 289 1
* 5383 5
= 14315 1
+ 55 13632
+ 218 397
= 14318 14040
refl 14317
law 14320
subst 14319 55 1 10883 14321
spec 5386 1 14015
subst 14316 14317 13836 14322 14323
= 13637 64
refl 14268
law 14326
subst 14325 193 289 12917 14327
subst 14313 14314 13836 14324 14328
refl 14269
law 14330
subst 14312 14268 13836 14329 14331
subst 14273 14294 14274 14311 14332
subst 14273 14274 14106 14293 14333
refl 14270
law 14335
subst 14272 14269 14106 14334 14336
* 1 13638
= 13639 14338
s 193
= 7216 1
+ 289 51
+ 5383 51
= 14343 1
+ 51 5218
+ 51 12867
= 14346 289
refl 14345
law 14348
subst 14347 5218 289 12900 14349
spec 12310 51 12895
subst 14344 14345 14105 14350 14351
s 289
= 1 14343
+ 289 0
s 14355
+ 5383 0
s 14357
= 14358 193
add0 289
law 14360
refl 14356
law 14362
subst 14359 14355 289 14361 14363
addS 289 0
law 14365
subst 14344 14356 14353 14364 14366
refl 14342
law 14368
subst 14354 14342 14353 14367 14369
= 7216 193
refl 14340
law 14372
subst 14371 193 289 12917 14373
subst 14341 14353 14342 14370 14374
subst 14341 14342 14105 14352 14375
* 14340 14269
refl 14377
law 14378
subst 14339 14340 14105 14376 14379
subst 13640 14270 14107 14337 14380
subst 13640 14107 13648 14267 14381
subst 13640 13648 13651 14104 14382
subst 13635 193 5 13636 14383
mp 13628 13629 14384
intro 14385
mp 13625 1949 14386
intro 14387
gen 14388
mp 196 13618 14389
intro 14390
dne 14391
intro 14392
gen 14393
mp 405 13616 14394
intro 14395
spec 198 1 1949
spec 2246 1 2247
mp 302 14398 1949
subst 1429 1 0 1949 5515
mp 2231 14399 14400
intro 14401
mp 192 14397 14402
intro 14403
gen 14404
mp 396 14396 14405
intro 14406
imp 383 89
all 14408
= 8923 17
imp 14410 89
all 14411
imp 14412 89
imp 14413 89
imp 673 14414
imp 14415 89
imp 14416 89
all 14417
imp 14418 89
* 193 5
spec 373 14420 1949
spec 14419 17 14421
imp 681 89
all 14423
imp 14424 89
spec 14423 1 1949
imp 8930 681
* 438 1
+ 14428 5
= 14429 569
imp 14430 89
all 14431
imp 14432 89
imp 14433 89
imp 6711 14434
imp 14435 89
imp 14436 6720
all 14437
= 376 576
imp 14439 89
all 14440
imp 14441 89
imp 14442 89
imp 242 14443
imp 14444 89
= 576 244
imp 14446 89
all 14447
imp 14448 89
imp 14449 89
imp 242 14450
imp 14451 89
imp 14445 14452
all 14453
all 14454
spec 387 112 1949
spec 14455 17 14456
spec 14438 5 14457
spec 14427 1 14458
mp 383 14459 1949
mp 251 14426 14460
intro 14461
mp 14425 1949 14462
intro 14463
gen 14464
mp 14409 14422 14465
intro 14466
dne 14467
gen 14468
gen 14469
gen 14470
mp 394 14407 14471
intro 14472
mp 382 1949 9069
intro 14474
dne 14475
mp 242 1949 14476
mp 380 1949 1949
intro 14478
intro 14479
mp 382 1949 14480
intro 14481
dne 14482
spec 521 1 1949
= 252 1
= 1 9082
subst 14486 376 127 1949 9092
subst 14485 376 244 9093 14487
mp 245 14484 14488
intro 14489
mp 523 1949 14490
intro 14491
gen 14492
mp 379 14483 14493
intro 14494
dne 14495
mp 248 14477 14496
intro 14497
intro 14498
gen 14499
gen 14500
gen 14501
gen 14502
mp 388 14473 14503
intro 14504
= 362 168
imp 14506 89
all 14507
imp 14508 89
imp 14509 89
imp 360 14510
imp 14511 89
imp 14512 89
all 14513
imp 14514 89
imp 372 14515
all 14516
+ 13619 5
= 14518 0
imp 14519 89
all 14520
imp 14521 89
imp 14522 89
imp 1125 14523
imp 14524 89
imp 14525 89
all 14526
imp 14527 89
ind 372
+ 58 0
= 14530 0
imp 14531 89
all 14532
imp 14533 89
imp 14534 89
imp 293 14535
imp 14536 89
spec 14526 0 1949
mp 293 1949 12832
* 193 0
+ 14540 0
= 14541 0
spec 14532 0 1949
* 6 0
+ 14544 0
= 14545 1
mul0 193
law 14547
add0 14540
law 14549
subst 14546 14540 0 14548 14550
mp 14542 14543 14551
intro 14552
mp 14534 14539 14553
intro 14554
mp 14537 14538 14555
intro 14556
mp 14528 14529 14557
+ 628 5
= 14559 356
imp 14560 89
all 14561
imp 14562 89
imp 14563 89
imp 11943 14564
imp 14565 89
imp 14566 89
all 14567
imp 14568 89
mp 366 1949 1949
intro 14570
intro 14571
mp 368 1949 14572
intro 14573
dne 14574
+ 1092 5
= 14576 618
imp 14577 89
all 14578
imp 14579 89
imp 14580 89
imp 12026 14581
imp 14582 89
imp 14583 89
all 14584
imp 14585 89
= 6 356
imp 14587 89
= 6922 618
imp 14589 89
all 14590
imp 14591 89
+ 628 168
= 14593 356
imp 14594 89
all 14595
imp 14596 89
imp 14597 89
imp 14592 14598
imp 14599 89
spec 14584 6 1949
imp 12866 89
= 6927 5
imp 14603 89
all 14604
imp 14605 89
imp 14602 14606
imp 6162 14607
spec 210 6 1949
spec 14608 356 14609
mp 1076 14610 1949
mp 14588 14611 1949
mp 14592 1949 14612
+ 361 6
= 14614 168
spec 14595 1 1949
+ 625 168
= 14617 1
s 362
s 9114
= 14620 193
refl 14619
law 14622
subst 14621 362 17 1949 14623
addS 361 5
law 14625
subst 14618 14619 168 14624 14626
mp 14615 14616 14627
intro 14628
mp 14597 14613 14629
intro 14630
mp 14600 14601 14631
intro 14632
mp 14586 1949 14633
intro 14634
+ 628 0
= 14636 356
imp 14637 89
all 14638
imp 14639 89
imp 14640 89
imp 9872 14641
imp 14642 89
spec 14584 0 1949
spec 293 112 1949
mp 9872 1949 14645
* 356 193
+ 14647 0
= 14648 168
spec 14638 193 1949
+ 9551 0
= 14651 1
+ 361 356
= 9393 1
+ 64 1
+ 64 168
= 14655 14656
refl 6
law 14658
subst 1066 6 356 1949 14659
refl 356
law 14661
subst 1666 356 6 14660 14662
+ 58 6
refl 14664
law 14665
subst 14657 6 356 14663 14666
subst 14654 14614 168 14627 14667
mulS 356 1
law 14669
add0 14647
law 14671
subst 14652 14647 14653 14670 14672
subst 14652 14653 168 14668 14673
mp 14649 14650 14674
intro 14675
mp 14640 14646 14676
intro 14677
mp 14643 14644 14678
intro 14679
mp 14586 1949 14680
intro 14681
mp 14588 14635 14682
intro 14683
dne 14684
mp 14586 1949 14685
intro 14686
gen 14687
mp 365 14575 14688
intro 14689
dne 14690
intro 14691
mp 368 1949 9284
intro 14693
dne 14694
mp 360 14692 14695
mp 14569 1949 14696
intro 14697
gen 14698
mp 371 1949 14699
intro 14700
dne 14701
intro 14702
gen 14703
mp 14517 14558 14704
gen 14705
mp 374 14505 14706
intro 14707
= 8 356
imp 14709 89
all 14710
imp 14711 89
imp 14712 341
imp 302 14713
all 14714
imp 14715 345
imp 14716 89
imp 14717 89
imp 302 14718
imp 14719 89
imp 14720 89
all 14721
imp 14722 89
imp 353 14723
all 14724
= 8 0
imp 14726 89
all 14727
imp 14728 89
imp 14729 341
imp 302 14730
all 14731
imp 14732 200
imp 14733 89
imp 14734 89
imp 302 14735
imp 14736 89
imp 14737 89
all 14738
imp 14739 89
ind 353
= 59 168
imp 14742 89
all 14743
imp 14744 89
imp 14729 14745
imp 302 14746
all 14747
imp 102 89
imp 14748 14749
imp 14750 89
imp 14751 89
imp 293 14752
imp 14753 89
spec 14738 193 1949
= 289 0
imp 14756 89
all 14757
imp 14758 89
spec 181 0 1949
spec 2207 1 2208
spec 2206 0 14761
mp 302 14762 1949
mp 14729 14763 1949
mp 14759 14760 14764
intro 14765
dne 14766
intro 14767
intro 14768
gen 14769
mp 14748 1949 14770
mp 102 14771 8905
intro 14772
mp 14751 14539 14773
intro 14774
mp 14754 14755 14775
intro 14776
mp 14740 14741 14777
= 8 618
imp 14779 89
all 14780
imp 14781 89
imp 14782 341
imp 302 14783
all 14784
imp 692 89
imp 14785 14786
imp 14787 89
imp 14788 89
imp 302 14789
imp 14790 89
imp 14791 89
all 14792
imp 14793 89
* 5 168
= 289 14795
imp 14796 89
all 14797
imp 14798 89
* 17 356
= 59 14800
imp 14801 89
all 14802
imp 14803 89
imp 14712 14804
imp 302 14805
all 14806
= 113 14795
imp 14808 89
all 14809
imp 14810 89
imp 14811 89
imp 14807 14812
imp 14813 89
imp 14814 89
imp 14799 14815
imp 14816 89
spec 14792 14082 1949
= 289 168
imp 14819 89
all 14820
imp 14821 89
spec 308 6 2125
mp 302 14823 1949
spec 293 5 1949
mp 14822 14824 14825
mp 14799 1949 14826
imp 1066 89
= 70 112
imp 14829 89
all 14830
imp 14831 89
= 70 148
imp 14833 89
all 14834
imp 14835 89
imp 14832 14836
spec 322 1 1949
spec 321 5 14838
spec 14837 168 14839
imp 421 473
imp 302 14841
spec 14842 1 1949
mp 302 14843 1949
spec 324 17 12147
spec 209 168 9646
mp 14712 14846 1949
mp 14828 14847 1949
mp 360 14845 14848
mp 337 14844 14849
mp 341 14840 14850
mp 14804 1949 14851
intro 14852
= 64 14795
spec 14802 5 1949
= 2302 14800
subst 1429 1 168 1949 5515
* 1 356
= 361 14858
spec 66 168 1949
spec 14859 5 14860
subst 14856 168 1 14857 14861
mp 14854 14855 14862
intro 14863
mp 14804 1949 14864
intro 14865
mp 14828 14853 14866
intro 14867
dne 14868
intro 14869
intro 14870
gen 14871
mp 14807 1949 14872
= 8 14795
imp 14874 89
all 14875
imp 14876 89
spec 8062 1 8063
spec 9813 14082 14878
mp 121 14879 1949
spec 332 1 1949
spec 331 6 14881
mp 14822 14882 14825
mp 14877 14880 14883
mp 14811 14873 14884
intro 14885
mp 14814 14827 14886
intro 14887
mp 14817 14818 14888
intro 14889
intro 14890
mp 121 1949 1949
intro 14892
intro 14893
mp 346 1949 14894
intro 14895
dne 14896
mp 121 14891 14897
intro 14898
mp 344 1949 1949
intro 14900
intro 14901
mp 346 1949 14902
intro 14903
dne 14904
mp 344 14899 14905
intro 14906
mp 347 1949 1949
intro 14908
intro 14909
mp 349 1949 14910
intro 14911
dne 14912
mp 347 14907 14913
intro 14914
mp 349 1949 8233
intro 14916
dne 14917
mp 302 14915 14918
intro 14919
mp 350 14920 1949
mp 14794 1949 14921
intro 14922
gen 14923
mp 352 1949 14924
intro 14925
dne 14926
intro 14927
gen 14928
mp 14725 14778 14929
gen 14930
mp 355 14708 14931
intro 14932
+ 10351 1
= 14934 69
imp 14935 89
all 14936
imp 14937 89
= 25 10351
imp 14939 89
all 14940
imp 14941 89
= 113 11158
imp 14943 89
all 14944
imp 14945 89
+ 11158 1
= 14947 5
imp 14948 89
all 14949
imp 14950 89
imp 14951 121
imp 14946 14952
spec 9814 10348 9815
spec 14953 59 14954
= 5 10348
spec 9653 10348 9654
= 1 10351
refl 10348
law 14959
subst 14958 10348 5 10374 14960
mp 14956 14957 14961
mp 14942 14955 14962
= 14947 148
imp 14964 89
all 14965
imp 14966 89
imp 302 14967
imp 11965 14968
= 147 2326
imp 14970 89
all 14971
imp 14972 89
imp 108 14973
imp 9864 14974
all 14975
= 7800 112
imp 14977 89
all 14978
imp 14979 89
+ 2328 1
= 14981 148
imp 14982 89
all 14983
imp 14984 89
imp 108 14985
imp 14980 14986
all 14987
all 14988
spec 157 5 1949
spec 14989 5 14990
spec 14976 51 14991
spec 14969 1 14992
mp 8268 14993 8270
mp 302 14994 1949
mp 14938 14963 14995
intro 14996
gen 14997
gen 14998
mp 333 14933 14999
intro 15000
+ 12869 1
= 15002 12867
imp 15003 89
all 15004
imp 15005 89
= 11038 18
imp 15007 89
all 15008
imp 15009 89
imp 15010 9811
all 15011
spec 166 5 1949
spec 15012 1 15013
spec 164 51 15014
= 169 12867
imp 15016 89
all 15017
imp 15018 89
= 15002 168
imp 15020 89
all 15021
imp 15022 89
+ 5394 1
= 15024 356
imp 15025 89
all 15026
imp 15027 89
= 15024 5
imp 15029 89
all 15030
imp 15031 89
imp 6162 15032
imp 15028 15033
+ 5399 1
= 15035 17
imp 15036 89
all 15037
imp 15038 89
= 15035 5
imp 15040 89
all 15041
imp 15042 89
imp 108 15043
imp 15039 15044
all 15045
spec 125 12867 1949
spec 15046 6 15047
spec 15034 5218 15048
= 12867 6
imp 12871 15032
spec 110 12867 1949
spec 15051 6 15052
subst 1066 6 5383 12888 14659
subst 12871 5383 6 15054 12868
mp 15050 15053 15055
mp 15023 15049 15056
= 7 12867
imp 15058 89
all 15059
imp 15060 89
= 722 168
imp 15062 89
all 15063
imp 15064 89
imp 186 6162
imp 15065 15066
spec 6175 193 6176
spec 15067 5218 15068
mp 173 15069 1949
= 193 5218
imp 12898 186
spec 110 193 1949
spec 15072 5218 15073
subst 12901 5218 289 12900 12915
subst 12898 289 5218 15075 12917
mp 15071 15074 15076
mp 15061 15070 15077
mp 15019 15057 15078
mp 15006 15015 15079
intro 15080
gen 15081
gen 15082
mp 326 15001 15083
intro 15084
= 1965 406
imp 15086 89
all 15087
imp 15088 89
* 112 64
= 15090 69
spec 15087 64 1949
* 127 2027
= 15093 1
* 311 5
* 2326 17
= 15096 2302
refl 15095
law 15098
subst 15097 311 17 1949 15099
= 1 15096
spec 11653 1 11654
spec 11203 5 15102
subst 15101 15095 15090 15103 15099
subst 15094 15095 69 15100 15104
mp 15091 15092 15105
intro 15106
mp 15089 1949 15107
intro 15108
gen 15109
mp 314 1949 15110
intro 15111
dne 15112
intro 15113
gen 15114
gen 15115
gen 15116
mp 323 15085 15117
intro 15118
+ 12433 1
= 15120 69
imp 15121 89
all 15122
imp 15123 89
= 289 12433
imp 15125 89
all 15126
imp 15127 89
= 15120 5
imp 15129 89
all 15130
imp 15131 89
imp 15132 302
imp 15128 15133
spec 2207 12433 2208
spec 15134 59 15135
= 51 12433
= 51 1
imp 15138 302
spec 110 51 1949
spec 15139 12433 15140
= 1 12433
refl 12433
law 15143
subst 15142 12433 51 12448 15144
mp 15137 15141 15145
mp 15128 15136 15146
= 15120 148
imp 15148 89
all 15149
imp 15150 89
imp 302 15151
imp 550 15152
= 9883 2326
imp 15154 89
all 15155
imp 15156 89
imp 108 15157
imp 417 15158
all 15159
spec 9898 5 9899
spec 15160 51 15161
spec 15153 1 15162
mp 298 15163 1949
mp 302 15164 1949
mp 15124 15147 15165
intro 15166
intro 15167
gen 15168
gen 15169
mp 310 15119 15170
intro 15171
imp 97 293
spec 175 0 1949
spec 15173 1 15174
mp 97 15175 11925
gen 15176
mp 294 15172 15177
intro 15178
= 51 225
imp 15180 89
all 15181
imp 15182 89
imp 15183 89
imp 223 15184
imp 15185 89
= 51 244
imp 15187 89
all 15188
imp 15189 89
imp 15190 89
imp 242 15191
imp 15192 89
s 2319
+ 15194 1
= 15195 258
imp 15196 89
all 15197
imp 15198 89
+ 263 2319
= 51 15200
imp 15201 89
all 15202
imp 15203 89
imp 15204 89
imp 15199 15205
imp 15206 89
imp 15193 15207
imp 236 15208
all 15209
all 15210
imp 15186 89
imp 15211 15212
imp 15213 89
imp 15214 89
imp 15186 15215
imp 15216 89
imp 15217 89
all 15218
imp 15219 89
spec 285 51 1949
s 12433
= 217 15222
imp 15223 89
all 15224
imp 15225 89
* 1 15222
+ 15227 51
= 51 15228
imp 15229 89
all 15230
imp 15231 89
imp 15232 89
imp 15226 15233
imp 15234 89
* 168 51
s 15236
= 7 15237
imp 15238 89
all 15239
imp 15240 89
* 1 15237
+ 15242 5
= 51 15243
imp 15244 89
all 15245
imp 15246 89
imp 15247 89
imp 15241 15248
imp 15249 89
+ 5228 1
* 256 51
s 15252
= 15251 15253
imp 15254 89
all 15255
imp 15256 89
* 1 15253
+ 15258 5207
= 51 15259
imp 15260 89
all 15261
imp 15262 89
imp 15263 89
imp 15257 15264
imp 15265 89
imp 15250 15266
imp 236 15267
all 15268
all 15269
imp 15235 89
imp 15270 15271
imp 15272 89
imp 15273 89
imp 15235 15274
imp 15275 89
spec 15218 51 1949
+ 216 0
= 15278 15222
spec 15224 0 1949
= 15278 1
+ 51 51
= 1 15222
= 15222 1
= 1 15282
= 15282 1
+ 51 0
s 15287
= 15288 193
add0 51
law 15290
refl 15288
law 15292
subst 15289 15287 51 15291 15293
addS 51 0
law 15295
subst 15286 15288 216 15294 15296
refl 15282
law 15298
subst 15285 15282 216 15297 15299
= 15222 193
refl 15222
law 15302
subst 15301 12433 51 12448 15303
subst 15284 216 15282 15300 15304
subst 15283 15222 15282 15305 15303
+ 15282 0
add0 15282
law 15308
= 15278 12903
refl 15278
law 15311
subst 15310 216 15282 15300 15312
subst 15281 15307 15282 15309 15313
subst 15281 15282 15222 15306 15314
mp 15279 15280 15315
intro 15316
mp 15226 1949 15317
* 0 15222
+ 15319 51
= 51 15320
spec 15230 0 1949
= 1 15320
= 15320 1
+ 0 51
spec 3 51 1949
= 15320 5218
= 15319 1
* 0 15282
spec 49 15282 1949
= 15319 48
refl 15319
law 15332
subst 15331 15222 15282 15305 15333
subst 15328 15329 0 15330 15334
refl 15320
law 15336
subst 15327 15319 0 15335 15337
subst 15324 15325 51 15326 15338
subst 15323 15320 51 15339 15337
mp 15321 15322 15340
intro 15341
mp 15232 15318 15342
intro 15343
mp 15235 1949 15344
mp 15270 1949 8323
mp 15235 15346 15344
intro 15347
mp 15273 15345 15348
intro 15349
mp 15276 15277 15350
intro 15351
mp 15220 15221 15352
intro 15353
gen 15354
mp 288 15179 15355
intro 15356
spec 6175 1 6176
spec 11919 5 15358
spec 7197 1 7198
mp 108 15360 1949
mp 187 15361 1949
mp 186 15359 15362
mp 204 15363 1949
mp 8305 8306 15364
intro 15365
dne 15366
intro 15367
intro 15368
gen 15369
gen 15370
mp 215 15357 15371
intro 15372
mp 192 14397 1949
spec 1615 1 1949
+ 618 5
= 15376 1
= 1 133
refl 135
law 15379
subst 15378 135 17 1949 15380
subst 1677 17 135 15381 2306
= 15376 128
+ 51 8069
+ 112 193
+ 127 6
= 1 15386
= 15386 1
+ 112 289
+ 127 5383
= 15390 1
+ 51 113
+ 51 7884
= 15393 289
spec 5396 1 5397
refl 15392
law 15396
subst 15394 113 8069 15395 15397
+ 127 289
+ 51 128
= 15399 15400
spec 10751 51 10752
spec 15401 1 15402
subst 15391 15392 15384 15398 15403
= 15386 128
refl 15385
law 15406
subst 15405 193 289 12917 15407
subst 15388 15389 15384 15404 15408
subst 15387 15385 15384 15409 15407
+ 5359 1
+ 5361 5
= 15412 1
+ 5361 1
= 15414 15400
spec 12311 112 12312
spec 15415 1 15416
subst 15413 15392 15384 15398 15417
= 15376 13
refl 722
law 15420
subst 15419 356 5359 5418 15421
subst 15377 15411 15384 15418 15422
subst 15377 15384 15385 15410 15423
subst 15383 193 5 13636 15424
subst 15377 135 17 15382 15425
mp 11914 15375 15426
intro 15427
mp 1617 1949 15428
intro 15429
gen 15430
mp 196 15374 15431
intro 15432
dne 15433
mp 11917 1949 15434
intro 15435
= 112 113
= 1 5402
refl 12874
law 15439
subst 15438 12874 17 13283 15440
subst 15437 0 1 14400 15441
subst 1436 25 5 1949 15442
mp 37 1949 15443
intro 15444
dne 15445
mp 11917 1949 15446
intro 15447
mp 192 15436 15448
intro 15449
dne 15450
mp 11917 1949 15451
intro 15452
gen 15453
mp 107 1949 15454
intro 15455
dne 15456
intro 15457
intro 15458
gen 15459
gen 15460
mp 211 15373 15461
intro 15462
imp 186 89
= 8 168
imp 15465 89
all 15466
imp 15467 89
imp 15464 15468
all 15469
imp 206 15470
all 15471
imp 97 89
imp 15473 14729
all 15474
ind 206
mp 97 1949 11925
intro 15477
dne 15478
intro 15479
gen 15480
mp 15475 15476 15481
= 25 356
imp 15483 89
all 15484
imp 15485 89
spec 175 1 1949
spec 174 17 15487
imp 14786 421
spec 15489 1 1949
= 619 6
imp 15491 89
all 15492
imp 15493 89
imp 692 15494
spec 175 17 1949
spec 15495 1 15496
mp 121 15497 1949
subst 6172 193 5 13636 15498
mp 11917 1949 15499
intro 15500
mp 345 15490 15501
mp 337 15488 15502
subst 14782 193 5 13636 15503
mp 15486 1949 15504
intro 15505
gen 15506
mp 196 15374 15507
intro 15508
dne 15509
mp 15468 1949 15510
intro 15511
spec 97 6 1949
subst 14712 0 1 14400 15513
mp 15468 1949 15514
intro 15515
mp 192 15512 15516
intro 15517
dne 15518
intro 15519
gen 15520
intro 15521
gen 15522
mp 15472 15482 15523
mp 207 15463 15524
intro 15525
= 193 0
imp 15527 89
= 6 193
imp 15529 89
all 15530
imp 15531 89
imp 15528 15532
imp 198 15533
all 15534
= 0 0
imp 15536 89
= 0 193
imp 15538 89
all 15539
imp 15540 89
imp 15537 15541
ind 198
mp 15536 1949 2286
intro 15544
dne 15545
intro 15546
mp 15542 15543 15547
= 193 193
spec 15530 1 1949
refl 193
law 15551
mp 15549 15550 15552
intro 15553
intro 15554
intro 15555
gen 15556
mp 15535 15548 15557
mp 199 15526 15558
intro 15559
mp 186 15359 1949
spec 110 1 1949
spec 109 5 15562
subst 1538 5 1 1949 2273
mp 1429 15563 15564
mp 204 15561 15565
mp 8305 8306 15566
intro 15567
intro 15568
gen 15569
gen 15570
mp 190 15560 15571
intro 15572
nz 1
law 15574
+ 5 193
= 15576 12872
+ 1 6
= 15578 12903
= 6 0
imp 15579 15580
+ 1 168
= 15582 13
= 168 5
imp 15583 15584
all 15585
spec 46 193 1949
spec 15586 0 15587
spec 15581 5 15588
+ 17 6
= 15590 1
= 1 12874
refl 12872
law 15593
subst 15592 12872 5 12878 15594
subst 12850 5 12872 15595 1949
+ 17 5383
= 15597 1
+ 17 289
= 15599 12860
spec 10595 51 10596
spec 15600 1 15601
subst 15598 11777 12847 12858 15602
= 15590 25
refl 15576
law 15605
subst 15604 193 289 12917 15606
subst 15591 11776 12847 15603 15607
subst 15591 12847 7 12893 15608
subst 15591 7 12872 15596 15609
mp 15577 15589 15610
mp 15527 15575 15611
mp 89 1949 15612
intro 15613
gen 15614
mp 179 1949 15615
intro 15616
dne 15617
intro 15618
gen 15619
mp 182 15573 15620
intro 15621
spec 15063 1 1949
+ 356 5
= 15624 193
= 1 135
refl 25
law 15627
subst 15626 25 5 1949 15628
subst 1538 5 25 15629 2273
= 15624 1
+ 51 42
s 25
s 135
= 1 15634
= 15634 1
+ 42 51
+ 5 112
+ 15638 51
= 15639 1
+ 1 12851
spec 11778 17 11780
+ 1 12869
+ 5 5394
= 15644 8
refl 15643
law 15646
subst 15645 12869 12851 13278 15647
+ 15638 1
= 15649 10593
spec 22 17 10297
spec 15650 51 15651
subst 15640 15643 15641 15648 15652
subst 15640 15641 15632 15642 15653
s 42
= 1 15639
+ 42 0
s 15657
+ 15638 0
s 15659
= 15660 193
add0 42
law 15662
refl 15658
law 15664
subst 15661 15657 42 15663 15665
addS 42 0
law 15667
subst 15640 15658 15655 15666 15668
refl 15637
law 15670
subst 15656 15637 15655 15669 15671
= 15634 193
spec 8070 1 8071
refl 15633
law 15675
subst 15673 25 42 15674 15676
subst 15636 15655 15637 15672 15677
subst 15636 15637 15632 15654 15678
subst 15635 15633 15632 15679 15676
+ 5359 5
= 15681 1
+ 51 135
= 15683 289
refl 12860
law 15685
subst 15684 25 42 15674 15686
= 15411 15392
spec 12311 17 12312
spec 15688 1 15689
subst 15682 12860 15632 15687 15690
= 15624 13
refl 169
law 15693
subst 15692 168 12851 13293 15694
subst 15631 12859 15632 15691 15695
subst 15631 15632 15633 15680 15696
subst 15625 25 5 15630 15697
mp 170 15623 15698
intro 15699
mp 15065 1949 15700
intro 15701
gen 15702
mp 107 1949 15703
intro 15704
dne 15705
intro 15706
gen 15707
gen 15708
mp 176 15622 15709
intro 15710
spec 130 1 1949
+ 113 5
= 15713 18
= 11038 113
= 7884 112
imp 15715 15716
= 7751 8
= 7750 5
imp 15718 15719
all 15720
spec 40 113 1949
spec 15721 17 15722
spec 15717 5 15723
+ 7884 17
= 15725 1
+ 1 15638
+ 133 5
= 1 15728
= 15728 1
+ 17 127
+ 15731 5
= 15732 1
+ 5 8069
spec 32 112 10611
+ 17 7884
= 15736 25
refl 10593
law 15738
subst 15737 113 8069 15395 15739
+ 15731 1
+ 17 128
= 15741 15742
spec 10254 112 10255
spec 15743 1 15744
subst 15733 10593 15734 15740 15745
subst 15733 15734 15727 15735 15746
= 15728 13
spec 5396 5 5397
refl 159
law 15750
subst 15748 135 15638 15749 15751
subst 15730 15649 15727 15747 15752
subst 15729 159 15727 15753 15751
+ 8069 5
+ 5 127
+ 15756 17
= 15757 1
+ 1 135
+ 5 133
= 15760 8
refl 15759
law 15762
subst 15761 135 15638 15749 15763
+ 15756 1
= 15765 10760
spec 22 112 10297
spec 15766 5 15767
subst 15758 15759 15727 15764 15768
= 15725 42
refl 15713
law 15771
subst 15770 113 8069 15395 15772
subst 15726 15755 15727 15769 15773
subst 15726 15727 159 15754 15774
subst 15726 159 18 1949 15775
mp 15714 15724 15776
mp 114 15712 15777
intro 15778
mp 132 1949 15779
intro 15780
gen 15781
mp 162 1949 15782
intro 15783
dne 15784
intro 15785
gen 15786
gen 15787
gen 15788
mp 167 15711 15789
intro 15790
= 5300 146
imp 15792 89
all 15793
imp 15794 89
= 5312 5141
imp 15796 89
all 15797
imp 15798 89
+ 5207 1965
+ 5141 15800
= 15801 146
spec 15797 15800 1949
+ 5212 64
+ 1380 15804
= 15805 1015
= 1 10144
refl 532
law 15808
subst 15807 532 127 1949 15809
subst 1460 127 532 15810 9085
* 10144 5
+ 5212 15812
+ 1380 15813
* 10144 1
= 15814 15815
= 1 7884
refl 113
law 15818
subst 15817 113 17 1949 15819
subst 1677 17 113 15820 2306
= 15814 1
+ 5207 854
+ 2308 15823
+ 64 15824
* 532 113
* 10144 7884
= 1 15827
= 15827 1
+ 5 252
* 15830 8069
+ 17 569
* 15832 15756
= 15833 1
+ 64 5207
+ 2308 854
+ 15835 15836
+ 2027 5212
+ 894 6654
+ 15838 15839
= 15840 1
+ 5207 15836
+ 64 15842
+ 5212 15839
+ 2027 15844
= 15845 2368
+ 5212 10224
+ 894 5213
= 15847 15848
spec 13336 2308 13337
spec 15849 854 15850
refl 15843
law 15852
subst 15846 15842 15824 15851 15853
+ 15838 1
+ 2027 5213
= 15855 15856
spec 11105 5207 11106
spec 15857 15836 15858
subst 15841 15843 15825 15854 15859
* 5 8069
* 252 8069
+ 15861 15862
* 17 15756
* 569 15756
+ 15864 15865
= 15866 1
+ 15835 15862
+ 15838 15865
= 15869 15855
= 15865 1
+ 1148 5141
+ 2348 1380
= 15873 1
+ 2308 5141
+ 894 1380
= 15876 10224
spec 10824 112 10825
refl 15875
law 15879
subst 15877 5141 854 15878 15880
+ 1 1380
= 15873 15882
refl 15872
law 15884
subst 15883 1148 2308 10826 15885
subst 15874 15875 15836 15881 15886
* 569 8
+ 2348 2433
= 15888 15889
* 576 8
+ 1193 1195
= 15891 15892
all 15893
spec 74 252 1949
spec 15894 1 15895
spec 15890 112 15896
subst 15871 15872 15836 15887 15897
refl 15868
law 15899
subst 15870 15862 15836 15898 15900
+ 1 15865
= 15866 15902
= 15864 1
+ 59 5207
+ 69 5212
= 15906 5214
refl 15905
law 15908
subst 15907 59 64 12355 15909
spec 10365 1 10366
spec 72 112 15911
subst 15904 15905 15835 15910 15912
refl 15863
law 15914
subst 15903 15861 15835 15913 15915
subst 15867 15868 15837 15901 15916
* 15832 1
+ 70 2433
= 15918 15919
* 135 1
+ 311 59
= 15921 15922
all 15923
spec 80 5 1949
spec 15924 252 15925
spec 15920 8069 15926
subst 15834 15863 15837 15917 15927
subst 15834 15837 15825 15860 15928
* 15830 113
* 15832 7884
= 15931 15918
refl 15930
law 15933
subst 15932 113 8069 15395 15934
* 1 7884
= 15827 15936
spec 10459 5 10460
refl 15826
law 15939
subst 15937 532 15830 15938 15940
subst 15829 15930 15831 15935 15941
subst 15829 15831 15825 15929 15942
subst 15828 15826 15825 15943 15940
+ 2308 5207
+ 64 15945
+ 854 15946
+ 894 5212
+ 2027 15948
+ 6654 15949
= 15950 1
+ 854 15945
+ 64 15952
+ 6654 15948
+ 2027 15954
= 15955 2368
= 15954 1
+ 854 5207
+ 2308 15958
+ 6654 5212
+ 894 15960
= 15961 10224
+ 6654 1
+ 1 6654
= 15963 15964
spec 15 854 1949
spec 15965 5207 15966
refl 15959
law 15968
subst 15962 15958 15823 15967 15969
+ 6654 10224
+ 894 15963
= 15971 15972
+ 6681 8
+ 6681 1
+ 5 15975
= 15974 15976
all 15977
spec 34 854 1949
spec 15978 2308 15979
spec 15973 5207 15980
subst 15957 15959 15824 15970 15981
refl 15953
law 15983
subst 15956 15952 15824 15982 15984
+ 6654 2368
+ 2027 15963
= 15986 15987
spec 15978 64 15979
spec 15988 15945 15989
subst 15951 15953 15825 15985 15990
* 532 1
+ 5207 15992
+ 854 15993
+ 6654 15813
= 15995 15963
= 15813 1
+ 64 2308
+ 5207 15998
+ 2027 894
+ 5212 16000
= 16001 1
+ 5207 2308
+ 64 16003
+ 5212 894
+ 2027 16005
= 16006 2368
spec 5215 2308 5216
refl 16004
law 16009
subst 16007 16003 15945 16008 16010
+ 5212 2368
= 16012 15856
spec 13336 64 13337
spec 16013 2308 16014
subst 16002 16004 15946 16011 16015
= 15813 5213
= 15812 1
* 15830 1
* 15832 5
= 16020 1
+ 59 1148
+ 69 2348
= 16023 1
+ 64 1148
+ 2027 2348
= 16026 2368
refl 16025
law 16028
subst 16027 1148 2308 10826 16029
= 16023 10830
refl 16022
law 16032
subst 16031 59 64 12355 16033
subst 16024 16025 15998 16030 16034
spec 15920 1 15926
subst 16021 16022 15998 16035 16036
= 15812 64
refl 15992
law 16039
subst 16038 532 15830 15938 16040
subst 16018 16019 15998 16037 16041
refl 15993
law 16043
subst 16017 15992 15998 16042 16044
subst 15997 15999 15946 16016 16045
refl 15994
law 16047
subst 15996 15993 15946 16046 16048
+ 1 15813
= 15814 16050
+ 5141 15993
refl 16052
law 16053
subst 16051 5141 854 15878 16054
subst 15822 15994 15947 16049 16055
subst 15822 15947 15825 15991 16056
subst 15822 15825 15826 15944 16057
subst 15816 113 17 15821 16058
subst 15806 532 127 15811 16059
mp 15802 15803 16060
intro 16061
mp 15799 1949 16062
intro 16063
gen 16064
mp 116 1949 16065
intro 16066
dne 16067
mp 15795 1949 16068
intro 16069
gen 16070
mp 131 1949 16071
intro 16072
dne 16073
intro 16074
intro 16075
gen 16076
gen 16077
gen 16078
gen 16079
mp 158 15791 16080
intro 16081
+ 252 112
+ 16083 1
= 16084 133
imp 16085 89
all 16086
imp 16087 89
+ 569 127
+ 16089 1
= 16090 16083
imp 16091 89
all 16092
imp 16093 89
+ 16083 8
= 16095 133
spec 16092 8 1949
+ 16089 18
= 16098 8069
+ 10144 1
= 16098 16100
= 16098 1
+ 112 252
+ 5 16103
+ 1 16104
+ 532 113
+ 10144 7884
= 1 16107
= 16107 1
+ 15830 8069
+ 15832 15756
= 16111 1
+ 1 16103
+ 5 16113
spec 32 16103 10611
+ 252 8069
+ 5 16116
+ 569 15756
+ 17 16118
= 16119 25
= 16118 1
+ 1 16083
+ 5 16089
= 16123 8
spec 10459 112 10460
refl 16122
law 16126
subst 16124 16083 16103 16125 16127
+ 569 8
+ 5 7812
= 16129 16130
+ 576 8
+ 5 6145
= 16132 16133
all 16134
spec 34 252 1949
spec 16135 1 16136
spec 16131 112 16137
subst 16121 16122 16113 16128 16138
refl 16117
law 16140
subst 16120 16116 16113 16139 16141
+ 15832 1
+ 17 7812
= 16143 16144
spec 10254 252 10255
spec 16145 8069 16146
subst 16112 16117 16114 16142 16147
subst 16112 16114 16105 16115 16148
+ 15830 113
+ 15832 7884
= 16151 16143
refl 16150
law 16153
subst 16152 113 8069 15395 16154
+ 1 7884
= 16107 16156
refl 16106
law 16158
subst 16157 532 15830 15938 16159
subst 16109 16150 16110 16155 16160
subst 16109 16110 16105 16149 16161
subst 16108 16106 16105 16162 16159
+ 16103 13
+ 127 569
+ 16165 10306
= 16166 1
+ 1 15830
+ 112 16168
+ 5 15832
+ 127 16170
= 16171 1
+ 112 15830
+ 1 16173
+ 127 15832
+ 5 16175
= 16176 8
+ 127 25
= 16178 15742
spec 10751 5 10752
spec 16179 252 16180
refl 16174
law 16182
subst 16177 16173 16104 16181 16183
spec 10761 15830 10762
subst 16172 16174 16105 16184 16185
+ 252 13
+ 112 16187
+ 569 10306
+ 127 16189
= 16190 128
= 16189 1
+ 1 532
+ 5 10144
= 16194 8
refl 16193
law 16196
subst 16195 532 15830 15938 16197
spec 16131 5 16137
subst 16192 16193 16168 16198 16199
refl 16188
law 16201
subst 16191 16187 16168 16200 16202
+ 16165 1
+ 127 7812
= 16204 16205
+ 532 1
= 16207 10748
all 16208
spec 23 112 1949
spec 16209 252 16210
spec 16206 13 16211
subst 16167 16188 16169 16203 16212
subst 16167 16169 16105 16186 16213
+ 16103 8
+ 16165 18
= 16216 16204
refl 16215
law 16218
subst 16217 8 13 10553 16219
+ 1 18
= 16098 16221
refl 16095
law 16223
subst 16222 16083 16103 16125 16224
subst 16102 16215 16164 16220 16225
subst 16102 16164 16105 16214 16226
subst 16102 16105 16106 16163 16227
subst 16101 113 17 15821 16228
subst 16099 532 127 15811 16229
mp 16096 16097 16230
intro 16231
mp 16094 1949 16232
intro 16233
gen 16234
mp 116 1949 16235
intro 16236
dne 16237
mp 16088 1949 16238
intro 16239
gen 16240
mp 131 1949 16241
intro 16242
dne 16243
intro 16244
intro 16245
gen 16246
gen 16247
gen 16248
gen 16249
mp 145 16082 16250
intro 16251
= 10759 17
spec 14978 8 1949
+ 252 18
= 16255 1
= 16255 13
= 1 7750
subst 16258 7884 112 1949 7891
refl 112
law 16260
subst 1743 112 7884 16259 16261
+ 1 15756
+ 7750 5
= 1 16264
= 16264 1
+ 8066 5
= 16267 1
+ 5 5395
spec 32 127 10611
+ 17 532
= 16271 25
spec 10520 1 10521
refl 10760
law 16274
subst 16272 128 5395 16273 16275
+ 8066 1
+ 17 7800
= 16277 16278
spec 10254 127 10255
spec 16279 1 16280
subst 16268 10760 16269 16276 16281
subst 16268 16269 16263 16270 16282
= 16264 13
spec 10520 5 10521
refl 11038
law 16286
subst 16284 7884 15756 16285 16287
subst 16266 15765 16263 16283 16288
subst 16265 11038 16263 16289 16287
+ 127 13
+ 252 10306
= 16292 1
+ 5 7750
= 16294 8
refl 16156
law 16296
subst 16295 7884 15756 16285 16297
all 16131
spec 34 127 1949
spec 16299 1 16300
spec 10750 5 16301
subst 16293 16156 16263 16298 16302
= 16255 7800
refl 10759
law 16305
subst 16304 8 13 10553 16306
subst 16256 16291 16263 16303 16307
subst 16256 16263 11038 16290 16308
subst 16257 7884 112 16262 16309
subst 16256 113 17 15821 16310
mp 16253 16254 16311
intro 16312
mp 14980 1949 16313
intro 16314
gen 16315
mp 116 1949 16316
intro 16317
dne 16318
mp 9811 1949 16319
intro 16320
gen 16321
mp 116 1949 16322
intro 16323
dne 16324
intro 16325
intro 16326
gen 16327
gen 16328
gen 16329
mp 126 16252 16330
intro 16331
= 12872 1
spec 106 0 1949
= 12874 1
subst 16335 5 1 1949 12878
mp 16333 16334 16336
intro 16337
intro 16338
gen 16339
gen 16340
mp 111 16332 16341
intro 16342
= 5218 193
spec 100 51 1949
= 1 6
subst 16346 193 289 12917 15552
subst 12902 289 193 16347 12900
mp 16344 16345 16348
intro 16349
gen 16350
mp 103 16343 16351
intro 16352
spec 95 1 1949
spec 3 1 1949
mp 3 16354 16355
intro 16356
gen 16357
mp 98 16353 16358
intro 16359
= 12903 1
spec 90 0 1949
mp 16361 16362 12907
intro 16363
gen 16364
mp 93 16360 16365
intro 16366
* 69 193
* 5 193
* 17 16369
= 16368 16370
imp 84 16371
all 16372
* 59 0
* 1 0
* 5 16375
= 16374 16376
ind 84
* 69 0
= 16379 1
* 5 0
* 17 0
= 16382 70
= 1 16381
mul0 1
law 16385
refl 16375
law 16387
subst 16384 16375 0 16386 16388
refl 16381
law 16390
subst 16383 0 16375 16389 16391
= 1 16382
mul0 5
law 16394
subst 16393 16381 0 16395 16391
subst 2231 16381 16376 16392 16396
mul0 59
law 16398
subst 16380 0 16376 16397 16399
mp 16377 16378 16400
* 406 6
= 16402 1
+ 82 69
* 406 5
+ 16405 406
= 16406 1
+ 83 69
+ 13558 406
= 16409 1
+ 59 5
* 17 16411
+ 69 17
* 112 16413
= 16414 311
* 17 6
= 1 16416
mulS 5 1
law 16418
refl 16369
law 16420
subst 16417 16369 16411 16419 16421
refl 16412
law 16423
subst 16415 16411 16369 16422 16424
= 1 16414
+ 69 1
* 112 16427
+ 13558 311
= 16428 16429
spec 11171 59 11172
spec 16430 5 16431
subst 16426 16412 16408 16432 16424
subst 16410 16412 16370 16425 16433
= 16406 12653
refl 16404
law 16436
subst 16435 82 83 1949 16437
subst 16407 16408 16370 16434 16438
mulS 69 1
law 16440
subst 16403 16404 16370 16439 16441
intro 16442
gen 16443
mp 16373 16401 16444
gen 16445
gen 16446
mp 87 16367 16447
intro 16448
+ 112 17
* 16450 5
= 16451 1
* 1 18
* 5 16450
= 16454 1
+ 2302 64
+ 5207 2027
= 16457 1
+ 70 64
+ 148 2027
+ 148 1
= 16460 16461
spec 66 1 1949
spec 65 5 16463
refl 16459
law 16465
subst 16462 64 59 16464 16466
+ 1 2027
= 16457 16468
spec 65 17 16463
refl 16456
law 16471
subst 16469 2302 70 16470 16472
subst 16458 16459 77 16467 16473
* 5 113
+ 5207 59
= 16475 16476
spec 73 17 10402
spec 16477 5 16478
subst 16455 16456 77 16474 16479
* 16450 1
* 1 16450
= 16481 16482
spec 66 18 1949
spec 16483 1 16484
subst 16452 16453 77 16480 16485
gen 16486
gen 16487
gen 16488
mp 81 16449 16489
intro 16490
* 17 15576
* 17 193
+ 69 16493
= 16492 16494
imp 72 16495
all 16496
* 5 12903
+ 59 16381
= 16498 16499
ind 72
* 17 12872
= 16502 1
= 69 1
+ 59 0
+ 69 0
= 16506 16427
refl 16505
law 16508
subst 16507 0 16381 16396 16509
= 1 16506
add0 59
law 16512
subst 16511 16505 59 16513 16509
subst 16504 16505 16499 16510 16514
= 16502 70
refl 16498
law 16517
subst 16516 12903 1 12907 16518
subst 16503 59 16499 16515 16519
mp 16500 16501 16520
* 112 15590
= 16522 1
* 17 9
s 18
* 112 16525
= 16526 1
+ 68 17
* 112 18
+ 16529 112
= 16530 1
+ 71 17
+ 406 148
+ 16533 112
= 16534 1
+ 70 17
+ 69 16536
+ 148 112
+ 406 16538
+ 406 1
= 16539 16540
* 112 6
= 1 16542
mulS 17 1
law 16544
refl 16493
law 16546
subst 16543 16493 16536 16545 16547
refl 16537
law 16549
subst 16541 16536 16493 16548 16550
+ 16533 1
+ 406 16461
= 16552 16553
+ 3562 5
+ 16555 1
+ 3562 8
= 16556 16557
all 16558
spec 23 69 1949
spec 16559 70 16560
spec 16554 17 16561
subst 16535 16537 16494 16551 16562
= 16530 8069
refl 16528
law 16565
subst 16564 68 71 1949 16566
subst 16531 16532 16494 16563 16567
mulS 17 8
law 16569
subst 16527 16528 16494 16568 16570
= 16522 311
addS 5 1
law 16573
refl 16492
law 16575
subst 16572 15576 9 16574 16576
subst 16523 16524 16494 16571 16577
intro 16578
gen 16579
mp 16497 16521 16580
gen 16581
gen 16582
mp 75 16491 16583
intro 16584
= 16369 14420
imp 65 16586
all 16587
= 16375 48
ind 65
= 16381 1
* 0 5
= 1 16592
spec 49 1 1949
refl 48
law 16595
subst 16593 48 0 16594 16596
subst 16591 0 48 16597 16386
mp 16589 16590 16598
= 16416 1
= 16413 1
+ 64 5
* 6 17
= 1 16603
spec 62 1 1949
spec 61 5 16605
refl 14420
law 16607
subst 16604 14420 16602 16606 16608
= 16413 42
refl 16411
law 16611
subst 16610 59 64 1949 16612
subst 16601 16602 14420 16609 16613
subst 16600 16411 14420 16614 16419
intro 16615
gen 16616
mp 16588 16599 16617
gen 16618
mp 67 16585 16619
intro 16620
* 6 193
+ 16369 193
= 16622 16623
imp 61 16624
all 16625
+ 16375 0
= 14540 16627
ind 61
= 14544 1
+ 16381 0
= 1 16631
add0 16375
law 16633
refl 16627
law 16635
subst 16632 16627 16375 16634 16636
subst 2231 16375 16627 16637 16389
subst 16630 0 16627 16638 14548
mp 16628 16629 16639
* 168 6
= 16641 1
+ 13125 168
= 16643 1
+ 60 6
+ 69 5
+ 16646 168
= 16647 1
+ 60 5
s 16649
+ 16646 17
s 16651
= 16652 1
+ 16411 1
s 16654
+ 16413 5
s 16656
= 16657 1
+ 16411 193
+ 16413 6
= 16660 15578
refl 16659
law 16662
subst 16661 16411 16369 16422 16663
= 1 16660
addS 16411 1
law 16666
subst 16665 16659 16655 16667 16663
subst 16658 16659 16623 16664 16668
= 16652 193
+ 16646 1
+ 16427 5
= 16671 16672
+ 502 1
+ 16540 5
= 16674 16675
all 16676
spec 29 59 1949
spec 16677 1 16678
spec 16673 5 16679
refl 16650
law 16681
subst 16670 16649 16654 16680 16682
subst 16653 16655 16623 16669 16683
addS 60 5
law 16685
subst 16648 16650 16623 16684 16686
= 16643 15582
subst 16688 58 60 1949 14666
subst 16644 16645 16623 16687 16689
mulS 6 1
law 16691
subst 16642 14664 16623 16690 16692
intro 16693
gen 16694
mp 16626 16640 16695
gen 16696
mp 63 16621 16697
intro 16698
* 51 193
= 16700 193
imp 56 16701
all 16702
* 51 0
= 16704 0
ind 56
mul0 51
law 16707
mp 16705 16706 16708
* 51 6
= 16710 1
+ 55 51
+ 218 51
= 16713 1
+ 55 0
s 16715
+ 218 0
s 16717
= 16718 1
s 55
= 219 193
refl 16720
law 16722
subst 16721 55 1 1949 16723
= 16718 193
add0 55
law 16726
refl 16716
law 16728
subst 16725 16715 55 16727 16729
subst 16719 16720 193 16724 16730
addS 55 0
law 16732
subst 16714 16716 193 16731 16733
mulS 51 1
law 16735
subst 16711 16712 193 16734 16736
intro 16737
gen 16738
mp 16703 16709 16739
mp 57 16699 16740
intro 16741
= 10348 1
+ 16375 1
+ 16381 5
= 16745 1
= 16745 13
refl 16744
law 16748
subst 16747 16375 0 16386 16749
subst 16746 2 1 16355 16750
mulS 1 0
law 16752
subst 16743 16744 1 16751 16753
gen 16754
mp 54 16742 16755
intro 16756
* 0 193
= 16758 0
imp 49 16759
all 16760
* 0 0
= 16762 0
ind 49
mul0 0
law 16765
mp 16763 16764 16766
* 0 6
= 16768 1
+ 48 0
+ 16592 0
= 16771 1
add0 48
law 16773
subst 16772 48 0 1949 16774
mulS 0 1
law 16776
subst 16769 16770 0 16775 16777
intro 16778
gen 16779
mp 16761 16767 16780
mp 50 16757 16781
intro 16782
= 113 25
imp 16784 5853
= 128 8
= 127 5
imp 16786 16787
all 16788
spec 40 17 1949
spec 16789 5 16790
spec 16785 1 16791
= 135 1
= 15638 1
spec 14 5 12899
subst 16794 13 8 16795 1949
subst 16793 42 8 16796 15674
mp 36 16792 16797
intro 16798
gen 16799
gen 16800
gen 16801
mp 47 16783 16802
intro 16803
+ 17 193
= 16805 15576
imp 16806 37
imp 38 16807
all 16808
= 12872 12903
imp 16810 104
ind 38
subst 16335 12903 1 12907 1949
subst 5690 12872 1 16813 15595
intro 16814
mp 16811 16812 16815
= 15633 9
inj 25 8
law 16818
+ 112 6
= 16820 1
subst 16821 15576 9 16574 1949
= 1 16820
addS 17 1
law 16824
refl 16805
law 16826
subst 16823 16805 15633 16825 16827
subst 15636 16805 9 16822 16828
mp 16817 16819 16829
mp 36 1949 16830
intro 16831
intro 16832
gen 16833
mp 16809 16816 16834
gen 16835
gen 16836
mp 41 16804 16837
intro 16838
+ 112 18
= 16840 1
+ 16450 5
= 16842 1
+ 10306 1
+ 17 112
+ 16845 1
= 16846 11016
spec 10254 17 10255
spec 16847 1 16848
= 16842 13
spec 8070 5 8071
refl 19
law 16852
subst 16850 18 10306 16851 16853
subst 16843 16844 31 16849 16854
= 1 16842
+ 16450 1
= 16857 11015
spec 11040 5 11041
spec 16858 1 16859
subst 16856 19 20 16860 16853
subst 16841 19 31 16855 16861
gen 16862
gen 16863
gen 16864
mp 35 16839 16865
intro 16866
+ 17 13
+ 135 17
= 1 16869
spec 11040 1 11041
spec 10253 5 16871
refl 26
law 16873
subst 16870 26 16868 16872 16874
= 16840 113
refl 20
law 16877
subst 16876 8 13 10553 16878
subst 16841 16868 26 16875 16879
subst 16843 20 26 16880 16860
gen 16881
gen 16882
gen 16883
mp 30 16867 16884
intro 16885
+ 18 193
+ 17 15576
= 16887 16888
imp 21 16889
all 16890
+ 8 0
+ 5 12903
= 16892 16893
ind 21
+ 18 0
= 16896 1
= 18 25
= 1 12872
refl 12903
law 16900
subst 16899 12903 1 12907 16901
refl 8
law 16903
subst 16898 1 12903 16902 16904
add0 8
law 16906
subst 16897 8 16893 16905 16907
mp 16894 16895 16908
+ 16450 6
= 16910 1
s 19
s 16842
= 16913 1
s 20
s 16840
= 16916 1
+ 17 9
+ 112 16525
= 16919 113
= 1 15590
subst 16921 15576 9 16574 15606
refl 16918
law 16923
subst 16920 9 15576 16922 16924
= 1 16919
addS 17 8
law 16927
subst 16926 16918 16915 16928 16924
subst 16917 16918 16888 16925 16929
= 16913 193
refl 16912
law 16932
subst 16931 19 20 1949 16933
subst 16914 16915 16888 16930 16934
addS 18 1
law 16936
subst 16911 16912 16888 16935 16937
intro 16938
gen 16939
mp 16891 16909 16940
gen 16941
gen 16942
mp 24 16886 16943
intro 16944
= 15576 12842
imp 14 16946
all 16947
= 12903 2
ind 14
+ 0 5
= 1 16951
refl 2
law 16953
subst 16952 2 1 16355 16954
subst 16333 1 2 16955 12907
mp 16949 16950 16956
= 16525 1
s 13
= 1 12845
spec 11 1 1949
spec 10 5 16961
subst 16960 12842 16959 16962 12919
= 16525 193
refl 9
law 16965
subst 16964 8 13 1949 16966
subst 16958 16959 12842 16963 16967
subst 15591 9 12842 16968 16574
intro 16969
gen 16970
mp 16948 16957 16971
gen 16972
mp 16 16945 16973
intro 16974
+ 6 193
s 15576
= 16976 16977
imp 10 16978
all 16979
+ 193 0
= 16981 12904
ind 10
+ 6 0
= 16984 1
subst 15529 1 12903 16902 15552
add0 193
law 16987
subst 16985 193 12904 16986 16988
mp 16982 16983 16989
+ 168 6
= 16991 1
s 7
s 12848
= 16994 1
s 9
s 16525
= 16997 193
refl 16996
law 16999
subst 16998 9 15576 16922 17000
= 16994 193
refl 16993
law 17003
subst 17002 7 9 1949 17004
subst 16995 16996 16977 17001 17005
addS 6 1
law 17007
subst 16992 16993 16977 17006 17008
intro 17009
gen 17010
mp 16980 16990 17011
gen 17012
mp 12 16975 17013
intro 17014
+ 0 193
= 17016 193
imp 3 17017
all 17018
+ 0 0
= 17020 0
ind 3
add0 0
law 17023
mp 17021 17022 17024
+ 0 6
= 17026 1
s 2
s 16951
= 17029 193
refl 17028
law 17031
subst 17030 2 1 1949 17032
addS 0 1
law 17034
subst 17027 17028 193 17033 17035
intro 17036
gen 17037
mp 17019 17025 17038
mp 4 17015 17039"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ n0)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = (Nat.succ n0)) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = (Nat.succ n0))))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ n0)) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + ((Nat.succ n0) * n4)) = ((Nat.succ 0) + ((Nat.succ n0) * n5))) → False)) → False) → False)) → False) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ n0)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = (Nat.succ n0)) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = (Nat.succ n0))))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n2 + ((Nat.succ n0) * n3)) = ((Nat.succ 0) + ((Nat.succ n0) * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)) → ((((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n3 * n6) = n5) → False)) → False)) → ((((∀ n6 : Nat, (((n3 * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n4 * n6) = n5) → False)) → False)) → ((((∀ n6 : Nat, (((n4 * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (n5 = (Nat.succ 0))))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n3 * n4)) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * (n1 * n2))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n1 * n2)))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((n3 * n4) * n6) = n5) → False)) → False)) → ((((∀ n6 : Nat, ((((n3 * n4) * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * (n1 * n2))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n1 * n2)))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n3)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n2 * n4)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n2 * n4)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n2 * n4)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n2 * n4)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n2 * n4)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n2 * n4)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n3)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n5))) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n1)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((n4 = n2) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False))))))))))) → ((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n1 = (n3 * n4)) → ((((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = (Nat.succ n0)) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = (Nat.succ n0))))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n2)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n4)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + ((Nat.succ n0) * n7)) = ((Nat.succ 0) + ((Nat.succ n0) * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n3 * n6) = n5) → False)) → False)) → ((((∀ n6 : Nat, (((n3 * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n4)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + ((Nat.succ n0) * n7)) = ((Nat.succ 0) + ((Nat.succ n0) * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ n0))) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = (Nat.succ n0))) → (((n2 = (Nat.succ 0)) → False) → (n2 = (Nat.succ n0)))))) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ n0))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n3 + ((Nat.succ n0) * n4)) = ((Nat.succ 0) + ((Nat.succ n0) * n5))))) → False))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ n0))) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = (Nat.succ n0))) → (((n2 = (Nat.succ 0)) → False) → (n2 = (Nat.succ n0)))))) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ n0))) → (∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, ((n2 + ((Nat.succ n0) * n3)) = ((Nat.succ 0) + ((Nat.succ n0) * n4)))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))))))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∀ n4 : Nat, (((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → (∃ n5 : Nat, ((n3 * n5) = n4))) ∧ ((∃ n5 : Nat, ((n3 * n5) = n4)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))) → (∃ n6 : Nat, ((n3 * n6) = n5))) ∧ ((∃ n6 : Nat, ((n3 * n6) = n5)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))) → (∃ n6 : Nat, ((n4 * n6) = n5))) ∧ ((∃ n6 : Nat, ((n4 * n6) = n5)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))))))) → ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → ((∃ n6 : Nat, ((n5 * n6) = n4)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n3 * n4))) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * (n1 * n2))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n1 * n2)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))) → (∃ n6 : Nat, (((n3 * n4) * n6) = n5))) ∧ ((∃ n6 : Nat, (((n3 * n4) * n6) = n5)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * (n1 * n2))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n1 * n2)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → (((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n3)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n3))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n2 * n4))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n2 * n4)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n2 * n4)) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7)))))))) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n2 * n4))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n2 * n4)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n2 * n4)) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n3)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n3))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → ((∃ n4 : Nat, ((n2 * n4) = n3)) → (∃ n4 : Nat, ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → (n2 = n5)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n1))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n2)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (((n4 = n2) → False) → (∃ n5 : Nat, ((n4 * n5) = n3)))))))))))) ∧ (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) ∧ ((n1 = (n3 * n4)) ∧ ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ n0))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = (Nat.succ n0))) → (((n4 = (Nat.succ 0)) → False) → (n4 = (Nat.succ n0)))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n2))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)))))))) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n4)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n4))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + ((Nat.succ n0) * n7)) = ((Nat.succ 0) + ((Nat.succ n0) * n8))))))) → (∃ n6 : Nat, ((n3 * n6) = n5))) ∧ ((∃ n6 : Nat, ((n3 * n6) = n5)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n4)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n4))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + ((Nat.succ n0) * n7)) = ((Nat.succ 0) + ((Nat.succ n0) * n8))))))))))))))))))))))) :=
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
