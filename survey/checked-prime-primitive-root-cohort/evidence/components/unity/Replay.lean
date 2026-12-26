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
all 169"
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
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
* 183 720
s 747
= 7 748
imp 749 89
all 750
imp 751 89
v n9
* 1 748
+ 754 5
= 753 755
imp 756 89
all 757
imp 758 89
imp 759 89
imp 752 760
imp 761 89
imp 762 558
imp 541 763
all 764
all 765
= 184 127
imp 767 89
all 768
imp 769 89
= 394 673
imp 771 89
all 772
imp 773 89
imp 774 89
imp 671 775
imp 776 89
imp 777 558
imp 770 778
imp 766 779
all 780
all 781
all 782
all 783
all 784
all 785
all 786
= 5 0
= 1 51
imp 788 789
= 5 127
= 1 142
imp 791 792
imp 788 89
imp 791 89
imp 795 206
imp 794 796
imp 797 89
imp 793 798
imp 799 89
imp 800 89
imp 790 801
imp 802 89
imp 803 89
all 804
imp 805 89
imp 409 806
all 807
= 5 394
= 1 542
imp 809 810
imp 809 89
imp 812 206
imp 794 813
imp 814 89
imp 811 815
imp 816 89
imp 817 89
imp 790 818
imp 819 89
imp 355 820
imp 541 821
all 822
all 823
imp 824 89
all 825
imp 826 89
imp 827 89
all 828
imp 829 89
imp 808 830
all 831
all 832
all 833
= 184 593
imp 835 89
all 836
imp 837 89
= 5 142
= 1 394
imp 839 840
imp 839 89
imp 842 206
imp 794 843
imp 844 89
imp 841 845
imp 846 89
imp 847 89
imp 790 848
imp 849 89
imp 355 850
imp 838 851
all 852
all 853
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
imp 259 860
all 861
all 862
= 1 6
imp 864 89
all 865
imp 866 89
imp 409 867
all 868
imp 355 864
imp 541 870
all 871
all 872
imp 873 89
all 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 869 879
all 880
* 51 5
s 882
= 246 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 0
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
= 695 0
imp 897 89
all 898
imp 899 89
* 313 720
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 753 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
* 17 549
+ 916 5
s 917
+ 918 1
s 313
* 920 142
s 921
= 919 922
imp 923 89
all 924
imp 925 89
* 1 922
+ 927 917
= 394 928
imp 929 89
all 930
imp 931 89
imp 932 89
imp 926 933
imp 934 89
imp 915 935
imp 499 936
imp 900 937
all 938
all 939
all 940
= 695 883
imp 942 89
all 943
imp 944 89
+ 888 127
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 945 951
imp 952 89
imp 953 89
imp 941 954
imp 955 89
imp 956 89
imp 896 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 965 206
all 966
all 967
all 968
all 969
s 720
= 695 971
imp 972 89
all 973
imp 974 89
v n10
* 313 976
s 977
= 7 978
imp 979 89
all 980
imp 981 89
v n11
* 1 978
+ 984 5
= 983 985
imp 986 89
all 987
imp 988 89
imp 989 89
imp 982 990
imp 991 89
* 17 753
+ 993 5
s 994
+ 995 1
= 996 922
imp 997 89
all 998
imp 999 89
+ 927 994
= 394 1001
imp 1002 89
all 1003
imp 1004 89
imp 1005 89
imp 1000 1006
imp 1007 89
imp 992 1008
imp 499 1009
imp 975 1010
all 1011
all 1012
all 1013
s 593
* 1015 5
s 1016
= 592 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 142
= 17 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
imp 1030 89
imp 1014 1031
imp 1032 89
imp 1033 89
imp 896 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
= 7 414
imp 1043 89
all 1044
imp 1045 89
* 1 414
+ 1047 5
= 542 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
imp 1046 1053
imp 1054 89
= 695 753
imp 1056 89
all 1057
imp 1058 89
* 313 983
s 1060
= 7 1061
imp 1062 89
all 1063
imp 1064 89
v n12
* 1 1061
+ 1067 5
= 1066 1068
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
imp 1065 1073
imp 1074 89
* 17 976
+ 1076 5
s 1077
+ 1078 1
= 1079 922
imp 1080 89
all 1081
imp 1082 89
+ 927 1077
= 394 1084
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1083 1089
imp 1090 89
imp 1075 1091
imp 499 1092
imp 1059 1093
all 1094
all 1095
all 1096
s 542
* 1098 5
s 1099
= 695 1100
imp 1101 89
all 1102
imp 1103 89
* 1 1100
+ 1105 127
= 17 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1104 1111
imp 1112 89
imp 1113 89
imp 1097 1114
imp 1115 89
imp 1116 89
imp 896 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
* 1 142
+ 1126 5
= 17 1127
imp 1128 89
imp 1125 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 1055 1134
imp 1042 1135
all 1136
all 1137
all 1138
all 1139
all 1140
all 1141
= 695 720
imp 1143 89
all 1144
imp 1145 89
imp 1146 1010
all 1147
all 1148
all 1149
* 593 5
s 1151
= 592 1152
imp 1153 89
all 1154
imp 1155 89
* 1 1152
+ 1157 142
= 17 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
imp 1156 1163
imp 1164 89
imp 1165 89
imp 1150 1166
imp 1167 89
imp 1168 89
imp 896 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
= 695 1152
imp 1178 89
all 1179
imp 1180 89
+ 1157 127
= 17 1182
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
imp 1181 1187
imp 1188 89
imp 1189 89
imp 1150 1190
imp 1191 89
imp 1192 89
imp 896 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 119
imp 1177 1202
all 1203
all 1204
all 1205
all 1206
all 1207
all 1208
* 142 542
+ 1210 127
s 1211
+ 1212 1
= 1213 1017
imp 1214 89
all 1215
imp 1216 89
+ 1022 1211
= 17 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
imp 1217 1223
imp 1224 89
imp 1225 89
imp 1014 1226
imp 1227 89
imp 1228 89
imp 896 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1055 1237
imp 1177 1238
all 1239
all 1240
all 1241
all 1242
all 1243
all 1244
* 313 549
s 1246
= 7 1247
imp 1248 89
all 1249
imp 1250 89
* 1 1247
+ 1252 5
= 720 1253
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
imp 1251 1258
imp 1259 89
* 17 542
+ 1261 5
s 1262
+ 1263 1
= 1264 922
imp 1265 89
all 1266
imp 1267 89
+ 927 1262
= 394 1269
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
imp 1268 1274
imp 1275 89
imp 1260 1276
imp 499 1277
imp 900 1278
all 1279
all 1280
all 1281
imp 896 89
imp 1282 1283
imp 1284 89
imp 1285 89
imp 896 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
all 1294
all 1295
all 1296
s 549
= 695 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 1010
all 1303
all 1304
all 1305
s 591
* 1307 5
s 1308
= 695 1309
imp 1310 89
all 1311
imp 1312 89
* 1 1309
+ 1314 127
= 17 1315
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
imp 1313 1320
imp 1321 89
imp 1322 89
imp 1306 1323
imp 1324 89
imp 1325 89
imp 896 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 409 1337
all 1338
* 313 1066
s 1340
= 7 1341
imp 1342 89
all 1343
imp 1344 89
v n13
* 1 1341
+ 1347 5
= 1346 1348
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
imp 1345 1353
imp 1354 89
* 17 983
+ 1356 5
s 1357
+ 1358 1
= 1359 922
imp 1360 89
all 1361
imp 1362 89
+ 927 1357
= 394 1364
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
imp 1363 1369
imp 1370 89
imp 1355 1371
imp 499 1372
imp 1302 1373
all 1374
all 1375
all 1376
imp 1377 1323
imp 1378 89
imp 1379 89
imp 896 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 355 1388
imp 541 1389
all 1390
all 1391
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1339 1398
all 1399
all 1400
all 1401
all 1402
= 695 549
imp 1404 89
all 1405
imp 1406 89
* 313 753
s 1408
= 7 1409
imp 1410 89
all 1411
imp 1412 89
* 1 1409
+ 1414 5
= 976 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1413 1420
imp 1421 89
* 17 720
+ 1423 5
s 1424
+ 1425 1
= 1426 922
imp 1427 89
all 1428
imp 1429 89
+ 927 1424
= 394 1431
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
imp 1430 1436
imp 1437 89
imp 1422 1438
imp 499 1439
imp 1407 1440
all 1441
all 1442
all 1443
imp 709 89
imp 1444 1445
imp 1446 89
imp 1447 89
imp 896 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
all 1459
all 1460
all 1461
all 1462
all 1398
all 1464
all 1465
all 1466
s 183
* 1468 142
s 1469
= 7 1470
imp 1471 89
all 1472
imp 1473 89
* 1 1470
+ 1475 5
= 394 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1474 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 409 1486
all 1487
* 1468 542
s 1489
= 7 1490
imp 1491 89
all 1492
imp 1493 89
* 1 1490
+ 1495 5
= 549 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1494 1501
imp 1502 89
imp 355 1503
imp 541 1504
all 1505
all 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
imp 1488 1513
all 1514
all 1515
all 1516
= 7 411
imp 1518 89
all 1519
imp 1520 89
* 1 411
+ 1522 5
= 542 1523
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
imp 1521 1528
imp 1529 89
* 313 1346
s 1531
= 7 1532
imp 1533 89
all 1534
imp 1535 89
v n14
* 1 1532
+ 1538 5
= 1537 1539
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 1536 1544
imp 1545 89
* 17 1066
+ 1547 5
s 1548
+ 1549 1
= 1550 922
imp 1551 89
all 1552
imp 1553 89
+ 927 1548
= 394 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
imp 1554 1560
imp 1561 89
imp 1546 1562
imp 499 1563
imp 1302 1564
all 1565
all 1566
all 1567
imp 1568 1323
imp 1569 89
imp 1570 89
imp 896 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1530 1579
imp 770 1580
all 1581
all 1582
s 753
= 695 1584
imp 1585 89
all 1586
imp 1587 89
* 313 1537
s 1589
= 7 1590
imp 1591 89
all 1592
imp 1593 89
v n15
* 1 1590
+ 1596 5
= 1595 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1594 1602
imp 1603 89
imp 1604 1091
imp 499 1605
imp 1588 1606
all 1607
all 1608
all 1609
+ 593 1
s 1098
* 1612 5
s 1613
= 1611 1614
imp 1615 89
all 1616
imp 1617 89
* 1 1614
+ 1619 394
= 17 1620
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
imp 1618 1625
imp 1626 89
imp 1627 89
imp 1610 1628
imp 1629 89
imp 1630 89
imp 896 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
* 17 1346
+ 1640 5
s 1641
+ 1642 1
= 1643 922
imp 1644 89
all 1645
imp 1646 89
+ 927 1641
= 394 1648
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
imp 1647 1653
imp 1654 89
imp 1604 1655
imp 499 1656
imp 1588 1657
all 1658
all 1659
all 1660
= 592 1614
imp 1662 89
all 1663
imp 1664 89
+ 1619 142
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1665 1671
imp 1672 89
imp 1673 89
imp 1661 1674
imp 1675 89
imp 1676 89
imp 896 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
* 549 1
+ 17 1686
* 142 1
+ 5 1688
= 1687 1689
imp 1125 1690
imp 1685 1691
imp 1639 1692
all 1693
all 1694
all 1695
imp 1583 1696
all 1697
all 1698
all 1699
all 1700
all 1701
all 1702
all 1703
= 70 5
imp 1705 89
all 1706
imp 1707 89
imp 207 123
imp 1708 1709
all 1710
all 1711
imp 231 89
all 1713
imp 1714 89
imp 1715 206
all 1716
= 268 18
imp 1718 89
all 1719
imp 1720 89
= 268 5
imp 1722 89
all 1723
imp 1724 89
imp 1721 1725
imp 272 1726
all 1727
all 1728
all 1729
imp 1721 272
imp 1725 1731
all 1732
all 1733
all 1734
+ 17 163
+ 0 268
= 1736 1737
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 1708
all 1745
all 1746
+ 17 142
* 394 5
+ 1748 1749
+ 17 127
* 394 1
+ 1751 1752
= 1750 1753
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
+ 142 1749
+ 127 1752
= 1761 1762
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1760 1769
all 1770
all 1771
all 1772
all 1773
* 142 5
+ 127 1775
+ 17 1688
= 1776 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
+ 17 1775
+ 127 1688
= 1785 1786
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1784 1793
all 1794
all 1795
all 1796
imp 1769 1760
all 1798
all 1799
all 1800
all 1801
imp 1708 1744
all 1803
all 1804
+ 127 17
+ 1806 1688
= 1776 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1814 1725
imp 1725 1814
imp 1816 89
imp 1815 1817
imp 1818 89
all 1819
all 1820
all 1821
+ 1751 1
= 1823 5
imp 1824 89
all 1825
imp 1826 89
imp 201 1827
imp 1784 1828
all 1829
all 1830
all 1831
+ 5 127
= 184 1833
imp 1834 89
all 1835
imp 1836 89
imp 1837 123
imp 1784 1838
all 1839
all 1840
all 1841
imp 453 119
imp 770 1843
imp 1784 1844
all 1845
all 1846
all 1847
= 1688 5
imp 1849 89
all 1850
imp 1851 89
imp 1769 1852
imp 1852 1769
imp 1854 89
imp 1853 1855
imp 1856 89
imp 120 1857
all 1858
all 1859
all 1860
all 1861
* 127 394
* 542 5
+ 1863 1864
* 127 142
* 542 1
+ 1866 1867
= 1865 1868
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
= 1867 163
imp 1876 89
all 1877
imp 1878 89
imp 1879 1708
all 1880
+ 394 69
+ 142 70
= 1882 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 1881 1890
imp 1875 1891
all 1892
all 1893
all 1894
all 1895
all 1896
imp 298 298
imp 102 1898
all 1899
imp 1900 89
imp 92 1901
imp 1902 89
imp 1903 89
imp 102 1904
imp 1905 89
all 1906
+ 69 1
= 1908 127
imp 1909 89
imp 453 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 259 1918
all 1919
all 1920
= 17 0
= 1 127
imp 1922 1923
+ 268 5
= 1925 142
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
imp 453 1930
imp 1931 89
imp 523 1932
imp 1933 89
imp 1924 1934
imp 1935 89
imp 1912 1936
all 1937
all 1938
all 1939
all 1940
= 1 17
imp 788 1942
+ 70 5
= 1944 127
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 409 1949
imp 1950 89
imp 255 1951
imp 1952 89
imp 1943 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
all 1958
all 1959
imp 446 298
imp 527 1961
all 1962
imp 1963 89
imp 298 1964
imp 1965 89
imp 1966 89
imp 446 1967
imp 1968 89
imp 527 298
imp 446 1970
all 1971
imp 1972 89
imp 446 1973
imp 1974 89
imp 1975 89
imp 298 1976
imp 1977 89
imp 1969 1978
all 1979
all 1980
all 1981
+ 127 1749
+ 17 1752
= 1983 1984
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
= 1761 1984
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1991 1998
imp 1769 1999
all 2000
all 2001
all 2002
all 2003
= 1688 127
imp 2005 89
all 2006
imp 2007 89
imp 1784 1991
imp 2008 2009
all 2010
all 2011
all 2012
all 2013
imp 398 298
imp 527 2015
all 2016
imp 2017 89
imp 527 2018
imp 2019 89
imp 2020 89
imp 446 2021
imp 2022 89
imp 446 2015
all 2024
imp 2025 89
imp 527 2026
imp 2027 89
imp 2028 89
imp 298 2029
imp 2030 89
imp 2023 2031
imp 1769 2032
all 2033
all 2034
all 2035
all 2036
imp 1922 788
= 7 142
imp 2039 89
all 2040
imp 2041 89
+ 378 1
= 2043 142
imp 2044 89
imp 2042 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 523 2050
imp 2051 89
imp 2038 2052
imp 2053 89
imp 1912 2054
all 2055
all 2056
all 2057
all 2058
imp 788 206
imp 255 1915
imp 2061 89
imp 2060 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
all 2067
all 2068
= 695 394
imp 2070 89
all 2071
imp 2072 89
* 142 127
+ 2074 17
= 2075 394
imp 2076 89
imp 2073 2077
imp 2078 89
= 7 394
imp 2080 89
all 2081
imp 2082 89
+ 1775 1
= 2084 394
imp 2085 89
imp 2083 2086
imp 2087 89
= 127 5
= 17 1
imp 2090 89
imp 2089 2091
imp 2092 89
imp 2088 2093
imp 2079 2094
all 2095
all 2096
all 2097
all 2098
all 2099
all 2100
imp 1936 1912
imp 2054 2102
imp 523 2103
all 2104
all 2105
all 2106
all 2107
imp 1936 1909
imp 2054 2109
all 2110
all 2111
all 2112
all 2113
+ 142 268
= 1736 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 1955 2122
all 2123
all 2124
all 2125
= 127 0
= 5 17
imp 2127 2128
= 184 142
imp 2130 89
all 2131
imp 2132 89
+ 1688 17
= 2134 127
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
imp 2133 2139
imp 2140 89
imp 389 2141
imp 2142 89
imp 2129 2143
imp 2144 89
imp 398 1970
all 2146
imp 2147 89
imp 446 2148
imp 2149 89
imp 2150 89
imp 527 2151
imp 2152 89
imp 2031 2153
imp 2145 2154
all 2155
all 2156
all 2157
all 2158
imp 1969 89
all 2160
imp 2161 89
imp 405 2162
all 2163
all 2164
all 2165
all 2162
all 2167
imp 1708 1725
imp 272 2169
all 2170
all 2171
all 2172
* 378 1
= 2174 163
imp 2175 89
all 2176
imp 2177 89
imp 1708 2178
all 2179
all 2180
all 2181
imp 1922 89
imp 2178 1708
imp 2183 2184
all 2185
all 2186
all 2187
= 268 394
imp 2189 89
all 2190
imp 2191 89
= 268 142
imp 2193 89
all 2194
imp 2195 89
= 59 542
imp 2197 89
all 2198
imp 2199 89
imp 398 527
imp 2200 2201
all 2202
imp 2203 89
imp 2196 2204
imp 2205 89
imp 2206 89
imp 2192 2207
imp 2208 89
* 17 394
= 59 2210
imp 2211 89
all 2212
imp 2213 89
* 17 142
= 59 2215
imp 2216 89
all 2217
imp 2218 89
* 17 127
= 59 2220
imp 2221 89
all 2222
imp 2223 89
imp 2219 2224
imp 2214 2225
imp 2209 2226
all 2227
all 2228
all 2229
all 2230
all 2231
imp 119 1708
all 2233
all 2234
imp 298 789
imp 446 2236
all 2237
= 55 17
imp 2239 89
all 2240
imp 2241 89
= 59 51
imp 2243 89
all 2244
imp 2245 89
imp 298 2246
imp 446 2247
all 2248
imp 2249 89
imp 97 2250
imp 2251 89
imp 2252 89
imp 2242 2253
imp 2254 89
imp 2238 2255
all 2256
all 2257
imp 446 789
imp 298 2259
all 2260
= 59 378
imp 2262 89
all 2263
imp 2264 89
imp 2265 446
imp 446 2265
imp 2267 89
imp 2266 2268
imp 2269 89
imp 2261 2270
all 2271
all 2272
all 2273
imp 398 2236
all 2275
+ 2215 1749
+ 2220 1752
= 2277 2278
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 1769
imp 2276 2286
all 2287
all 2288
all 2289
all 2290
s 51
+ 2292 1
= 2293 17
imp 2294 89
all 2295
imp 2296 89
imp 789 89
imp 2298 1942
imp 446 2299
all 2300
imp 2301 89
imp 2297 2302
imp 2303 89
imp 1708 89
imp 2238 2305
imp 2305 2238
imp 2307 89
imp 2306 2308
imp 2309 89
imp 2304 2310
all 2311
all 2312
+ 148 1749
+ 1806 1752
= 2314 2315
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 1769 2322
all 2323
all 2324
all 2325
all 2326
+ 394 1864
+ 142 1867
= 2328 2329
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
+ 394 127
+ 2337 1864
+ 148 1867
= 2338 2339
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
+ 127 1864
+ 17 1867
= 2347 2348
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2346 2355
imp 2336 2356
all 2357
all 2358
all 2359
all 2360
all 2361
+ 17 268
= 1736 2363
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
all 2370
all 2371
= 2293 142
imp 2373 89
all 2374
imp 2375 89
imp 2298 792
imp 398 2377
all 2378
imp 2379 89
imp 2376 2380
imp 2381 89
imp 1604 1008
imp 499 2383
imp 1302 2384
all 2385
all 2386
all 2387
imp 2388 1323
imp 2389 89
imp 2390 89
imp 896 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 729 2399
imp 838 2400
all 2401
all 2402
s 1584
= 695 2404
imp 2405 89
all 2406
imp 2407 89
imp 1546 1438
imp 499 2409
imp 2408 2410
all 2411
all 2412
all 2413
s 1612
* 2415 5
s 2416
= 695 2417
imp 2418 89
all 2419
imp 2420 89
* 1 2417
+ 2422 127
= 17 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2421 2428
imp 2429 89
imp 2430 89
imp 2414 2431
imp 2432 89
imp 2433 89
imp 896 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
+ 17 1864
+ 0 1867
= 2443 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
imp 2442 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 1546 935
imp 499 2458
imp 2408 2459
all 2460
all 2461
all 2462
imp 2463 2431
imp 2464 89
imp 2465 89
imp 896 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 2452
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 1075 935
imp 499 2480
imp 1588 2481
all 2482
all 2483
all 2484
= 695 1614
imp 2486 89
all 2487
imp 2488 89
+ 1619 127
= 17 2490
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
imp 2489 2495
imp 2496 89
imp 2497 89
imp 2485 2498
imp 2499 89
imp 2500 89
imp 896 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 2452
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2479 2514
imp 2457 2515
imp 2403 2516
imp 202 2517
imp 2042 2518
imp 2133 2519
imp 2382 2520
all 2521
all 2522
all 2523
all 2524
all 2525
all 2526
all 2527
all 2528
= 2293 127
imp 2530 89
all 2531
imp 2532 89
imp 2298 1923
imp 527 2534
all 2535
imp 2536 89
imp 2533 2537
imp 2538 89
* 51 394
s 2540
= 7 2541
imp 2542 89
all 2543
imp 2544 89
* 1 2541
+ 2546 5
= 542 2547
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
imp 2545 2552
imp 2553 89
+ 17 1749
+ 0 1752
= 2555 2556
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
imp 2564 89
imp 2554 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
= 184 1584
imp 2571 89
all 2572
imp 2573 89
imp 777 37
imp 654 2575
imp 2574 2576
imp 1588 2577
all 2578
all 2579
all 2580
= 184 971
imp 2582 89
all 2583
imp 2584 89
s 1537
= 695 2586
imp 2587 89
all 2588
imp 2589 89
imp 1355 935
imp 499 2591
imp 2590 2592
all 2593
all 2594
all 2595
s 983
s 2597
* 2598 5
s 2599
= 695 2600
imp 2601 89
all 2602
imp 2603 89
* 1 2600
+ 2605 127
= 17 2606
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
imp 2604 2611
imp 2612 89
imp 2613 89
imp 2596 2614
imp 2615 89
imp 2616 89
imp 896 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
* 549 5
+ 17 2626
+ 0 1686
= 2627 2628
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
imp 2625 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 2083 2642
imp 2643 89
imp 355 2644
imp 2585 2645
all 2646
all 2647
imp 2648 89
imp 2581 2649
imp 2570 2650
imp 2539 2651
all 2652
all 2653
all 2654
all 2655
all 2656
all 2657
= 48 5
imp 2659 89
all 2660
imp 2661 89
imp 2662 206
all 2663
imp 298 119
imp 1708 2665
all 2666
all 2667
imp 2246 789
all 2669
= 2293 5
imp 2671 89
all 2672
imp 2673 89
= 1 5
imp 2298 2675
imp 298 2676
all 2677
imp 2678 89
imp 2674 2679
imp 2680 89
imp 2246 89
imp 2681 2682
all 2683
= 2293 883
imp 2685 89
all 2686
imp 2687 89
+ 888 51
= 17 2689
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
imp 2688 2694
imp 2695 89
= 184 0
imp 2697 89
all 2698
imp 2699 89
* 5 394
s 2701
+ 2702 1
* 1468 127
s 2704
= 2703 2705
imp 2706 89
all 2707
imp 2708 89
* 1 2705
+ 2710 2701
= 142 2711
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
imp 2709 2716
imp 2717 89
imp 355 2718
imp 2700 2719
all 2720
all 2721
imp 2696 89
imp 2722 2723
imp 2724 89
imp 2725 89
imp 2696 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
all 2734
* 5 549
s 2736
+ 2737 1
= 2738 2705
imp 2739 89
all 2740
imp 2741 89
+ 2710 2736
= 142 2743
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 2742 2748
imp 2749 89
imp 355 2750
imp 713 2751
all 2752
all 2753
imp 2754 1445
imp 2755 89
imp 2756 89
imp 2696 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
= 184 1098
imp 2766 89
all 2767
imp 2768 89
imp 2769 2751
all 2770
all 2771
s 1863
+ 2773 1
= 2774 1309
imp 2775 89
all 2776
imp 2777 89
+ 1314 1863
= 17 2779
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
imp 2778 2784
imp 2785 89
imp 2786 89
imp 2772 2787
imp 2788 89
imp 2789 89
imp 2696 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2765 2798
all 2799
all 2800
all 2801
imp 2765 89
all 2803
imp 2804 89
all 2805
all 2806
imp 2772 1323
imp 2808 89
imp 2809 89
imp 2696 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
= 184 549
imp 2819 89
all 2820
imp 2821 89
* 5 720
s 2823
+ 2824 1
= 2825 2705
imp 2826 89
all 2827
imp 2828 89
+ 2710 2823
= 142 2830
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
imp 2829 2835
imp 2836 89
imp 355 2837
imp 2822 2838
all 2839
all 2840
imp 2841 1190
imp 2842 89
imp 2843 89
imp 2696 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
* 1 127
= 5 2853
imp 2854 89
imp 2852 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2818 2860
all 2861
all 2862
all 2863
* 5 542
s 2865
+ 2866 1
= 2867 2705
imp 2868 89
all 2869
imp 2870 89
+ 2710 2865
= 142 2872
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
imp 2871 2877
imp 2878 89
imp 355 2879
imp 2700 2880
all 2881
all 2882
imp 2883 954
imp 2884 89
imp 2885 89
imp 2696 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 789
all 2895
all 2896
imp 777 820
imp 2769 2898
all 2899
all 2900
imp 1302 1440
all 2902
all 2903
all 2904
imp 2905 1323
imp 2906 89
imp 2907 89
imp 896 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2765 2916
imp 713 2917
all 2918
all 2919
imp 2901 2920
all 2921
all 2922
all 2923
all 2924
all 2925
= 246 394
imp 2927 89
all 2928
imp 2929 89
= 184 1298
imp 2931 89
all 2932
imp 2933 89
= 5 542
= 1 549
imp 2935 2936
imp 2935 89
imp 2938 206
imp 794 2939
imp 2940 89
imp 2937 2941
imp 2942 89
imp 2943 89
imp 790 2944
imp 2945 89
imp 1530 2946
imp 2934 2947
all 2948
all 2949
= 184 753
imp 2951 89
all 2952
imp 2953 89
imp 2954 2880
all 2955
all 2956
* 1298 5
s 2958
= 695 2959
imp 2960 89
all 2961
imp 2962 89
* 1 2959
+ 2964 127
= 17 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
imp 2963 2970
imp 2971 89
imp 2972 89
imp 2957 2973
imp 2974 89
imp 2975 89
imp 2696 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
s 976
= 695 2985
imp 2986 89
all 2987
imp 2988 89
imp 2989 937
all 2990
all 2991
all 2992
+ 127 720
s 2994
+ 2995 1
s 1298
* 2997 5
s 2998
= 2996 2999
imp 3000 89
all 3001
imp 3002 89
* 1 2999
+ 3004 2994
= 17 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3003 3010
imp 3011 89
imp 3012 89
imp 2993 3013
imp 3014 89
imp 3015 89
imp 896 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 2984 3024
imp 2950 3025
imp 2930 3026
all 3027
all 3028
all 3029
all 3030
all 3031
all 3032
= 2293 183
imp 3034 89
all 3035
imp 3036 89
= 59 313
imp 3038 89
all 3039
imp 3040 89
= 1 183
imp 2298 3042
imp 3041 3043
all 3044
imp 3045 89
imp 3037 3046
imp 3047 89
= 184 591
imp 3049 89
all 3050
imp 3051 89
imp 2822 2880
all 3053
all 3054
imp 3055 1190
imp 3056 89
imp 3057 89
imp 2696 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
+ 17 1151
* 593 1
+ 51 3068
= 3067 3069
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3066 3076
imp 3052 3077
imp 255 3078
all 3079
all 3080
imp 3081 89
imp 409 3082
imp 259 3083
imp 3048 3084
all 3085
all 3086
= 2293 313
imp 3088 89
all 3089
imp 3090 89
= 59 591
imp 3092 89
all 3093
imp 3094 89
= 1 313
imp 2298 3096
imp 3095 3097
all 3098
imp 3099 89
imp 3091 3100
imp 3101 89
+ 17 1099
* 1098 1
+ 51 3104
= 3103 3105
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3066 3112
imp 838 3113
imp 255 3114
all 3115
all 3116
imp 3117 89
imp 453 3118
imp 259 3119
imp 3102 3120
hyp
spec 3086 5 3122
spec 3121 1 3123
mp 3048 3124 3122
mp 259 3125 3122
mp 409 3126 3122
+ 17 2958
* 1298 1
+ 51 3129
= 3128 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3138 89
imp 2984 3139
imp 3140 89
imp 3141 89
imp 2769 3142
imp 3143 89
imp 3144 89
imp 255 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
= 695 593
imp 3154 89
all 3155
imp 3156 89
= 184 720
imp 3158 89
all 3159
imp 3160 89
imp 3161 2751
all 3162
all 3163
imp 3164 1114
imp 3165 89
imp 3166 89
imp 2696 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3112 89
imp 3176 89
imp 3175 3177
imp 3178 89
imp 3179 89
imp 3157 3180
imp 3181 89
imp 3182 89
imp 523 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
spec 3151 5 3122
imp 3076 89
imp 3190 89
imp 3066 3191
imp 3192 89
imp 3193 89
imp 3052 3194
imp 3195 89
imp 3196 89
imp 255 3197
imp 3198 89
spec 3186 1 3122
mp 255 3122 3122
mp 3052 3122 3122
mp 3066 3122 3122
mp 3190 3203 3122
intro 3204
mp 3193 3202 3205
intro 3206
mp 3196 3201 3207
intro 3208
mp 3199 3200 3209
intro 3210
mp 3188 3189 3211
intro 3212
mp 3153 3122 3213
intro 3214
dne 3215
intro 3216
intro 3217
intro 3218
gen 3219
gen 3220
mp 3081 3127 3221
intro 3222
dne 3223
intro 3224
intro 3225
intro 3226
gen 3227
gen 3228
intro 3229
imp 839 810
imp 3231 845
imp 3232 89
imp 3233 89
imp 790 3234
imp 3235 89
imp 355 3236
imp 838 3237
all 3238
all 3239
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 259 3246
spec 862 5 3122
spec 3247 1 3248
mp 259 3249 3122
imp 2934 870
all 3251
all 3252
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
= 7 591
imp 3259 89
all 3260
imp 3261 89
imp 3262 867
all 3263
spec 880 183 3122
= 208 208
spec 865 208 3122
refl 208
law 3268
mp 3266 3267 3269
intro 3270
intro 3271
gen 3272
mp 3264 3265 3273
= 7 971
imp 3275 89
all 3276
imp 3277 89
s 1346
= 695 3279
imp 3280 89
all 3281
imp 3282 89
imp 3283 2481
all 3284
all 3285
all 3286
s 2985
* 3288 5
s 3289
= 695 3290
imp 3291 89
all 3292
imp 3293 89
* 1 3290
+ 3295 127
= 17 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 3294 3301
imp 3302 89
imp 3303 89
imp 3287 3304
imp 3305 89
imp 3306 89
imp 896 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
* 2985 5
+ 17 3316
* 2985 1
+ 0 3318
= 3317 3319
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 3315 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3278 3333
imp 3334 89
imp 355 3335
imp 2934 3336
all 3337
all 3338
imp 2585 2576
imp 975 3340
all 3341
all 3342
all 3343
* 51 142
s 3345
= 7 3346
imp 3347 89
all 3348
imp 3349 89
* 1 3346
+ 3351 5
= 394 3352
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
imp 3350 3357
imp 3358 89
* 971 5
+ 17 3360
* 971 1
+ 0 3362
= 3361 3363
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 3371 89
imp 3359 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
= 2293 1098
imp 3378 89
all 3379
imp 3380 89
= 59 1298
imp 3382 89
all 3383
imp 3384 89
= 1 1098
imp 2298 3386
imp 3385 3387
all 3388
imp 3389 89
imp 3381 3390
imp 3391 89
= 2293 1298
imp 3393 89
all 3394
imp 3395 89
= 59 971
imp 3397 89
all 3398
imp 3399 89
= 1 1298
imp 2298 3401
imp 3400 3402
all 3403
imp 3404 89
imp 3396 3405
imp 3406 89
* 1584 5
+ 17 3408
* 1584 1
+ 0 3410
= 3409 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 3419 89
imp 2554 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
= 542 647
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
imp 646 3430
imp 3431 89
= 542 673
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
imp 671 3437
imp 3438 89
imp 3439 37
imp 3432 3440
imp 2574 3441
imp 1588 3442
all 3443
all 3444
all 3445
= 394 348
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 337 3451
imp 3452 89
= 7 1584
imp 3454 89
all 3455
imp 3456 89
* 2597 5
+ 17 3458
* 2597 1
+ 0 3460
= 3459 3461
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 2625 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 3457 3475
imp 3476 89
imp 3453 3477
imp 2585 3478
all 3479
all 3480
imp 3481 89
imp 3446 3482
imp 3425 3483
imp 3407 3484
= 2293 971
imp 3486 89
all 3487
imp 3488 89
= 59 1584
imp 3490 89
all 3491
imp 3492 89
= 1 971
imp 2298 3494
imp 3493 3495
all 3496
imp 3497 89
imp 3489 3498
imp 3499 89
* 51 542
s 3501
= 7 3502
imp 3503 89
all 3504
imp 3505 89
* 1 3502
+ 3507 5
= 549 3508
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 3506 3513
imp 3514 89
imp 3327 89
imp 3515 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
= 184 2985
imp 3522 89
all 3523
imp 3524 89
imp 3525 2576
imp 2989 3526
all 3527
all 3528
all 3529
= 7 2985
imp 3531 89
all 3532
imp 3533 89
s 1595
= 695 3535
imp 3536 89
all 3537
imp 3538 89
imp 3539 2459
all 3540
all 3541
all 3542
s 1066
s 3544
* 3545 5
s 3546
= 695 3547
imp 3548 89
all 3549
imp 3550 89
* 1 3547
+ 3552 127
= 17 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 3551 3558
imp 3559 89
imp 3560 89
imp 3543 3561
imp 3562 89
imp 3563 89
imp 896 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
* 3544 5
+ 17 3573
* 3544 1
+ 0 3575
= 3574 3576
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 3572 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 3534 3590
imp 3591 89
imp 355 3592
imp 2574 3593
all 3594
all 3595
imp 3596 89
imp 3530 3597
imp 3521 3598
imp 3500 3599
all 3600
* 51 549
s 3602
= 7 3603
imp 3604 89
all 3605
imp 3606 89
* 1 3603
+ 3608 5
= 720 3609
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
imp 3607 3614
imp 3615 89
imp 3616 2565
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
= 695 2597
imp 3622 89
all 3623
imp 3624 89
= 184 2597
imp 3626 89
all 3627
imp 3628 89
imp 3629 2576
imp 3625 3630
all 3631
all 3632
all 3633
v n16
s 3635
= 695 3636
imp 3637 89
all 3638
imp 3639 89
imp 1604 935
imp 499 3641
imp 3640 3642
all 3643
all 3644
all 3645
s 3279
* 3647 5
s 3648
= 695 3649
imp 3650 89
all 3651
imp 3652 89
* 1 3649
+ 3654 127
= 17 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 3653 3660
imp 3661 89
imp 3662 89
imp 3646 3663
imp 3664 89
imp 3665 89
imp 896 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 2636
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
imp 2083 3680
imp 3681 89
imp 355 3682
imp 3525 3683
all 3684
all 3685
imp 3686 89
imp 3634 3687
imp 3621 3688
imp 2539 3689
all 3690
all 3691
= 753 2547
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 2545 3697
imp 3698 89
imp 3699 2565
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
= 695 3544
imp 3705 89
all 3706
imp 3707 89
= 184 3544
imp 3709 89
all 3710
imp 3711 89
imp 3712 2576
imp 3708 3713
all 3714
all 3715
all 3716
v n17
s 3718
= 695 3719
imp 3720 89
all 3721
imp 3722 89
= 3635 1348
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
imp 1345 3728
imp 3729 89
imp 3730 935
imp 499 3731
imp 3723 3732
all 3733
all 3734
all 3735
s 2586
* 3737 5
s 3738
= 695 3739
imp 3740 89
all 3741
imp 3742 89
* 1 3739
+ 3744 127
= 17 3745
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
imp 3743 3750
imp 3751 89
imp 3752 89
imp 3736 3753
imp 3754 89
imp 3755 89
imp 896 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 2636
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
imp 2083 3770
imp 3771 89
imp 355 3772
imp 3629 3773
all 3774
all 3775
imp 3776 89
imp 3717 3777
imp 3704 3778
imp 2539 3779
all 3780
all 3781
all 3782
= 184 3279
imp 3784 89
all 3785
imp 3786 89
imp 3787 2576
imp 3283 3788
all 3789
all 3790
all 3791
v n18
s 3793
= 695 3794
imp 3795 89
all 3796
imp 3797 89
imp 3798 2592
all 3799
all 3800
all 3801
s 3535
* 3803 5
s 3804
= 695 3805
imp 3806 89
all 3807
imp 3808 89
* 1 3805
+ 3810 127
= 17 3811
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
imp 3809 3816
imp 3817 89
imp 3818 89
imp 3802 3819
imp 3820 89
imp 3821 89
imp 896 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 2636
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
imp 2083 3836
imp 3837 89
imp 355 3838
imp 3712 3839
all 3840
all 3841
imp 3842 89
imp 3792 3843
imp 2570 3844
imp 2539 3845
all 3846
all 3847
all 3848
all 3849
spec 2657 142 3122
spec 3850 127 3851
spec 3783 17 3852
spec 3692 593 3853
spec 3601 5 3854
spec 3485 1 3855
mp 3392 3856 3122
imp 3359 89
all 3858
imp 1530 89
all 3860
imp 3861 89
= 549 348
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 337 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
all 3872
spec 365 127 3122
spec 3873 17 3874
spec 3862 0 3875
spec 3423 1 3122
mp 3359 3122 3122
= 3129 51
imp 3879 89
all 3880
imp 3881 89
spec 2683 1098 3122
mp 3407 3883 3122
+ 51 3360
= 3885 3363
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
= 3362 5
imp 3893 89
all 3894
imp 3895 89
imp 3418 3896
spec 1746 1098 3122
spec 3897 51 3898
= 0 0
imp 3900 789
= 0 394
imp 3902 810
imp 3900 89
imp 3902 89
imp 3905 206
imp 3904 3906
imp 3907 89
imp 3903 3908
imp 3909 89
imp 3910 89
imp 3901 3911
= 246 1098
imp 3913 89
all 3914
imp 3915 89
= 246 1298
imp 3917 89
all 3918
imp 3919 89
= 0 542
imp 3921 2936
imp 3921 89
imp 3923 206
imp 3904 3924
imp 3925 89
imp 3922 3926
imp 3927 89
imp 3928 89
imp 3901 3929
imp 3930 89
imp 2554 3931
imp 3920 3932
= 5 549
= 1 720
imp 3934 3935
imp 3934 89
imp 3937 206
imp 794 3938
imp 3939 89
imp 3936 3940
imp 3941 89
imp 3942 89
imp 790 3943
imp 3944 89
imp 558 3945
imp 2585 3946
all 3947
spec 3948 0 3122
spec 3933 1 3949
spec 250 394 3122
mp 3916 3950 3951
mp 3359 3952 3122
mp 3901 3122 3122
intro 3954
intro 3955
mp 3912 3953 3956
intro 3957
dne 3958
refl 0
law 3960
mp 3900 3959 3961
subst 3418 1 51 3962 3122
mp 3892 3899 3963
mp 3882 3884 3964
intro 3965
mp 3371 3878 3966
intro 3967
mp 3374 3877 3968
intro 3969
mp 3425 3122 3970
intro 3971
gen 3972
mp 3859 3876 3973
intro 3974
dne 3975
mp 3377 3857 3976
= 183 6
inj 17 5
law 3979
= 313 1
imp 1055 3042
imp 1588 3982
imp 558 864
imp 3525 3984
all 3985
spec 3986 5 3122
spec 3983 1 3987
mp 2585 3988 3122
mp 777 3989 3122
= 592 1584
imp 3991 89
all 3992
imp 3993 89
* 591 394
s 3995
= 7 3996
imp 3997 89
all 3998
imp 3999 89
* 1 3996
+ 4001 5
= 542 4002
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 4000 4007
imp 4008 89
imp 4009 3096
imp 3994 4010
spec 3986 17 3122
spec 4011 1 4012
mp 975 4013 3122
mp 654 4014 3122
refl 1
law 4016
subst 2675 1 183 4015 4017
subst 3981 1 6 3990 4018
mp 3978 3980 4019
intro 4020
intro 4021
intro 4022
intro 4023
gen 4024
gen 4025
gen 4026
mp 3344 3977 4027
mp 3278 3122 3122
= 184 1066
imp 4030 89
all 4031
imp 4032 89
imp 4033 2880
all 4034
all 4035
s 3316
= 695 4037
imp 4038 89
all 4039
imp 4040 89
* 1 4037
+ 4042 127
= 17 4043
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
imp 4041 4048
imp 4049 89
imp 4050 89
imp 4036 4051
imp 4052 89
imp 4053 89
imp 2696 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
spec 2806 1 3122
spec 2805 542 4065
imp 1355 1438
imp 499 4067
imp 2590 4068
all 4069
all 4070
all 4071
imp 4072 2614
imp 4073 89
imp 4074 89
imp 896 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 3469
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
+ 127 983
s 4089
+ 4090 1
= 4091 3290
imp 4092 89
all 4093
imp 4094 89
+ 3295 4089
= 17 4096
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
imp 4095 4101
imp 4102 89
imp 4103 89
imp 3287 4104
imp 4105 89
imp 4106 89
imp 896 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
+ 17 976
+ 4116 3316
= 4117 3319
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 4115 4125
imp 4126 89
+ 1 720
spec 4086 4128 3122
= 5 753
= 1 976
imp 4130 4131
imp 4130 89
imp 4133 206
imp 794 4134
imp 4135 89
imp 4132 4136
imp 4137 89
imp 4138 89
imp 790 4139
imp 4140 89
imp 762 4141
imp 3525 4142
all 4143
all 4144
= 246 720
imp 4146 89
all 4147
imp 4148 89
= 246 753
imp 4150 89
all 4151
imp 4152 89
* 183 753
s 4154
= 7 4155
imp 4156 89
all 4157
imp 4158 89
* 1 4155
+ 4160 5
= 976 4161
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
imp 4159 4166
imp 4167 89
= 5 976
= 1 983
imp 4169 4170
imp 4169 89
imp 4172 206
imp 794 4173
imp 4174 89
imp 4171 4175
imp 4176 89
imp 4177 89
imp 790 4178
imp 4179 89
imp 4168 4180
imp 3629 4181
all 4182
all 4183
= 184 1346
imp 4185 89
all 4186
imp 4187 89
imp 4188 2751
all 4189
all 4190
s 3458
= 695 4192
imp 4193 89
all 4194
imp 4195 89
* 1 4192
+ 4197 127
= 17 4198
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 4196 4203
imp 4204 89
imp 4205 89
imp 4191 4206
imp 4207 89
imp 4208 89
imp 2696 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
+ 127 1066
s 4218
+ 4219 1
= 4220 2600
imp 4221 89
all 4222
imp 4223 89
+ 2605 4218
= 17 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 4224 4230
imp 4231 89
imp 4232 89
imp 4072 4233
imp 4234 89
imp 4235 89
imp 896 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4217 4244
imp 4184 4245
imp 4153 4246
= 246 976
imp 4248 89
all 4249
imp 4250 89
* 183 976
s 4252
= 7 4253
imp 4254 89
all 4255
imp 4256 89
* 1 4253
+ 4258 5
= 983 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
imp 4257 4264
imp 4265 89
= 5 983
= 1 1066
imp 4267 4268
imp 4267 89
imp 4270 206
imp 794 4271
imp 4272 89
imp 4269 4273
imp 4274 89
imp 4275 89
imp 790 4276
imp 4277 89
imp 4266 4278
imp 3712 4279
all 4280
all 4281
= 184 1537
imp 4283 89
all 4284
imp 4285 89
imp 4286 2880
all 4287
all 4288
s 3573
= 695 4290
imp 4291 89
all 4292
imp 4293 89
* 1 4290
+ 4295 127
= 17 4296
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
imp 4294 4301
imp 4302 89
imp 4303 89
imp 4289 4304
imp 4305 89
imp 4306 89
imp 2696 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
+ 127 1346
s 4316
+ 4317 1
= 4318 3547
imp 4319 89
all 4320
imp 4321 89
+ 3552 4316
= 17 4323
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
imp 4322 4328
imp 4329 89
imp 4330 89
imp 3543 4331
imp 4332 89
imp 4333 89
imp 896 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4315 4342
imp 4282 4343
imp 4251 4344
all 4345
= 246 983
imp 4347 89
all 4348
imp 4349 89
= 1066 1523
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 1521 4355
imp 4356 89
= 5 1066
= 1 1346
imp 4358 4359
imp 4358 89
imp 4361 206
imp 794 4362
imp 4363 89
imp 4360 4364
imp 4365 89
imp 4366 89
imp 790 4367
imp 4368 89
imp 4357 4369
imp 3787 4370
all 4371
all 4372
= 184 1595
imp 4374 89
all 4375
imp 4376 89
imp 4377 2880
all 4378
all 4379
* 3279 5
s 4381
= 695 4382
imp 4383 89
all 4384
imp 4385 89
* 1 4382
+ 4387 127
= 17 4388
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
imp 4386 4393
imp 4394 89
imp 4395 89
imp 4380 4396
imp 4397 89
imp 4398 89
imp 2696 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
= 1595 908
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
imp 906 4412
imp 4413 89
imp 4414 935
imp 499 4415
imp 3640 4416
all 4417
all 4418
all 4419
+ 127 1537
s 4421
+ 4422 1
= 4423 3649
imp 4424 89
all 4425
imp 4426 89
+ 3654 4421
= 17 4428
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
imp 4427 4433
imp 4434 89
imp 4435 89
imp 4420 4436
imp 4437 89
imp 4438 89
imp 896 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4407 4447
imp 4373 4448
imp 4350 4449
all 4450
all 4451
= 246 1066
imp 4453 89
all 4454
imp 4455 89
= 184 2586
imp 4457 89
all 4458
imp 4459 89
= 5 1346
= 1 1537
imp 4461 4462
imp 4461 89
imp 4464 206
imp 794 4465
imp 4466 89
imp 4463 4467
imp 4468 89
imp 4469 89
imp 790 4470
imp 4471 89
imp 1530 4472
imp 4460 4473
all 4474
all 4475
= 184 3635
imp 4477 89
all 4478
imp 4479 89
imp 4480 2880
all 4481
all 4482
* 2586 5
s 4484
= 695 4485
imp 4486 89
all 4487
imp 4488 89
* 1 4485
+ 4490 127
= 17 4491
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
imp 4489 4496
imp 4497 89
imp 4498 89
imp 4483 4499
imp 4500 89
imp 4501 89
imp 2696 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 3723 937
all 4511
all 4512
all 4513
+ 127 1595
s 4515
+ 4516 1
= 4517 3739
imp 4518 89
all 4519
imp 4520 89
+ 3744 4515
= 17 4522
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
imp 4521 4527
imp 4528 89
imp 4529 89
imp 4514 4530
imp 4531 89
imp 4532 89
imp 896 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 4510 4541
imp 4476 4542
imp 4456 4543
all 4544
all 4545
all 4546
= 1 1595
imp 2935 4548
imp 4549 2941
imp 4550 89
imp 4551 89
imp 790 4552
imp 4553 89
imp 1530 4554
imp 2934 4555
all 4556
all 4557
+ 127 3635
s 4559
+ 4560 1
= 4561 2999
imp 4562 89
all 4563
imp 4564 89
+ 3004 4559
= 17 4566
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 4565 4571
imp 4572 89
imp 4573 89
imp 2993 4574
imp 4575 89
imp 4576 89
imp 896 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 2984 4585
imp 4558 4586
imp 2930 4587
all 4588
all 4589
all 4590
all 4591
spec 3032 720 3122
spec 4592 549 4593
spec 4547 542 4594
spec 4452 394 4595
spec 4346 5 4596
spec 4247 1 4597
mp 4149 4598 3122
mp 4145 4599 3122
mp 4062 4600 3122
mp 4115 3122 4601
+ 51 976
+ 4603 3316
= 4604 3319
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
+ 4603 3318
= 4117 4612
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
+ 4089 3458
+ 51 983
+ 4621 3460
= 4620 4622
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
+ 4621 3458
+ 17 3460
= 4630 4631
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
= 4620 4631
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4638 4645
imp 4629 4646
+ 142 1066
+ 4648 3573
+ 127 3575
= 4649 4650
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
+ 127 3573
+ 17 3575
= 4658 4659
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
= 4649 4659
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4666 4673
imp 4657 4674
all 4675
+ 51 720
+ 142 4381
* 3279 1
+ 127 4679
= 4678 4680
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
+ 127 4381
+ 17 4679
= 4688 4689
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
= 4678 4689
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4696 4703
imp 4687 4704
all 4705
all 4706
spec 2003 971 3122
spec 4707 4128 4708
spec 4676 4677 4709
spec 4647 0 4710
+ 51 3318
= 3317 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
+ 127 3458
+ 51 3460
= 4720 4721
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
+ 1806 3458
+ 51 17
+ 4730 3460
= 4729 4731
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4728 4738
+ 142 3573
= 4740 4650
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
+ 148 3573
+ 1806 3575
= 4748 4749
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4747 4756
all 4757
+ 148 4381
+ 1806 4679
= 4759 4760
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4687 4767
all 4768
all 4769
spec 2326 971 3122
spec 4770 1 4771
spec 4758 51 4772
spec 4739 720 4773
= 3459 4721
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4217 4781
imp 2989 4782
imp 523 4783
+ 51 3575
= 3574 4785
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4315 4792
imp 3629 4793
imp 255 4794
all 4795
spec 4796 5 3122
spec 4784 1 4797
mp 255 4798 3122
mp 2574 4799 3122
mp 4062 4800 3122
mp 4719 4774 4801
mp 4619 4711 4802
+ 51 753
* 1584 0
+ 4804 4805
= 4806 3411
imp 4807 89
all 4808
imp 4809 89
spec 4609 0 3122
* 971 0
+ 4677 4812
* 971 51
+ 0 4814
= 4813 4815
spec 4808 51 3122
= 4806 1
* 1584 51
+ 0 4819
= 1 4820
= 4820 1
+ 0 4677
spec 3 4677 3122
= 4820 2
= 4819 1
* 4677 51
* 4804 51
= 4828 1
* 51 51
* 720 51
+ 4830 4831
* 753 51
+ 4830 4833
= 4834 1
+ 51 4831
+ 51 4833
= 4837 246
spec 53 720 3122
refl 4836
law 4840
subst 4838 4831 720 4839 4841
+ 1 4833
= 4834 4843
spec 56 51 3122
refl 4832
law 4846
subst 4844 4830 51 4845 4847
subst 4835 4836 4677 4842 4848
* 4804 1
* 753 1
+ 55 4851
= 4850 4852
+ 51 5
* 4854 1
+ 55 59
= 4855 4856
all 4857
spec 80 51 3122
spec 4858 720 4859
spec 4853 51 4860
subst 4829 4832 4677 4849 4861
= 4819 52
= 1584 1
+ 720 51
+ 753 1
+ 1 753
= 4866 4867
spec 15 720 3122
spec 4868 51 4869
+ 753 51
= 1 4871
= 4871 1
+ 720 0
s 4874
+ 753 0
s 4876
= 4877 208
add0 720
law 4879
refl 4875
law 4881
subst 4878 4874 720 4880 4882
addS 720 0
law 4884
subst 4873 4875 971 4883 4885
refl 4865
law 4887
subst 4872 4865 971 4886 4888
subst 4864 4865 4677 4870 4889
refl 4814
law 4891
subst 4863 971 4677 4890 4892
subst 4826 4827 4677 4862 4893
refl 4815
law 4895
subst 4825 4814 4677 4894 4896
subst 4822 4823 4677 4824 4897
subst 4821 4815 4677 4898 4896
+ 4677 0
add0 4677
law 4901
+ 4804 1
= 4806 4903
= 4805 1
* 4677 0
mul0 4677
law 4907
* 1 0
= 4805 4909
refl 4812
law 4911
subst 4910 971 4677 4890 4912
subst 4905 4906 0 4908 4913
refl 4813
law 4915
subst 4904 4812 0 4914 4916
subst 4818 4900 4677 4902 4917
subst 4818 4677 4815 4899 4918
mp 4816 4817 4919
intro 4920
mp 4810 4811 4921
intro 4922
mp 4611 4803 4923
mp 4124 4602 4924
intro 4925
mp 4127 4129 4926
intro 4927
mp 4088 3122 4928
intro 4929
gen 4930
mp 4064 4066 4931
intro 4932
dne 4933
mp 3332 4029 4934
intro 4935
intro 4936
imp 654 3042
imp 975 4938
imp 1530 864
imp 2574 4940
all 4941
spec 4942 5 3122
spec 4939 1 4943
mp 2934 4944 3122
mp 355 4945 3122
subst 2675 1 6 4946 4017
+ 2997 1
= 4948 971
imp 4949 89
all 4950
imp 4951 89
+ 1468 1
= 4953 2997
imp 4954 89
all 4955
imp 4956 89
+ 920 1
s 971
= 4958 4959
imp 4960 89
all 4961
imp 4962 89
+ 4959 1
= 4964 5
imp 4965 89
all 4966
imp 4967 89
= 4958 5
imp 4969 89
all 4970
imp 4971 89
imp 4968 4972
imp 4963 4973
+ 1307 1
= 4975 17
imp 4976 89
all 4977
imp 4978 89
= 4975 5
imp 4980 89
all 4981
imp 4982 89
imp 123 4983
imp 4979 4984
all 4985
s 6
spec 140 4987 3122
spec 4986 1612 4988
spec 4974 1298 4989
= 695 5
imp 4991 89
all 4992
imp 4993 89
= 4958 6
imp 4995 89
all 4996
imp 4997 89
imp 4994 4998
spec 190 6 3122
spec 4999 1098 5000
mp 2934 5001 3122
mp 4957 4990 5002
+ 1298 1
= 5004 720
imp 5005 89
all 5006
imp 5007 89
+ 971 1
= 5009 5
imp 5010 89
all 5011
imp 5012 89
= 4964 6
imp 5014 89
all 5015
imp 5016 89
imp 5013 5017
spec 190 1098 3122
spec 5018 549 5019
mp 5008 5020 3122
mp 4952 5003 5021
subst 3457 6 1 4947 5022
mp 3278 4937 5023
intro 5024
subst 2675 1 6 3122 4017
spec 250 5 3122
subst 259 6 1 5026 5027
mp 259 5025 5028
intro 5029
mp 864 5030 4946
intro 5031
intro 5032
gen 5033
gen 5034
mp 3339 4028 5035
mp 89 3122 5036
intro 5037
gen 5038
mp 3255 3122 5039
intro 5040
dne 5041
mp 89 3122 5042
intro 5043
gen 5044
mp 3258 3274 5045
intro 5046
dne 5047
mp 89 3122 5048
intro 5049
gen 5050
mp 856 3122 5051
intro 5052
dne 5053
mp 89 3122 5054
intro 5055
gen 5056
mp 859 3250 5057
intro 5058
dne 5059
intro 5060
intro 5061
intro 5062
intro 5063
gen 5064
gen 5065
mp 3087 3230 5066
intro 5067
= 394 208
imp 5069 89
all 5070
= 142 0
imp 5072 89
spec 213 142 3122
= 0 142
= 0 1
imp 5076 89
imp 259 5077
spec 204 0 3122
spec 5078 142 5079
mp 2930 5080 3122
refl 142
law 5082
subst 840 142 0 3122 5083
mp 5075 5081 5084
intro 5085
mp 5073 5074 5086
imp 3625 1440
all 5088
all 5089
all 5090
+ 142 753
s 5092
+ 5093 1
* 4959 5
s 5095
= 5094 5096
imp 5097 89
all 5098
imp 5099 89
* 1 5096
+ 5101 5092
= 17 5102
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
imp 5100 5107
imp 5108 89
imp 5109 89
imp 5091 5110
imp 5111 89
imp 5112 89
imp 896 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 838 2751
all 5122
all 5123
* 920 5
s 5125
= 592 5126
imp 5127 89
all 5128
imp 5129 89
* 1 5126
+ 5131 142
= 17 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5130 5137
imp 5138 89
imp 5139 89
imp 5124 5140
imp 5141 89
imp 5142 89
imp 2696 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 713 2838
all 5152
all 5153
imp 5154 1445
imp 5155 89
imp 5156 89
imp 2696 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
= 17 2853
imp 5166 89
imp 5165 5167
imp 5168 89
imp 5169 89
all 5170
imp 2769 2838
all 5172
all 5173
imp 5174 1323
imp 5175 89
imp 5176 89
imp 2696 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
* 5 753
s 5186
+ 5187 1
= 5188 2705
imp 5189 89
all 5190
imp 5191 89
+ 2710 5186
= 142 5193
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 5192 5198
imp 5199 89
imp 355 5200
imp 2822 5201
all 5202
all 5203
imp 5204 1190
imp 5205 89
imp 5206 89
imp 2696 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
= 5 1126
imp 5216 89
imp 5215 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5185 5222
imp 2769 5201
all 5224
all 5225
imp 5226 1323
imp 5227 89
imp 5228 89
imp 2696 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
* 5 976
s 5238
+ 5239 1
= 5240 2705
imp 5241 89
all 5242
imp 5243 89
+ 2710 5238
= 142 5245
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 5244 5250
imp 5251 89
imp 355 5252
imp 2822 5253
all 5254
all 5255
imp 5256 1190
imp 5257 89
imp 5258 89
imp 2696 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
* 1 394
= 5 5268
imp 5269 89
imp 5267 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5237 5275
all 5276
spec 2863 17 3122
spec 5277 1 5278
spec 5223 5 5279
mp 5151 5280 3122
imp 3708 1010
all 5282
all 5283
all 5284
+ 394 976
s 5286
+ 5287 1
* 2404 5
s 5289
= 5288 5290
imp 5291 89
all 5292
imp 5293 89
* 1 5290
+ 5295 5286
= 17 5296
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
imp 5294 5301
imp 5302 89
imp 5303 89
imp 5285 5304
imp 5305 89
imp 5306 89
imp 896 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
* 971 542
s 5316
= 7 5317
imp 5318 89
all 5319
imp 5320 89
* 1 5317
+ 5322 5
= 549 5323
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
imp 5321 5328
imp 5329 89
imp 5330 89
all 5331
imp 729 89
all 5333
imp 5334 89
= 753 348
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 337 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
all 5345
spec 365 394 3122
spec 5346 142 5347
spec 5335 542 5348
imp 3283 1093
all 5350
all 5351
all 5352
+ 542 983
s 5354
+ 5355 1
= 5356 3290
imp 5357 89
all 5358
imp 5359 89
+ 3295 5354
= 17 5361
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
imp 5360 5366
imp 5367 89
imp 5368 89
imp 5353 5369
imp 5370 89
imp 5371 89
imp 896 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 2590 1373
all 5381
all 5382
all 5383
imp 5384 2614
imp 5385 89
imp 5386 89
imp 896 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
* 5 142
+ 5396 1
+ 2210 5
= 5398 1
+ 5396 720
+ 2210 753
= 5401 4867
refl 127
law 5403
subst 792 127 5396 3122 5404
refl 5400
law 5406
subst 5402 5396 127 5405 5407
+ 2210 1
= 5409 5401
= 549 549
imp 5411 3935
= 549 0
imp 5413 89
imp 5411 89
imp 5415 206
imp 5414 5416
imp 5417 89
imp 5412 5418
imp 5413 789
imp 5419 89
imp 5421 89
imp 5420 5422
= 5009 971
imp 5424 89
all 5425
imp 5426 89
+ 1584 1
= 5428 1584
imp 5429 89
all 5430
imp 5431 89
* 1584 549
s 5433
= 7 5434
imp 5435 89
all 5436
imp 5437 89
* 1 5434
+ 5439 5
= 720 5440
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 5438 5445
imp 5446 89
= 720 0
imp 5448 789
= 720 720
= 1 753
imp 5450 5451
imp 5448 89
imp 5450 89
imp 5454 206
imp 5453 5455
imp 5456 89
imp 5452 5457
imp 5458 89
imp 5459 89
imp 5449 5460
imp 5461 89
imp 5447 5462
imp 5432 5463
spec 4144 549 3122
spec 5464 1 5465
spec 107 1298 3122
mp 5427 5466 5467
mp 5330 5468 3122
mp 5421 3122 3122
intro 5470
intro 5471
mp 5423 5469 5472
intro 5473
dne 5474
mp 5412 3122 3122
intro 5476
intro 5477
mp 5419 5475 5478
intro 5479
dne 5480
refl 549
law 5482
mp 5411 5481 5483
subst 2675 1 720 5484 4017
subst 5410 720 1 5485 5407
subst 5399 5400 2994 5408 5486
= 695 1346
imp 5488 89
all 5489
imp 5490 89
imp 5491 1093
all 5492
all 5493
all 5494
= 592 4037
imp 5496 89
all 5497
imp 5498 89
+ 4042 142
= 17 5500
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 5499 5505
imp 5506 89
imp 5507 89
imp 5495 5508
imp 5509 89
imp 5510 89
imp 896 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
= 695 1537
imp 5520 89
all 5521
imp 5522 89
imp 5523 1373
all 5524
all 5525
all 5526
= 1611 4192
imp 5528 89
all 5529
imp 5530 89
+ 4197 394
= 17 5532
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
imp 5531 5537
imp 5538 89
imp 5539 89
imp 5527 5540
imp 5541 89
imp 5542 89
imp 896 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
* 394 720
+ 5552 127
s 5553
+ 5554 1
= 5555 2600
imp 5556 89
all 5557
imp 5558 89
+ 2605 5553
= 17 5560
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
imp 5559 5565
imp 5566 89
imp 5567 89
imp 5384 5568
imp 5569 89
imp 5570 89
imp 896 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5447 5579
imp 5551 5580
= 695 1595
imp 5582 89
all 5583
imp 5584 89
imp 5585 1564
all 5586
all 5587
all 5588
= 592 4290
imp 5590 89
all 5591
imp 5592 89
+ 4295 142
= 17 5594
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
imp 5593 5599
imp 5600 89
imp 5601 89
imp 5589 5602
imp 5603 89
imp 5604 89
imp 896 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
* 2985 720
s 5614
= 7 5615
imp 5616 89
all 5617
imp 5618 89
* 1 5615
+ 5620 5
= 753 5621
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
imp 5619 5626
imp 5627 89
imp 3539 1564
all 5629
all 5630
all 5631
* 142 753
+ 5633 127
s 5634
+ 5635 1
= 5636 3547
imp 5637 89
all 5638
imp 5639 89
+ 3552 5634
= 17 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 5640 5646
imp 5647 89
imp 5648 89
imp 5632 5649
imp 5650 89
imp 5651 89
imp 896 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5628 5660
imp 5613 5661
all 5662
imp 1146 1657
all 5664
all 5665
all 5666
imp 5667 1166
imp 5668 89
imp 5669 89
imp 896 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 975 1657
all 5679
all 5680
all 5681
* 142 976
+ 5683 127
s 5684
+ 5685 1
= 5686 1017
imp 5687 89
all 5688
imp 5689 89
+ 1022 5684
= 17 5691
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 5690 5696
imp 5697 89
imp 5698 89
imp 5682 5699
imp 5700 89
imp 5701 89
imp 896 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 1422 5710
imp 5678 5711
all 5712
all 5713
* 313 1595
s 5715
= 7 5716
imp 5717 89
all 5718
imp 5719 89
* 1 5716
+ 5721 5
= 3635 5722
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 5720 5727
imp 5728 89
imp 5729 1008
imp 499 5730
imp 1146 5731
all 5732
all 5733
all 5734
imp 5735 1166
imp 5736 89
imp 5737 89
imp 896 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 975 5731
all 5747
all 5748
all 5749
imp 5750 1226
imp 5751 89
imp 5752 89
imp 896 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 992 5761
imp 5746 5762
all 5763
all 5764
all 5765
= 3718 985
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 982 5771
imp 5772 89
imp 5773 1008
imp 499 5774
imp 1146 5775
all 5776
all 5777
all 5778
imp 5779 1166
imp 5780 89
imp 5781 89
imp 896 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
= 1066 1048
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
imp 1046 5795
imp 5796 89
imp 975 5775
all 5798
all 5799
all 5800
imp 5801 1226
imp 5802 89
imp 5803 89
imp 896 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5797 5812
imp 5790 5813
all 5814
all 5815
all 5816
all 5817
spec 1244 542 3122
spec 5818 394 5819
spec 5766 142 5820
spec 5714 549 5821
spec 5663 5 5822
spec 5581 1 5823
= 695 542
imp 5825 89
all 5826
imp 5827 89
imp 5828 1373
all 5829
all 5830
all 5831
* 313 5
s 5833
= 1611 5834
imp 5835 89
all 5836
imp 5837 89
* 1 5834
+ 5839 394
= 17 5840
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
imp 5838 5845
imp 5846 89
imp 5847 89
imp 5832 5848
imp 5849 89
imp 5850 89
imp 896 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
subst 3935 549 183 3122 5483
imp 5204 1166
imp 5861 89
imp 5862 89
imp 2696 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
= 592 753
imp 5872 89
all 5873
imp 5874 89
imp 3161 5253
all 5876
all 5877
imp 5878 1114
imp 5879 89
imp 5880 89
imp 2696 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 1588 1373
all 5890
all 5891
all 5892
imp 5893 2498
imp 5894 89
imp 5895 89
imp 896 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5889 5904
imp 5875 5905
= 184 976
imp 5907 89
all 5908
imp 5909 89
* 5 983
s 5911
+ 5912 1
= 5913 2705
imp 5914 89
all 5915
imp 5916 89
+ 2710 5911
= 142 5918
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 5917 5923
imp 5924 89
imp 355 5925
imp 713 5926
all 5927
all 5928
imp 5929 1445
imp 5930 89
imp 5931 89
imp 2696 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5940 1579
imp 5910 5941
all 5942
= 184 983
imp 5944 89
all 5945
imp 5946 89
imp 1604 1438
imp 499 5948
imp 1302 5949
all 5950
all 5951
all 5952
imp 5953 1323
imp 5954 89
imp 5955 89
imp 896 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 2765 5964
imp 5947 5965
all 5966
all 5967
imp 4184 5968
= 983 673
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
imp 671 5974
imp 5975 89
imp 5976 4278
imp 3712 5977
all 5978
all 5979
= 3635 1415
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
imp 1413 5985
imp 5986 89
imp 5987 1438
imp 499 5988
imp 1302 5989
all 5990
all 5991
all 5992
imp 5993 1323
imp 5994 89
imp 5995 89
imp 896 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 2765 6004
imp 4033 6005
all 6006
all 6007
imp 5980 6008
all 6009
imp 777 4369
imp 3787 6011
all 6012
all 6013
imp 4188 2917
all 6015
all 6016
imp 6014 6017
all 6018
all 6019
imp 809 4462
imp 6021 815
imp 6022 89
imp 6023 89
imp 790 6024
imp 6025 89
imp 777 6026
imp 2769 6027
all 6028
all 6029
imp 6030 2920
all 6031
all 6032
all 6033
spec 2925 720 3122
spec 6034 549 6035
spec 6020 542 6036
spec 6010 394 6037
spec 5969 142 6038
mp 4145 6039 3122
spec 5943 17 6040
spec 5906 5 6041
= 592 5
imp 6043 89
all 6044
imp 6045 89
spec 107 183 3122
subst 6046 183 549 5860 6047
mp 1146 6042 6048
mp 5871 6049 3122
subst 5859 183 549 5860 6050
mp 5519 5824 6051
mp 5330 6052 3122
subst 5395 5397 2994 5487 6053
mp 5380 3122 6054
intro 6055
gen 6056
mp 5332 5349 6057
intro 6058
dne 6059
intro 6060
mp 5166 3122 3122
intro 6062
intro 6063
mp 5168 3122 6064
intro 6065
dne 6066
mp 5166 6061 6067
intro 6068
mp 5165 3122 3122
intro 6070
intro 6071
mp 5168 3122 6072
intro 6073
dne 6074
mp 5165 6069 6075
intro 6076
mp 5169 6077 3122
mp 5315 3122 6078
intro 6079
gen 6080
mp 5171 5281 6081
intro 6082
dne 6083
intro 6084
imp 541 2838
all 6086
all 6087
imp 6088 5848
imp 6089 89
imp 6090 89
imp 2696 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
subst 6099 394 208 3122 3122
mp 5151 6085 6100
mp 5121 3122 6101
intro 6102
gen 6103
mp 5071 5087 6104
intro 6105
dne 6106
intro 6107
intro 6108
intro 6109
gen 6110
gen 6111
gen 6112
gen 6113
gen 6114
gen 6115
mp 3033 5068 6116
intro 6117
= 4953 542
imp 6119 89
all 6120
imp 6121 89
= 695 2997
imp 6123 89
all 6124
imp 6125 89
imp 6126 1440
all 6127
all 6128
all 6129
s 1307
* 6131 5
s 6132
= 695 6133
imp 6134 89
all 6135
imp 6136 89
* 1 6133
+ 6138 127
= 17 6139
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 6137 6144
imp 6145 89
imp 6146 89
imp 6130 6147
imp 6148 89
imp 6149 89
imp 896 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 2818 6158
imp 6122 6159
all 6160
imp 2919 6161
all 6162
= 695 51
imp 6164 89
all 6165
imp 6166 89
imp 6167 937
all 6168
all 6169
all 6170
* 2292 5
s 6172
= 695 6173
imp 6174 89
all 6175
imp 6176 89
* 1 6173
+ 6178 127
= 17 6179
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 6177 6184
imp 6185 89
imp 6186 89
imp 6171 6187
imp 6188 89
imp 6189 89
imp 896 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 2894 6198
imp 2930 6199
all 6200
ind 2919
imp 6167 1440
all 6203
all 6204
all 6205
= 592 6173
imp 6207 89
all 6208
imp 6209 89
+ 6178 142
= 17 6211
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
imp 6210 6216
imp 6217 89
imp 6218 89
imp 6206 6219
imp 6220 89
imp 6221 89
imp 896 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 6167 1010
all 6231
all 6232
all 6233
imp 6234 6187
imp 6235 89
imp 6236 89
imp 896 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 2700 2751
all 6246
all 6247
= 592 883
imp 6249 89
all 6250
imp 6251 89
+ 888 142
= 17 6253
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
imp 6252 6258
imp 6259 89
imp 6260 89
imp 6248 6261
imp 6262 89
imp 6263 89
imp 2696 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 2700 2838
all 6273
all 6274
imp 6275 954
imp 6276 89
imp 6277 89
imp 2696 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6286 789
spec 2896 17 3122
spec 6287 5 6288
mp 6272 6289 3122
refl 5
law 6291
subst 1942 5 51 6290 6292
* 0 17
+ 6294 1
* 0 127
+ 6296 5
= 6297 1
spec 3 1 3122
= 6297 13
spec 49 17 3122
refl 6295
law 6302
subst 6300 6294 0 6301 6303
subst 6298 2 1 6299 6304
subst 6298 1 51 3962 6305
imp 900 1440
all 6307
all 6308
all 6309
imp 6310 1283
imp 6311 89
imp 6312 89
imp 896 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 900 1010
all 6322
all 6323
all 6324
imp 6325 1283
imp 6326 89
imp 6327 89
imp 896 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
* 0 542
+ 6337 127
s 6338
+ 6339 1
= 6340 6173
imp 6341 89
all 6342
imp 6343 89
+ 6178 6338
= 17 6345
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
imp 6344 6350
imp 6351 89
imp 6352 89
imp 6234 6353
imp 6354 89
imp 6355 89
imp 896 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 2554 6364
imp 6336 6365
imp 900 1093
all 6367
all 6368
all 6369
imp 6370 6261
imp 6371 89
imp 6372 89
imp 896 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 6167 1093
all 6382
all 6383
all 6384
* 142 549
+ 6386 127
s 6387
+ 6388 1
= 6389 6173
imp 6390 89
all 6391
imp 6392 89
+ 6178 6387
= 17 6394
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
imp 6393 6399
imp 6400 89
imp 6401 89
imp 6385 6402
imp 6403 89
imp 6404 89
imp 896 6405
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 3515 6413
imp 6381 6414
all 6415
imp 1146 1373
all 6417
all 6418
all 6419
imp 6420 1166
imp 6421 89
imp 6422 89
imp 896 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 975 1373
all 6432
all 6433
all 6434
* 142 720
+ 6436 127
s 6437
+ 6438 1
= 6439 1017
imp 6440 89
all 6441
imp 6442 89
+ 1022 6437
= 17 6444
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
imp 6443 6449
imp 6450 89
imp 6451 89
imp 6435 6452
imp 6453 89
imp 6454 89
imp 896 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 1260 6463
imp 6431 6464
all 6465
all 6466
imp 1546 1008
imp 499 6468
imp 1146 6469
all 6470
all 6471
all 6472
imp 6473 1166
imp 6474 89
imp 6475 89
imp 896 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 975 6469
all 6485
all 6486
all 6487
imp 6488 1226
imp 6489 89
imp 6490 89
imp 896 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 915 6499
imp 6484 6500
all 6501
all 6502
all 6503
= 1595 985
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 982 6509
imp 6510 89
imp 6511 1008
imp 499 6512
imp 1146 6513
all 6514
all 6515
all 6516
imp 6517 1166
imp 6518 89
imp 6519 89
imp 896 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
= 976 1048
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
imp 1046 6533
imp 6534 89
imp 975 6513
all 6536
all 6537
all 6538
imp 6539 1226
imp 6540 89
imp 6541 89
imp 896 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6535 6550
imp 6528 6551
all 6552
all 6553
all 6554
all 6555
spec 1244 142 3122
spec 6556 127 6557
spec 6504 17 6558
spec 6467 0 6559
spec 6416 0 6560
spec 6366 1 6561
imp 992 1276
imp 499 6563
imp 900 6564
all 6565
all 6566
all 6567
imp 6568 1283
imp 6569 89
imp 6570 89
imp 896 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
= 1066 1253
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 1251 6584
imp 6585 89
imp 6586 1276
imp 499 6587
imp 900 6588
all 6589
all 6590
all 6591
imp 6592 1283
imp 6593 89
imp 6594 89
imp 896 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
all 6603
spec 1296 142 3122
spec 6604 127 6605
spec 6579 17 6606
mp 6321 6562 6607
mp 3359 6608 3122
subst 6245 6295 51 6306 6609
subst 6245 51 5 6293 6610
mp 6230 3122 6611
intro 6612
gen 6613
mp 3859 3876 6614
intro 6615
dne 6616
intro 6617
intro 6618
gen 6619
mp 6201 6202 6620
imp 2934 2838
all 6622
all 6623
= 695 1017
imp 6625 89
all 6626
imp 6627 89
+ 1022 127
= 17 6629
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
imp 6628 6634
imp 6635 89
imp 6636 89
imp 6624 6637
imp 6638 89
imp 6639 89
imp 2696 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
imp 3161 5201
all 6649
all 6650
imp 6651 1114
imp 6652 89
imp 6653 89
imp 2696 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 6662 5217
imp 6663 89
imp 6664 89
all 6665
imp 6666 89
imp 6648 6667
spec 5277 5 5278
spec 6668 1 6669
mp 2818 6670 3122
= 695 4959
imp 6672 89
all 6673
imp 6674 89
imp 6675 1010
all 6676
all 6677
all 6678
s 1015
* 6680 5
s 6681
= 592 6682
imp 6683 89
all 6684
imp 6685 89
* 1 6682
+ 6687 142
= 17 6688
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 6686 6693
imp 6694 89
imp 6695 89
imp 6679 6696
imp 6697 89
imp 6698 89
imp 896 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
* 1307 542
s 6708
= 7 6709
imp 6710 89
all 6711
imp 6712 89
* 1 6709
+ 6714 5
= 549 6715
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 6713 6720
imp 6721 89
imp 6722 89
all 6723
spec 5335 183 5348
imp 2408 1093
all 6726
all 6727
all 6728
= 1611 2417
imp 6730 89
all 6731
imp 6732 89
+ 2422 394
= 17 6734
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
imp 6733 6739
imp 6740 89
imp 6741 89
imp 6729 6742
imp 6743 89
imp 6744 89
imp 896 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
= 695 3288
imp 6754 89
all 6755
imp 6756 89
imp 6757 1373
all 6758
all 6759
all 6760
s 2997
* 6762 5
s 6763
= 695 6764
imp 6765 89
all 6766
imp 6767 89
* 1 6764
+ 6769 127
= 17 6770
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
imp 6768 6775
imp 6776 89
imp 6777 89
imp 6761 6778
imp 6779 89
imp 6780 89
imp 896 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
refl 17
law 6790
subst 1923 17 5396 3122 6791
= 5409 2210
= 313 549
imp 6794 89
= 313 0
imp 6796 89
imp 6794 3935
imp 6795 206
imp 6797 6799
imp 6800 89
imp 6798 6801
imp 6796 789
imp 6802 89
imp 6804 89
imp 6803 6805
= 4975 971
imp 6807 89
all 6808
imp 6809 89
+ 1015 1
= 6811 1584
imp 6812 89
all 6813
imp 6814 89
* 1015 549
s 6816
= 7 6817
imp 6818 89
all 6819
imp 6820 89
* 1 6817
+ 6822 5
= 720 6823
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 6821 6828
imp 6829 89
= 591 0
imp 6831 789
= 591 720
imp 6833 5451
imp 6831 89
imp 6833 89
imp 6836 206
imp 6835 6837
imp 6838 89
imp 6834 6839
imp 6840 89
imp 6841 89
imp 6832 6842
imp 6843 89
imp 6830 6844
imp 6815 6845
spec 4144 313 3122
spec 6846 1 6847
+ 720 1
= 6849 971
imp 6850 89
all 6851
imp 6852 89
= 4975 720
imp 6854 89
all 6855
imp 6856 89
= 6811 753
imp 6858 89
all 6859
imp 6860 89
= 4866 5
imp 6862 89
all 6863
imp 6864 89
= 6811 5
imp 6866 89
all 6867
imp 6868 89
imp 6865 6869
imp 6861 6870
+ 1612 1
= 6872 17
imp 6873 89
all 6874
imp 6875 89
= 6872 5
imp 6877 89
all 6878
imp 6879 89
imp 123 6880
imp 6876 6881
all 6882
spec 140 920 3122
spec 6883 549 6884
spec 6871 1298 6885
mp 6857 6886 3122
= 4866 1584
imp 6888 89
all 6889
imp 6890 89
= 5428 5
imp 6892 89
all 6893
imp 6894 89
imp 6895 6865
imp 6891 6896
+ 976 1
= 6898 17
imp 6899 89
all 6900
imp 6901 89
= 6898 5
imp 6903 89
all 6904
imp 6905 89
imp 123 6906
imp 6902 6907
all 6908
spec 140 549 3122
spec 6909 1298 6910
spec 6897 1298 6911
spec 117 549 3122
mp 6853 6912 6913
mp 5427 6914 5467
mp 6853 6887 6915
mp 6810 6848 6916
mp 6722 6917 3122
mp 6804 3122 3122
intro 6919
intro 6920
mp 6806 6918 6921
intro 6922
dne 6923
mp 6800 3122 3122
intro 6925
intro 6926
mp 6802 6924 6927
intro 6928
dne 6929
= 0 313
= 246 591
imp 6932 89
all 6933
imp 6934 89
spec 5078 313 5079
spec 250 127 3122
mp 6935 6936 6937
= 1 591
refl 313
law 6940
subst 6939 313 0 3122 6941
mp 6931 6938 6942
intro 6943
mp 6797 6930 6944
= 591 1
imp 6946 89
imp 6869 6947
spec 204 313 3122
spec 6948 549 6949
mp 6857 6950 3122
mp 6795 6945 6951
subst 2675 1 0 6952 4017
add0 5396
law 6954
subst 6793 0 1 6953 6955
subst 5399 5396 17 6792 6956
imp 1588 1093
all 6958
all 6959
all 6960
imp 6961 1674
imp 6962 89
imp 6963 89
imp 896 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 2989 1373
all 6973
all 6974
all 6975
= 1611 2999
imp 6977 89
all 6978
imp 6979 89
+ 3004 394
= 17 6981
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
imp 6980 6986
imp 6987 89
imp 6988 89
imp 6976 6989
imp 6990 89
imp 6991 89
imp 896 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
= 5555 6764
imp 7001 89
all 7002
imp 7003 89
+ 6769 5553
= 17 7005
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
imp 7004 7010
imp 7011 89
imp 7012 89
imp 6761 7013
imp 7014 89
imp 7015 89
imp 896 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 6830 7024
imp 7000 7025
imp 3625 1564
all 7027
all 7028
all 7029
= 592 5096
imp 7031 89
all 7032
imp 7033 89
+ 5101 142
= 17 7035
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 7034 7040
imp 7041 89
imp 7042 89
imp 7030 7043
imp 7044 89
imp 7045 89
imp 896 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
* 1612 720
s 7055
= 7 7056
imp 7057 89
all 7058
imp 7059 89
* 1 7056
+ 7061 5
= 753 7062
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
imp 7060 7067
imp 7068 89
= 695 2598
imp 7070 89
all 7071
imp 7072 89
imp 7073 1564
all 7074
all 7075
all 7076
s 4959
* 7078 5
s 7079
= 5636 7080
imp 7081 89
all 7082
imp 7083 89
* 1 7080
+ 7085 5634
= 17 7086
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
imp 7084 7091
imp 7092 89
imp 7093 89
imp 7077 7094
imp 7095 89
imp 7096 89
imp 896 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 7069 7105
imp 7054 7106
all 7107
spec 5714 313 5821
spec 7108 5 7109
spec 7026 1 7110
= 592 1100
imp 7112 89
all 7113
imp 7114 89
+ 1105 142
= 17 7116
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 7115 7121
imp 7122 89
imp 7123 89
imp 6651 7124
imp 7125 89
imp 7126 89
imp 2696 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
= 592 720
imp 7136 89
all 7137
imp 7138 89
= 1611 753
imp 7140 89
all 7141
imp 7142 89
imp 2954 5253
all 7144
all 7145
imp 7146 2973
imp 7147 89
imp 7148 89
imp 2696 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
= 695 2999
imp 7158 89
all 7159
imp 7160 89
+ 3004 127
= 17 7162
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
imp 7161 7167
imp 7168 89
imp 7169 89
imp 6976 7170
imp 7171 89
imp 7172 89
imp 896 7173
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 7157 7181
imp 7143 7182
spec 7183 5 3122
= 592 591
imp 7185 89
all 7186
imp 7187 89
= 1611 593
imp 7189 89
all 7190
imp 7191 89
= 1611 5
imp 7193 89
all 7194
imp 7195 89
imp 7196 7196
imp 7192 7197
+ 1098 1
= 7199 17
imp 7200 89
all 7201
imp 7202 89
= 7199 5
imp 7204 89
all 7205
imp 7206 89
imp 123 7207
imp 7203 7208
all 7209
spec 140 313 3122
spec 7210 313 7211
spec 7198 549 7212
spec 107 313 3122
mp 7188 7213 7214
= 592 1307
imp 7216 89
all 7217
imp 7218 89
= 1611 1015
imp 7220 89
all 7221
imp 7222 89
imp 6869 7196
imp 7223 7224
spec 7210 920 7211
spec 7225 549 7226
spec 117 313 3122
mp 7219 7227 7228
mp 6857 7229 3122
mp 7139 7215 7230
mp 7139 7184 7231
mp 7135 7232 3122
mp 6972 7111 7233
mp 6722 7234 3122
subst 6789 5397 17 6957 7235
mp 6753 3122 7236
intro 7237
gen 7238
mp 6724 6725 7239
intro 7240
dne 7241
intro 7242
mp 2854 3122 3122
intro 7244
intro 7245
mp 2856 3122 7246
intro 7247
dne 7248
mp 2854 7243 7249
intro 7250
mp 2852 3122 3122
intro 7252
intro 7253
mp 2856 3122 7254
intro 7255
dne 7256
mp 2852 7251 7257
intro 7258
mp 2857 7259 3122
mp 6707 3122 7260
intro 7261
gen 7262
mp 2859 6671 7263
intro 7264
dne 7265
intro 7266
intro 7267
gen 7268
intro 7269
gen 7270
mp 6163 6621 7271
intro 7272
gen 7273
gen 7274
gen 7275
gen 7276
gen 7277
mp 2926 6118 7278
intro 7279
= 5 51
= 17 51
* 51 17
s 7283
= 592 7284
imp 7285 89
all 7286
imp 7287 89
* 1 7284
+ 7289 142
= 127 7290
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
imp 7288 7295
imp 7296 89
= 7 7284
imp 7298 89
all 7299
imp 7300 89
+ 7289 5
= 127 7302
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
imp 7301 7307
imp 7308 89
= 127 1
imp 7309 7310
imp 7297 7311
* 51 127
s 7313
= 184 7314
imp 7315 89
all 7316
imp 7317 89
* 1 7314
+ 7319 17
= 142 7320
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
imp 7318 7325
imp 7326 89
= 7 7314
imp 7328 89
all 7329
imp 7330 89
+ 7319 5
= 142 7332
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
imp 7331 7337
imp 7338 89
imp 7339 119
imp 7327 7340
all 7341
= 542 492
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
imp 490 7347
imp 7348 89
imp 3432 119
imp 7349 7350
all 7351
all 7352
all 7353
spec 660 5 3122
spec 7354 1 7355
spec 658 0 7356
spec 7342 17 7357
spec 7312 51 7358
mp 953 7359 3122
mp 2696 7360 3122
intro 7361
mp 953 3122 3122
intro 7363
intro 7364
mp 2884 3122 7365
intro 7366
dne 7367
mp 953 7362 7368
intro 7369
mp 2883 3122 3122
intro 7371
intro 7372
mp 2884 3122 7373
intro 7374
dne 7375
mp 2883 7370 7376
intro 7377
mp 2885 3122 3122
intro 7379
intro 7380
mp 2887 3122 7381
intro 7382
dne 7383
mp 2885 7378 7384
intro 7385
mp 2696 3122 3122
intro 7387
intro 7388
mp 2887 3122 7389
intro 7390
dne 7391
mp 2696 7386 7392
intro 7393
mp 2888 7394 3122
mp 7282 3122 7395
intro 7396
gen 7397
mp 2890 3122 7398
intro 7399
dne 7400
mp 7281 3122 7401
intro 7402
gen 7403
mp 2893 3122 7404
intro 7405
dne 7406
intro 7407
gen 7408
gen 7409
mp 2897 7280 7410
intro 7411
= 17 1126
imp 7413 89
imp 6662 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
= 127 5268
imp 7420 89
imp 7157 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
* 593 17
s 7427
= 7 7428
imp 7429 89
all 7430
imp 7431 89
* 1 7428
+ 7433 5
= 127 7434
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 7432 7439
imp 7440 89
imp 7441 89
all 7442
imp 3453 89
all 7444
imp 7445 89
all 7446
spec 365 5 3122
spec 7447 1 7448
spec 363 127 7449
imp 5910 5926
all 7451
all 7452
s 3360
= 695 7454
imp 7455 89
all 7456
imp 7457 89
* 1 7454
+ 7459 127
= 17 7460
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
imp 7458 7465
imp 7466 89
imp 7467 89
imp 7453 7468
imp 7469 89
imp 7470 89
imp 2696 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
* 1 542
= 142 7480
imp 7481 89
imp 7479 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
spec 7485 1 3122
= 142 2689
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 2688 7493
imp 7494 89
= 542 348
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
imp 337 7500
imp 7501 89
= 542 5193
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
imp 5192 7507
imp 7508 89
imp 7502 7509
imp 3161 7510
all 7511
all 7512
= 184 1100
imp 7514 89
all 7515
imp 7516 89
+ 1105 17
= 142 7518
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 7517 7523
imp 7524 89
imp 7525 89
imp 7513 7526
imp 7527 89
imp 7528 89
imp 7495 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
spec 7155 17 3122
= 2293 7284
imp 7536 89
all 7537
imp 7538 89
+ 7289 51
= 127 7540
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
imp 7539 7545
imp 7546 89
= 2825 1470
imp 7548 89
all 7549
imp 7550 89
+ 1475 2823
= 394 7552
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
imp 7551 7557
imp 7558 89
imp 777 7559
imp 2822 7560
all 7561
all 7562
imp 7563 7442
imp 7564 89
imp 7565 89
imp 7547 7566
imp 7567 89
spec 7532 5 3122
mp 7547 3122 3122
* 920 394
s 7571
= 5188 7572
imp 7573 89
all 7574
imp 7575 89
* 1 7572
+ 7577 5186
= 542 7578
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
imp 7576 7583
imp 7584 89
imp 1055 7585
imp 975 7586
= 5240 1490
imp 7588 89
all 7589
imp 7590 89
+ 1495 5238
= 549 7592
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
imp 7591 7597
imp 7598 89
imp 558 7599
imp 2574 7600
all 7601
spec 7602 5 3122
spec 7587 1 7603
+ 549 1
= 7605 1298
imp 7606 89
all 7607
imp 7608 89
= 6849 5
imp 7610 89
all 7611
imp 7612 89
imp 7613 4994
imp 1146 7614
= 592 17
imp 7616 89
all 7617
imp 7618 89
imp 123 6046
imp 7619 7620
all 7621
spec 140 6 3122
spec 7622 542 7623
spec 7615 1098 7624
mp 2822 7625 3122
spec 117 542 3122
mp 7609 7626 7627
mp 2934 7604 7628
mp 777 7629 3122
intro 7630
intro 7631
gen 7632
gen 7633
mp 7563 3122 7634
mp 7441 7635 3122
intro 7636
mp 7565 7570 7637
intro 7638
mp 7568 7569 7639
intro 7640
mp 7534 7535 7641
intro 7642
mp 7157 3122 7643
* 1015 17
s 7645
= 2867 7646
imp 7647 89
all 7648
imp 7649 89
* 1 7646
+ 7651 2865
= 127 7652
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
imp 7650 7657
imp 7658 89
= 592 7646
imp 7660 89
all 7661
imp 7662 89
+ 7651 142
= 127 7664
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
imp 7663 7669
imp 7670 89
* 1612 127
s 7672
= 1611 7673
imp 7674 89
all 7675
imp 7676 89
* 1 7673
+ 7678 394
= 142 7679
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
imp 7677 7684
imp 7685 89
= 7 7673
imp 7687 89
all 7688
imp 7689 89
+ 7678 5
= 142 7691
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
imp 7690 7696
imp 7697 89
= 142 1
imp 7698 7699
imp 7686 7700
* 2997 142
s 7702
= 184 7703
imp 7704 89
all 7705
imp 7706 89
* 1 7703
+ 7708 17
= 394 7709
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
imp 7707 7714
imp 7715 89
= 7 7703
imp 7717 89
all 7718
imp 7719 89
+ 7708 5
= 394 7721
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
imp 7720 7726
imp 7727 89
imp 7728 119
imp 7716 7729
all 7730
= 184 414
imp 7732 89
all 7733
imp 7734 89
+ 1047 17
= 542 7736
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
imp 7735 7741
imp 7742 89
imp 1055 119
imp 7743 7744
all 7745
all 7746
= 549 492
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
imp 490 7752
imp 7753 89
= 549 647
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
imp 646 7759
imp 7760 89
imp 7761 119
imp 7754 7762
all 7763
all 7764
all 7765
spec 660 17 3122
spec 7766 5 7767
spec 7747 591 7768
spec 7731 127 7769
spec 7701 5268 7770
mp 7671 7771 3122
= 7199 1098
imp 7773 89
all 7774
imp 7775 89
* 1098 127
s 7777
= 7 7778
imp 7779 89
all 7780
imp 7781 89
* 1 7778
+ 7783 5
= 142 7784
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
imp 7782 7789
imp 7790 89
= 2738 7673
imp 7792 89
all 7793
imp 7794 89
+ 7678 2736
= 142 7796
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
imp 7795 7801
imp 7802 89
imp 7791 7803
imp 7776 7804
imp 2934 7560
all 7806
spec 7807 142 3122
spec 7805 1 7808
spec 107 591 3122
mp 7192 7809 7810
mp 7441 7811 3122
mp 7659 7772 7812
mp 7420 7644 7813
intro 7814
mp 7423 7488 7815
intro 7816
mp 7487 3122 7817
intro 7818
gen 7819
mp 7443 7450 7820
intro 7821
dne 7822
intro 7823
mp 1322 3122 3122
intro 7825
intro 7826
mp 2808 3122 7827
intro 7828
dne 7829
mp 1322 7824 7830
intro 7831
mp 2772 3122 3122
intro 7833
intro 7834
mp 2808 3122 7835
intro 7836
dne 7837
mp 2772 7832 7838
intro 7839
mp 2809 3122 3122
intro 7841
intro 7842
mp 2811 3122 7843
intro 7844
dne 7845
mp 2809 7840 7846
intro 7847
mp 2811 3122 7389
intro 7849
dne 7850
mp 2696 7848 7851
intro 7852
mp 2812 7853 3122
mp 7426 3122 7854
intro 7855
gen 7856
mp 2814 3122 7857
intro 7858
dne 7859
mp 7419 3122 7860
intro 7861
gen 7862
mp 2817 3122 7863
intro 7864
dne 7865
intro 7866
gen 7867
gen 7868
gen 7869
mp 2864 7412 7870
intro 7871
imp 2818 89
all 7873
imp 7874 89
imp 2805 7875
all 7876
imp 2894 89
all 7878
imp 7879 89
ind 2805
spec 7878 51 3122
spec 2734 1 3122
mp 2734 7882 7883
intro 7884
mp 7880 7881 7885
imp 6648 89
all 7887
imp 7888 89
* 1 17
spec 7887 7890 3122
* 127 542
s 7892
+ 7893 1
= 7894 1017
imp 7895 89
all 7896
imp 7897 89
+ 1022 7892
= 17 7899
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
imp 7898 7904
imp 7905 89
imp 7906 89
imp 6624 7907
imp 7908 89
imp 7909 89
imp 2696 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 2852 7918
imp 713 5201
all 7920
all 7921
imp 7922 1445
imp 7923 89
imp 7924 89
imp 2696 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
* 127 549
s 7934
+ 7935 1
= 7936 1309
imp 7937 89
all 7938
imp 7939 89
+ 1314 7934
= 17 7941
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
imp 7940 7946
imp 7947 89
imp 7948 89
imp 5226 7949
imp 7950 89
imp 7951 89
imp 2696 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
imp 7933 7960
all 7961
spec 2801 17 3122
spec 7962 5 7963
spec 7919 1 7964
mp 2765 7965 3122
mp 2798 7891 7966
intro 7967
mp 7889 3122 7968
intro 7969
gen 7970
mp 2804 3122 7971
intro 7972
dne 7973
intro 7974
gen 7975
mp 7877 7886 7976
gen 7977
mp 2807 7872 7978
intro 7979
s 1210
+ 7981 1
= 7982 1017
imp 7983 89
all 7984
imp 7985 89
+ 1022 1210
= 17 7987
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
imp 7986 7992
imp 7993 89
imp 7994 89
imp 6624 7995
imp 7996 89
imp 7997 89
imp 2696 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
imp 2585 5201
all 8007
all 8008
* 394 549
s 8010
+ 8011 1
= 8012 1614
imp 8013 89
all 8014
imp 8015 89
+ 1619 8010
= 17 8017
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
imp 8016 8022
imp 8023 89
imp 8024 89
imp 8009 8025
imp 8026 89
imp 8027 89
imp 2696 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
imp 1530 355
imp 2585 8037
all 8038
all 8039
imp 8040 89
imp 8024 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
all 8047
imp 558 355
imp 2574 8049
all 8050
all 8051
imp 8052 89
imp 7169 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
= 753 722
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
imp 719 8066
imp 8067 89
imp 8068 355
imp 713 8069
all 8070
all 8071
imp 8072 89
imp 709 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
all 8081
all 8082
spec 745 5 3122
spec 8083 1 8084
spec 743 313 8085
spec 8061 2215 8086
imp 2574 5253
all 8088
all 8089
* 542 720
s 8091
+ 8092 1
= 8093 2999
imp 8094 89
all 8095
imp 8096 89
+ 3004 8091
= 17 8098
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
imp 8097 8103
imp 8104 89
imp 8105 89
imp 8090 8106
imp 8107 89
imp 8108 89
imp 2696 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 3525 5926
all 8118
all 8119
* 549 753
s 8121
+ 8122 1
= 8123 5096
imp 8124 89
all 8125
imp 8126 89
+ 5101 8121
= 17 8128
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
imp 8127 8133
imp 8134 89
imp 8135 89
imp 8120 8136
imp 8137 89
imp 8138 89
imp 2696 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
= 127 2689
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
imp 2688 8152
imp 8153 89
= 394 5245
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
imp 5244 8159
imp 8160 89
imp 3453 8161
imp 2574 8162
all 8163
all 8164
= 127 8098
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
imp 8097 8170
imp 8171 89
imp 8172 89
imp 8165 8173
imp 8174 89
imp 8175 89
imp 8154 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
spec 8145 5 3122
spec 8179 1 3122
= 2293 7314
imp 8184 89
all 8185
imp 8186 89
+ 7319 51
= 142 8188
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
imp 8187 8193
imp 8194 89
imp 3359 7309
imp 3920 8196
spec 8039 0 3122
spec 8197 51 8198
mp 3916 8199 3951
mp 8195 8200 3122
mp 2696 3122 8201
* 1468 394
s 8203
= 5188 8204
imp 8205 89
all 8206
imp 8207 89
* 1 8204
+ 8209 5186
= 542 8210
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
imp 8208 8215
imp 8216 89
= 4953 971
imp 8218 89
all 8219
imp 8220 89
= 4958 1584
imp 8222 89
all 8223
imp 8224 89
* 920 542
s 8226
= 7 8227
imp 8228 89
all 8229
imp 8230 89
* 1 8227
+ 8232 5
= 549 8233
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
imp 8231 8238
imp 8239 89
= 7 922
imp 8241 89
all 8242
imp 8243 89
+ 927 5
= 394 8245
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
imp 8244 8250
imp 8251 89
imp 8240 8252
imp 8225 8253
* 1 720
imp 729 1530
imp 3525 8256
all 8257
spec 8258 6 3122
spec 8254 8255 8259
spec 4999 549 5000
mp 3161 8261 3122
mp 8221 8260 8262
* 313 542
s 8264
= 7 8265
imp 8266 89
all 8267
imp 8268 89
* 1 8265
+ 8270 5
= 549 8271
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
imp 8269 8276
imp 8277 89
= 5240 8227
imp 8279 89
all 8280
imp 8281 89
+ 8232 5238
= 549 8283
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
imp 8282 8288
imp 8289 89
imp 8278 8290
imp 1059 8291
* 1468 549
s 8293
= 5913 8294
imp 8295 89
all 8296
imp 8297 89
* 1 8294
+ 8299 5911
= 720 8300
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
imp 8298 8305
imp 8306 89
imp 729 8307
imp 5910 8308
all 8309
spec 8310 5 3122
spec 8292 1 8311
mp 3161 8312 3122
all 8258
imp 3629 763
all 8315
all 8316
imp 654 8278
imp 1588 8318
imp 8317 8319
imp 4168 729
imp 3712 8321
all 8322
all 8323
imp 1530 729
imp 3525 8325
imp 8324 8326
all 8327
imp 4266 762
imp 541 8329
all 8330
all 8331
imp 558 762
imp 770 8333
imp 8332 8334
all 8335
all 8336
* 183 983
s 8338
= 7 8339
imp 8340 89
all 8341
imp 8342 89
* 1 8339
+ 8344 5
= 1066 8345
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
imp 8343 8350
imp 8351 89
= 976 551
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 548 8357
imp 8358 89
imp 8352 8359
imp 541 8360
all 8361
all 8362
= 720 673
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
imp 671 8368
imp 8369 89
imp 8370 4168
imp 770 8371
imp 8363 8372
all 8373
all 8374
all 8375
* 183 1066
s 8377
= 7 8378
imp 8379 89
all 8380
imp 8381 89
* 1 8378
+ 8383 5
= 1346 8384
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
imp 8382 8389
imp 8390 89
imp 8391 558
imp 541 8392
all 8393
all 8394
imp 777 4266
imp 770 8396
imp 8395 8397
all 8398
all 8399
all 8400
all 8401
= 1537 755
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
imp 752 8407
imp 8408 89
imp 8409 558
imp 541 8410
all 8411
all 8412
= 1066 551
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 548 8418
imp 8419 89
imp 777 8420
imp 770 8421
imp 8413 8422
all 8423
all 8424
all 8425
all 8426
all 8427
spec 786 394 3122
spec 8428 142 8429
spec 8402 127 8430
spec 8376 17 8431
spec 8337 1298 8432
spec 8328 5 8433
spec 8320 1 8434
mp 8314 8435 3122
mp 2585 8436 3122
mp 355 8437 3122
mp 1530 8313 8438
mp 8217 8263 8439
intro 8440
= 25 720
imp 8442 89
all 8443
imp 8444 89
imp 2091 4994
imp 136 8446
spec 225 5 3122
spec 8447 549 8448
= 695 6
imp 8450 89
all 8451
imp 8452 89
imp 8453 136
spec 282 5 3122
spec 8454 549 8455
mp 2585 8456 3122
mp 8445 8449 8457
mp 3937 8458 3122
mp 3161 8441 8459
mp 5200 3122 8460
intro 8461
s 1076
+ 8463 1
* 4987 142
s 8465
= 8464 8466
imp 8467 89
all 8468
imp 8469 89
* 1 8466
+ 8471 1076
= 394 8472
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
imp 8470 8477
imp 8478 89
subst 1942 5 549 3122 6292
* 2404 142
s 8481
= 5240 8482
imp 8483 89
all 8484
imp 8485 89
* 1 8482
+ 8487 5238
= 394 8488
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
imp 8486 8493
imp 8494 89
* 971 127
s 8496
= 7 8497
imp 8498 89
all 8499
imp 8500 89
* 1 8497
+ 8502 5
= 142 8503
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
imp 8501 8508
imp 8509 89
= 5004 8497
imp 8511 89
all 8512
imp 8513 89
+ 8502 549
= 142 8515
imp 8516 89
all 8517
imp 8518 89
imp 8519 89
imp 8514 8520
imp 8521 89
* 1584 142
s 8523
= 5009 8524
imp 8525 89
all 8526
imp 8527 89
* 1 8524
+ 8529 720
= 394 8530
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
imp 8528 8535
imp 8536 89
= 7 8524
imp 8538 89
all 8539
imp 8540 89
+ 8529 5
= 394 8542
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
imp 8541 8547
imp 8548 89
= 549 1
imp 8549 8550
imp 8537 8551
* 2985 394
s 8553
= 184 8554
imp 8555 89
all 8556
imp 8557 89
* 1 8554
+ 8559 17
= 542 8560
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
imp 8558 8565
imp 8566 89
= 7 8554
imp 8568 89
all 8569
imp 8570 89
+ 8559 5
= 542 8572
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
imp 8571 8577
imp 8578 89
imp 8579 119
imp 8567 8580
all 8581
= 184 8265
imp 8583 89
all 8584
imp 8585 89
+ 8270 17
= 549 8587
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
imp 8586 8592
imp 8593 89
imp 8278 119
imp 8594 8595
all 8596
all 8597
= 720 492
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
imp 490 8603
imp 8604 89
= 720 647
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
imp 646 8610
imp 8611 89
imp 8612 119
imp 8605 8613
all 8614
all 8615
all 8616
spec 660 127 3122
spec 8617 17 8618
spec 8598 549 8619
spec 8582 542 8620
spec 8552 1 8621
* 971 394
s 8623
= 5004 8624
imp 8625 89
all 8626
imp 8627 89
* 1 8624
+ 8629 549
= 542 8630
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
imp 8628 8635
imp 8636 89
* 1584 542
s 8638
= 7 8639
imp 8640 89
all 8641
imp 8642 89
* 1 8639
+ 8644 5
= 549 8645
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
imp 8643 8650
imp 8651 89
imp 8652 8549
imp 5432 8653
spec 8258 549 3122
spec 8654 542 8655
mp 5427 8656 5467
mp 8637 8657 3122
mp 8522 8622 8658
= 184 455
imp 8660 89
all 8661
imp 8662 89
* 1 455
+ 8664 17
= 394 8665
imp 8666 89
all 8667
imp 8668 89
imp 8669 89
imp 8663 8670
imp 8671 89
subst 8672 5 549 3122 3122
mp 8510 8659 8673
subst 8495 542 1 8674 3122
subst 8479 549 5 8480 8675
mp 5200 3122 8676
intro 8677
mp 3937 8462 8678
intro 8679
dne 8680
intro 8681
intro 8682
gen 8683
gen 8684
mp 8009 3122 8685
mp 8024 8686 3122
intro 8687
mp 8027 8202 8688
intro 8689
mp 8030 8183 8690
intro 8691
mp 8181 8182 8692
intro 8693
intro 8694
mp 8040 3122 3122
intro 8696
intro 8697
mp 8042 3122 8698
intro 8699
dne 8700
mp 8040 8695 8701
intro 8702
mp 8024 3122 3122
intro 8704
intro 8705
mp 8042 3122 8706
intro 8707
dne 8708
mp 8024 8703 8709
intro 8710
mp 8043 8711 3122
mp 8147 3122 8712
intro 8713
gen 8714
mp 8045 3122 8715
intro 8716
dne 8717
mp 8117 3122 8718
intro 8719
gen 8720
mp 8048 8087 8721
intro 8722
dne 8723
intro 8724
mp 709 3122 3122
intro 8726
intro 8727
mp 2755 3122 8728
intro 8729
dne 8730
mp 709 8725 8731
intro 8732
mp 2754 3122 3122
intro 8734
intro 8735
mp 2755 3122 8736
intro 8737
dne 8738
mp 2754 8733 8739
intro 8740
mp 2756 3122 3122
intro 8742
intro 8743
mp 2758 3122 8744
intro 8745
dne 8746
mp 2756 8741 8747
intro 8748
mp 2758 3122 7389
intro 8750
dne 8751
mp 2696 8749 8752
intro 8753
mp 2759 8754 3122
mp 8036 3122 8755
intro 8756
gen 8757
mp 2761 3122 8758
intro 8759
dne 8760
mp 8006 3122 8761
intro 8762
gen 8763
mp 2764 3122 8764
intro 8765
dne 8766
intro 8767
gen 8768
gen 8769
gen 8770
mp 2802 7980 8771
intro 8772
= 51 2689
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
imp 2688 8778
imp 8779 89
= 51 348
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
imp 337 8785
imp 8786 89
s 5396
+ 8788 1
= 8789 2705
imp 8790 89
all 8791
imp 8792 89
+ 2710 5396
= 51 8794
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
imp 8793 8799
imp 8800 89
imp 8787 8801
imp 2700 8802
all 8803
all 8804
imp 8780 89
imp 8805 8806
imp 8807 89
imp 8808 89
imp 8780 8809
imp 8810 89
imp 8811 89
all 8812
imp 8813 89
spec 2732 51 3122
s 4830
= 2293 8816
imp 8817 89
all 8818
imp 8819 89
* 1 8816
+ 8821 51
= 51 8822
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
imp 8820 8827
imp 8828 89
* 183 51
s 8830
= 7 8831
imp 8832 89
all 8833
imp 8834 89
* 1 8831
+ 8836 5
= 51 8837
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
imp 8835 8842
imp 8843 89
* 5 127
s 8845
+ 8846 1
* 1468 51
s 8848
= 8847 8849
imp 8850 89
all 8851
imp 8852 89
* 1 8849
+ 8854 8845
= 51 8855
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
imp 8853 8860
imp 8861 89
imp 8844 8862
imp 2700 8863
all 8864
all 8865
imp 8829 89
imp 8866 8867
imp 8868 89
imp 8869 89
imp 8829 8870
imp 8871 89
spec 8812 51 3122
+ 2292 0
= 8874 8816
spec 8818 0 3122
= 8874 1
+ 51 51
= 1 8816
= 8816 1
= 1 8878
= 8878 1
+ 51 0
s 8883
= 8884 208
add0 51
law 8886
refl 8884
law 8888
subst 8885 8883 51 8887 8889
addS 51 0
law 8891
subst 8882 8884 2292 8890 8892
refl 8878
law 8894
subst 8881 8878 2292 8893 8895
= 8816 208
refl 8816
law 8898
subst 8897 4830 51 4845 8899
subst 8880 2292 8878 8896 8900
subst 8879 8816 8878 8901 8899
+ 8878 0
add0 8878
law 8904
+ 1 0
= 8874 8906
refl 8874
law 8908
subst 8907 2292 8878 8896 8909
subst 8877 8903 8878 8905 8910
subst 8877 8878 8816 8902 8911
mp 8875 8876 8912
intro 8913
mp 8820 3122 8914
* 0 8816
+ 8916 51
= 51 8917
spec 8824 0 3122
= 1 8917
= 8917 1
+ 0 51
spec 3 51 3122
+ 1 51
= 8917 8924
= 8916 1
* 0 8878
spec 49 8878 3122
= 8916 48
refl 8916
law 8930
subst 8929 8816 8878 8901 8931
subst 8926 8927 0 8928 8932
refl 8917
law 8934
subst 8925 8916 0 8933 8935
subst 8921 8922 51 8923 8936
subst 8920 8917 51 8937 8935
mp 8918 8919 8938
intro 8939
mp 8826 8915 8940
intro 8941
mp 8829 3122 8942
= 184 17
imp 8944 89
all 8945
imp 8946 89
spec 196 5 3122
= 2 17
imp 8949 89
all 8950
imp 8951 89
imp 112 4994
imp 900 8953
spec 7622 0 7623
spec 8954 5 8955
mp 2700 8956 3122
spec 112 5 3122
mp 8952 8957 8958
mp 8947 8948 8959
intro 8960
dne 8961
intro 8962
intro 8963
gen 8964
gen 8965
mp 8866 3122 8966
mp 8829 8967 8942
intro 8968
mp 8869 8943 8969
intro 8970
mp 8872 8873 8971
intro 8972
mp 8814 8815 8973
intro 8974
gen 8975
mp 2735 8773 8976
intro 8977
= 51 1
imp 8979 89
imp 2674 8980
spec 204 51 3122
spec 8981 1 8982
mp 2674 3122 3122
intro 8984
intro 8985
mp 2680 3122 8986
intro 8987
dne 8988
mp 2674 8983 8989
subst 2675 1 51 3122 4017
mp 8979 8990 8991
intro 8992
spec 2669 1 3122
mp 2246 8994 3122
mp 789 8993 8995
intro 8996
intro 8997
gen 8998
mp 2684 8978 8999
intro 9000
spec 2667 1 3122
spec 2666 51 9002
mp 2246 9003 3122
spec 97 1 3122
mp 97 9004 9005
intro 9006
gen 9007
mp 2670 9001 9008
intro 9009
imp 294 2090
imp 136 9011
spec 229 5 3122
spec 9012 1 9013
imp 207 136
imp 1725 9015
spec 1711 5 3122
spec 9016 1 9017
mp 1708 9018 3122
mp 207 9019 3122
mp 123 9014 9020
spec 1711 1 3122
spec 1710 5 9022
mp 298 9023 3122
mp 794 9024 3122
mp 219 9021 9025
mp 119 3122 9026
intro 9027
subst 1942 5 0 3122 6292
subst 119 0 5 9029 3122
intro 9030
= 48 17
imp 9032 89
all 9033
imp 9034 89
spec 2663 5 3122
subst 446 1 0 3122 3122
mp 9035 9036 9037
mp 788 9031 9038
subst 2675 1 5 9039 4017
mp 119 3122 9040
intro 9041
mp 207 9028 9042
intro 9043
dne 9044
mp 119 3122 9045
intro 9046
subst 2675 1 0 3122 4017
subst 2090 0 1 9048 3122
intro 9049
spec 2663 1 3122
subst 298 5 0 3122 3122
mp 2662 9051 9052
mp 206 9050 9053
mp 119 3122 9054
intro 9055
mp 794 9047 9056
intro 9057
dne 9058
intro 9059
intro 9060
gen 9061
gen 9062
mp 2668 9010 9063
intro 9064
spec 49 1 3122
* 0 5
= 1 9067
refl 48
law 9069
subst 9068 48 5 3122 9070
subst 2090 48 0 9066 9071
mp 788 3122 9072
intro 9073
gen 9074
mp 2661 3122 9075
intro 9076
dne 9077
intro 9078
gen 9079
mp 2664 9065 9080
intro 9081
= 184 2404
imp 9083 89
all 9084
imp 9085 89
imp 9086 2576
imp 2408 9087
all 9088
all 9089
all 9090
= 184 4959
imp 9092 89
all 9093
imp 9094 89
= 695 3737
imp 9096 89
all 9097
imp 9098 89
imp 9099 2592
all 9100
all 9101
all 9102
s 2598
* 9104 5
s 9105
= 695 9106
imp 9107 89
all 9108
imp 9109 89
* 1 9106
+ 9111 127
= 17 9112
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
imp 9110 9117
imp 9118 89
imp 9119 89
imp 9103 9120
imp 9121 89
imp 9122 89
imp 896 9123
imp 9124 89
imp 9125 89
all 9126
imp 9127 89
imp 9128 89
all 9129
imp 9130 89
imp 9131 2636
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
imp 2083 9137
imp 9138 89
imp 355 9139
imp 9095 9140
all 9141
all 9142
imp 9143 89
imp 9091 9144
imp 2570 9145
imp 2539 9146
all 9147
all 9148
all 9149
all 9150
all 9151
imp 2657 9152
all 9153
= 184 51
imp 9155 89
all 9156
imp 9157 89
imp 9158 2576
imp 6167 9159
all 9160
all 9161
all 9162
imp 6167 2592
all 9164
all 9165
all 9166
imp 9167 6187
imp 9168 89
imp 9169 89
imp 896 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
imp 9178 2636
imp 9179 89
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
imp 2083 9184
imp 9185 89
imp 355 9186
imp 9158 9187
all 9188
all 9189
imp 9190 89
imp 9163 9191
imp 2570 9192
imp 2539 9193
all 9194
all 9195
all 9196
all 9197
all 9198
ind 2657
imp 7339 89
all 9201
imp 777 89
all 9203
imp 9204 89
imp 7502 89
all 9206
imp 9207 89
all 9208
spec 365 17 3122
spec 9209 5 9210
spec 9205 0 9211
+ 142 2626
= 9213 2628
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
* 720 5
+ 17 9221
* 720 1
+ 0 9223
= 9222 9224
imp 9225 89
all 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
= 1611 6173
imp 9232 89
all 9233
imp 9234 89
+ 6178 394
= 17 9236
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
imp 9235 9241
imp 9242 89
imp 9243 89
imp 9167 9244
imp 9245 89
imp 9246 89
imp 896 9247
imp 9248 89
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
all 9253
imp 9254 89
imp 6167 2410
all 9256
all 9257
all 9258
imp 9259 6219
imp 9260 89
imp 9261 89
imp 896 9262
imp 9263 89
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
all 9268
imp 9269 89
imp 9259 6187
imp 9271 89
imp 9272 89
imp 896 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 119
imp 9270 9282
imp 6167 2384
all 9284
all 9285
all 9286
imp 9287 6219
imp 9288 89
imp 9289 89
imp 896 9290
imp 9291 89
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
all 9296
imp 9297 89
imp 9287 6187
imp 9299 89
imp 9300 89
imp 896 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
imp 9309 119
imp 9298 9310
all 9311
imp 5729 1091
imp 499 9313
imp 1146 9314
all 9315
all 9316
all 9317
imp 9318 1166
imp 9319 89
imp 9320 89
imp 896 9321
imp 9322 89
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
imp 9318 1190
imp 9330 89
imp 9331 89
imp 896 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
all 9338
imp 9339 89
imp 9340 119
imp 9329 9341
all 9342
all 9343
* 313 3635
s 9345
= 7 9346
imp 9347 89
all 9348
imp 9349 89
* 1 9346
+ 9351 5
= 3718 9352
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
imp 9350 9357
imp 9358 89
imp 9359 1008
imp 499 9360
imp 1146 9361
all 9362
all 9363
all 9364
imp 9365 1166
imp 9366 89
imp 9367 89
imp 896 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
imp 9365 1190
imp 9377 89
imp 9378 89
imp 896 9379
imp 9380 89
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
imp 9387 119
imp 9376 9388
all 9389
all 9390
all 9391
= 3793 985
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
imp 982 9397
imp 9398 89
imp 9399 1008
imp 499 9400
imp 1146 9401
all 9402
all 9403
all 9404
imp 9405 1166
imp 9406 89
imp 9407 89
imp 896 9408
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
all 9414
imp 9415 89
imp 9405 1190
imp 9417 89
imp 9418 89
imp 896 9419
imp 9420 89
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
imp 9427 119
imp 9416 9428
all 9429
all 9430
all 9431
all 9432
spec 1208 549 3122
spec 9433 542 9434
spec 9392 5 9435
spec 9344 51 9436
spec 9312 1 9437
spec 9283 17 9438
mp 9178 9439 3122
+ 9067 17
+ 6294 127
= 9442 1
+ 0 17
spec 3 17 3122
+ 1 127
= 9442 9446
spec 49 5 3122
refl 9441
law 9449
subst 9447 9067 0 9448 9450
subst 9443 9444 17 9445 9451
= 695 3603
imp 9453 89
all 9454
imp 9455 89
+ 3608 127
= 720 9457
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
imp 9456 9462
imp 9463 89
imp 900 2592
all 9465
all 9466
all 9467
imp 9468 1283
imp 9469 89
imp 9470 89
imp 896 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
all 9477
imp 9478 89
imp 900 2410
all 9480
all 9481
all 9482
imp 9483 1283
imp 9484 89
imp 9485 89
imp 896 9486
imp 9487 89
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
all 9492
imp 9493 89
* 51 720
s 9495
= 7 9496
imp 9497 89
all 9498
imp 9499 89
* 1 9496
+ 9501 5
= 753 9502
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
imp 9500 9507
imp 9508 89
* 0 394
+ 9510 127
s 9511
+ 9512 1
= 9513 6173
imp 9514 89
all 9515
imp 9516 89
+ 6178 9511
= 17 9518
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
imp 9517 9523
imp 9524 89
imp 9525 89
imp 9259 9526
imp 9527 89
imp 9528 89
imp 896 9529
imp 9530 89
imp 9531 89
all 9532
imp 9533 89
imp 9534 89
all 9535
imp 9536 89
imp 9509 9537
imp 9494 9538
imp 900 2384
all 9540
all 9541
all 9542
imp 9543 6261
imp 9544 89
imp 9545 89
imp 896 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
imp 9551 89
all 9552
imp 9553 89
* 51 753
s 9555
= 7 9556
imp 9557 89
all 9558
imp 9559 89
* 1 9556
+ 9561 5
= 976 9562
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
imp 9560 9567
imp 9568 89
= 1213 6173
imp 9570 89
all 9571
imp 9572 89
+ 6178 1211
= 17 9574
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
imp 9573 9579
imp 9580 89
imp 9581 89
imp 9287 9582
imp 9583 89
imp 9584 89
imp 896 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
imp 9569 9593
imp 9554 9594
all 9595
imp 975 9314
all 9597
all 9598
all 9599
= 6389 1017
imp 9601 89
all 9602
imp 9603 89
+ 1022 6387
= 17 9605
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
imp 9604 9610
imp 9611 89
imp 9612 89
imp 9600 9613
imp 9614 89
imp 9615 89
imp 896 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
imp 992 9624
imp 9329 9625
all 9626
all 9627
imp 975 9361
all 9629
all 9630
all 9631
imp 9632 1226
imp 9633 89
imp 9634 89
imp 896 9635
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
all 9641
imp 9642 89
imp 1075 9643
imp 9376 9644
all 9645
all 9646
all 9647
= 1346 1048
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
imp 1046 9653
imp 9654 89
imp 975 9401
all 9656
all 9657
all 9658
imp 9659 1226
imp 9660 89
imp 9661 89
imp 896 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
imp 9667 89
all 9668
imp 9669 89
imp 9655 9670
imp 9416 9671
all 9672
all 9673
all 9674
all 9675
spec 1244 549 3122
spec 9676 542 9677
spec 9648 5 9678
spec 9628 0 9679
spec 9596 0 9680
spec 9539 17 9681
imp 1546 1276
imp 499 9683
imp 900 9684
all 9685
all 9686
all 9687
imp 9688 1283
imp 9689 89
imp 9690 89
imp 896 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
= 1595 1253
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
imp 1251 9704
imp 9705 89
imp 9706 1276
imp 499 9707
imp 900 9708
all 9709
all 9710
all 9711
imp 9712 1283
imp 9713 89
imp 9714 89
imp 896 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
all 9723
spec 1296 549 3122
spec 9724 542 9725
spec 9699 5 9726
mp 9479 9682 9727
mp 9464 9728 3122
subst 9281 9441 17 9452 9729
mp 9255 9440 9730
subst 9231 1 17 9731 3122
mp 9220 3122 9732
intro 9733
mp 2635 3122 3122
intro 9735
intro 9736
mp 9179 3122 9737
intro 9738
dne 9739
mp 2635 9734 9740
intro 9741
mp 9178 3122 3122
intro 9743
intro 9744
mp 9179 3122 9745
intro 9746
dne 9747
mp 9178 9742 9748
intro 9749
mp 9180 9750 3122
mp 89 3122 9751
intro 9752
gen 9753
mp 9182 3122 9754
intro 9755
dne 9756
intro 9757
mp 9183 3122 3122
intro 9759
intro 9760
mp 9185 3122 9761
intro 9762
dne 9763
mp 9183 9758 9764
intro 9765
mp 2083 3122 3122
intro 9767
intro 9768
mp 9185 3122 9769
intro 9770
dne 9771
mp 2083 9766 9772
intro 9773
= 246 51
imp 9775 89
all 9776
imp 9777 89
= 7 542
imp 9779 89
all 9780
imp 9781 89
imp 6167 2459
all 9783
all 9784
all 9785
imp 9786 6187
imp 9787 89
imp 9788 89
imp 896 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
all 9795
imp 9796 89
imp 9231 89
imp 9797 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
imp 9782 9804
imp 9805 89
imp 3359 9806
imp 9778 9807
= 7 549
imp 9809 89
all 9810
imp 9811 89
imp 6167 3642
all 9813
all 9814
all 9815
imp 9816 6187
imp 9817 89
imp 9818 89
imp 896 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
* 753 5
+ 17 9828
+ 0 4851
= 9829 9830
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
imp 9827 9838
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
imp 9812 9844
imp 9845 89
imp 1530 9846
imp 9158 9847
all 9848
spec 9849 0 3122
spec 9808 1 9850
spec 250 0 3122
mp 9778 9851 9852
mp 7339 9853 3122
mp 9186 9774 9854
mp 89 3122 9855
intro 9856
gen 9857
mp 9202 9212 9858
intro 9859
dne 9860
intro 9861
mp 2564 3122 3122
intro 9863
intro 9864
mp 2566 3122 9865
intro 9866
dne 9867
mp 2564 9862 9868
intro 9869
mp 2554 3122 3122
intro 9871
intro 9872
mp 2566 3122 9873
intro 9874
dne 9875
mp 2554 9870 9876
intro 9877
mp 2567 9878 3122
mp 89 3122 9879
intro 9880
gen 9881
mp 2569 3122 9882
intro 9883
dne 9884
intro 9885
intro 9886
intro 9887
intro 9888
gen 9889
gen 9890
gen 9891
gen 9892
gen 9893
mp 9199 9200 9894
imp 1302 9314
all 9896
all 9897
all 9898
imp 9899 1323
imp 9900 89
imp 9901 89
imp 896 9902
imp 9903 89
imp 9904 89
all 9905
imp 9906 89
imp 9907 89
all 9908
imp 9909 89
imp 355 9910
imp 3712 9911
all 9912
all 9913
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
all 9918
imp 9359 1371
imp 499 9920
imp 1302 9921
all 9922
all 9923
all 9924
imp 9925 1323
imp 9926 89
imp 9927 89
imp 896 9928
imp 9929 89
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
imp 355 9936
imp 541 9937
all 9938
all 9939
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
* 313 3718
s 9947
= 7 9948
imp 9949 89
all 9950
imp 9951 89
* 1 9948
+ 9953 5
= 3793 9954
imp 9955 89
all 9956
imp 9957 89
imp 9958 89
imp 9952 9959
imp 9960 89
imp 9961 1371
imp 499 9962
imp 1302 9963
all 9964
all 9965
all 9966
imp 9967 1323
imp 9968 89
imp 9969 89
imp 896 9970
imp 9971 89
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
imp 355 9978
imp 541 9979
all 9980
all 9981
imp 9982 89
all 9983
imp 9984 89
imp 9985 89
all 9986
imp 9987 89
all 9988
v n19
= 9990 1348
imp 9991 89
all 9992
imp 9993 89
imp 9994 89
imp 1345 9995
imp 9996 89
imp 9997 1371
imp 499 9998
imp 1302 9999
all 10000
all 10001
all 10002
imp 10003 1323
imp 10004 89
imp 10005 89
imp 896 10006
imp 10007 89
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
all 10012
imp 10013 89
imp 355 10014
imp 541 10015
all 10016
all 10017
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
all 10022
imp 10023 89
all 10024
all 10025
spec 1466 542 3122
spec 10026 394 10027
spec 9989 1 10028
spec 9946 1298 10029
imp 9838 89
imp 7309 10031
imp 10032 89
imp 10033 89
all 10034
imp 10035 89
* 1468 753
s 10037
= 7 10038
imp 10039 89
all 10040
imp 10041 89
* 1 10038
+ 10043 5
= 976 10044
imp 10045 89
all 10046
imp 10047 89
imp 10048 89
imp 10042 10049
imp 10050 89
imp 355 10051
imp 4460 10052
all 10053
all 10054
imp 10055 89
all 10056
imp 10057 89
imp 10058 89
all 10059
= 7 2597
imp 10061 89
all 10062
imp 10063 89
= 7 8294
imp 10065 89
all 10066
imp 10067 89
+ 8299 5
= 720 10069
imp 10070 89
all 10071
imp 10072 89
imp 10073 89
imp 10068 10074
imp 10075 89
imp 10076 89
all 10077
imp 10078 89
imp 10064 10079
all 10080
* 1468 720
s 10082
= 7 10083
imp 10084 89
all 10085
imp 10086 89
* 1 10083
+ 10088 5
= 753 10089
imp 10090 89
all 10091
imp 10092 89
imp 10093 89
imp 10087 10094
imp 10095 89
imp 10096 89
all 10097
imp 10098 89
imp 409 10099
all 10100
* 1468 976
s 10102
= 7 10103
imp 10104 89
all 10105
imp 10106 89
* 1 10103
+ 10108 5
= 983 10109
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
imp 10107 10114
imp 10115 89
imp 355 10116
imp 541 10117
all 10118
all 10119
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
all 10124
imp 10125 89
imp 10101 10126
= 976 1476
imp 10128 89
all 10129
imp 10130 89
imp 10131 89
imp 1474 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
imp 409 10137
all 10138
= 1066 1496
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
imp 1494 10144
imp 10145 89
imp 355 10146
imp 541 10147
all 10148
all 10149
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
imp 10139 10156
all 10157
spec 1516 394 3122
spec 10158 142 10159
spec 10127 1584 10160
imp 762 89
all 10162
imp 10163 89
= 976 348
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
imp 337 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
all 10174
spec 365 542 3122
spec 10175 394 10176
spec 10164 208 10177
* 920 720
s 10179
= 7 10180
imp 10181 89
all 10182
imp 10183 89
* 1 10180
+ 10185 5
= 753 10186
imp 10187 89
all 10188
imp 10189 89
imp 10190 89
imp 10184 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
spec 10194 1 3122
mp 10076 10197 3122
intro 10198
mp 10196 3122 10199
intro 10200
gen 10201
mp 10078 10178 10202
intro 10203
dne 10204
intro 10205
gen 10206
mp 10081 10161 10207
= 7 983
imp 10209 89
all 10210
imp 10211 89
v n20
s 10213
= 695 10214
imp 10215 89
all 10216
imp 10217 89
imp 10218 2481
all 10219
all 10220
all 10221
s 3719
* 10223 5
s 10224
= 695 10225
imp 10226 89
all 10227
imp 10228 89
* 1 10225
+ 10230 127
= 17 10231
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
imp 10229 10236
imp 10237 89
imp 10238 89
imp 10222 10239
imp 10240 89
imp 10241 89
imp 896 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
all 10248
imp 10249 89
* 1346 5
+ 17 10251
* 1346 1
+ 0 10253
= 10252 10254
imp 10255 89
all 10256
imp 10257 89
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
imp 10250 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
imp 10212 10268
imp 10269 89
imp 355 10270
imp 4460 10271
all 10272
all 10273
= 184 3535
imp 10275 89
all 10276
imp 10277 89
imp 10278 2576
imp 3539 10279
all 10280
all 10281
all 10282
* 983 5
+ 17 10284
* 983 1
+ 0 10286
= 10285 10287
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
all 10292
imp 10293 89
imp 10294 89
imp 10295 89
imp 3359 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
= 2293 753
imp 10302 89
all 10303
imp 10304 89
= 59 976
imp 10306 89
all 10307
imp 10308 89
imp 2298 5451
imp 10309 10310
all 10311
imp 10312 89
imp 10305 10313
imp 10314 89
= 2293 976
imp 10316 89
all 10317
imp 10318 89
= 59 983
imp 10320 89
all 10321
imp 10322 89
imp 2298 4131
imp 10323 10324
all 10325
imp 10326 89
imp 10319 10327
imp 10328 89
* 1066 5
+ 17 10330
* 1066 1
+ 0 10332
= 10331 10333
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
all 10338
imp 10339 89
imp 10340 89
imp 10341 89
imp 2554 10342
imp 10343 89
imp 10344 89
all 10345
imp 10346 89
= 184 3636
imp 10348 89
all 10349
imp 10350 89
imp 10351 3441
imp 3640 10352
all 10353
all 10354
all 10355
= 7 1066
imp 10357 89
all 10358
imp 10359 89
v n21
s 10361
= 695 10362
imp 10363 89
all 10364
imp 10365 89
imp 10366 2592
all 10367
all 10368
all 10369
s 3794
* 10371 5
s 10372
= 695 10373
imp 10374 89
all 10375
imp 10376 89
* 1 10373
+ 10378 127
= 17 10379
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
imp 10377 10384
imp 10385 89
imp 10386 89
imp 10370 10387
imp 10388 89
imp 10389 89
imp 896 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
all 10396
imp 10397 89
* 1537 5
+ 17 10399
* 1537 1
+ 0 10401
= 10400 10402
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
imp 10398 10410
imp 10411 89
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
imp 10360 10416
imp 10417 89
imp 3453 10418
imp 10278 10419
all 10420
all 10421
imp 10422 89
imp 10356 10423
imp 10347 10424
imp 10329 10425
= 2293 983
imp 10427 89
all 10428
imp 10429 89
= 59 1066
imp 10431 89
all 10432
imp 10433 89
imp 2298 4170
imp 10434 10435
all 10436
imp 10437 89
imp 10430 10438
imp 10439 89
imp 10262 89
imp 3515 10441
imp 10442 89
imp 10443 89
all 10444
imp 10445 89
= 184 3719
imp 10447 89
all 10448
imp 10449 89
imp 10450 2576
imp 3723 10451
all 10452
all 10453
all 10454
= 7 1346
imp 10456 89
all 10457
imp 10458 89
v n22
s 10460
= 695 10461
imp 10462 89
all 10463
imp 10464 89
imp 10465 2459
all 10466
all 10467
all 10468
s 9990
s 10470
* 10471 5
s 10472
= 695 10473
imp 10474 89
all 10475
imp 10476 89
* 1 10473
+ 10478 127
= 17 10479
imp 10480 89
all 10481
imp 10482 89
imp 10483 89
imp 10477 10484
imp 10485 89
imp 10486 89
imp 10469 10487
imp 10488 89
imp 10489 89
imp 896 10490
imp 10491 89
imp 10492 89
all 10493
imp 10494 89
imp 10495 89
all 10496
imp 10497 89
* 1595 5
+ 17 10499
* 1595 1
+ 0 10501
= 10500 10502
imp 10503 89
all 10504
imp 10505 89
imp 10506 89
all 10507
imp 10508 89
imp 10509 89
imp 10498 10510
imp 10511 89
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
imp 10459 10516
imp 10517 89
imp 355 10518
imp 10351 10519
all 10520
all 10521
imp 10522 89
imp 10455 10523
imp 10446 10524
imp 10440 10525
all 10526
= 184 3794
imp 10528 89
all 10529
imp 10530 89
imp 10531 2576
imp 3798 10532
all 10533
all 10534
all 10535
v n23
s 10537
= 695 10538
imp 10539 89
all 10540
imp 10541 89
imp 10542 3642
all 10543
all 10544
all 10545
s 10214
* 10547 5
s 10548
= 695 10549
imp 10550 89
all 10551
imp 10552 89
* 1 10549
+ 10554 127
= 17 10555
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
imp 10553 10560
imp 10561 89
imp 10562 89
imp 10546 10563
imp 10564 89
imp 10565 89
imp 896 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
imp 10574 2636
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
imp 10579 89
imp 2083 10580
imp 10581 89
imp 355 10582
imp 10450 10583
all 10584
all 10585
imp 10586 89
imp 10536 10587
imp 3621 10588
imp 2539 10589
all 10590
all 10591
= 695 10470
imp 10593 89
all 10594
imp 10595 89
= 184 10470
imp 10597 89
all 10598
imp 10599 89
imp 10600 2576
imp 10596 10601
all 10602
all 10603
all 10604
v n24
s 10606
= 695 10607
imp 10608 89
all 10609
imp 10610 89
imp 10611 3732
all 10612
all 10613
all 10614
s 10362
* 10616 5
s 10617
= 695 10618
imp 10619 89
all 10620
imp 10621 89
* 1 10618
+ 10623 127
= 17 10624
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
imp 10622 10629
imp 10630 89
imp 10631 89
imp 10615 10632
imp 10633 89
imp 10634 89
imp 896 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
imp 10643 2636
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
imp 2083 10649
imp 10650 89
imp 355 10651
imp 10531 10652
all 10653
all 10654
imp 10655 89
imp 10605 10656
imp 3704 10657
imp 2539 10658
all 10659
all 10660
all 10661
= 184 10214
imp 10663 89
all 10664
imp 10665 89
imp 10666 2576
imp 10218 10667
all 10668
all 10669
all 10670
v n25
s 10672
= 695 10673
imp 10674 89
all 10675
imp 10676 89
imp 10677 2592
all 10678
all 10679
all 10680
s 10461
* 10682 5
s 10683
= 695 10684
imp 10685 89
all 10686
imp 10687 89
* 1 10684
+ 10689 127
= 17 10690
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
imp 10688 10695
imp 10696 89
imp 10697 89
imp 10681 10698
imp 10699 89
imp 10700 89
imp 896 10701
imp 10702 89
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
all 10707
imp 10708 89
imp 10709 2636
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
imp 2083 10715
imp 10716 89
imp 355 10717
imp 10600 10718
all 10719
all 10720
imp 10721 89
imp 10671 10722
imp 2570 10723
imp 2539 10724
all 10725
all 10726
all 10727
all 10728
spec 10729 127 3122
spec 10662 17 10730
spec 10592 720 10731
spec 10527 5 10732
spec 10426 1 10733
mp 10315 10734 3122
mp 10301 10735 3122
* 920 976
s 10737
= 7 10738
imp 10739 89
all 10740
imp 10741 89
* 1 10738
+ 10743 5
= 983 10744
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
imp 10742 10749
imp 10750 89
= 4953 3803
imp 10752 89
all 10753
imp 10754 89
= 4958 3803
imp 10756 89
all 10757
imp 10758 89
s 3636
= 4975 10760
imp 10761 89
all 10762
imp 10763 89
= 4958 10760
imp 10765 89
all 10766
imp 10767 89
* 1307 983
s 10769
= 7 10770
imp 10771 89
all 10772
imp 10773 89
* 1 10770
+ 10775 5
= 1066 10776
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
imp 10774 10781
imp 10782 89
* 920 983
s 10784
= 7 10785
imp 10786 89
all 10787
imp 10788 89
* 1 10785
+ 10790 5
= 1066 10791
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
imp 10789 10796
imp 10797 89
= 313 183
imp 10798 10799
imp 10783 10800
imp 10768 10801
imp 10764 10802
= 6811 10223
imp 10804 89
all 10805
imp 10806 89
= 184 10223
imp 10808 89
all 10809
imp 10810 89
* 1015 1066
s 10812
= 7 10813
imp 10814 89
all 10815
imp 10816 89
* 1 10813
+ 10818 5
= 1346 10819
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
imp 10817 10824
imp 10825 89
= 591 5
imp 8391 10827
imp 10826 10828
imp 10811 10829
imp 10807 10830
all 10831
= 695 10371
imp 10833 89
all 10834
imp 10835 89
= 184 10371
imp 10837 89
all 10838
imp 10839 89
* 183 1346
s 10841
= 7 10842
imp 10843 89
all 10844
imp 10845 89
* 1 10842
+ 10847 5
= 1537 10848
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
imp 10846 10853
imp 10854 89
imp 10855 37
imp 1546 10856
imp 10840 10857
imp 10836 10858
all 10859
all 10860
spec 10861 183 3122
spec 10832 6 10862
spec 10803 1 10863
= 4975 6
imp 10865 89
all 10866
imp 10867 89
imp 6046 10868
spec 190 183 3122
spec 10869 2586 10870
mp 3539 10871 3122
mp 10759 10864 10872
spec 4999 2586 5000
mp 10278 10874 3122
mp 10755 10873 10875
= 592 3636
imp 10877 89
all 10878
imp 10879 89
imp 4009 10783
imp 10880 10881
* 1468 1066
s 10883
= 7 10884
imp 10885 89
all 10886
imp 10887 89
* 1 10884
+ 10889 5
= 1346 10890
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
imp 10888 10895
imp 10896 89
imp 558 10897
imp 10450 10898
all 10899
spec 10900 17 3122
spec 10882 1 10901
mp 3539 10902 3122
mp 654 10903 3122
mp 10751 10876 10904
imp 1055 10798
imp 3640 10906
spec 10900 5 3122
spec 10907 1 10908
mp 10278 10909 3122
mp 777 10910 3122
mp 10116 10905 10911
mp 3978 3980 10912
intro 10913
intro 10914
intro 10915
intro 10916
gen 10917
gen 10918
gen 10919
mp 10283 10736 10920
= 695 10547
imp 10922 89
all 10923
imp 10924 89
* 313 3793
s 10926
= 7 10927
imp 10928 89
all 10929
imp 10930 89
* 1 10927
+ 10932 5
= 9990 10933
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
imp 10931 10938
imp 10939 89
imp 10940 935
imp 499 10941
imp 10925 10942
all 10943
all 10944
all 10945
s 10223
* 10947 5
s 10948
= 695 10949
imp 10950 89
all 10951
imp 10952 89
* 1 10949
+ 10954 127
= 17 10955
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
imp 10953 10960
imp 10961 89
imp 10962 89
imp 10946 10963
imp 10964 89
imp 10965 89
imp 896 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
imp 10974 10262
imp 10975 89
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
imp 10212 10980
imp 10981 89
mp 10212 3122 3122
imp 10940 1655
imp 499 10984
imp 10925 10985
all 10986
all 10987
all 10988
imp 10989 10963
imp 10990 89
imp 10991 89
imp 896 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
all 10998
imp 10999 89
imp 11000 10262
imp 11001 89
imp 11002 89
all 11003
imp 11004 89
* 313 9990
s 11006
= 7 11007
imp 11008 89
all 11009
imp 11010 89
* 1 11007
+ 11012 5
= 10213 11013
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
imp 11011 11018
imp 11019 89
* 17 1537
+ 11021 5
s 11022
+ 11023 1
= 11024 922
imp 11025 89
all 11026
imp 11027 89
+ 927 11022
= 394 11029
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
imp 11028 11034
imp 11035 89
imp 11020 11036
imp 499 11037
imp 1302 11038
all 11039
all 11040
all 11041
imp 11042 1323
imp 11043 89
imp 11044 89
imp 896 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
all 11051
imp 11052 89
imp 729 11053
imp 10351 11054
all 11055
all 11056
= 542 1
imp 11058 89
= 5004 983
imp 11060 89
all 11061
imp 11062 89
= 2293 1066
imp 11064 89
all 11065
imp 11066 89
= 59 1346
imp 11068 89
all 11069
imp 11070 89
imp 2298 4268
imp 11071 11072
all 11073
imp 11074 89
imp 11067 11075
imp 11076 89
= 5009 1066
imp 11078 89
all 11079
imp 11080 89
imp 8550 89
* 313 10213
s 11083
= 7 11084
imp 11085 89
all 11086
imp 11087 89
* 1 11084
+ 11089 5
= 10361 11090
imp 11091 89
all 11092
imp 11093 89
imp 11094 89
imp 11088 11095
imp 11096 89
* 17 1595
+ 11098 5
s 11099
+ 11100 1
= 11101 922
imp 11102 89
all 11103
imp 11104 89
+ 927 11099
= 394 11106
imp 11107 89
all 11108
imp 11109 89
imp 11110 89
imp 11105 11111
imp 11112 89
imp 11097 11113
imp 499 11114
imp 1302 11115
all 11116
all 11117
all 11118
imp 11119 1323
imp 11120 89
imp 11121 89
imp 896 11122
imp 11123 89
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
imp 762 11130
imp 10450 11131
all 11132
all 11133
= 695 10616
imp 11135 89
all 11136
imp 11137 89
imp 11138 11038
all 11139
all 11140
all 11141
s 10371
* 11143 5
s 11144
= 695 11145
imp 11146 89
all 11147
imp 11148 89
* 1 11145
+ 11150 127
= 17 11151
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
imp 11149 11156
imp 11157 89
imp 11158 89
imp 11142 11159
imp 11160 89
imp 11161 89
imp 896 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 11170 10410
imp 11171 89
imp 11172 89
all 11173
imp 11174 89
imp 11020 935
imp 499 11176
imp 11138 11177
all 11178
all 11179
all 11180
imp 11181 11159
imp 11182 89
imp 11183 89
imp 896 11184
imp 11185 89
imp 11186 89
all 11187
imp 11188 89
imp 11189 89
all 11190
imp 11191 89
imp 11192 10410
imp 11193 89
imp 11194 89
all 11195
imp 11196 89
imp 11197 10415
imp 11175 11198
imp 11134 11199
imp 11082 11200
imp 10360 11201
imp 11081 11202
imp 11077 11203
= 2293 1346
imp 11205 89
all 11206
imp 11207 89
= 59 1537
imp 11209 89
all 11210
imp 11211 89
imp 2298 4359
imp 11212 11213
all 11214
imp 11215 89
imp 11208 11216
imp 11217 89
* 313 10361
s 11219
= 7 11220
imp 11221 89
all 11222
imp 11223 89
* 1 11220
+ 11225 5
= 10460 11226
imp 11227 89
all 11228
imp 11229 89
imp 11230 89
imp 11224 11231
imp 11232 89
imp 11233 1008
imp 499 11234
imp 1302 11235
all 11236
all 11237
all 11238
imp 11239 1323
imp 11240 89
imp 11241 89
imp 896 11242
imp 11243 89
imp 11244 89
all 11245
imp 11246 89
imp 11247 89
all 11248
imp 11249 89
imp 4168 11250
imp 10531 11251
all 11252
all 11253
= 695 10682
imp 11255 89
all 11256
imp 11257 89
imp 11097 1438
imp 499 11259
imp 11258 11260
all 11261
all 11262
all 11263
s 10471
* 11265 5
s 11266
= 695 11267
imp 11268 89
all 11269
imp 11270 89
* 1 11267
+ 11272 127
= 17 11273
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
imp 11271 11278
imp 11279 89
imp 11280 89
imp 11264 11281
imp 11282 89
imp 11283 89
imp 896 11284
imp 11285 89
imp 11286 89
all 11287
imp 11288 89
imp 11289 89
all 11290
imp 11291 89
imp 11292 10510
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
imp 11097 935
imp 499 11298
imp 11258 11299
all 11300
all 11301
all 11302
imp 11303 11281
imp 11304 89
imp 11305 89
imp 896 11306
imp 11307 89
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
all 11312
imp 11313 89
imp 11314 10510
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 11319 10515
imp 11297 11320
imp 11254 11321
imp 202 11322
imp 10459 11323
imp 4188 11324
imp 11218 11325
all 11326
= 2293 1537
imp 11328 89
all 11329
imp 11330 89
= 59 1595
imp 11332 89
all 11333
imp 11334 89
imp 2298 4462
imp 11335 11336
all 11337
imp 11338 89
imp 11331 11339
imp 11340 89
= 7 1537
imp 11342 89
all 11343
imp 11344 89
* 313 10460
s 11346
= 7 11347
imp 11348 89
all 11349
imp 11350 89
* 1 11347
+ 11352 5
= 10537 11353
imp 11354 89
all 11355
imp 11356 89
imp 11357 89
imp 11351 11358
imp 11359 89
imp 11360 1008
imp 499 11361
imp 1302 11362
all 11363
all 11364
all 11365
imp 11366 1323
imp 11367 89
imp 11368 89
imp 896 11369
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
imp 11374 89
all 11375
imp 11376 89
imp 4266 11377
imp 838 11378
all 11379
all 11380
imp 11233 1438
imp 499 11382
imp 2408 11383
all 11384
all 11385
all 11386
imp 11387 2431
imp 11388 89
imp 11389 89
imp 896 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
* 3635 5
+ 17 11399
* 3635 1
+ 0 11401
= 11400 11402
imp 11403 89
all 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
imp 11398 11410
imp 11411 89
imp 11412 89
all 11413
imp 11414 89
imp 11233 935
imp 499 11416
imp 2408 11417
all 11418
all 11419
all 11420
imp 11421 2431
imp 11422 89
imp 11423 89
imp 896 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
all 11430
imp 11431 89
imp 11432 11410
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
imp 1588 3642
all 11438
all 11439
all 11440
imp 11441 2498
imp 11442 89
imp 11443 89
imp 896 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
imp 11452 11410
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
imp 11437 11457
imp 11415 11458
imp 11381 11459
imp 202 11460
imp 11345 11461
imp 4286 11462
imp 11341 11463
all 11464
all 11465
* 313 10537
s 11467
= 7 11468
imp 11469 89
all 11470
imp 11471 89
* 1 11468
+ 11473 5
= 10606 11474
imp 11475 89
all 11476
imp 11477 89
imp 11478 89
imp 11472 11479
imp 11480 89
imp 11481 1008
imp 499 11482
imp 1302 11483
all 11484
all 11485
all 11486
imp 11487 1323
imp 11488 89
imp 11489 89
imp 896 11490
imp 11491 89
imp 11492 89
all 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
imp 8352 11498
imp 838 11499
all 11500
all 11501
imp 11360 1438
imp 499 11503
imp 2408 11504
all 11505
all 11506
all 11507
imp 11508 2431
imp 11509 89
imp 11510 89
imp 896 11511
imp 11512 89
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
all 11517
imp 11518 89
imp 11519 2452
imp 11520 89
imp 11521 89
all 11522
imp 11523 89
imp 11360 935
imp 499 11525
imp 2408 11526
all 11527
all 11528
all 11529
imp 11530 2431
imp 11531 89
imp 11532 89
imp 896 11533
imp 11534 89
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
all 11539
imp 11540 89
imp 11541 2452
imp 11542 89
imp 11543 89
all 11544
imp 11545 89
imp 5729 935
imp 499 11547
imp 1588 11548
all 11549
all 11550
all 11551
imp 11552 2498
imp 11553 89
imp 11554 89
imp 896 11555
imp 11556 89
imp 11557 89
all 11558
imp 11559 89
imp 11560 89
all 11561
imp 11562 89
imp 11563 2452
imp 11564 89
imp 11565 89
all 11566
imp 11567 89
imp 11546 11568
imp 11524 11569
imp 11502 11570
imp 202 11571
imp 2042 11572
imp 2133 11573
imp 2382 11574
all 11575
all 11576
all 11577
= 1346 722
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
imp 719 11583
imp 11584 89
* 313 10606
s 11586
= 7 11587
imp 11588 89
all 11589
imp 11590 89
* 1 11587
+ 11592 5
= 10672 11593
imp 11594 89
all 11595
imp 11596 89
imp 11597 89
imp 11591 11598
imp 11599 89
imp 11600 1008
imp 499 11601
imp 1302 11602
all 11603
all 11604
all 11605
imp 11606 1323
imp 11607 89
imp 11608 89
imp 896 11609
imp 11610 89
imp 11611 89
all 11612
imp 11613 89
imp 11614 89
all 11615
imp 11616 89
imp 11585 11617
imp 838 11618
all 11619
all 11620
imp 11481 1438
imp 499 11622
imp 2408 11623
all 11624
all 11625
all 11626
imp 11627 2431
imp 11628 89
imp 11629 89
imp 896 11630
imp 11631 89
imp 11632 89
all 11633
imp 11634 89
imp 11635 89
all 11636
imp 11637 89
imp 11638 2452
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 11481 935
imp 499 11644
imp 2408 11645
all 11646
all 11647
all 11648
imp 11649 2431
imp 11650 89
imp 11651 89
imp 896 11652
imp 11653 89
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
all 11658
imp 11659 89
imp 11660 2452
imp 11661 89
imp 11662 89
all 11663
imp 11664 89
= 3718 1068
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
imp 1065 11670
imp 11671 89
imp 11672 935
imp 499 11673
imp 1588 11674
all 11675
all 11676
all 11677
imp 11678 2498
imp 11679 89
imp 11680 89
imp 896 11681
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
all 11687
imp 11688 89
imp 11689 2452
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
imp 11665 11694
imp 11643 11695
imp 11621 11696
imp 202 11697
imp 2042 11698
imp 2133 11699
imp 2382 11700
all 11701
all 11702
all 11703
all 11704
* 313 10672
s 11706
= 7 11707
imp 11708 89
all 11709
imp 11710 89
v n26
* 1 11707
+ 11713 5
= 11712 11714
imp 11715 89
all 11716
imp 11717 89
imp 11718 89
imp 11711 11719
imp 11720 89
imp 11721 1008
imp 499 11722
imp 1302 11723
all 11724
all 11725
all 11726
imp 11727 1323
imp 11728 89
imp 11729 89
imp 896 11730
imp 11731 89
imp 11732 89
all 11733
imp 11734 89
imp 11735 89
all 11736
imp 11737 89
imp 729 11738
imp 838 11739
all 11740
all 11741
imp 11600 1438
imp 499 11743
imp 2408 11744
all 11745
all 11746
all 11747
imp 11748 2431
imp 11749 89
imp 11750 89
imp 896 11751
imp 11752 89
imp 11753 89
all 11754
imp 11755 89
imp 11756 89
all 11757
imp 11758 89
imp 11759 2452
imp 11760 89
imp 11761 89
all 11762
imp 11763 89
imp 11600 935
imp 499 11765
imp 2408 11766
all 11767
all 11768
all 11769
imp 11770 2431
imp 11771 89
imp 11772 89
imp 896 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
imp 11781 2452
imp 11782 89
imp 11783 89
all 11784
imp 11785 89
imp 11786 2514
imp 11764 11787
imp 11742 11788
imp 202 11789
imp 2042 11790
imp 2133 11791
imp 2382 11792
all 11793
all 11794
all 11795
all 11796
all 11797
v n27
= 11799 1597
imp 11800 89
all 11801
imp 11802 89
imp 11803 89
imp 1594 11804
imp 11805 89
imp 11806 1008
imp 499 11807
imp 1302 11808
all 11809
all 11810
all 11811
imp 11812 1323
imp 11813 89
imp 11814 89
imp 896 11815
imp 11816 89
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
imp 729 11823
imp 838 11824
all 11825
all 11826
= 11712 1539
imp 11828 89
all 11829
imp 11830 89
imp 11831 89
imp 1536 11832
imp 11833 89
imp 11834 1438
imp 499 11835
imp 2408 11836
all 11837
all 11838
all 11839
imp 11840 2431
imp 11841 89
imp 11842 89
imp 896 11843
imp 11844 89
imp 11845 89
all 11846
imp 11847 89
imp 11848 89
all 11849
imp 11850 89
imp 11851 2452
imp 11852 89
imp 11853 89
all 11854
imp 11855 89
imp 11834 935
imp 499 11857
imp 2408 11858
all 11859
all 11860
all 11861
imp 11862 2431
imp 11863 89
imp 11864 89
imp 896 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
imp 11873 2452
imp 11874 89
imp 11875 89
all 11876
imp 11877 89
imp 11878 2514
imp 11856 11879
imp 11827 11880
imp 202 11881
imp 2042 11882
imp 2133 11883
imp 2382 11884
all 11885
all 11886
all 11887
all 11888
all 11889
all 11890
spec 2528 1066 3122
spec 11891 983 11892
spec 11798 394 11893
spec 11705 142 11894
spec 11578 976 11895
spec 11466 1346 11896
spec 11327 542 11897
spec 11204 1 11898
mp 10440 11899 3122
mp 11063 11900 3122
mp 10212 11901 3122
= 0 6
= 246 183
imp 11904 89
all 11905
imp 11906 89
spec 5078 6 5079
mp 11907 11908 5027
= 5004 10038
imp 11910 89
all 11911
imp 11912 89
+ 10043 549
= 976 11914
imp 11915 89
all 11916
imp 11917 89
imp 11918 89
imp 11913 11919
imp 11920 89
= 5004 9556
imp 11922 89
all 11923
imp 11924 89
+ 9561 549
= 976 11926
imp 11927 89
all 11928
imp 11929 89
imp 11930 89
imp 11925 11931
imp 11932 89
= 4953 3737
imp 11934 89
all 11935
imp 11936 89
= 246 3737
imp 11938 89
all 11939
imp 11940 89
= 246 3803
imp 11942 89
all 11943
imp 11944 89
* 51 976
s 11946
= 7 11947
imp 11948 89
all 11949
imp 11950 89
* 1 11947
+ 11952 5
= 983 11953
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
imp 11951 11958
imp 11959 89
= 0 183
imp 10751 11961
imp 11960 11962
imp 10759 11963
imp 11945 11964
= 246 10760
imp 11966 89
all 11967
imp 11968 89
= 184 10760
imp 11970 89
all 11971
imp 11972 89
* 51 983
s 11974
= 7 11975
imp 11976 89
all 11977
imp 11978 89
* 1 11975
+ 11980 5
= 1066 11981
imp 11982 89
all 11983
imp 11984 89
imp 11985 89
imp 11979 11986
imp 11987 89
= 0 5
imp 8352 11989
imp 11988 11990
imp 11973 11991
imp 11969 11992
all 11993
= 695 10223
imp 11995 89
all 11996
imp 11997 89
imp 8391 37
imp 1355 11999
imp 10811 12000
imp 11998 12001
all 12002
all 12003
spec 12004 0 3122
spec 11994 6 12005
spec 11965 542 12006
spec 250 3279 3122
mp 11941 12007 12008
spec 4999 3279 5000
mp 4460 12010 3122
mp 11937 12009 12011
mp 11933 12012 3122
refl 542
law 12014
subst 2936 542 1 3122 12015
imp 654 10751
imp 3539 12017
* 1468 983
s 12019
= 7 12020
imp 12021 89
all 12022
imp 12023 89
* 1 12020
+ 12025 5
= 1066 12026
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
imp 12024 12031
imp 12032 89
imp 1530 12033
imp 10351 12034
all 12035
spec 12036 5 3122
spec 12018 1 12037
mp 4460 12038 3122
mp 355 12039 3122
subst 10751 1 542 12016 12040
mp 11921 12013 12041
mp 11903 11909 12042
intro 12043
mp 11059 11902 12044
mp 11057 12045 3122
mp 11005 12046 3122
mp 10979 12047 3122
mp 10267 10983 12048
intro 12049
intro 12050
mp 10979 3122 3122
intro 12052
intro 12053
mp 10981 3122 12054
intro 12055
dne 12056
mp 10979 12051 12057
intro 12058
intro 10983
intro 12060
mp 10981 3122 12061
intro 12062
dne 12063
mp 10212 12059 12064
intro 12065
imp 11197 89
imp 10360 12067
imp 12068 89
imp 10751 12069
imp 10759 12070
imp 11319 89
imp 10459 12072
imp 12073 89
imp 8352 12074
imp 11973 12075
all 12076
spec 12077 6 3122
spec 12071 1 12078
mp 11937 12079 12011
mp 10051 12080 3122
mp 10982 12066 12081
intro 12082
mp 10051 12083 12040
intro 12084
intro 12085
gen 12086
gen 12087
mp 10274 10921 12088
mp 89 3122 12089
intro 12090
gen 12091
mp 10057 3122 12092
intro 12093
dne 12094
mp 89 3122 12095
intro 12096
gen 12097
mp 10060 10208 12098
intro 12099
dne 12100
intro 12101
imp 7309 89
all 12103
spec 363 0 7449
* 976 5
+ 17 12106
* 976 1
+ 0 12108
= 12107 12109
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
all 12114
imp 12115 89
imp 12116 89
imp 12117 89
imp 7339 12118
imp 12119 89
imp 12120 89
all 12121
imp 12122 89
spec 12121 1 3122
mp 7309 3122 3122
= 5004 6173
imp 12126 89
all 12127
imp 12128 89
+ 6178 549
= 17 12130
imp 12131 89
all 12132
imp 12133 89
imp 12134 89
imp 12129 12135
imp 12136 89
imp 12137 89
imp 9287 12138
imp 12139 89
imp 12140 89
imp 896 12141
imp 12142 89
imp 12143 89
all 12144
imp 12145 89
imp 12146 89
all 12147
imp 12148 89
imp 6167 9314
all 12150
all 12151
all 12152
imp 12153 6219
imp 12154 89
imp 12155 89
imp 896 12156
imp 12157 89
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
all 12162
imp 12163 89
imp 12153 6187
imp 12165 89
imp 12166 89
imp 896 12167
imp 12168 89
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
all 12173
imp 12174 89
imp 12175 119
imp 12164 12176
imp 6167 9921
all 12178
all 12179
all 12180
imp 12181 6219
imp 12182 89
imp 12183 89
imp 896 12184
imp 12185 89
imp 12186 89
all 12187
imp 12188 89
imp 12189 89
all 12190
imp 12191 89
imp 12181 6187
imp 12193 89
imp 12194 89
imp 896 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
all 12201
imp 12202 89
imp 12203 119
imp 12192 12204
all 12205
imp 9961 1562
imp 499 12207
imp 1146 12208
all 12209
all 12210
all 12211
imp 12212 1166
imp 12213 89
imp 12214 89
imp 896 12215
imp 12216 89
imp 12217 89
all 12218
imp 12219 89
imp 12220 89
all 12221
imp 12222 89
imp 12212 1190
imp 12224 89
imp 12225 89
imp 896 12226
imp 12227 89
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
all 12232
imp 12233 89
imp 12234 119
imp 12223 12235
all 12236
all 12237
imp 10940 1008
imp 499 12239
imp 1146 12240
all 12241
all 12242
all 12243
imp 12244 1166
imp 12245 89
imp 12246 89
imp 896 12247
imp 12248 89
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
all 12253
imp 12254 89
imp 12244 1190
imp 12256 89
imp 12257 89
imp 896 12258
imp 12259 89
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
all 12264
imp 12265 89
imp 12266 119
imp 12255 12267
all 12268
all 12269
all 12270
= 10213 985
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
imp 982 12276
imp 12277 89
imp 12278 1008
imp 499 12279
imp 1146 12280
all 12281
all 12282
all 12283
imp 12284 1166
imp 12285 89
imp 12286 89
imp 896 12287
imp 12288 89
imp 12289 89
all 12290
imp 12291 89
imp 12292 89
all 12293
imp 12294 89
imp 12284 1190
imp 12296 89
imp 12297 89
imp 896 12298
imp 12299 89
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
imp 12306 119
imp 12295 12307
all 12308
all 12309
all 12310
all 12311
spec 1208 753 3122
spec 12312 720 12313
spec 12271 127 12314
spec 12238 51 12315
spec 12206 1 12316
spec 12177 142 12317
= 246 2597
imp 12319 89
all 12320
imp 12321 89
= 246 3544
imp 12323 89
all 12324
imp 12325 89
imp 7339 12175
imp 12326 12327
imp 777 9936
imp 3787 12329
all 12330
spec 12331 0 3122
spec 12328 1 12332
spec 250 976 3122
mp 12322 12333 12334
mp 7309 12335 3122
mp 9309 12318 12336
+ 6296 142
* 0 142
+ 12339 394
= 12340 1
+ 0 142
spec 3 142 3122
+ 1 394
= 12340 12344
spec 49 127 3122
refl 12338
law 12347
subst 12345 6296 0 12346 12348
subst 12341 12342 142 12343 12349
= 1611 9556
imp 12351 89
all 12352
imp 12353 89
+ 9561 394
= 976 12355
imp 12356 89
all 12357
imp 12358 89
imp 12359 89
imp 12354 12360
imp 12361 89
imp 9543 1283
imp 12363 89
imp 12364 89
imp 896 12365
imp 12366 89
imp 12367 89
all 12368
imp 12369 89
imp 12370 89
all 12371
imp 12372 89
imp 900 9314
all 12374
all 12375
all 12376
imp 12377 1283
imp 12378 89
imp 12379 89
imp 896 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
imp 12385 89
all 12386
imp 12387 89
* 0 549
+ 12389 127
s 12390
+ 12391 1
= 12392 6173
imp 12393 89
all 12394
imp 12395 89
+ 6178 12390
= 17 12397
imp 12398 89
all 12399
imp 12400 89
imp 12401 89
imp 12396 12402
imp 12403 89
imp 12404 89
imp 12153 12405
imp 12406 89
imp 12407 89
imp 896 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
imp 12413 89
all 12414
imp 12415 89
imp 11960 12416
imp 12388 12417
imp 900 9921
all 12419
all 12420
all 12421
imp 12422 6261
imp 12423 89
imp 12424 89
imp 896 12425
imp 12426 89
imp 12427 89
all 12428
imp 12429 89
imp 12430 89
all 12431
imp 12432 89
= 6439 6173
imp 12434 89
all 12435
imp 12436 89
+ 6178 6437
= 17 12438
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
imp 12437 12443
imp 12444 89
imp 12445 89
imp 12181 12446
imp 12447 89
imp 12448 89
imp 896 12449
imp 12450 89
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
all 12455
imp 12456 89
imp 11988 12457
imp 12433 12458
all 12459
imp 975 12208
all 12461
all 12462
all 12463
= 5636 1017
imp 12465 89
all 12466
imp 12467 89
+ 1022 5634
= 17 12469
imp 12470 89
all 12471
imp 12472 89
imp 12473 89
imp 12468 12474
imp 12475 89
imp 12476 89
imp 12464 12477
imp 12478 89
imp 12479 89
imp 896 12480
imp 12481 89
imp 12482 89
all 12483
imp 12484 89
imp 12485 89
all 12486
imp 12487 89
imp 1355 12488
imp 12223 12489
all 12490
all 12491
imp 975 12240
all 12493
all 12494
all 12495
imp 12496 1226
imp 12497 89
imp 12498 89
imp 896 12499
imp 12500 89
imp 12501 89
all 12502
imp 12503 89
imp 12504 89
all 12505
imp 12506 89
imp 1546 12507
imp 12255 12508
all 12509
all 12510
all 12511
= 1595 1048
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
imp 1046 12517
imp 12518 89
imp 975 12280
all 12520
all 12521
all 12522
imp 12523 1226
imp 12524 89
imp 12525 89
imp 896 12526
imp 12527 89
imp 12528 89
all 12529
imp 12530 89
imp 12531 89
all 12532
imp 12533 89
imp 12519 12534
imp 12295 12535
all 12536
all 12537
all 12538
all 12539
spec 1244 753 3122
spec 12540 720 12541
spec 12512 127 12542
spec 12492 0 12543
spec 12460 0 12544
spec 12418 142 12545
imp 5729 1276
imp 499 12547
imp 900 12548
all 12549
all 12550
all 12551
imp 12552 1283
imp 12553 89
imp 12554 89
imp 896 12555
imp 12556 89
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
all 12561
imp 12562 89
= 3718 1253
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
imp 1251 12568
imp 12569 89
imp 12570 1276
imp 499 12571
imp 900 12572
all 12573
all 12574
all 12575
imp 12576 1283
imp 12577 89
imp 12578 89
imp 896 12579
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
imp 12584 89
all 12585
imp 12586 89
all 12587
spec 1296 753 3122
spec 12588 720 12589
spec 12563 127 12590
mp 12373 12546 12591
mp 12362 12592 3122
subst 12175 12338 142 12350 12593
mp 12149 12337 12594
subst 2675 1 142 12595 4017
subst 12117 142 1 12596 3122
mp 9838 12125 12597
intro 12598
mp 10033 12124 12599
intro 12600
mp 12123 3122 12601
intro 12602
gen 12603
mp 12104 12105 12604
intro 12605
dne 12606
mp 10036 12102 12607
mp 89 3122 12608
intro 12609
gen 12610
mp 9916 3122 12611
intro 12612
dne 12613
mp 89 3122 12614
intro 12615
gen 12616
mp 9919 10030 12617
intro 12618
dne 12619
intro 12620
mp 9136 3122 3122
intro 12622
intro 12623
mp 9138 3122 12624
intro 12625
dne 12626
mp 9136 12621 12627
intro 12628
mp 9138 3122 9769
intro 12630
dne 12631
mp 2083 12629 12632
intro 12633
= 246 4959
imp 12635 89
all 12636
imp 12637 89
= 246 2404
imp 12639 89
all 12640
imp 12641 89
= 695 3803
imp 12643 89
all 12644
imp 12645 89
imp 12646 2459
all 12647
all 12648
all 12649
s 3545
* 12651 5
s 12652
= 695 12653
imp 12654 89
all 12655
imp 12656 89
* 1 12653
+ 12658 127
= 17 12659
imp 12660 89
all 12661
imp 12662 89
imp 12663 89
imp 12657 12664
imp 12665 89
imp 12666 89
imp 12650 12667
imp 12668 89
imp 12669 89
imp 896 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
all 12676
imp 12677 89
imp 12678 9798
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
imp 9782 12684
imp 12685 89
imp 3359 12686
imp 12642 12687
= 184 3288
imp 12689 89
all 12690
imp 12691 89
= 695 10760
imp 12693 89
all 12694
imp 12695 89
imp 12696 3642
all 12697
all 12698
all 12699
s 3647
* 12701 5
s 12702
= 695 12703
imp 12704 89
all 12705
imp 12706 89
* 1 12703
+ 12708 127
= 17 12709
imp 12710 89
all 12711
imp 12712 89
imp 12713 89
imp 12707 12714
imp 12715 89
imp 12716 89
imp 12700 12717
imp 12718 89
imp 12719 89
imp 896 12720
imp 12721 89
imp 12722 89
all 12723
imp 12724 89
imp 12725 89
all 12726
imp 12727 89
imp 12728 9838
imp 12729 89
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
imp 9812 12734
imp 12735 89
imp 1530 12736
imp 12692 12737
all 12738
spec 12739 0 3122
spec 12688 1 12740
spec 250 1298 3122
mp 12638 12741 12742
mp 7339 12743 3122
mp 9139 12634 12744
mp 89 3122 12745
intro 12746
gen 12747
mp 9202 9212 12748
intro 12749
dne 12750
intro 12751
mp 2564 12752 9868
intro 12753
mp 2554 12754 9876
intro 12755
mp 2567 12756 3122
mp 89 3122 12757
intro 12758
gen 12759
mp 2569 3122 12760
intro 12761
dne 12762
intro 12763
intro 12764
intro 12765
intro 12766
gen 12767
gen 12768
gen 12769
gen 12770
gen 12771
intro 12772
gen 12773
mp 9154 9895 12774
mp 2658 9082 12775
intro 12776
imp 2989 4068
all 12778
all 12779
all 12780
imp 12781 7170
imp 12782 89
imp 12783 89
imp 896 12784
imp 12785 89
imp 12786 89
all 12787
imp 12788 89
imp 12789 89
all 12790
imp 12791 89
imp 12792 2636
imp 12793 89
imp 12794 89
all 12795
imp 12796 89
imp 6757 5949
all 12798
all 12799
all 12800
imp 12801 6778
imp 12802 89
imp 12803 89
imp 896 12804
imp 12805 89
imp 12806 89
all 12807
imp 12808 89
imp 12809 89
all 12810
imp 12811 89
imp 12812 2636
imp 12813 89
imp 12814 89
all 12815
imp 3625 6469
all 12817
all 12818
all 12819
= 695 5096
imp 12821 89
all 12822
imp 12823 89
+ 5101 127
= 17 12825
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
imp 12824 12830
imp 12831 89
imp 12832 89
imp 12820 12833
imp 12834 89
imp 12835 89
imp 896 12836
imp 12837 89
imp 12838 89
all 12839
imp 12840 89
imp 12841 89
all 12842
imp 12843 89
imp 12844 9798
imp 12845 89
imp 12846 89
all 12847
imp 12848 89
imp 12844 89
all 12850
imp 1407 1606
all 12852
all 12853
all 12854
imp 12855 1445
imp 12856 89
imp 12857 89
imp 896 12858
imp 12859 89
imp 12860 89
all 12861
imp 12862 89
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
all 12867
imp 12868 89
imp 5729 1438
imp 499 12870
imp 1407 12871
all 12872
all 12873
all 12874
imp 12875 1445
imp 12876 89
imp 12877 89
imp 896 12878
imp 12879 89
imp 12880 89
all 12881
imp 12882 89
imp 12883 89
all 12884
imp 12885 89
imp 12886 89
all 12887
imp 12888 89
all 12889
= 3718 1415
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
imp 1413 12895
imp 12896 89
imp 12897 1438
imp 499 12898
imp 1407 12899
all 12900
all 12901
all 12902
imp 12903 1445
imp 12904 89
imp 12905 89
imp 896 12906
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
all 12915
imp 12916 89
all 12917
all 12918
spec 1462 549 3122
spec 12919 542 12920
spec 12890 17 12921
spec 12869 591 12922
imp 3708 1606
all 12924
all 12925
all 12926
= 695 5290
imp 12928 89
all 12929
imp 12930 89
+ 5295 127
= 17 12932
imp 12933 89
all 12934
imp 12935 89
imp 12936 89
imp 12931 12937
imp 12938 89
imp 12939 89
imp 12927 12940
imp 12941 89
imp 12942 89
imp 896 12943
imp 12944 89
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
all 12949
imp 12950 89
imp 12951 9838
imp 12952 89
imp 12953 89
all 12954
imp 12955 89
= 1689 2363
spec 12954 1 3122
mp 12844 3122 3122
= 142 127
= 592 549
imp 12961 89
all 12962
imp 12963 89
= 1611 549
imp 12965 89
all 12966
imp 12967 89
+ 542 9221
+ 394 9223
= 12969 12970
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
all 12975
imp 12976 89
+ 549 9828
+ 17 4851
= 12978 12979
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
all 12984
imp 12985 89
= 7199 720
imp 12987 89
all 12988
imp 12989 89
= 7 720
imp 12991 89
all 12992
imp 12993 89
= 394 1
imp 12994 12995
imp 12990 12996
imp 12986 12997
+ 127 12106
+ 17 12108
= 12999 13000
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
= 7 753
imp 13008 89
all 13009
imp 13010 89
imp 13011 119
imp 2954 13012
imp 13007 13013
all 13014
spec 1847 542 3122
spec 13015 142 13016
spec 12998 127 13017
+ 542 4851
= 9829 13019
imp 13020 89
all 13021
imp 13022 89
imp 13023 89
all 13024
imp 13025 89
+ 1261 9221
+ 2210 9223
= 13027 13028
imp 13029 89
all 13030
imp 13031 89
imp 13032 89
all 13033
imp 13034 89
= 59 720
imp 13036 89
all 13037
imp 13038 89
imp 13039 2236
all 13040
= 59 753
imp 13042 89
all 13043
imp 13044 89
imp 13045 2236
all 13046
+ 916 9828
+ 1261 4851
= 13048 13049
imp 13050 89
all 13051
imp 13052 89
imp 13053 89
all 13054
imp 13055 89
= 12978 13019
imp 13057 89
all 13058
imp 13059 89
imp 13060 89
all 13061
imp 13062 89
imp 13056 13063
imp 13047 13064
imp 10309 2236
all 13066
+ 1423 12106
+ 2220 12108
= 13068 13069
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
all 13074
imp 13075 89
+ 720 12106
+ 127 12108
= 13077 13078
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
all 13083
imp 13084 89
imp 13076 13085
imp 13067 13086
all 13087
imp 10323 2236
all 13089
+ 2215 10284
+ 2220 10286
= 13091 13092
imp 13093 89
all 13094
imp 13095 89
imp 13096 89
all 13097
imp 13098 89
+ 142 10284
+ 127 10286
= 13100 13101
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
all 13106
imp 13107 89
imp 13099 13108
imp 13090 13109
all 13110
all 13111
spec 2290 542 3122
spec 13112 142 13113
spec 13088 127 13114
spec 13065 1 13115
= 1686 5
imp 13117 89
all 13118
imp 13119 89
imp 13120 89
imp 13041 13121
imp 13121 13041
imp 13123 89
imp 13122 13124
= 2293 549
imp 13126 89
all 13127
imp 13128 89
imp 2298 2936
imp 13039 13130
all 13131
imp 13132 89
imp 13129 13133
imp 13134 89
= 2293 720
imp 13136 89
all 13137
imp 13138 89
imp 2298 3935
imp 13045 13140
all 13141
imp 13142 89
imp 13139 13143
imp 13144 89
= 9223 5
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
imp 13047 13150
imp 13150 13047
imp 13152 89
imp 13151 13153
imp 13154 89
imp 13145 13155
spec 2312 542 3122
spec 13156 1 13157
mp 13135 13158 3122
mp 13123 3122 3122
intro 13160
intro 13161
mp 13125 13159 13162
intro 13163
dne 13164
imp 13149 9837
spec 1804 542 3122
spec 13166 1 13167
mp 13120 13168 3122
mp 9231 3122 13169
intro 13170
mp 13121 13165 13171
mp 13041 13116 13172
+ 7934 9828
= 13174 12979
imp 13175 89
all 13176
imp 13177 89
imp 13178 89
all 13179
imp 13180 89
= 1688 1126
spec 66 127 3122
spec 13182 1 13183
* 542 127
+ 13185 4851
= 9829 13186
imp 13187 89
all 13188
imp 13189 89
imp 13190 89
all 13191
imp 13192 89
= 1752 5268
spec 66 142 3122
spec 13194 1 13195
* 542 17
+ 127 13197
+ 13198 9221
* 394 17
+ 142 13200
+ 13201 9223
= 13199 13202
imp 13203 89
all 13204
imp 13205 89
imp 13206 89
all 13207
imp 13208 89
+ 127 9221
+ 142 9223
= 13210 13211
imp 13212 89
all 13213
imp 13214 89
imp 13215 89
all 13216
imp 13217 89
+ 142 9828
+ 394 4851
= 13219 13220
imp 13221 89
all 13222
imp 13223 89
imp 13224 89
all 13225
imp 13226 89
* 549 127
+ 142 13228
+ 13229 9828
+ 394 17
+ 13231 4851
= 13230 13232
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
all 13237
imp 13238 89
+ 13228 9828
= 13240 12979
imp 13241 89
all 13242
imp 13243 89
imp 13244 89
all 13245
imp 13246 89
imp 13239 13247
imp 13227 13248
+ 394 12106
+ 542 12108
= 13250 13251
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
all 13256
imp 13257 89
+ 2337 12106
+ 542 17
+ 13260 12108
= 13259 13261
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
all 13266
imp 13267 89
imp 13268 13007
imp 13258 13269
all 13270
+ 542 10284
+ 142 10286
= 13272 13273
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
all 13278
imp 13279 89
+ 542 127
+ 13281 10284
+ 148 10286
= 13282 13283
imp 13284 89
all 13285
imp 13286 89
imp 13287 89
all 13288
imp 13289 89
+ 127 10284
+ 17 10286
= 13291 13292
imp 13293 89
all 13294
imp 13295 89
imp 13296 89
all 13297
imp 13298 89
imp 13290 13299
imp 13280 13300
all 13301
all 13302
+ 394 10330
+ 142 10332
= 13304 13305
imp 13306 89
all 13307
imp 13308 89
imp 13309 89
all 13310
imp 13311 89
+ 2337 10330
+ 148 10332
= 13313 13314
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
all 13319
imp 13320 89
+ 127 10330
+ 17 10332
= 13322 13323
imp 13324 89
all 13325
imp 13326 89
imp 13327 89
all 13328
imp 13329 89
imp 13321 13330
imp 13312 13331
all 13332
all 13333
all 13334
spec 2361 542 3122
spec 13335 5 13336
spec 13303 17 13337
spec 13271 1688 13338
spec 13249 268 13339
+ 0 9221
= 13341 13211
imp 13342 89
all 13343
imp 13344 89
imp 13345 89
all 13346
imp 13347 89
= 13210 9224
imp 13349 89
all 13350
imp 13351 89
imp 13352 89
all 13353
imp 13354 89
= 13219 9830
imp 13356 89
all 13357
imp 13358 89
imp 13359 89
all 13360
imp 13361 89
+ 0 9828
= 13363 12979
imp 13364 89
all 13365
imp 13366 89
imp 13367 89
all 13368
imp 13369 89
= 13219 12979
imp 13371 89
all 13372
imp 13373 89
imp 13374 89
all 13375
imp 13376 89
imp 13370 13377
imp 13362 13378
= 13250 13078
imp 13380 89
all 13381
imp 13382 89
imp 13383 89
all 13384
imp 13385 89
= 13250 13000
imp 13387 89
all 13388
imp 13389 89
imp 13390 89
all 13391
imp 13392 89
imp 13007 13393
imp 13386 13394
all 13395
= 13100 13292
imp 13397 89
all 13398
imp 13399 89
imp 13400 89
all 13401
imp 13402 89
imp 13299 13403
imp 13108 13404
all 13405
all 13406
spec 2003 542 3122
spec 13407 5 13408
spec 13396 0 13409
spec 13379 17 13410
mp 13355 13411 3122
+ 142 9221
= 13413 9224
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
all 13418
imp 13419 89
+ 394 9828
= 13421 12979
imp 13422 89
all 13423
imp 13424 89
imp 13425 89
all 13426
imp 13427 89
= 9829 13220
imp 13429 89
all 13430
imp 13431 89
imp 13432 89
all 13433
imp 13434 89
imp 13428 13435
= 12107 13078
imp 13437 89
all 13438
imp 13439 89
imp 13440 89
all 13441
imp 13442 89
imp 13007 13443
all 13444
spec 1796 542 3122
spec 13445 17 13446
spec 13436 0 13447
mp 13420 13448 3122
mp 13348 13412 13449
mp 13218 13340 13450
= 13230 12979
imp 13452 89
all 13453
imp 13454 89
imp 13455 89
all 13456
imp 13457 89
= 9829 12979
imp 13459 89
all 13460
imp 13461 89
imp 13462 89
all 13463
imp 13464 89
spec 2371 542 3122
spec 13465 1689 13466
subst 13458 1689 2363 3122 13467
mp 13209 13451 13468
subst 13193 1688 1126 13196 13469
subst 13181 268 2853 13184 13470
mp 13035 13173 13471
subst 13026 142 142 5083 13472
subst 12986 127 127 5404 13473
mp 12977 13018 13474
mp 12968 13475 3122
mp 12964 13476 3122
mp 12960 3122 13477
intro 13478
dne 13479
mp 9231 12959 13480
intro 13481
mp 12846 12958 13482
intro 13483
intro 13484
imp 7073 9314
all 13486
all 13487
all 13488
= 1611 7080
imp 13490 89
all 13491
imp 13492 89
+ 7085 394
= 17 13494
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
imp 13493 13499
imp 13500 89
imp 13501 89
imp 13489 13502
imp 13503 89
imp 13504 89
imp 896 13505
imp 13506 89
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
all 13511
imp 13512 89
imp 7073 5731
all 13514
all 13515
all 13516
= 592 7080
imp 13518 89
all 13519
imp 13520 89
+ 7085 142
= 17 13522
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
imp 13521 13527
imp 13528 89
imp 13529 89
imp 13517 13530
imp 13531 89
imp 13532 89
imp 896 13533
imp 13534 89
imp 13535 89
all 13536
imp 13537 89
imp 13538 89
all 13539
imp 13540 89
= 695 3545
imp 13542 89
all 13543
imp 13544 89
imp 9359 1091
imp 499 13546
imp 13545 13547
all 13548
all 13549
all 13550
s 2404
* 13552 5
s 13553
= 1611 13554
imp 13555 89
all 13556
imp 13557 89
* 1 13554
+ 13559 394
= 17 13560
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
imp 13558 13565
imp 13566 89
imp 13567 89
imp 13551 13568
imp 13569 89
imp 13570 89
imp 896 13571
imp 13572 89
imp 13573 89
all 13574
imp 13575 89
imp 13576 89
all 13577
imp 13578 89
imp 13545 9921
all 13580
all 13581
all 13582
= 7199 13554
imp 13584 89
all 13585
imp 13586 89
+ 13559 542
= 17 13588
imp 13589 89
all 13590
imp 13591 89
imp 13592 89
imp 13587 13593
imp 13594 89
imp 13595 89
imp 13583 13596
imp 13597 89
imp 13598 89
imp 896 13599
imp 13600 89
imp 13601 89
all 13602
imp 13603 89
imp 13604 89
all 13605
imp 13606 89
= 1984 1786
imp 12951 13608
imp 13607 13609
imp 13579 13610
= 695 3647
imp 13612 89
all 13613
imp 13614 89
imp 13615 9963
all 13616
all 13617
all 13618
s 3288
* 13620 5
s 13621
= 7199 13622
imp 13623 89
all 13624
imp 13625 89
* 1 13622
+ 13627 542
= 17 13628
imp 13629 89
all 13630
imp 13631 89
imp 13632 89
imp 13626 13633
imp 13634 89
imp 13635 89
imp 13619 13636
imp 13637 89
imp 13638 89
imp 896 13639
imp 13640 89
imp 13641 89
all 13642
imp 13643 89
imp 13644 89
all 13645
imp 13646 89
imp 13615 12208
all 13648
all 13649
all 13650
= 592 13622
imp 13652 89
all 13653
imp 13654 89
+ 13627 142
= 17 13656
imp 13657 89
all 13658
imp 13659 89
imp 13660 89
imp 13655 13661
imp 13662 89
imp 13663 89
imp 13651 13664
imp 13665 89
imp 13666 89
imp 896 13667
imp 13668 89
imp 13669 89
all 13670
imp 13671 89
imp 13672 89
all 13673
imp 13674 89
imp 5729 1371
imp 499 13676
imp 3283 13677
all 13678
all 13679
all 13680
imp 13681 3304
imp 13682 89
imp 13683 89
imp 896 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
+ 127 1867
+ 5 1752
= 13693 13694
imp 13692 13695
imp 13675 13696
imp 13647 13697
all 13698
imp 10940 1562
imp 499 13700
imp 9099 13701
all 13702
all 13703
all 13704
= 1611 9106
imp 13706 89
all 13707
imp 13708 89
+ 9111 394
= 17 13710
imp 13711 89
all 13712
imp 13713 89
imp 13714 89
imp 13709 13715
imp 13716 89
imp 13717 89
imp 13705 13718
imp 13719 89
imp 13720 89
imp 896 13721
imp 13722 89
imp 13723 89
all 13724
imp 13725 89
imp 13726 89
all 13727
imp 13728 89
imp 9099 10985
all 13730
all 13731
all 13732
= 592 9106
imp 13734 89
all 13735
imp 13736 89
+ 9111 142
= 17 13738
imp 13739 89
all 13740
imp 13741 89
imp 13742 89
imp 13737 13743
imp 13744 89
imp 13745 89
imp 13733 13746
imp 13747 89
imp 13748 89
imp 896 13749
imp 13750 89
imp 13751 89
all 13752
imp 13753 89
imp 13754 89
all 13755
imp 13756 89
imp 9359 1562
imp 499 13758
imp 2590 13759
all 13760
all 13761
all 13762
imp 13763 2614
imp 13764 89
imp 13765 89
imp 896 13766
imp 13767 89
imp 13768 89
all 13769
imp 13770 89
imp 13771 89
all 13772
imp 13773 89
+ 5 1867
= 1687 13775
imp 13774 13776
imp 13757 13777
imp 13729 13778
all 13779
all 13780
imp 1302 12208
all 13782
all 13783
all 13784
imp 13785 1323
imp 13786 89
imp 13787 89
imp 896 13788
imp 13789 89
imp 13790 89
all 13791
imp 13792 89
imp 13793 89
all 13794
imp 13795 89
imp 4266 13796
imp 2585 13797
all 13798
all 13799
imp 1302 10985
all 13801
all 13802
all 13803
imp 13804 1323
imp 13805 89
imp 13806 89
imp 896 13807
imp 13808 89
imp 13809 89
all 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
imp 8352 13815
imp 770 13816
all 13817
all 13818
imp 11020 1655
imp 499 13820
imp 1588 13821
all 13822
all 13823
all 13824
imp 13825 1628
imp 13826 89
imp 13827 89
imp 896 13828
imp 13829 89
imp 13830 89
all 13831
imp 13832 89
imp 13833 89
all 13834
imp 13835 89
imp 1588 11038
all 13837
all 13838
all 13839
imp 13840 1674
imp 13841 89
imp 13842 89
imp 896 13843
imp 13844 89
imp 13845 89
all 13846
imp 13847 89
imp 13848 89
all 13849
imp 13850 89
imp 9961 1655
imp 499 13852
imp 1059 13853
all 13854
all 13855
all 13856
imp 13857 1114
imp 13858 89
imp 13859 89
imp 896 13860
imp 13861 89
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
all 13866
imp 13867 89
+ 17 9223
+ 5 1686
= 13869 13870
imp 13868 13871
imp 13851 13872
imp 13836 13873
all 13874
all 13875
all 13876
imp 13819 13877
imp 8391 11053
imp 770 13879
all 13880
all 13881
imp 11097 1091
imp 499 13883
imp 1588 13884
all 13885
all 13886
all 13887
imp 13888 1628
imp 13889 89
imp 13890 89
imp 896 13891
imp 13892 89
imp 13893 89
all 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
imp 1588 11115
all 13900
all 13901
all 13902
imp 13903 1674
imp 13904 89
imp 13905 89
imp 896 13906
imp 13907 89
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
all 13912
imp 13913 89
imp 10940 1091
imp 499 13915
imp 1059 13916
all 13917
all 13918
all 13919
imp 13920 1114
imp 13921 89
imp 13922 89
imp 896 13923
imp 13924 89
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
all 13929
imp 13930 89
= 12979 1689
imp 13931 13932
imp 13914 13933
imp 13899 13934
all 13935
all 13936
all 13937
imp 13882 13938
all 13939
= 1537 1523
imp 13941 89
all 13942
imp 13943 89
imp 13944 89
imp 1521 13945
imp 13946 89
imp 13947 11130
imp 770 13948
all 13949
all 13950
imp 11233 1091
imp 499 13952
imp 1588 13953
all 13954
all 13955
all 13956
imp 13957 1628
imp 13958 89
imp 13959 89
imp 896 13960
imp 13961 89
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
all 13966
imp 13967 89
* 17 3635
+ 13969 5
s 13970
+ 13971 1
= 13972 922
imp 13973 89
all 13974
imp 13975 89
+ 927 13970
= 394 13977
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
imp 13976 13982
imp 13983 89
imp 11233 13984
imp 499 13985
imp 1588 13986
all 13987
all 13988
all 13989
imp 13990 1674
imp 13991 89
imp 13992 89
imp 896 13993
imp 13994 89
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
all 13999
imp 14000 89
= 10213 1068
imp 14002 89
all 14003
imp 14004 89
imp 14005 89
imp 1065 14006
imp 14007 89
imp 14008 1091
imp 499 14009
imp 1059 14010
all 14011
all 14012
all 14013
imp 14014 1114
imp 14015 89
imp 14016 89
imp 896 14017
imp 14018 89
imp 14019 89
all 14020
imp 14021 89
imp 14022 89
all 14023
imp 14024 89
= 13000 1689
imp 14025 14026
imp 14001 14027
imp 13968 14028
all 14029
all 14030
all 14031
imp 13951 14032
all 14033
all 14034
imp 1302 13986
all 14036
all 14037
all 14038
imp 14039 1323
imp 14040 89
imp 14041 89
imp 896 14042
imp 14043 89
imp 14044 89
all 14045
imp 14046 89
imp 14047 89
all 14048
imp 14049 89
imp 1530 14050
imp 770 14051
all 14052
all 14053
imp 11360 1091
imp 499 14055
imp 1588 14056
all 14057
all 14058
all 14059
imp 14060 1628
imp 14061 89
imp 14062 89
imp 896 14063
imp 14064 89
imp 14065 89
all 14066
imp 14067 89
imp 14068 89
all 14069
imp 14070 89
* 17 3718
+ 14072 5
s 14073
+ 14074 1
= 14075 922
imp 14076 89
all 14077
imp 14078 89
+ 927 14073
= 394 14080
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
imp 14079 14085
imp 14086 89
imp 11360 14087
imp 499 14088
imp 1588 14089
all 14090
all 14091
all 14092
imp 14093 1674
imp 14094 89
imp 14095 89
imp 896 14096
imp 14097 89
imp 14098 89
all 14099
imp 14100 89
imp 14101 89
all 14102
imp 14103 89
= 13292 1689
imp 1125 14105
imp 14104 14106
imp 14071 14107
all 14108
all 14109
all 14110
imp 14054 14111
all 14112
all 14113
all 14114
imp 11360 1562
imp 499 14116
imp 1302 14117
all 14118
all 14119
all 14120
imp 14121 1323
imp 14122 89
imp 14123 89
imp 896 14124
imp 14125 89
imp 14126 89
all 14127
imp 14128 89
imp 14129 89
all 14130
imp 14131 89
imp 1530 14132
imp 770 14133
all 14134
all 14135
imp 11481 1091
imp 499 14137
imp 1588 14138
all 14139
all 14140
all 14141
imp 14142 1628
imp 14143 89
imp 14144 89
imp 896 14145
imp 14146 89
imp 14147 89
all 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
imp 11481 1655
imp 499 14154
imp 1588 14155
all 14156
all 14157
all 14158
imp 14159 1674
imp 14160 89
imp 14161 89
imp 896 14162
imp 14163 89
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
all 14168
imp 14169 89
imp 14170 1691
imp 14153 14171
all 14172
all 14173
all 14174
imp 14136 14175
all 14176
all 14177
all 14178
all 14179
= 10606 1539
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
imp 1536 14185
imp 14186 89
imp 14187 1562
imp 499 14188
imp 1302 14189
all 14190
all 14191
all 14192
imp 14193 1323
imp 14194 89
imp 14195 89
imp 896 14196
imp 14197 89
imp 14198 89
all 14199
imp 14200 89
imp 14201 89
all 14202
imp 14203 89
imp 1530 14204
imp 770 14205
all 14206
all 14207
= 10672 1597
imp 14209 89
all 14210
imp 14211 89
imp 14212 89
imp 1594 14213
imp 14214 89
imp 14215 1091
imp 499 14216
imp 1588 14217
all 14218
all 14219
all 14220
imp 14221 1628
imp 14222 89
imp 14223 89
imp 896 14224
imp 14225 89
imp 14226 89
all 14227
imp 14228 89
imp 14229 89
all 14230
imp 14231 89
imp 14215 1655
imp 499 14233
imp 1588 14234
all 14235
all 14236
all 14237
imp 14238 1674
imp 14239 89
imp 14240 89
imp 896 14241
imp 14242 89
imp 14243 89
all 14244
imp 14245 89
imp 14246 89
all 14247
imp 14248 89
imp 14249 1691
imp 14232 14250
all 14251
all 14252
all 14253
imp 14208 14254
all 14255
all 14256
all 14257
all 14258
all 14259
spec 1703 976 3122
spec 14260 753 14261
spec 14180 142 14262
spec 14115 720 14263
spec 14035 549 14264
spec 13940 127 14265
spec 13878 593 14266
mp 13800 14267 3122
spec 13781 5 14268
spec 13699 17 14269
spec 13611 1 14270
mp 13541 14271 3122
mp 13513 14272 3122
mp 12844 14273 3122
mp 12957 13485 14274
mp 12956 3122 14275
intro 14276
gen 14277
mp 12851 12923 14278
intro 14279
dne 14280
intro 14281
mp 12813 3122 9737
intro 14283
dne 14284
mp 2635 14282 14285
intro 14286
mp 12812 3122 3122
intro 14288
intro 14289
mp 12813 3122 14290
intro 14291
dne 14292
mp 12812 14287 14293
intro 14294
mp 12814 14295 3122
mp 12849 3122 14296
intro 14297
gen 14298
mp 12816 3122 14299
intro 14300
dne 14301
intro 14302
mp 2451 3122 3122
intro 14304
intro 14305
mp 2453 3122 14306
intro 14307
dne 14308
mp 2451 14303 14309
intro 14310
mp 2442 3122 3122
intro 14312
intro 14313
mp 2453 3122 14314
intro 14315
dne 14316
mp 2442 14311 14317
intro 14318
mp 2454 14319 3122
mp 12797 3122 14320
intro 14321
gen 14322
mp 2456 3122 14323
intro 14324
dne 14325
intro 14326
intro 14327
intro 14328
intro 14329
intro 14330
intro 14331
intro 14332
gen 14333
gen 14334
gen 14335
gen 14336
gen 14337
gen 14338
gen 14339
gen 14340
mp 2529 12777 14341
intro 14342
* 17 0
+ 5 14344
+ 5 70
= 14345 14346
imp 14347 89
all 14348
imp 14349 89
spec 2368 0 3122
* 5 0
+ 1 14352
= 14353 14353
spec 14348 0 3122
refl 14353
law 14356
mp 14354 14355 14357
intro 14358
mp 14350 14351 14359
intro 14360
gen 14361
gen 14362
mp 2372 14343 14363
intro 14364
+ 142 127
+ 14366 1864
= 14367 2339
imp 14368 89
all 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
+ 1748 2626
+ 1751 1686
= 14375 14376
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
all 14381
imp 14382 89
+ 127 1686
= 9213 14384
imp 14385 89
all 14386
imp 14387 89
imp 14388 89
all 14389
imp 14390 89
imp 14383 14391
+ 17 394
+ 14393 9221
+ 1751 9223
= 14394 14395
imp 14396 89
all 14397
imp 14398 89
imp 14399 89
all 14400
imp 14401 89
+ 394 9221
+ 127 9223
= 14403 14404
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
all 14409
imp 14410 89
imp 14402 14411
all 14412
+ 1748 9828
+ 1751 4851
= 14414 14415
imp 14416 89
all 14417
imp 14418 89
imp 14419 89
all 14420
imp 14421 89
+ 127 4851
= 13219 14423
imp 14424 89
all 14425
imp 14426 89
imp 14427 89
all 14428
imp 14429 89
imp 14422 14430
all 14431
all 14432
spec 1773 142 3122
spec 14433 5 14434
spec 14413 1 14435
spec 14392 17 14436
+ 2337 1867
= 14367 14438
imp 14439 89
all 14440
imp 14441 89
imp 14442 89
all 14443
imp 14444 89
+ 394 142
+ 14446 2626
+ 542 142
+ 14448 1686
= 14447 14449
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
all 14454
imp 14455 89
+ 14448 2626
= 14457 1687
imp 14458 89
all 14459
imp 14460 89
imp 14461 89
all 14462
imp 14463 89
= 14447 1687
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
all 14469
imp 14470 89
imp 14464 14471
imp 14456 14472
+ 542 394
+ 14474 9221
= 14475 14404
imp 14476 89
all 14477
imp 14478 89
imp 14479 89
all 14480
imp 14481 89
= 13210 13869
imp 14483 89
all 14484
imp 14485 89
imp 14486 89
all 14487
imp 14488 89
= 14475 13869
imp 14490 89
all 14491
imp 14492 89
imp 14493 89
all 14494
imp 14495 89
imp 14489 14496
imp 14482 14497
all 14498
+ 127 9828
= 14500 12979
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
all 14505
imp 14506 89
imp 14507 13377
imp 14430 14508
all 14509
all 14510
spec 2003 142 3122
spec 14511 18 14512
spec 14499 150 14513
spec 14473 25 14514
+ 142 1864
+ 394 1867
= 14516 14517
imp 14518 89
all 14519
imp 14520 89
imp 14521 89
all 14522
imp 14523 89
+ 394 2626
+ 542 1686
= 14525 14526
imp 14527 89
all 14528
imp 14529 89
imp 14530 89
all 14531
imp 14532 89
+ 13231 2626
+ 13260 1686
= 14534 14535
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
imp 14533 14542
= 12969 14404
imp 14544 89
all 14545
imp 14546 89
imp 14547 89
all 14548
imp 14549 89
+ 13260 9221
+ 1806 9223
= 14551 14552
imp 14553 89
all 14554
imp 14555 89
imp 14556 89
all 14557
imp 14558 89
imp 14550 14559
all 14560
+ 148 9828
+ 1806 4851
= 14562 14563
imp 14564 89
all 14565
imp 14566 89
imp 14567 89
all 14568
imp 14569 89
imp 14430 14570
all 14571
all 14572
spec 2326 142 3122
spec 14573 17 14574
spec 14561 127 14575
spec 14543 5 14576
+ 542 2626
= 14578 1687
imp 14579 89
all 14580
imp 14581 89
imp 14582 89
all 14583
imp 14584 89
= 2627 14526
imp 14586 89
all 14587
imp 14588 89
imp 14589 89
all 14590
imp 14591 89
imp 14585 14592
= 9222 14404
imp 14594 89
all 14595
imp 14596 89
imp 14597 89
all 14598
imp 14599 89
imp 14489 14600
all 14601
spec 1796 142 3122
spec 14602 127 14603
spec 14593 17 14604
mp 2336 14605 3122
mp 14524 14577 14606
mp 14445 14515 14607
mp 2346 14608 3122
mp 14374 14437 14609
intro 14610
intro 14611
gen 14612
gen 14613
gen 14614
gen 14615
gen 14616
mp 2362 14365 14617
intro 14618
+ 14366 1867
= 2338 14620
imp 14621 89
all 14622
imp 14623 89
imp 14624 89
all 14625
imp 14626 89
+ 14446 1686
= 14457 14628
imp 14629 89
all 14630
imp 14631 89
imp 14632 89
all 14633
imp 14634 89
+ 2337 13197
= 14636 14620
imp 14637 89
all 14638
imp 14639 89
spec 14633 5 3122
spec 14638 1 3122
= 14636 1
+ 1761 17
+ 394 13197
+ 14645 127
= 14646 1
+ 1762 17
+ 14516 127
= 14649 1
+ 5268 1751
= 1 14367
= 14367 1
+ 1751 5268
+ 127 142
+ 14655 2865
= 14656 1
+ 5268 127
+ 17 14658
+ 2865 1
+ 127 14660
+ 2865 128
= 14661 14662
+ 142 8
+ 5 143
= 14664 14665
all 14666
spec 34 17 3122
spec 14667 5268 14668
spec 14663 127 14669
+ 127 5268
+ 17 14671
+ 142 2865
+ 127 14673
= 14674 128
+ 1 142
= 143 14676
spec 15 127 3122
spec 14677 5268 14678
refl 14672
law 14680
subst 14675 14671 14658 14679 14681
+ 14655 1
+ 127 143
= 14683 14684
+ 142 5
+ 14686 1
= 14687 14664
all 14688
spec 23 17 3122
spec 14689 127 14690
spec 14685 5268 14691
subst 14657 14672 14659 14682 14692
subst 14657 14659 14651 14670 14693
+ 14655 1864
= 14695 14683
= 1867 7480
spec 66 394 3122
spec 14697 1 14698
refl 1753
law 14700
subst 14696 1752 5268 14699 14701
+ 1 1864
= 14367 14703
spec 14677 17 14678
refl 2315
law 14706
subst 14704 1806 1751 14705 14707
subst 14653 1753 14654 14702 14708
subst 14653 14654 14651 14694 14709
subst 14652 2315 14651 14710 14707
+ 14658 17
+ 2865 142
+ 14713 127
= 14714 1
+ 5268 1806
+ 2865 14366
= 14717 14660
refl 14716
law 14719
subst 14718 1806 1751 14705 14720
+ 14713 1
+ 2865 143
= 14722 14723
+ 917 1
+ 916 8
= 14725 14726
all 14727
spec 23 5268 3122
spec 14728 127 14729
spec 14724 17 14730
subst 14715 14716 14651 14721 14731
= 14649 9446
= 14516 1
= 14516 143
refl 1762
law 14736
subst 14735 1752 5268 14699 14737
subst 14734 14671 14658 14679 14738
refl 14648
law 14740
subst 14733 1762 14658 14739 14741
subst 14650 14712 14651 14732 14742
subst 14650 14651 2315 14711 14743
= 14646 9446
refl 14644
law 14746
subst 14745 1761 1762 3122 14747
subst 14647 14648 2315 14744 14748
+ 2701 1748
= 1 14646
+ 2701 142
+ 14752 17
+ 1261 394
+ 14754 127
= 14755 1
+ 2701 148
+ 1261 2337
+ 1261 1
= 14758 14759
+ 394 1
= 14761 12344
spec 15 142 3122
spec 14762 17 14763
refl 14757
law 14765
subst 14760 148 1748 14764 14766
+ 14754 1
+ 1261 14761
= 14768 14769
+ 7934 5
+ 14771 1
+ 7934 8
= 14772 14773
all 14774
spec 23 2701 3122
spec 14775 142 14776
spec 14770 17 14777
subst 14756 14757 14750 14767 14778
= 14645 1
+ 142 2701
spec 14762 2701 14763
= 14645 14761
spec 14697 5 14698
refl 1761
law 14785
subst 14783 1749 2701 14784 14786
subst 14780 14781 14752 14782 14787
subst 14745 1761 14752 14788 14747
subst 14647 14753 14750 14779 14789
subst 14751 14644 14750 14790 14747
+ 1748 2701
+ 127 394
+ 14793 1261
= 14794 1
+ 17 14752
+ 127 14759
+ 1261 128
= 14797 14798
spec 14667 2701 14668
spec 14799 142 14800
+ 17 14781
+ 394 1261
+ 127 14803
= 14804 128
refl 14802
law 14806
subst 14805 14781 14752 14782 14807
+ 14793 1
+ 127 14761
= 14809 14810
spec 14689 142 14690
spec 14811 2701 14812
subst 14795 14802 14796 14808 14813
subst 14795 14796 14750 14801 14814
+ 14793 13197
= 14816 14809
refl 1750
law 14818
subst 14817 1749 2701 14784 14819
+ 1 13197
= 14636 14821
refl 2314
law 14823
subst 14822 148 1748 14764 14824
subst 14643 1750 14792 14820 14825
subst 14643 14792 14750 14815 14826
subst 14643 14750 14644 14791 14827
subst 14643 14644 2315 14749 14828
mp 2316 14642 14829
intro 14830
mp 14640 14641 14831
intro 14832
mp 14635 3122 14833
intro 14834
gen 14835
mp 1765 3122 14836
intro 14837
dne 14838
mp 14627 3122 14839
intro 14840
gen 14841
mp 1768 3122 14842
intro 14843
dne 14844
intro 14845
gen 14846
gen 14847
gen 14848
gen 14849
mp 2327 14619 14850
intro 14851
= 51 5
spec 8981 5 8982
mp 2297 3122 3122
intro 14855
intro 14856
mp 2303 3122 14857
intro 14858
dne 14859
mp 2297 14854 14860
subst 1942 5 51 3122 6292
mp 14853 14861 14862
intro 14863
= 70 17
imp 14865 89
all 14866
imp 14867 89
spec 2237 5 3122
spec 92 5 3122
mp 14868 14869 14870
mp 1708 14871 3122
mp 7281 14864 14872
intro 14873
intro 14874
mp 2306 3122 14875
mp 2536 3122 3122
intro 14877
intro 14878
mp 2538 3122 14879
intro 14880
dne 14881
spec 2535 1 14882
mp 446 14883 3122
mp 2298 14884 3122
subst 446 1 17 14885 3122
mp 272 3122 14886
intro 14887
dne 14888
intro 14889
intro 14890
gen 14891
intro 14892
mp 2307 14876 14893
intro 14894
intro 14895
gen 14896
gen 14897
mp 2313 14852 14898
intro 14899
= 1752 69
imp 14901 89
all 14902
imp 14903 89
= 1752 5
imp 14905 89
all 14906
imp 14907 89
imp 14904 14908
all 14909
+ 7892 2626
+ 1863 1686
= 14911 14912
imp 14913 89
all 14914
imp 14915 89
imp 14916 89
all 14917
imp 14918 89
= 1686 163
imp 14920 89
all 14921
imp 14922 89
imp 14923 1708
all 14924
+ 542 69
+ 394 70
= 14926 14927
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
all 14932
imp 14933 89
imp 14925 14934
imp 14919 14935
all 14936
+ 7934 9221
+ 1866 9223
= 14938 14939
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
all 14944
imp 14945 89
= 9223 163
imp 14947 89
all 14948
imp 14949 89
imp 14950 1708
all 14951
+ 549 69
= 14953 1883
imp 14954 89
all 14955
imp 14956 89
imp 14957 89
all 14958
imp 14959 89
imp 14952 14960
imp 14946 14961
all 14962
all 14963
+ 1863 9828
+ 1866 4851
= 14965 14966
imp 14967 89
all 14968
imp 14969 89
imp 14970 89
all 14971
imp 14972 89
= 4851 163
imp 14974 89
all 14975
imp 14976 89
imp 14977 1708
all 14978
imp 14979 1890
imp 14973 14980
all 14981
all 14982
all 14983
spec 1896 127 3122
spec 14984 17 14985
spec 14964 5 14986
spec 14937 1 14987
spec 1892 127 14988
mp 2285 14989 3122
* 5 17
= 1752 14991
imp 14992 89
all 14993
imp 14994 89
imp 14995 14908
imp 14908 14995
imp 14997 89
imp 14996 14998
imp 2200 2259
all 15000
imp 527 789
imp 298 15002
all 15003
imp 2224 298
imp 298 2224
imp 15006 89
imp 15005 15007
imp 15008 89
imp 15004 15009
spec 2273 1 3122
spec 2272 5 15011
spec 15010 142 15012
mp 15001 15013 3122
mp 14996 3122 3122
intro 15015
intro 15016
mp 14999 15014 15017
intro 15018
dne 15019
= 1867 5
imp 15021 89
all 15022
imp 15023 89
= 70 7890
spec 66 5 3122
spec 15025 1 15026
subst 15024 59 64 15027 3122
mp 14995 15020 15028
intro 15029
gen 15030
mp 14910 14990 15031
intro 15032
intro 15033
gen 15034
gen 15035
gen 15036
gen 15037
mp 2291 14900 15038
intro 15039
* 17 51
spec 53 17 3122
= 59 163
imp 15043 89
all 15044
imp 15045 89
imp 446 2246
imp 298 15047
all 15048
imp 15049 89
imp 2242 15050
imp 15051 89
imp 15052 89
imp 97 15053
imp 15054 89
= 55 127
imp 15056 89
all 15057
imp 15058 89
imp 527 2246
imp 446 15060
all 15061
imp 15062 89
imp 15059 15063
imp 15064 89
imp 15065 89
imp 2242 15066
imp 15067 89
= 59 161
imp 15069 89
all 15070
imp 15071 89
= 59 2074
imp 15073 89
all 15074
imp 15075 89
* 142 51
= 59 15077
imp 15078 89
all 15079
imp 15080 89
imp 15076 15081
imp 15072 15082
imp 15068 15083
= 55 142
imp 15085 89
all 15086
imp 15087 89
imp 398 2246
imp 527 15089
all 15090
imp 15091 89
imp 15088 15092
imp 15093 89
imp 15094 89
imp 15059 15095
imp 15096 89
= 59 15041
imp 15098 89
all 15099
imp 15100 89
imp 2219 15101
imp 2224 15102
imp 15097 15103
all 15104
imp 2200 527
imp 398 15106
all 15107
imp 15108 89
imp 2192 15109
imp 15110 89
imp 15111 89
imp 2196 15112
imp 15113 89
imp 2214 2224
imp 2219 15115
imp 15114 15116
all 15117
all 15118
spec 2231 1 3122
spec 2230 5 15120
spec 15119 51 15121
spec 15105 17 15122
spec 15084 1 15123
spec 2257 1 3122
spec 2256 5 15125
mp 2261 15126 3122
mp 15055 15124 15127
= 7890 70
spec 15044 17 3122
= 1 163
= 268 2853
spec 66 17 3122
spec 15132 1 15133
refl 70
law 15135
subst 15131 70 7890 15134 15136
mp 15129 15130 15137
intro 15138
mp 15046 15128 15139
mp 2265 15140 3122
subst 1708 15041 17 15042 15141
intro 15142
mp 2266 3122 15143
= 70 142
imp 15145 89
all 15146
imp 15147 89
= 70 1775
imp 15149 89
all 15150
imp 15151 89
imp 15148 15152
spec 279 1 3122
spec 278 17 15154
spec 15153 5 15155
mp 446 15156 3122
intro 15157
mp 2267 15144 15158
intro 15159
intro 15160
gen 15161
gen 15162
gen 15163
mp 2274 15040 15164
intro 15165
spec 97 5 3122
mp 2242 3122 15167
mp 97 3122 9005
spec 2234 1 3122
spec 2233 51 15170
imp 527 2259
spec 15172 1 3122
mp 446 15173 3122
mp 298 15174 3122
mp 789 15171 15175
intro 15176
intro 15177
gen 15178
mp 2249 15169 15179
intro 15180
mp 2252 15168 15181
intro 15182
intro 15183
gen 15184
gen 15185
mp 2258 15166 15186
intro 15187
subst 1725 5 1 3122 14870
intro 15189
gen 15190
gen 15191
mp 2235 15188 15192
intro 15193
= 59 7892
imp 15195 89
all 15196
imp 15197 89
= 59 1863
imp 15199 89
all 15200
imp 15201 89
= 59 6386
imp 15203 89
all 15204
imp 15205 89
= 59 1210
imp 15207 89
all 15208
imp 15209 89
imp 15210 298
imp 15206 15211
all 15212
imp 15213 89
imp 15202 15214
imp 15215 89
imp 15216 89
imp 15198 15217
imp 15218 89
imp 15219 89
all 15220
= 59 5552
imp 15222 89
all 15223
imp 15224 89
imp 15225 1961
all 15226
imp 15227 89
imp 298 15228
imp 15229 89
imp 15230 89
imp 15206 15231
imp 15232 89
imp 15233 89
all 15234
imp 15235 89
spec 2167 5396 3122
spec 15236 8845 15237
= 70 1866
imp 15239 89
all 15240
imp 15241 89
= 268 1863
imp 15243 89
all 15244
imp 15245 89
= 268 7892
imp 15247 89
all 15248
imp 15249 89
mp 15216 3122 3122
intro 15251
intro 15252
mp 15218 3122 15253
intro 15254
dne 15255
mp 15213 3122 3122
intro 15257
intro 15258
mp 15215 15256 15259
intro 15260
dne 15261
spec 15212 17 15262
= 2210 2210
spec 15248 394 3122
refl 2210
law 15266
mp 15264 15265 15267
intro 15268
mp 15250 15263 15269
= 2215 2215
spec 15244 142 3122
refl 2215
law 15273
mp 15271 15272 15274
intro 15275
mp 15246 15270 15276
* 142 394
= 268 15278
imp 15279 89
all 15280
imp 15281 89
= 70 15278
imp 15283 89
all 15284
imp 15285 89
imp 1725 1852
imp 2008 15287
= 1752 17
imp 15289 89
all 15290
imp 15291 89
imp 1708 14908
imp 15292 15293
all 15294
spec 2172 17 3122
spec 15295 5 15296
spec 15288 1866 15297
= 268 1210
imp 15299 89
all 15300
imp 15301 89
= 268 6386
imp 15303 89
all 15304
imp 15305 89
= 59 8010
imp 15307 89
all 15308
imp 15309 89
imp 15310 446
imp 15225 15311
= 70 1210
imp 15313 89
all 15314
imp 15315 89
all 15312
imp 15317 89
imp 15316 15318
= 70 6386
imp 15320 89
all 15321
imp 15322 89
imp 15319 89
imp 15324 89
imp 15323 15325
mp 15324 3122 3122
intro 15327
intro 15328
mp 15326 3122 15329
intro 15330
dne 15331
mp 15317 3122 3122
intro 15333
intro 15334
mp 15319 15332 15335
intro 15336
dne 15337
spec 15312 17 15338
mp 15306 15339 3122
mp 15302 15340 3122
mp 272 15298 15341
* 394 542
= 59 15343
imp 15344 89
all 15345
imp 15346 89
* 13200 1
= 15348 1749
imp 15349 89
all 15350
imp 15351 89
imp 1708 15352
* 13197 1
= 15354 1864
imp 15355 89
all 15356
imp 15357 89
imp 1708 15358
all 15359
spec 2181 127 3122
spec 15360 1 15361
spec 15353 142 15362
= 59 549
imp 15364 89
all 15365
imp 15366 89
imp 15367 2200
imp 13039 15368
= 1752 542
imp 15370 89
all 15371
imp 15372 89
all 15369
imp 15374 89
imp 15373 15375
= 1752 549
imp 15377 89
all 15378
imp 15379 89
imp 15376 89
imp 15381 89
imp 15380 15382
mp 15381 3122 3122
intro 15384
intro 15385
mp 15383 3122 15386
intro 15387
dne 15388
mp 15374 3122 3122
intro 15390
intro 15391
mp 15376 15389 15392
intro 15393
dne 15394
spec 15369 1 15395
* 1775 1
= 15397 6386
imp 15398 89
all 15399
imp 15400 89
imp 2127 89
imp 15352 1708
imp 5073 15403
= 394 0
imp 15405 89
imp 15358 1708
imp 15406 15407
all 15408
spec 2187 127 3122
spec 15409 1 15410
spec 15404 542 15411
mp 15402 15412 3122
= 1 1775
refl 268
law 15415
subst 15414 268 5 3122 15416
mp 15323 3122 3122
intro 15418
intro 15419
mp 15326 3122 15420
intro 15421
dne 15422
subst 15225 5 268 15417 15423
mp 15401 15413 15424
mp 15367 15396 15425
= 15397 1210
imp 15427 89
all 15428
imp 15429 89
spec 15404 394 15411
mp 15402 15431 3122
mp 15316 3122 3122
intro 15433
intro 15434
mp 15319 15332 15435
intro 15436
dne 15437
subst 15310 5 268 15417 15438
mp 15430 15432 15439
mp 2200 15426 15440
mp 398 15363 15441
subst 15347 268 5 3122 15442
mp 15286 15342 15443
mp 15282 3122 15444
intro 15445
gen 15446
mp 1724 15277 15447
intro 15448
dne 15449
mp 15242 3122 15450
intro 15451
gen 15452
mp 15221 15238 15453
intro 15454
dne 15455
mp 2224 3122 15456
intro 15457
= 1 2220
= 2853 0
subst 15460 0 5 9029 6301
refl 14991
law 15462
subst 15459 14991 0 15461 15463
spec 102 1 3122
subst 1708 0 14991 15464 15465
mp 2224 3122 15466
intro 15467
mp 794 15458 15468
intro 15469
dne 15470
intro 15471
intro 15472
intro 15473
gen 15474
gen 15475
gen 15476
gen 15477
gen 15478
mp 2232 15194 15479
intro 15480
spec 270 1 3122
= 142 208
imp 15483 89
all 15484
spec 213 127 3122
mp 15402 15486 3122
= 163 17
* 163 208
= 15489 235
* 161 208
* 127 208
= 15491 15492
= 161 127
imp 15493 15494
* 394 127
* 15496 208
= 15497 236
= 15496 5
imp 15498 15499
all 15500
spec 244 163 3122
spec 15501 17 15502
spec 15495 1 15503
* 161 1
= 15505 268
* 161 394
= 15507 1
* 2074 5
* 394 142
* 15510 17
= 15511 1
spec 13194 17 13195
subst 15512 161 2215 15513 3122
* 5 1866
= 1 15511
* 1866 5
* 15278 17
= 15518 1
* 127 5396
* 142 2210
= 15521 1
* 8845 142
* 2215 1
* 17 1688
= 15524 15525
* 163 1
* 127 59
= 15527 15528
all 15529
spec 86 5 3122
spec 15530 127 15531
spec 15526 142 15532
* 163 142
= 15507 5268
spec 13182 5 13183
refl 15534
law 15537
subst 15535 163 8845 15536 15538
= 1 15507
* 142 70
= 15505 15541
* 1749 1
* 394 59
= 15543 15544
all 15545
spec 86 127 3122
spec 15546 5 15547
spec 15542 142 15548
subst 15540 15534 15520 15549 15538
subst 15522 15534 15523 15539 15550
subst 15522 15523 15515 15533 15551
* 127 1775
* 142 13200
= 15554 1688
spec 13194 5 13195
refl 15553
law 15557
subst 15555 1775 5396 15556 15558
* 15278 1
* 142 1752
= 15560 15561
spec 15546 142 15547
spec 15562 5 15563
subst 15519 15553 15520 15559 15564
subst 15519 15520 15515 15552 15565
= 15511 7890
spec 13194 127 13195
refl 15509
law 15569
subst 15567 2074 1866 15568 15570
subst 15512 15517 15515 15566 15571
subst 15516 15509 15515 15572 15570
subst 15508 15523 15515 15533 15539
subst 15508 15515 15509 15573 15574
subst 15508 15509 2215 15514 15575
subst 15506 142 208 3122 15576
mp 15490 15504 15577
mp 15488 3122 15578
intro 15579
gen 15580
mp 15485 15487 15581
intro 15582
dne 15583
mp 1705 15482 15584
intro 15585
mp 272 3122 15586
intro 15587
gen 15588
mp 2177 3122 15589
intro 15590
dne 15591
intro 15592
intro 15593
gen 15594
gen 15595
gen 15596
mp 2188 15481 15597
intro 15598
* 2074 1
= 15600 161
imp 15601 89
all 15602
imp 15603 89
spec 15602 1 3122
= 15509 1
* 127 70
* 142 163
= 15608 1688
refl 15607
law 15610
subst 15609 70 5 3122 15611
* 1 2220
= 1 15608
= 15608 1
* 127 7890
* 142 8845
= 15617 1
* 1 378
* 5 2074
= 15620 59
spec 13182 17 13183
refl 15619
law 15623
subst 15621 378 2220 15622 15624
* 2853 17
* 5396 1
* 5 1688
= 15627 15628
spec 86 1 3122
spec 85 127 15630
spec 15629 17 15631
* 268 17
* 1775 127
= 15634 2853
refl 15633
law 15636
subst 15635 268 2853 13184 15637
= 1 15634
* 142 59
= 15397 15640
spec 15546 1 15547
spec 15641 17 15642
subst 15639 15633 15616 15643 15637
subst 15618 15633 15626 15638 15644
subst 15618 15626 15619 15632 15645
subst 15618 15619 15613 15625 15646
subst 15609 70 7890 15134 15611
subst 15615 15616 15613 15647 15648
subst 15614 15607 15613 15649 15611
* 2220 1
= 15517 1
* 17 2853
= 15520 1
* 7890 127
* 8845 1
* 5 268
= 15656 15657
spec 85 17 15630
spec 15658 127 15659
* 70 127
= 15534 1126
refl 15661
law 15663
subst 15662 70 7890 15134 15664
= 1 15534
all 15641
spec 86 17 3122
spec 15667 1 15668
spec 15529 127 15669
subst 15666 15661 15653 15670 15664
subst 15654 15661 15655 15665 15671
subst 15654 15655 15613 15660 15672
* 17 268
= 15553 268
refl 15674
law 15676
subst 15675 268 2853 13184 15677
* 1866 1
* 127 1688
= 15679 15680
spec 15667 127 15668
spec 15681 1 15682
subst 15652 15674 15653 15678 15683
subst 15652 15653 15613 15673 15684
= 15509 64
refl 2174
law 15687
subst 15686 378 2220 15622 15688
subst 15606 15651 15613 15685 15689
subst 15606 15613 15607 15650 15690
subst 15606 15607 163 15612 15691
mp 2175 15605 15692
intro 15693
mp 15604 3122 15694
intro 15695
gen 15696
mp 1707 3122 15697
intro 15698
dne 15699
intro 15700
gen 15701
gen 15702
gen 15703
mp 2182 15599 15704
intro 15705
= 1688 17
imp 15707 89
all 15708
imp 15709 89
= 1752 127
imp 15711 89
all 15712
imp 15713 89
= 15640 17
spec 15712 59 3122
* 394 69
= 15717 1
* 13200 5
= 15719 1
= 15719 64
refl 15397
law 15722
subst 15721 1775 127 3122 15723
subst 15720 268 17 3122 15724
= 1 15719
* 394 70
= 15348 15727
* 1864 1
* 542 59
= 15729 15730
all 15731
spec 86 142 3122
spec 15732 5 15733
spec 15728 1 15734
subst 15726 15397 15640 15735 15723
subst 15718 15397 17 15725 15736
mp 15715 15716 15737
intro 15738
mp 15714 3122 15739
intro 15740
gen 15741
mp 271 3122 15742
intro 15743
dne 15744
mp 15710 3122 15745
intro 15746
gen 15747
mp 271 3122 15748
intro 15749
dne 15750
intro 15751
intro 15752
gen 15753
gen 15754
gen 15755
mp 2173 15706 15756
intro 15757
= 25 17
imp 15759 89
all 15760
imp 15761 89
= 128 127
imp 15763 89
all 15764
imp 15765 89
imp 398 1961
all 15767
imp 15768 89
imp 298 15769
imp 15770 89
imp 15771 89
imp 527 15772
imp 15773 89
imp 15774 89
all 15775
imp 15776 89
imp 15766 15777
= 25 142
imp 15779 89
all 15780
imp 15781 89
imp 15782 2162
all 15783
spec 2165 5 3122
spec 15784 5 15785
spec 15778 1 15786
spec 107 5 3122
mp 15762 15787 15788
gen 15789
gen 15790
mp 2168 15758 15791
intro 15792
= 25 313
imp 15794 89
all 15795
imp 15796 89
imp 15797 2162
all 15798
all 15799
imp 2165 15800
all 15801
= 25 0
imp 15803 89
all 15804
imp 15805 89
imp 15806 2162
all 15807
all 15808
ind 2165
imp 446 1898
all 15811
imp 15812 89
imp 92 15813
imp 15814 89
imp 15815 89
imp 298 15816
imp 15817 89
spec 2160 1 3122
imp 446 446
imp 298 15820
all 15821
imp 15822 89
imp 14868 15823
imp 15824 89
imp 15825 89
imp 1708 15826
imp 15827 89
spec 1716 5 3122
mp 15806 15829 3122
subst 1942 5 0 15830 6292
spec 1906 1 3122
subst 15828 0 5 15831 15832
mp 15818 15819 15833
intro 15834
intro 15835
gen 15836
gen 15837
mp 15809 15810 15838
imp 1922 2675
= 1925 17
imp 15841 89
all 15842
imp 15843 89
imp 15844 89
imp 453 15845
imp 15846 89
imp 523 15847
imp 15848 89
imp 15840 15849
imp 15850 89
imp 15851 89
all 15852
spec 1959 1 3122
spec 1958 5 15854
imp 2153 89
all 15856
imp 15857 89
imp 2031 89
all 15859
= 25 394
imp 15861 89
all 15862
imp 15863 89
imp 15864 2162
= 25 542
imp 15866 89
all 15867
imp 15868 89
imp 15869 2162
all 15870
spec 15871 1 3122
spec 15865 17 15872
spec 282 1 3122
spec 281 127 15874
= 128 591
imp 15876 89
all 15877
imp 15878 89
imp 665 201
imp 2133 15880
= 695 17
imp 15882 89
all 15883
imp 15884 89
imp 123 4994
imp 15885 15886
all 15887
spec 140 208 3122
spec 15888 17 15889
spec 15881 313 15890
mp 15848 3122 3122
intro 15892
intro 15893
mp 15850 3122 15894
intro 15895
dne 15896
= 0 17
imp 15898 89
= 2 127
imp 15900 89
all 15901
imp 15902 89
imp 5077 259
imp 112 15904
spec 225 0 3122
spec 15905 17 15906
spec 112 17 3122
mp 15903 15907 15908
subst 206 0 17 3122 3961
mp 1922 3122 15910
intro 15911
mp 15899 15909 15912
mp 523 15897 15913
mp 453 3122 3122
intro 15915
intro 15916
mp 15846 15914 15917
intro 15918
dne 15919
mp 453 15891 15920
mp 15879 15921 3122
mp 3262 15875 15922
mp 393 15873 15923
imp 2200 2015
all 15925
imp 15926 89
imp 527 15927
imp 15928 89
imp 15929 89
imp 398 15930
imp 15931 89
imp 15932 89
all 15933
imp 15934 89
spec 15933 1 3122
= 17 127
imp 5072 15937
+ 1752 127
= 15939 142
imp 15940 89
all 15941
imp 15942 89
imp 15943 89
imp 2073 15944
imp 15945 89
imp 2930 15946
imp 15947 89
imp 15938 15948
imp 15949 89
imp 2200 298
imp 527 15951
all 15952
imp 15953 89
imp 398 15954
imp 15955 89
imp 15956 89
imp 446 15957
imp 15958 89
imp 15959 15932
imp 15950 15960
imp 15405 839
= 246 542
imp 15963 89
all 15964
imp 15965 89
+ 1867 17
= 15967 394
imp 15968 89
all 15969
imp 15970 89
imp 15971 89
imp 713 15972
imp 15973 89
imp 15966 15974
imp 15975 89
imp 15962 15976
imp 15977 89
imp 15367 298
imp 446 15979
all 15980
imp 15981 89
imp 2200 15982
imp 15983 89
imp 15984 89
imp 298 15985
imp 15986 89
imp 15367 15951
all 15988
imp 15989 89
imp 398 15990
imp 15991 89
imp 15992 89
imp 2200 15993
imp 15994 89
imp 15987 15995
imp 15978 15996
all 15997
= 542 0
imp 15999 2128
= 246 549
imp 16001 89
all 16002
imp 16003 89
+ 1686 17
= 16005 127
imp 16006 89
all 16007
imp 16008 89
imp 16009 89
imp 2822 16010
imp 16011 89
imp 16004 16012
imp 16013 89
imp 16000 16014
imp 16015 89
imp 13039 298
imp 446 16017
all 16018
imp 16019 89
imp 15367 16020
imp 16021 89
imp 16022 89
imp 298 16023
imp 16024 89
imp 13039 1970
all 16026
imp 16027 89
imp 446 16028
imp 16029 89
imp 16030 89
imp 15367 16031
imp 16032 89
imp 16025 16033
imp 16016 16034
all 16035
all 16036
spec 2158 127 3122
spec 16037 17 16038
spec 15998 5 16039
spec 15961 1 16040
mp 2145 16041 3122
mp 2031 16042 3122
mp 2153 15936 16043
intro 16044
mp 15935 3122 16045
intro 16046
gen 16047
mp 15860 15924 16048
intro 16049
dne 16050
mp 15858 3122 16051
intro 16052
gen 16053
mp 15853 15855 16054
intro 16055
dne 16056
mp 2162 3122 16057
intro 16058
subst 15828 0 5 9029 15832
mp 15818 15819 16060
intro 16061
mp 2162 3122 16062
intro 16063
mp 794 16059 16064
intro 16065
dne 16066
intro 16067
gen 16068
gen 16069
intro 16070
gen 16071
mp 15802 15839 16072
mp 2166 15793 16073
intro 16074
imp 398 15951
all 16076
imp 16077 89
imp 398 16078
imp 16079 89
imp 16080 89
imp 527 16081
imp 16082 89
imp 16083 15932
imp 2200 1961
all 16085
imp 16086 89
imp 298 16087
imp 16088 89
imp 16089 89
imp 398 16090
imp 16091 89
imp 446 15951
all 16093
imp 16094 89
imp 398 16095
imp 16096 89
imp 16097 89
imp 298 16098
imp 16099 89
imp 16092 16100
all 16101
spec 1981 17 3122
spec 16102 127 16103
spec 16084 1 16104
+ 142 1752
= 1983 16106
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
all 16111
imp 16112 89
imp 15959 16083
imp 14524 16114
= 14525 14384
imp 16116 89
all 16117
imp 16118 89
imp 16119 89
all 16120
imp 16121 89
imp 398 15979
all 16123
imp 16124 89
imp 2200 16125
imp 16126 89
imp 16127 89
imp 527 16128
imp 16129 89
imp 16130 15987
imp 16122 16131
all 16132
= 13413 14404
imp 16134 89
all 16135
imp 16136 89
imp 16137 89
all 16138
imp 16139 89
imp 527 16017
all 16141
imp 16142 89
imp 15367 16143
imp 16144 89
imp 16145 89
imp 446 16146
imp 16147 89
imp 16148 16025
imp 16140 16149
all 16150
all 16151
spec 2036 127 3122
spec 16152 5 16153
spec 16133 17 16154
spec 16115 1 16155
imp 5072 1923
+ 1752 5
= 16158 142
imp 16159 89
all 16160
imp 16161 89
imp 16162 89
imp 2083 16163
imp 16164 89
imp 2930 16165
imp 16166 89
imp 16157 16167
imp 16168 89
= 2443 14517
imp 16170 89
all 16171
imp 16172 89
imp 16173 89
all 16174
imp 16175 89
imp 16169 16176
imp 788 792
= 1944 394
imp 16179 89
all 16180
imp 16181 89
imp 16182 89
imp 409 16183
imp 16184 89
imp 255 16185
imp 16186 89
imp 16178 16187
imp 16188 89
+ 542 268
= 1736 16190
imp 16191 89
all 16192
imp 16193 89
imp 16194 89
all 16195
imp 16196 89
imp 16189 16197
all 16198
spec 2125 17 3122
spec 16199 127 16200
spec 16177 5 16201
mp 2145 16202 3122
mp 16113 16156 16203
mp 2031 16204 3122
mp 2023 16105 16205
intro 16206
intro 16207
gen 16208
gen 16209
gen 16210
gen 16211
mp 2159 16075 16212
intro 16213
imp 1922 206
+ 163 1
= 16216 142
imp 16217 89
imp 2042 16218
imp 16219 89
imp 16220 89
all 16221
imp 16222 89
imp 523 16223
imp 16224 89
imp 16215 16225
imp 16226 89
imp 16227 89
all 16228
= 1908 394
imp 16230 89
imp 453 16231
imp 16232 89
imp 16233 89
all 16234
imp 16235 89
imp 255 16236
imp 16237 89
imp 2060 16238
imp 16239 89
imp 16240 89
all 16241
imp 16242 89
spec 2068 17 3122
spec 16243 5 16244
+ 394 1688
= 1776 16246
imp 16247 89
all 16248
imp 16249 89
imp 16250 89
all 16251
imp 16252 89
spec 16251 1 3122
+ 127 14344
= 14346 16255
spec 2117 0 3122
= 1736 1
+ 163 17
= 16259 1
* 127 0
+ 142 16261
= 1 16262
= 16262 1
+ 127 0
add0 127
law 16266
= 16262 143
mul0 17
law 16269
refl 16255
law 16271
subst 16268 14344 0 16270 16272
subst 16264 16265 127 16267 16273
subst 16263 16255 127 16274 16272
imp 1922 791
+ 268 17
= 16277 142
imp 16278 89
all 16279
imp 16280 89
imp 16281 89
imp 770 16282
imp 16283 89
imp 523 16284
imp 16285 89
imp 16276 16286
imp 16287 89
imp 2127 788
= 162 394
imp 16290 89
imp 2083 16291
imp 16292 89
imp 16293 89
all 16294
imp 16295 89
imp 389 16296
imp 16297 89
imp 16289 16298
imp 16299 89
imp 2127 792
+ 1688 5
= 16302 394
imp 16303 89
all 16304
imp 16305 89
imp 16306 89
imp 2042 16307
imp 16308 89
imp 389 16309
imp 16310 89
imp 16301 16311
imp 16312 89
imp 16313 16217
imp 16300 16314
imp 5072 788
+ 13200 1
= 16317 542
imp 16318 89
imp 9782 16319
imp 16320 89
imp 16321 89
all 16322
imp 16323 89
imp 2930 16324
imp 16325 89
imp 16316 16326
imp 16327 89
imp 5072 840
= 16158 542
imp 16330 89
all 16331
imp 16332 89
imp 16333 89
imp 2083 16334
imp 16335 89
imp 2930 16336
imp 16337 89
imp 16329 16338
imp 16339 89
imp 16340 2085
imp 16328 16341
all 16342
= 2043 549
imp 16344 89
imp 2042 16345
imp 16346 89
imp 16347 89
all 16348
imp 16349 89
imp 523 16350
imp 16351 89
imp 2038 16352
imp 16353 89
imp 1922 810
= 1925 549
imp 16356 89
all 16357
imp 16358 89
imp 16359 89
imp 453 16360
imp 16361 89
imp 523 16362
imp 16363 89
imp 16355 16364
imp 16365 89
= 1908 542
imp 16366 16367
imp 16354 16368
all 16369
all 16370
spec 2113 127 3122
spec 16371 17 16372
spec 16343 1 16373
spec 16315 5 16374
mp 16227 16375 3122
mp 16288 16376 3122
subst 16260 127 16255 16275 16377
+ 7890 5
= 1 16259
= 16259 42
refl 1944
law 16382
subst 16381 70 7890 15134 16383
subst 16380 1944 16379 16384 16383
+ 5 7890
= 25 42
spec 15 5 3122
spec 16387 7890 16388
= 1736 25
refl 14346
law 16391
subst 16390 70 7890 15134 16392
subst 16258 16386 16379 16389 16393
subst 16258 16379 1944 16385 16394
subst 16258 1944 16255 16378 16395
mp 16256 16257 16396
intro 16397
mp 2119 16254 16398
intro 16399
mp 16253 3122 16400
intro 16401
gen 16402
mp 16229 16245 16403
intro 16404
dne 16405
intro 16406
gen 16407
gen 16408
gen 16409
mp 2126 16214 16410
intro 16411
imp 2127 1922
+ 2074 1
= 16414 394
imp 16415 89
imp 2083 16416
imp 16417 89
imp 16418 89
all 16419
imp 16420 89
imp 389 16421
imp 16422 89
imp 16413 16423
imp 16424 89
imp 16313 2047
imp 16425 16426
imp 389 16427
imp 16340 2088
imp 16328 16429
imp 2930 16430
all 16431
imp 16367 89
imp 453 16433
imp 16434 89
imp 16366 16435
imp 16354 16436
imp 523 16437
all 16438
all 16439
spec 2107 127 3122
spec 16440 17 16441
spec 16432 5 16442
spec 16428 1 16443
mp 523 16444 15913
mp 2054 16445 3122
mp 1936 16446 3122
mp 1909 3122 3122
intro 16448
intro 16449
mp 1911 16447 16450
intro 16451
dne 16452
mp 1909 3122 16453
intro 16454
= 475 1
mp 1924 3122 3122
intro 16457
intro 16458
mp 1935 3122 16459
intro 16460
dne 16461
mp 1922 16462 3122
= 475 13
= 378 1
= 378 7890
refl 69
law 16467
subst 16466 17 0 3122 16468
subst 16465 9067 0 9448 16469
refl 1908
law 16471
subst 16464 69 0 16470 16472
subst 16456 2 1 6299 16473
subst 16456 1 127 16463 16474
mp 1909 3122 16475
intro 16476
mp 2183 16455 16477
intro 16478
dne 16479
intro 16480
intro 16481
gen 16482
gen 16483
gen 16484
gen 16485
mp 2114 16412 16486
intro 16487
mp 2051 3122 3122
intro 16489
intro 16490
mp 2053 3122 16491
intro 16492
dne 16493
mp 523 16494 3122
= 475 142
imp 16496 89
imp 2133 16497
imp 16498 89
= 2134 394
imp 16500 89
all 16501
imp 16502 89
imp 16503 89
imp 2133 16504
imp 16505 89
imp 2073 16501
imp 16507 89
+ 15510 1
= 16509 542
imp 16510 89
imp 9782 16511
imp 16512 89
imp 2128 89
imp 7310 16514
+ 2074 5
= 16516 394
imp 16517 89
imp 541 16518
imp 16519 89
+ 15510 17
= 16521 542
imp 16522 89
imp 5828 16523
imp 16524 89
+ 1749 1
= 16526 542
imp 16527 89
imp 9782 16528
imp 16529 89
= 142 5
imp 16531 2091
imp 16532 89
imp 16530 16533
imp 16525 16534
* 542 394
+ 16536 127
= 16537 549
imp 16538 89
imp 12964 16539
imp 16540 89
+ 1864 1
= 16542 549
imp 16543 89
imp 9812 16544
imp 16545 89
= 394 5
imp 7310 89
imp 16547 16548
imp 16549 89
imp 16546 16550
imp 16541 16551
all 16552
* 549 542
+ 16554 17
= 16555 720
imp 16556 89
imp 1146 16557
imp 16558 89
+ 2626 1
= 16560 720
imp 16561 89
imp 12994 16562
imp 16563 89
= 542 5
imp 16565 2091
imp 16566 89
imp 16564 16567
imp 16559 16568
all 16569
all 16570
* 720 127
+ 16572 17
= 16573 753
imp 16574 89
imp 1059 16575
imp 16576 89
+ 9221 1
= 16578 753
imp 16579 89
imp 13011 16580
imp 16581 89
imp 16582 2093
imp 16577 16583
all 16584
all 16585
all 16586
= 2075 976
imp 16588 89
imp 2073 16589
imp 16590 89
= 2084 976
imp 16592 89
imp 2083 16593
imp 16594 89
imp 16595 2093
imp 16591 16596
all 16597
all 16598
all 16599
all 16600
spec 2100 394 3122
spec 16601 142 16602
spec 16587 127 16603
spec 16571 5 16604
spec 16553 1 16605
spec 16535 17 16606
mp 16520 16607 3122
mp 16508 16608 3122
mp 2128 3122 3122
intro 16610
intro 16611
mp 16515 16609 16612
intro 16613
dne 16614
subst 16513 5 17 16615 3122
intro 16616
mp 2073 3122 3122
mp 16500 16618 3122
intro 16619
mp 16508 16617 16620
mp 2079 3122 16621
intro 16622
gen 16623
mp 16502 3122 16624
intro 16625
dne 16626
intro 16627
mp 16503 3122 3122
intro 16629
intro 16630
mp 16505 3122 16631
intro 16632
dne 16633
mp 16503 16628 16634
intro 16635
mp 2133 3122 3122
intro 16637
intro 16638
mp 16505 3122 16639
intro 16640
dne 16641
mp 2133 16636 16642
intro 16643
imp 2127 839
imp 389 16506
imp 16646 89
imp 16645 16647
mp 16646 3122 3122
intro 16649
intro 16650
mp 16648 3122 16651
intro 16652
dne 16653
mp 389 16654 3122
mp 16506 16644 16655
intro 16656
mp 2044 3122 3122
intro 16658
intro 16659
mp 2046 3122 16660
intro 16661
dne 16662
mp 2044 16657 16663
intro 16664
mp 2042 3122 3122
intro 16666
intro 16667
mp 2046 3122 16668
intro 16669
dne 16670
mp 2042 16665 16671
intro 16672
mp 2047 16673 3122
mp 16499 3122 16674
intro 16675
gen 16676
mp 2049 16495 16677
intro 16678
dne 16679
intro 16680
intro 16681
intro 16682
gen 16683
gen 16684
gen 16685
gen 16686
mp 2108 16488 16687
intro 16688
spec 367 142 3122
= 246 313
imp 16691 89
all 16692
imp 16693 89
imp 6046 259
imp 6935 16695
imp 123 259
imp 255 16697
all 16698
spec 140 51 3122
spec 16699 183 16700
spec 16696 142 16701
imp 112 250
spec 190 0 3122
spec 16703 17 16704
mp 15903 16705 15908
mp 16694 16702 16706
intro 16618
intro 16708
mp 2078 3122 16709
intro 16710
dne 16711
mp 2073 16707 16712
mp 2930 16690 16713
= 142 17
imp 2089 89
imp 16715 16716
imp 16717 89
= 592 6
imp 16719 89
all 16720
imp 16721 89
* 208 142
+ 16723 127
= 16724 542
imp 16725 89
imp 16722 16726
imp 16727 89
* 208 17
+ 16729 5
= 16730 542
imp 16731 89
imp 188 16732
imp 16733 89
= 128 394
imp 16735 89
all 16736
imp 16737 89
= 14761 127
imp 16739 89
all 16740
imp 16741 89
+ 542 1
= 16743 5
imp 16744 89
all 16745
imp 16746 89
= 8 542
imp 16748 89
all 16749
imp 16750 89
imp 16751 12995
imp 16747 16752
spec 229 142 3122
spec 16753 17 16754
= 695 183
imp 16756 89
all 16757
imp 16758 89
* 6 127
+ 16760 17
= 16761 549
+ 58 142
= 16763 549
imp 16764 393
imp 16762 16765
imp 16759 16766
= 592 313
imp 16768 89
all 16769
imp 16770 89
* 183 5
+ 16772 127
= 16773 720
* 183 1
+ 16775 394
= 16776 720
imp 16777 219
imp 16774 16778
imp 16771 16779
all 16780
= 1611 591
imp 16782 89
all 16783
imp 16784 89
+ 5833 142
= 16786 753
= 617 753
imp 16788 219
imp 16787 16789
imp 16785 16790
all 16791
all 16792
= 599 976
= 602 976
imp 16795 219
imp 16794 16796
imp 597 16797
all 16798
all 16799
all 16800
= 599 983
= 602 983
imp 16803 219
imp 16802 16804
imp 597 16805
all 16806
all 16807
all 16808
all 16809
spec 611 542 3122
spec 16810 1 16811
spec 16801 5 16812
spec 16793 127 16813
spec 16781 17 16814
spec 16767 142 16815
mp 188 16816 3122
mp 16731 16817 3122
mp 16725 16818 3122
mp 16742 16755 16819
= 1611 183
imp 16821 89
all 16822
imp 16823 89
* 6 394
+ 16825 142
= 16826 549
+ 58 17
= 16828 549
imp 16829 16751
imp 16827 16830
imp 16824 16831
= 7199 313
imp 16833 89
all 16834
imp 16835 89
+ 16772 394
= 16837 720
+ 16775 127
= 16839 720
imp 16840 219
imp 16838 16841
imp 16836 16842
all 16843
= 5004 591
imp 16845 89
all 16846
imp 16847 89
+ 5833 542
= 16849 753
imp 16850 16789
imp 16848 16851
all 16852
all 16853
spec 16801 127 16812
spec 16854 5 16855
spec 16844 142 16856
spec 16832 17 16857
mp 16722 16858 3122
mp 16725 16859 3122
mp 16731 16860 3122
mp 16738 16820 16861
mp 16715 3122 16862
+ 16723 5
= 16724 16864
= 14676 42
imp 16866 16715
= 12344 13
imp 16868 16547
all 16869
spec 46 127 3122
spec 16870 5 16871
spec 16867 16723 16872
= 16826 1
= 16761 16828
subst 840 142 17 16862 5083
refl 16730
law 16877
subst 16875 17 142 16876 16878
= 1 16761
subst 16880 16730 542 3122 16878
subst 8550 16730 16864 16879 16881
subst 16874 542 16864 16882 3122
mp 16865 16873 16883
mp 2089 16863 16884
intro 16885
intro 16886
mp 16731 3122 3122
intro 16888
intro 16889
mp 16733 3122 16890
intro 16891
dne 16892
mp 16731 16887 16893
intro 16894
mp 188 3122 3122
intro 16896
intro 16897
mp 16733 3122 16898
intro 16899
dne 16900
mp 188 16895 16901
intro 16902
+ 2853 17
= 16904 549
imp 16905 89
imp 4994 16906
imp 16907 89
subst 16908 394 208 3122 3122
mp 16734 16903 16909
intro 16910
mp 16725 3122 3122
intro 16912
intro 16913
mp 16727 3122 16914
intro 16915
dne 16916
mp 16725 16911 16917
intro 16918
mp 16722 3122 3122
intro 16920
intro 16921
mp 16727 3122 16922
intro 16923
dne 16924
mp 16722 16919 16925
intro 16926
+ 5268 142
= 16928 549
imp 16929 89
imp 7196 16930
imp 16931 89
subst 16932 394 208 3122 3122
mp 16728 16927 16933
mp 16718 3122 16934
intro 16935
gen 16936
mp 5071 16714 16937
intro 16938
dne 16939
intro 16940
intro 16941
gen 16942
gen 16943
gen 16944
gen 16945
gen 16946
gen 16947
mp 2101 16689 16948
intro 16949
= 1908 142
imp 16951 89
imp 453 16952
imp 16953 89
imp 16954 89
all 16955
imp 16956 89
imp 16957 89
all 16958
imp 16959 89
imp 259 16960
spec 1920 5 3122
spec 16961 1 16962
spec 15905 1 15906
spec 112 1 3122
mp 112 16964 16965
subst 206 0 1 3122 3961
mp 206 3122 16967
intro 16968
mp 5077 16966 16969
mp 259 16963 16970
imp 16229 89
imp 2127 206
imp 2088 89
all 16974
imp 16975 89
imp 389 16976
imp 16977 89
imp 16973 16978
imp 16979 89
imp 16980 89
all 16981
imp 16982 89
spec 16981 5 3122
imp 2047 16425
imp 2088 16328
all 16986
imp 16435 16354
all 16988
all 16989
spec 2058 127 3122
spec 16990 17 16991
spec 16987 5 16992
spec 16985 1 16993
mp 1912 16994 3122
mp 2054 16984 16995
intro 16996
mp 16983 3122 16997
intro 16998
gen 16999
mp 1914 3122 17000
intro 17001
dne 17002
mp 16972 3122 17003
intro 17004
gen 17005
mp 1917 16971 17006
intro 17007
dne 17008
mp 2067 3122 17009
intro 17010
imp 206 3900
+ 14352 1
= 17013 17
imp 17014 89
imp 409 17015
imp 17016 89
imp 17017 89
all 17018
imp 17019 89
imp 259 17020
imp 17021 89
imp 17012 17022
imp 17023 89
spec 2065 0 3122
intro 3961
mp 17012 3122 17026
spec 5078 1 5079
mp 259 17028 3122
mp 5076 17029 9048
intro 17030
dne 17031
intro 17032
mp 17021 17027 17033
intro 17034
mp 17024 17025 17035
intro 17036
mp 2067 3122 17037
intro 17038
mp 207 17011 17039
intro 17040
dne 17041
gen 17042
gen 17043
mp 2069 16950 17044
intro 17045
spec 5078 17 5079
imp 201 259
imp 11907 17048
spec 16699 208 16700
spec 17049 17 17050
spec 16703 1 16704
mp 112 17052 16965
mp 250 17051 17053
mp 1911 3122 15917
intro 17055
dne 17056
mp 453 17054 17057
mp 523 17047 17058
subst 1923 17 0 3122 6791
mp 15898 17059 17060
intro 17061
dne 17062
intro 17063
mp 2038 3122 17064
spec 2048 1 3122
mp 1912 17066 3122
intro 17067
intro 17068
mp 2051 17065 17069
intro 17070
intro 17071
gen 17072
gen 17073
gen 17074
gen 17075
mp 2059 17046 17076
intro 17077
+ 127 69
+ 0 70
= 17079 17080
imp 17081 89
all 17082
imp 17083 89
imp 17084 89
all 17085
imp 17086 89
spec 1746 1 3122
spec 1745 5 17088
+ 142 69
= 17090 17080
imp 17091 89
all 17092
imp 17093 89
imp 17094 89
all 17095
imp 17096 89
= 17079 1883
imp 17098 89
all 17099
imp 17100 89
imp 17101 89
all 17102
imp 17103 89
+ 142 163
+ 394 268
= 17105 17106
imp 17107 89
all 17108
imp 17109 89
imp 17110 89
all 17111
imp 17112 89
+ 394 163
= 17114 2363
imp 17115 89
all 17116
imp 17117 89
imp 17118 89
all 17119
imp 17120 89
= 17105 2363
imp 17122 89
all 17123
imp 17124 89
imp 17125 89
all 17126
imp 17127 89
imp 17121 17128
imp 17113 17129
+ 394 1775
= 17131 1786
imp 17132 89
all 17133
imp 17134 89
imp 17135 89
all 17136
imp 17137 89
= 17131 1777
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
all 17143
imp 17144 89
imp 1784 17145
imp 17138 17146
all 17147
spec 2003 1 3122
spec 2002 5 17149
spec 17148 17 17150
spec 17130 0 17151
+ 127 70
= 17090 17153
imp 17154 89
all 17155
imp 17156 89
imp 17157 89
all 17158
imp 17159 89
= 1736 17106
imp 17161 89
all 17162
imp 17163 89
imp 17164 89
all 17165
imp 17166 89
imp 17121 17167
spec 1796 1 3122
spec 1795 17 17169
spec 17168 5 17170
= 70 394
imp 17172 89
all 17173
imp 17174 89
= 2328 2348
imp 17176 89
all 17177
imp 17178 89
imp 17179 89
all 17180
imp 17181 89
imp 17182 17121
imp 17175 17183
= 268 542
imp 17185 89
all 17186
imp 17187 89
+ 127 2626
= 17189 1687
imp 17190 89
all 17191
imp 17192 89
imp 17193 89
all 17194
imp 17195 89
imp 17196 1784
imp 17188 17197
all 17198
spec 2013 1 3122
spec 2012 127 17200
spec 17199 17 17201
spec 17184 5 17202
mp 2020 3122 3122
intro 17204
intro 17205
mp 2022 3122 17206
intro 17207
dne 17208
mp 527 3122 3122
intro 17210
intro 17211
mp 2019 17209 17212
intro 17213
dne 17214
mp 527 17203 17215
mp 1769 17216 3122
mp 17160 17171 17217
mp 17104 17152 17218
spec 1804 1 3122
spec 1803 17 17220
mp 446 3122 3122
intro 17222
intro 17223
mp 2022 3122 17224
intro 17225
dne 17226
mp 446 17221 17227
mp 17097 17219 17228
mp 17087 17089 17229
mp 298 3122 17230
mp 527 3122 17215
imp 2200 446
imp 398 17233
all 17234
imp 17235 89
imp 17175 17236
imp 17237 89
imp 17238 89
imp 15148 17239
mp 17238 3122 3122
intro 17241
intro 17242
mp 17240 3122 17243
intro 17244
dne 17245
mp 17235 3122 3122
intro 17247
intro 17248
mp 17237 17246 17249
intro 17250
dne 17251
spec 17234 1 17252
= 1882 17080
imp 17254 89
all 17255
imp 17256 89
imp 17257 89
all 17258
imp 17259 89
spec 1745 127 17088
+ 542 163
= 17262 17106
imp 17263 89
all 17264
imp 17265 89
imp 17266 89
all 17267
imp 17268 89
= 17262 2363
imp 17270 89
all 17271
imp 17272 89
imp 17273 89
all 17274
imp 17275 89
imp 17121 17276
imp 17269 17277
+ 549 1775
= 17279 1786
imp 17280 89
all 17281
imp 17282 89
imp 17283 89
all 17284
imp 17285 89
= 17279 1777
imp 17287 89
all 17288
imp 17289 89
imp 17290 89
all 17291
imp 17292 89
imp 1784 17293
imp 17286 17294
all 17295
spec 2002 127 17149
spec 17296 17 17297
spec 17278 0 17298
= 17090 14927
imp 17300 89
all 17301
imp 17302 89
imp 17303 89
all 17304
imp 17305 89
spec 17168 127 17170
= 70 542
imp 17308 89
all 17309
imp 17310 89
= 14525 1687
imp 17312 89
all 17313
imp 17314 89
imp 17315 89
all 17316
imp 17317 89
imp 17318 17121
imp 17311 17319
= 268 549
imp 17321 89
all 17322
imp 17323 89
imp 14489 1784
imp 17324 17325
all 17326
spec 2012 142 17200
spec 17327 17 17328
spec 17320 127 17329
mp 398 17330 3122
mp 14524 17331 14606
mp 17306 17307 17332
mp 1890 17299 17333
mp 446 17221 3122
mp 17097 17334 17335
mp 17260 17261 17336
mp 527 17253 17337
mp 398 17338 3122
intro 17339
intro 17340
gen 17341
mp 2025 17232 17342
intro 17343
mp 2028 17231 17344
intro 17345
intro 17346
intro 17347
gen 17348
gen 17349
gen 17350
gen 17351
mp 2037 17078 17352
intro 17353
= 14516 13693
imp 17355 89
all 17356
imp 17357 89
imp 17358 89
all 17359
imp 17360 89
+ 142 1686
= 14525 17362
imp 17363 89
all 17364
imp 17365 89
imp 17366 89
all 17367
imp 17368 89
* 549 378
+ 394 17370
= 17371 17362
imp 17372 89
all 17373
imp 17374 89
spec 12975 69 3122
* 542 69
+ 142 17377
* 542 70
+ 127 17379
= 17378 17380
spec 17373 70 3122
= 17371 1
* 13197 5
+ 142 17384
* 13228 17
+ 394 17386
= 17387 1
+ 127 15354
* 13228 5
+ 142 17390
= 17391 1
* 1 1261
+ 17393 127
* 549 163
+ 142 17395
= 1 17396
= 17396 1
+ 127 17393
spec 14677 17393 14678
= 17396 143
= 17395 1
* 542 7890
* 549 8845
= 17404 1
* 1 13197
* 5 13228
= 17407 59
* 1 549
= 1686 17409
spec 66 542 3122
spec 17410 17 17411
refl 17406
law 17413
subst 17408 13197 1261 17412 17414
* 7480 17
* 2736 1
* 5 1686
= 17417 17418
spec 85 542 15630
spec 17419 17 17420
* 1867 17
* 2626 127
= 17423 2853
spec 17410 1 17411
refl 17422
law 17426
subst 17424 1867 7480 17425 17427
= 1 17423
* 2626 1
* 549 59
= 17430 17431
* 9221 1
* 720 59
= 17433 17434
all 17435
spec 86 542 3122
spec 17436 1 17437
spec 17432 17 17438
subst 17429 17422 17403 17439 17427
subst 17405 17422 17416 17428 17440
subst 17405 17416 17406 17421 17441
subst 17405 17406 17393 17415 17442
= 17395 1686
refl 17379
law 17445
subst 17444 70 7890 15134 17446
subst 17402 17403 17393 17443 17447
refl 17380
law 17449
subst 17401 17379 17393 17448 17450
subst 17398 17399 17394 17400 17451
subst 17397 17380 17394 17452 17450
= 17391 143
= 17390 1
* 1261 1
* 7934 5
= 17457 1
* 17 7480
* 127 2736
= 17460 1
* 7890 542
spec 15658 542 15659
* 70 542
* 163 549
= 17465 17409
refl 17464
law 17467
subst 17466 70 7890 15134 17468
= 1 17465
spec 15529 542 15669
subst 17470 17464 17459 17471 17468
subst 17461 17464 17462 17469 17472
subst 17461 17462 17393 17463 17473
* 17 1867
* 127 2626
= 17476 268
refl 17475
law 17478
subst 17477 1867 7480 17425 17479
* 7934 1
* 127 1686
= 17481 17482
spec 15667 542 15668
spec 17483 1 17484
subst 17458 17475 17459 17480 17485
subst 17458 17459 17393 17474 17486
= 17390 64
refl 15354
law 17489
subst 17488 13197 1261 17412 17490
subst 17455 17456 17393 17487 17491
refl 17389
law 17493
subst 17454 15354 17393 17492 17494
subst 17392 17399 17394 17400 17495
subst 17392 17394 17380 17453 17496
+ 142 64
= 14516 17498
= 1 13228
refl 13197
law 17501
subst 17500 13197 394 3122 17502
subst 17499 394 13197 17503 14737
subst 14734 17389 17380 17497 17504
subst 14780 1762 17380 17505 3122
+ 394 7890
= 17387 17507
refl 17385
law 17509
subst 17508 13197 394 3122 17510
subst 17388 1761 17380 17506 17511
* 5 1261
+ 17513 142
= 1 17387
+ 142 17513
spec 14762 17513 14763
= 17387 14761
= 17386 1
* 1261 5
* 7934 17
= 17521 1
* 17 2865
* 127 916
= 17524 1
* 14991 542
= 15651 15674
spec 15530 17 15531
spec 17527 542 17528
* 69 542
* 378 549
= 17531 17409
spec 15132 5 15133
refl 17530
law 17534
subst 17532 69 14991 17533 17535
= 1 17531
= 2174 15607
spec 15667 5 15668
spec 17538 542 17539
subst 17537 17530 17523 17540 17535
subst 17525 17530 17526 17536 17541
subst 17525 17526 17513 17529 17542
* 17 1864
* 549 17
* 127 17545
= 17546 268
spec 17410 5 17411
refl 17544
law 17549
subst 17547 1864 2865 17548 17550
spec 17483 5 17484
subst 17522 17544 17523 17551 17552
subst 17522 17523 17513 17543 17553
= 17386 7890
refl 17384
law 17556
subst 17555 13197 1261 17412 17557
subst 17519 17520 17513 17554 17558
subst 17518 17384 17513 17559 17510
subst 17388 17516 17514 17517 17560
subst 17515 17385 17514 17561 17510
= 17371 14761
= 17370 1
* 542 14991
* 549 2220
= 17566 1
* 5 13197
* 17 13228
= 17569 70
refl 17568
law 17571
subst 17570 13197 1261 17412 17572
* 2865 17
* 916 1
* 17 1686
= 17575 17576
spec 15530 542 15531
spec 17577 17 17578
* 1864 17
* 17545 127
= 17581 2853
refl 17580
law 17583
subst 17582 1864 2865 17548 17584
= 1 17581
* 17545 1
* 549 70
= 17587 17588
spec 17436 5 17437
spec 17589 17 17590
subst 17586 17580 17565 17591 17584
subst 17567 17580 17574 17585 17592
subst 17567 17574 17568 17579 17593
subst 17567 17568 17513 17573 17594
= 17370 1686
refl 17377
law 17597
subst 17596 69 14991 17533 17598
subst 17564 17565 17513 17595 17599
refl 17378
law 17601
subst 17563 17377 17513 17600 17602
subst 17383 17516 17514 17517 17603
subst 17383 17514 17385 17562 17604
subst 17383 17385 17380 17512 17605
mp 17381 17382 17606
intro 17607
mp 17375 17376 17608
intro 17609
mp 12977 3122 17610
intro 17611
gen 17612
mp 1765 3122 17613
intro 17614
dne 17615
mp 17369 3122 17616
intro 17617
gen 17618
mp 1768 3122 17619
intro 17620
dne 17621
mp 17361 3122 17622
intro 17623
gen 17624
mp 2007 3122 17625
intro 17626
dne 17627
intro 17628
intro 17629
gen 17630
gen 17631
gen 17632
gen 17633
mp 2014 17354 17634
intro 17635
= 2328 13693
imp 17637 89
all 17638
imp 17639 89
imp 17640 89
all 17641
imp 17642 89
= 14578 17362
imp 17644 89
all 17645
imp 17646 89
imp 17647 89
all 17648
imp 17649 89
+ 549 9221
= 17651 12970
imp 17652 89
all 17653
imp 17654 89
imp 17655 89
all 17656
imp 17657 89
+ 720 9828
= 17659 13019
imp 17660 89
all 17661
imp 17662 89
imp 17663 89
all 17664
imp 17665 89
* 720 148
+ 549 17667
= 17668 12970
imp 17669 89
all 17670
imp 17671 89
spec 17664 150 3122
* 549 150
+ 542 17674
* 549 25
+ 142 17676
= 17675 17677
spec 17670 25 3122
= 17668 1
+ 542 13228
+ 17681 2626
* 720 142
+ 549 17683
* 720 17
+ 17684 17685
= 17686 1
+ 394 17545
+ 17688 2626
+ 542 16572
+ 17690 17685
= 17691 1
+ 14525 17545
+ 542 17685
+ 17694 16572
= 17695 1
+ 17362 17545
+ 14403 16572
= 17698 1
+ 916 142
+ 17409 17700
* 720 150
+ 394 17702
= 1 17703
= 17703 1
+ 17409 916
+ 142 17706
* 127 720
+ 2823 17708
+ 394 17709
= 17710 1
+ 142 916
+ 17409 17712
+ 394 17708
+ 2823 17714
+ 2823 1
= 17715 17716
spec 14762 916 14763
refl 17713
law 17719
subst 17717 17712 17700 17718 17720
+ 394 17716
+ 2823 14761
= 17722 17723
+ 542 8
+ 5 16743
= 17725 17726
all 17727
spec 34 142 3122
spec 17728 17409 17729
spec 17724 916 17730
subst 17711 17713 17701 17721 17731
= 17703 14761
= 17702 1
* 549 42
* 720 1833
= 17736 1
+ 1686 17545
+ 9221 16572
= 17739 1
+ 17409 17545
+ 2823 16572
= 17742 17716
= 9223 8255
spec 66 549 3122
spec 17744 17 17745
refl 17741
law 17747
subst 17743 17545 916 17746 17748
+ 1 16572
= 17739 17750
spec 17744 1 17745
refl 17738
law 17753
subst 17751 1686 17409 17752 17754
subst 17740 17741 17706 17749 17755
* 720 8
+ 9221 9223
= 17757 17758
* 753 8
+ 9828 4851
= 17760 17761
all 17762
spec 74 549 3122
spec 17763 1 17764
spec 17759 17 17765
subst 17737 17738 17706 17756 17766
= 17702 9223
= 128 9446
spec 15 17 3122
spec 17769 1 17770
refl 17676
law 17772
subst 17768 25 42 17771 17773
subst 17734 17735 17706 17767 17774
refl 17677
law 17776
subst 17733 17676 17706 17775 17777
subst 17705 17707 17701 17732 17778
subst 17704 17677 17701 17779 17777
+ 17409 142
+ 17781 916
+ 2823 394
+ 17783 17708
= 17784 1
+ 17783 1
= 17786 17723
+ 994 1
+ 993 8
= 17788 17789
all 17790
spec 23 17409 3122
spec 17791 142 17792
spec 17787 916 17793
subst 17785 17713 17701 17721 17794
+ 17781 17545
+ 17783 16572
= 17797 17786
refl 17796
law 17799
subst 17798 17545 916 17746 17800
= 17698 17750
= 14403 1
+ 142 17409
spec 14762 17409 14763
= 14403 14761
refl 17362
law 17807
subst 17806 1686 17409 17752 17808
subst 17803 17804 17781 17805 17809
refl 17697
law 17811
subst 17802 17362 17781 17810 17812
subst 17699 17796 17782 17801 17813
subst 17699 17782 17701 17795 17814
subst 17699 17701 17677 17780 17815
= 17695 17750
refl 17693
law 17818
subst 17817 14525 17362 3122 17819
subst 17696 17697 17677 17816 17820
+ 916 394
+ 2736 17822
= 1 17695
+ 2736 394
+ 17825 916
+ 1423 542
+ 17827 17708
= 17828 1
+ 394 916
+ 2736 17830
+ 542 17708
+ 1423 17832
+ 1423 1
= 17833 17834
+ 1 542
= 16743 17836
spec 15 394 3122
spec 17837 916 17838
refl 17831
law 17840
subst 17835 17830 17822 17839 17841
+ 17827 1
+ 1423 16743
= 17843 17844
* 127 753
+ 17846 5
+ 17847 1
+ 17846 8
= 17848 17849
all 17850
spec 23 2736 3122
spec 17851 394 17852
spec 17845 916 17853
subst 17829 17831 17823 17842 17854
+ 17825 17545
+ 17827 16572
= 17857 17843
refl 17856
law 17859
subst 17858 17545 916 17746 17860
= 17694 1
+ 394 2736
spec 17837 2736 17838
= 17694 16743
spec 17744 5 17745
refl 14525
law 17867
subst 17865 2626 2736 17866 17868
subst 17862 17863 17825 17864 17869
subst 17817 14525 17825 17870 17819
subst 17696 17856 17826 17861 17871
subst 17696 17826 17823 17855 17872
subst 17824 17693 17823 17873 17819
+ 17822 2736
+ 17708 542
+ 17876 1423
= 17877 1
+ 916 17825
+ 17708 17834
+ 17708 1
+ 1423 17881
= 17880 17882
+ 5633 8
+ 5633 1
+ 5 17885
= 17884 17886
all 17887
spec 34 916 3122
spec 17888 2736 17889
spec 17883 394 17890
+ 916 17863
+ 542 1423
+ 17708 17893
= 17894 17881
refl 17892
law 17896
subst 17895 17863 17825 17864 17897
+ 17876 1
+ 17708 16743
= 17899 17900
+ 5633 5
+ 17902 1
= 17903 17884
all 17904
spec 23 916 3122
spec 17905 394 17906
spec 17901 2736 17907
subst 17878 17892 17879 17898 17908
subst 17878 17879 17823 17891 17909
+ 17822 2626
+ 17876 17685
= 17912 17899
refl 17911
law 17914
subst 17913 2626 2736 17866 17915
+ 1 17685
= 17691 17917
= 17690 1
= 17690 16743
refl 17688
law 17921
subst 17920 17545 916 17746 17922
subst 17919 17830 17822 17839 17923
refl 17689
law 17925
subst 17918 17688 17822 17924 17926
subst 17692 17911 17875 17916 17927
subst 17692 17875 17823 17910 17928
subst 17692 17823 17693 17874 17929
subst 17692 17693 17677 17821 17930
= 17686 17917
refl 17682
law 17933
subst 17932 17681 17688 3122 17934
subst 17687 17689 17677 17931 17935
+ 7934 542
+ 2736 17937
= 1 17686
+ 17937 2736
+ 6436 549
+ 17941 1423
= 17942 1
+ 2736 542
+ 7934 17944
+ 6436 17834
+ 6436 1
+ 1423 17947
= 17946 17948
* 394 753
+ 17950 8
+ 17950 1
+ 5 17952
= 17951 17953
all 17954
spec 34 7934 3122
spec 17955 2736 17956
spec 17949 542 17957
+ 542 2736
+ 7934 17959
+ 549 1423
+ 6436 17961
= 17962 17947
+ 1 549
= 7605 17964
spec 15 542 3122
spec 17965 2736 17966
refl 17960
law 17968
subst 17963 17959 17944 17967 17969
+ 17941 1
+ 6436 7605
= 17971 17972
+ 17950 5
+ 17974 1
= 17975 17951
all 17976
spec 23 7934 3122
spec 17977 542 17978
spec 17973 2736 17979
subst 17943 17960 17945 17970 17980
subst 17943 17945 17938 17958 17981
+ 17937 2626
+ 17941 17685
= 17984 17971
refl 17983
law 17986
subst 17985 2626 2736 17866 17987
= 17684 1
+ 542 7934
spec 17965 7934 17966
= 17684 7605
spec 17744 127 17745
refl 17681
law 17994
subst 17992 13228 7934 17993 17995
subst 17989 17990 17937 17991 17996
subst 17932 17681 17937 17997 17934
subst 17687 17983 17940 17988 17998
subst 17687 17940 17938 17982 17999
subst 17939 17682 17938 18000 17934
+ 2736 7934
+ 542 18002
+ 1423 6436
+ 549 18004
= 18005 1
+ 2736 17990
+ 549 6436
+ 1423 18008
= 18009 17834
refl 18007
law 18011
subst 18010 17990 17937 17991 18012
+ 549 17834
+ 1423 7605
= 18014 18015
+ 720 8
+ 5 6849
= 18017 18018
all 18019
spec 34 542 3122
spec 18020 2736 18021
spec 18016 7934 18022
subst 18006 18007 17938 18013 18023
= 17668 7605
= 17667 1
* 549 1833
* 720 1748
= 18028 1
+ 2626 13228
+ 17685 17683
= 18031 1
+ 2736 13228
+ 1423 17683
= 18034 17834
refl 18033
law 18036
subst 18035 13228 7934 17993 18037
+ 1 17683
= 18031 18039
refl 18030
law 18041
subst 18040 2626 2736 17866 18042
subst 18032 18033 18002 18038 18043
* 720 25
+ 17685 9223
= 18045 18046
spec 17763 5 17764
spec 18047 127 18048
subst 18029 18030 18002 18044 18049
= 17667 9223
spec 14677 5 14678
refl 17674
law 18053
subst 18051 150 1833 18052 18054
subst 18026 18027 18002 18050 18055
refl 17675
law 18057
subst 18025 17674 18002 18056 18058
subst 17680 18003 17938 18024 18059
subst 17680 17938 17682 18001 18060
subst 17680 17682 17677 17936 18061
mp 17678 17679 18062
intro 18063
mp 17672 17673 18064
intro 18065
mp 17666 3122 18066
intro 18067
gen 18068
mp 17365 3122 18069
intro 18070
dne 18071
mp 17658 3122 18072
intro 18073
gen 18074
mp 17368 3122 18075
intro 18076
dne 18077
mp 17650 3122 18078
intro 18079
gen 18080
mp 1765 3122 18081
intro 18082
dne 18083
mp 17643 3122 18084
intro 18085
gen 18086
mp 1768 3122 18087
intro 18088
dne 18089
intro 18090
intro 18091
gen 18092
gen 18093
gen 18094
gen 18095
mp 2004 17636 18096
intro 18097
mp 1966 3122 3122
intro 18099
intro 18100
mp 1968 3122 18101
intro 18102
dne 18103
mp 298 3122 3122
intro 18105
intro 18106
mp 1965 18104 18107
intro 18108
dne 18109
mp 298 3122 18110
mp 1968 3122 17224
intro 18112
dne 18113
mp 446 3122 18114
imp 527 446
imp 398 18116
= 70 127
imp 18118 89
all 18119
imp 18120 89
all 18117
imp 18122 89
imp 18121 18123
imp 18124 89
imp 18125 89
imp 15148 18126
mp 18125 3122 3122
intro 18128
intro 18129
mp 18127 3122 18130
intro 18131
dne 18132
mp 18122 3122 3122
intro 18134
intro 18135
mp 18124 18133 18136
intro 18137
dne 18138
spec 18117 1 18139
mp 527 18140 3122
mp 446 18141 3122
intro 18142
intro 18143
gen 18144
mp 1972 18115 18145
intro 18146
mp 1975 18111 18147
intro 18148
intro 18149
gen 18150
gen 18151
gen 18152
mp 1982 18098 18153
intro 18154
imp 1936 89
all 18156
imp 18157 89
imp 16313 89
all 18159
imp 18160 89
spec 18159 1 3122
imp 2047 16313
imp 2088 16340
all 18164
imp 16435 16366
all 18166
all 18167
spec 1940 127 3122
spec 18168 17 18169
spec 18165 5 18170
spec 18163 1 18171
mp 1912 18172 3122
mp 1936 18162 18173
intro 18174
mp 18161 3122 18175
intro 18176
gen 18177
mp 1914 3122 18178
intro 18179
dne 18180
mp 18158 3122 18181
intro 18182
gen 18183
mp 1917 16971 18184
intro 18185
dne 18186
mp 1958 3122 18187
intro 18188
= 5 5
imp 206 18190
+ 59 17
= 18192 17
imp 18193 89
all 18194
imp 18195 89
imp 18196 89
imp 201 18197
imp 18198 89
imp 259 18199
imp 18200 89
imp 18191 18201
imp 18202 89
spec 1956 5 3122
intro 6292
mp 18191 3122 18205
mp 18200 18206 17033
intro 18207
mp 18203 18204 18208
intro 18209
mp 1958 3122 18210
intro 18211
mp 207 18189 18212
intro 18213
dne 18214
gen 18215
gen 18216
mp 1960 18155 18217
intro 18218
mp 1924 3122 17064
mp 453 3122 17057
spec 1927 5 3122
mp 1911 3122 16450
intro 18223
dne 18224
mp 1909 18222 18225
intro 18226
mp 1929 18221 18227
intro 18228
intro 18229
mp 1933 18220 18230
intro 18231
intro 18232
gen 18233
gen 18234
gen 18235
gen 18236
mp 1941 18219 18237
intro 18238
spec 367 1 3122
mp 259 18240 3122
imp 16223 89
all 18242
imp 18243 89
imp 16236 89
all 18245
imp 18246 89
subst 1942 5 208 3122 6292
= 7 183
imp 18249 89
all 18250
imp 18251 89
+ 16775 5
= 18253 142
imp 18254 89
all 18255
imp 18256 89
imp 18257 89
imp 18252 18258
imp 18259 89
imp 18260 89
all 18261
spec 330 1 3122
spec 329 17 18263
+ 5833 1
= 18265 394
imp 18266 89
imp 3262 18267
imp 18268 89
imp 18269 89
all 18270
imp 18271 89
imp 18272 89
all 18273
imp 18274 89
= 7 593
imp 18276 89
all 18277
imp 18278 89
+ 598 1
= 18280 542
imp 18281 89
imp 18279 18282
imp 18283 89
imp 18284 89
all 18285
imp 18286 89
imp 18287 89
all 18288
imp 18289 89
spec 18288 1 3122
imp 616 18255
imp 18292 89
spec 18270 5 3122
mp 616 3122 3122
mp 18254 18295 3122
intro 18296
mp 18293 18294 18297
intro 18298
mp 18272 18291 18299
intro 18300
mp 18290 3122 18301
intro 18302
gen 18303
mp 18256 3122 18304
intro 18305
dne 18306
intro 18307
mp 18257 3122 3122
intro 18309
intro 18310
mp 18259 3122 18311
intro 18312
dne 18313
mp 18257 18308 18314
intro 18315
mp 18252 3122 3122
intro 18317
intro 18318
mp 18259 3122 18319
intro 18320
dne 18321
mp 18252 18316 18322
intro 18323
mp 18260 18324 3122
mp 18275 3122 18325
intro 18326
gen 18327
mp 18262 18264 18328
intro 18329
dne 18330
subst 18247 208 5 18248 18331
mp 18244 3122 18332
intro 18333
gen 18334
mp 211 18241 18335
intro 18336
dne 18337
intro 18338
gen 18339
gen 18340
mp 1921 18239 18341
intro 18342
mp 102 3122 15465
spec 92 1 3122
mp 92 3122 18345
intro 3122
intro 18347
gen 18348
mp 1900 18346 18349
intro 18350
mp 1903 18344 18351
intro 18352
gen 18353
mp 1907 18343 18354
intro 18355
imp 147 89
= 128 142
imp 18358 89
all 18359
= 14761 5
imp 18361 89
all 18362
imp 18363 89
imp 18364 89
= 8 394
imp 18366 89
all 18367
imp 18368 89
imp 18365 18369
spec 221 127 3122
spec 18370 17 18371
mp 18357 18372 3122
= 17114 16190
imp 18374 89
all 18375
imp 18376 89
imp 18377 89
all 18378
imp 18379 89
imp 18380 1708
imp 1708 18380
imp 18382 89
imp 18381 18383
= 143 394
+ 542 1775
+ 549 1688
= 18386 18387
imp 18388 89
all 18389
imp 18390 89
imp 18391 89
all 18392
imp 18393 89
imp 18394 1725
imp 1725 18394
imp 18396 89
imp 18395 18397
imp 18398 89
imp 18385 18399
+ 549 1749
= 18401 1762
imp 18402 89
all 18403
imp 18404 89
imp 18405 89
all 18406
imp 18407 89
imp 18408 1852
imp 1852 18408
imp 18410 89
imp 18409 18411
imp 18412 89
imp 18361 18413
all 18414
imp 17361 14908
imp 14908 17361
imp 18417 89
imp 18416 18418
imp 18419 89
imp 120 18420
all 18421
all 18422
spec 1861 5 3122
spec 18423 127 18424
spec 18415 142 18425
spec 18400 1 18426
mp 18358 18427 3122
mp 18382 3122 3122
intro 18429
intro 18430
mp 18384 18428 18431
intro 18432
dne 18433
= 1686 1775
imp 18435 89
all 18436
imp 18437 89
imp 18438 1725
spec 18439 1 3122
+ 15278 2626
+ 1210 1686
= 18441 18442
imp 18443 89
all 18444
imp 18445 89
imp 18446 89
all 18447
imp 18448 89
imp 18449 1879
imp 1879 18449
imp 18451 89
imp 18450 18452
+ 2220 70
= 18454 2215
+ 1866 1
= 18456 1863
+ 15343 9221
+ 8010 9223
= 18458 18459
imp 18460 89
all 18461
imp 18462 89
imp 18463 89
all 18464
imp 18465 89
imp 18466 13120
imp 13120 18466
imp 18468 89
imp 18467 18469
imp 18470 89
imp 18457 18471
+ 15278 1
= 18473 5
* 542 549
+ 18475 9828
= 18476 14423
imp 18477 89
all 18478
imp 18479 89
imp 18480 89
all 18481
imp 18482 89
imp 18483 13149
imp 13149 18483
imp 18485 89
imp 18484 18486
imp 18487 89
imp 18474 18488
all 18489
+ 142 12106
= 18491 13078
imp 18492 89
all 18493
imp 18494 89
imp 18495 89
all 18496
imp 18497 89
= 4851 5
imp 18499 89
all 18500
imp 18501 89
imp 18498 18502
imp 18502 18498
imp 18504 89
imp 18503 18505
imp 18506 89
imp 120 18507
all 18508
all 18509
spec 1861 394 3122
spec 18510 2220 18511
spec 18490 2215 18512
spec 18472 70 18513
+ 1866 163
= 18515 1
* 17 128
* 127 14686
= 18518 268
refl 18517
law 18520
subst 18519 128 142 3122 18521
+ 7890 2220
= 1 18518
= 18518 1
* 17 9446
+ 5 142
* 127 18527
= 18528 1
+ 70 2220
+ 163 1866
+ 1 1866
= 18531 18532
refl 18530
law 18534
subst 18533 70 7890 15134 18535
* 127 8
+ 163 268
= 18537 18538
* 142 8
+ 1775 1688
= 18540 18541
all 18542
spec 74 17 3122
spec 18543 1 18544
spec 18539 127 18545
subst 18529 18530 18523 18536 18546
spec 14677 1 14678
subst 18519 128 9446 18548 18521
subst 18525 18526 18523 18547 18549
subst 18524 18517 18523 18550 18521
+ 2220 7890
= 18456 18532
spec 15 2220 3122
spec 18553 7890 18554
= 18515 18456
refl 18454
law 18557
subst 18556 70 7890 15134 18558
subst 18516 18552 18523 18555 18559
subst 18516 18523 18517 18551 18560
subst 18516 18517 2215 18522 18561
mp 18455 18514 18562
mp 18450 3122 3122
intro 18564
intro 18565
mp 18453 18563 18566
intro 18567
dne 18568
+ 1210 2626
+ 15278 1686
= 18570 18571
imp 18572 89
all 18573
imp 18574 89
imp 18575 89
all 18576
imp 18577 89
+ 8010 9221
= 18579 13869
imp 18580 89
all 18581
imp 18582 89
imp 18583 89
all 18584
imp 18585 89
= 9222 18459
imp 18587 89
all 18588
imp 18589 89
imp 18590 89
all 18591
imp 18592 89
imp 18586 18593
= 9829 14423
imp 18595 89
all 18596
imp 18597 89
imp 18598 89
all 18599
imp 18600 89
imp 14507 18601
all 18602
spec 1796 394 3122
spec 18603 2215 18604
spec 18594 2220 18605
mp 18578 18606 3122
mp 18449 18569 18607
mp 1879 18440 18608
mp 1708 18434 18609
mp 18380 3122 18610
intro 18611
gen 18612
mp 18360 18373 18613
intro 18614
dne 18615
mp 17306 17307 18616
mp 1890 3122 18617
intro 18618
imp 17269 1708
imp 1708 17269
imp 18621 89
imp 18620 18622
= 14761 142
+ 542 1688
= 17279 18625
imp 18626 89
all 18627
imp 18628 89
imp 18629 89
all 18630
imp 18631 89
imp 18632 1725
imp 1725 18632
imp 18634 89
imp 18633 18635
imp 18636 89
imp 18624 18637
+ 720 1749
= 18639 1762
imp 18640 89
all 18641
imp 18642 89
imp 18643 89
all 18644
imp 18645 89
imp 18646 1852
imp 1852 18646
imp 18648 89
imp 18647 18649
imp 18650 89
imp 16744 18651
all 18652
spec 18423 142 18424
spec 18653 127 18654
spec 18638 1 18655
mp 144 18656 3122
mp 18621 3122 3122
intro 18658
intro 18659
mp 18623 18657 18660
intro 18661
dne 18662
imp 18578 1879
imp 1879 18578
imp 18665 89
imp 18664 18666
+ 2215 70
= 18668 2220
+ 1863 1
= 18670 1866
+ 15343 9223
= 18579 18672
imp 18673 89
all 18674
imp 18675 89
imp 18676 89
all 18677
imp 18678 89
imp 18679 13120
imp 13120 18679
imp 18681 89
imp 18680 18682
imp 18683 89
imp 18671 18684
+ 1210 1
= 18686 5
+ 8091 9828
= 18688 14423
imp 18689 89
all 18690
imp 18691 89
imp 18692 89
all 18693
imp 18694 89
imp 18695 13149
imp 13149 18695
imp 18697 89
imp 18696 18698
imp 18699 89
imp 18687 18700
all 18701
spec 18510 2215 18511
spec 18702 2220 18703
spec 18685 70 18704
+ 1863 163
= 18706 1
* 17 143
* 127 505
= 18709 268
refl 18708
law 18711
subst 18710 143 127 3122 18712
+ 7890 2215
= 1 18709
= 18709 1
* 17 14676
+ 5 394
* 127 18718
= 18719 1
+ 70 2215
+ 163 1863
+ 1 1863
= 18722 18723
refl 18721
law 18725
subst 18724 70 7890 15134 18726
spec 18539 142 18545
subst 18720 18721 18714 18727 18728
spec 14762 1 14763
subst 18710 143 14676 18730 18712
subst 18716 18717 18714 18729 18731
subst 18715 18708 18714 18732 18712
+ 2215 7890
= 18670 18723
spec 15 2215 3122
spec 18735 7890 18736
= 18706 18670
refl 18668
law 18739
subst 18738 70 7890 15134 18740
subst 18707 18734 18714 18737 18741
subst 18707 18714 18708 18733 18742
subst 18707 18708 2220 18713 18743
mp 18669 18705 18744
mp 18664 3122 3122
intro 18746
intro 18747
mp 18667 18745 18748
intro 18749
dne 18750
mp 18578 18751 3122
mp 1879 18440 18752
mp 1708 18663 18753
mp 17269 3122 18754
intro 18755
gen 18756
mp 146 3122 18757
intro 18758
dne 18759
mp 1890 3122 18760
intro 18761
mp 18357 18619 18762
intro 18763
dne 18764
intro 18765
intro 18766
gen 18767
gen 18768
gen 18769
gen 18770
gen 18771
mp 1897 18356 18772
intro 18773
+ 148 1752
= 1761 18775
imp 18776 89
all 18777
imp 18778 89
imp 18779 89
all 18780
imp 18781 89
imp 18782 1852
imp 1852 18782
imp 18784 89
imp 18783 18785
+ 13231 1867
= 2328 18787
imp 18788 89
all 18789
imp 18790 89
imp 18791 89
all 18792
imp 18793 89
imp 18794 14908
imp 14908 18794
imp 18796 89
imp 18795 18797
imp 18798 89
+ 1806 1686
= 17189 18800
imp 18801 89
all 18802
imp 18803 89
imp 18804 89
all 18805
imp 18806 89
imp 18807 15024
imp 15024 18807
imp 18809 89
imp 18808 18810
imp 18811 89
all 18812
spec 1821 127 3122
spec 18813 17 18814
spec 18799 1 18815
mp 18783 3122 3122
intro 18817
intro 18818
mp 18786 18816 18819
intro 18820
dne 18821
= 1 150
refl 25
law 18824
subst 18823 25 5 3122 18825
subst 17182 5 25 18826 3122
mp 18782 18822 18827
intro 18828
mp 1853 3122 18829
mp 18784 3122 3122
intro 18831
intro 18832
mp 18786 18816 18833
intro 18834
dne 18835
mp 1852 18836 3122
subst 17182 25 5 3122 18837
intro 18838
mp 1854 18830 18839
intro 18840
intro 18841
gen 18842
gen 18843
gen 18844
gen 18845
mp 1862 18774 18846
intro 18847
= 695 18527
imp 18849 89
all 18850
imp 18851 89
imp 18852 136
imp 1998 18853
= 184 18718
imp 18855 89
all 18856
imp 18857 89
imp 18858 123
imp 2355 18859
all 18860
spec 1841 17 3122
spec 18861 5 18862
spec 18854 1 18863
mp 1784 18864 3122
= 128 1833
imp 18866 89
all 18867
imp 18868 89
= 695 142
imp 18870 89
all 18871
imp 18872 89
imp 665 4994
imp 18873 18874
spec 7622 17 7623
spec 18875 42 18876
mp 770 18877 3122
spec 18867 1 3122
mp 16387 18879 17771
intro 18880
mp 18869 18878 18881
mp 1837 18865 18882
mp 123 9014 18883
= 7 1751
imp 18885 89
all 18886
imp 18887 89
= 184 18527
imp 18889 89
all 18890
imp 18891 89
imp 18892 123
imp 1991 18893
spec 18861 1 18862
spec 18894 5 18895
= 2555 16106
imp 18897 89
all 18898
imp 18899 89
imp 18900 89
all 18901
imp 18902 89
imp 1998 18903
= 2443 13693
imp 18905 89
all 18906
imp 18907 89
imp 18908 89
all 18909
imp 18910 89
imp 2355 18911
all 18912
spec 1796 17 3122
spec 18913 5 18914
spec 18904 1 18915
mp 1784 18916 3122
mp 1793 18896 18917
= 128 1751
imp 18919 89
all 18920
imp 18921 89
+ 5 17
spec 15881 18923 15890
mp 453 18924 3122
= 18 18923
spec 18920 5 3122
spec 17769 5 17770
mp 18926 18927 18928
intro 18929
mp 18922 18925 18930
mp 18888 18918 18931
mp 219 18884 18932
intro 18933
intro 18934
intro 18935
gen 18936
gen 18937
gen 18938
mp 1848 18848 18939
intro 18940
+ 1833 1
= 18942 17
imp 18943 89
all 18944
imp 18945 89
= 695 1748
imp 18947 89
all 18948
imp 18949 89
+ 1748 1
= 18951 5
imp 18952 89
all 18953
imp 18954 89
imp 18955 4994
imp 18950 18956
spec 7622 42 7623
spec 18957 5 18958
mp 1837 18959 3122
imp 201 18955
imp 1991 18961
+ 14393 1
= 18963 5
imp 18964 89
all 18965
imp 18966 89
imp 201 18967
imp 2355 18968
all 18969
spec 1831 17 3122
spec 18970 1 18971
spec 18962 5 18972
mp 1793 18973 18917
imp 302 453
spec 589 5 3122
spec 18975 1 18976
mp 215 18977 3122
mp 409 18974 18978
mp 18946 18960 18979
mp 8947 8948 18980
intro 18981
dne 18982
intro 18983
intro 18984
gen 18985
gen 18986
gen 18987
mp 1842 18941 18988
intro 18989
= 25 183
imp 18991 89
all 18992
imp 18993 89
= 128 313
imp 18995 89
all 18996
imp 18997 89
imp 4994 136
imp 18998 18999
= 143 17
imp 19001 89
all 19002
imp 19003 89
imp 123 665
imp 19004 19005
all 19006
spec 140 5 3122
spec 19007 6 19008
spec 19000 1 19009
spec 117 5 3122
mp 18994 19010 19011
mp 201 19012 3122
= 14683 17
imp 19014 89
all 19015
imp 19016 89
= 174 17
imp 19018 89
all 19019
imp 19020 89
= 14683 150
imp 19022 89
all 19023
imp 19024 89
+ 142 394
+ 19026 1
= 19027 148
imp 19028 89
all 19029
imp 19030 89
= 149 5
imp 19032 89
all 19033
imp 19034 89
= 19027 5
imp 19036 89
all 19037
imp 19038 89
imp 19035 19039
imp 19031 19040
+ 394 542
+ 19042 1
= 19043 17
imp 19044 89
all 19045
imp 19046 89
= 19043 5
imp 19048 89
all 19049
imp 19050 89
imp 123 19051
imp 19047 19052
all 19053
spec 140 1751 3122
spec 19054 25 19055
spec 19041 5 19056
= 143 142
imp 19058 89
all 19059
imp 19060 89
= 19027 14686
imp 19062 89
all 19063
imp 19064 89
imp 18364 19065
imp 19061 19066
= 14761 394
imp 19068 89
all 19069
imp 19070 89
+ 13231 1
= 19072 505
imp 19073 89
all 19074
imp 19075 89
imp 123 19076
imp 19071 19077
all 19078
= 16743 127
imp 19080 89
all 19081
imp 19082 89
+ 13260 1
= 19084 150
imp 19085 89
all 19086
imp 19087 89
imp 123 19088
imp 19083 19089
all 19090
all 19091
spec 159 17 3122
spec 19092 17 19093
spec 19079 127 19094
spec 19067 1 19095
spec 107 17 3122
mp 15766 19096 19097
imp 207 18364
imp 14908 19099
spec 1711 127 3122
spec 19100 1 19101
mp 1852 19102 18828
mp 207 19103 3122
mp 665 19098 19104
mp 19025 19057 19105
= 150 1
imp 19107 19035
spec 125 25 3122
spec 19108 5 19109
mp 120 19110 3122
mp 19021 19106 19111
intro 19112
imp 6046 16548
spec 204 17 3122
spec 19114 5 19115
mp 15885 19116 3122
+ 17 0
= 16265 1
= 16265 128
refl 19118
law 19121
subst 19120 0 1 9048 19122
subst 19119 25 5 3122 19123
= 1 16265
add0 17
law 19126
subst 19125 19118 17 19127 19122
subst 7310 19118 5 19124 19128
mp 37 19117 19129
intro 19130
mp 207 19113 19131
mp 19017 3122 19132
intro 19133
gen 19134
mp 122 19013 19135
intro 19136
dne 19137
intro 19138
intro 19139
gen 19140
gen 19141
gen 19142
mp 1832 18990 19143
intro 19144
+ 0 1688
= 1785 19146
imp 19147 89
all 19148
imp 19149 89
imp 19150 89
all 19151
imp 19152 89
imp 2563 1852
spec 1746 17 3122
spec 19154 1 19155
+ 1806 1775
+ 16265 1688
= 19157 19158
imp 19159 89
all 19160
imp 19161 89
imp 19162 89
all 19163
imp 19164 89
+ 1751 1749
+ 19118 1752
= 19166 19167
imp 19168 89
all 19169
imp 19170 89
imp 19171 89
all 19172
imp 19173 89
= 1983 2556
imp 19175 89
all 19176
imp 19177 89
imp 19178 89
all 19179
imp 19180 89
imp 19174 19181
+ 1748 1864
+ 1751 1867
= 19183 19184
imp 19185 89
all 19186
imp 19187 89
imp 19188 89
all 19189
imp 19190 89
imp 19191 17361
all 19192
all 14392
all 19194
spec 1773 17 3122
spec 19195 1 19196
spec 19193 0 19197
spec 19182 5 19198
+ 14366 1749
= 19200 1984
imp 19201 89
all 19202
imp 19203 89
imp 19204 89
all 19205
imp 19206 89
+ 5 0
= 1 19118
add0 5
law 19210
refl 19208
law 19212
subst 19209 19208 5 19211 19213
refl 8
law 19215
spec 18904 8 18915
mp 1814 19217 3122
subst 18903 8 8 19216 19218
subst 19207 5 19208 19214 19219
mp 19165 19199 19220
mp 19153 19156 19221
intro 19222
mp 1815 3122 19223
= 19157 1786
imp 19225 89
all 19226
imp 19227 89
imp 19228 89
all 19229
imp 19230 89
+ 14366 1752
= 2555 19232
imp 19233 89
all 19234
imp 19235 89
imp 19236 89
all 19237
imp 19238 89
imp 19207 19239
spec 18913 8 18914
spec 19240 5 19241
+ 142 0
+ 19243 1752
= 2555 19244
imp 19245 89
all 19246
imp 19247 89
imp 19248 89
all 19249
imp 19250 89
imp 19181 19174
imp 17361 19191
all 19253
imp 14391 14383
all 19255
all 19256
spec 1801 17 3122
spec 19257 1 19258
spec 19254 0 19259
spec 19252 5 19260
imp 1852 2563
spec 1804 17 3122
spec 19262 1 19263
mp 1725 19264 3122
mp 19153 19261 19265
subst 19251 8 8 19216 19266
subst 19207 19208 5 19211 19267
mp 19231 19242 19268
intro 19269
mp 1816 19224 19270
intro 19271
gen 19272
gen 19273
gen 19274
mp 1822 19145 19275
intro 19276
= 1776 19146
imp 19278 89
all 19279
imp 19280 89
imp 19281 89
all 19282
imp 19283 89
+ 17 16261
= 19285 1737
imp 19286 89
all 19287
imp 19288 89
spec 19282 0 3122
= 14345 17080
spec 19287 1 3122
= 19285 1
= 163 1
+ 0 163
= 1 19295
= 19295 1
+ 0 7890
spec 3 7890 3122
= 19295 2
refl 17080
law 19301
subst 19300 70 7890 15134 19302
subst 19297 19298 7890 19299 19303
subst 19296 17080 7890 19304 19302
subst 19294 7890 17080 19305 15134
subst 15131 70 5 3122 15136
subst 2090 70 17080 19306 19307
= 19285 25
refl 14345
law 19310
subst 19309 14344 0 16270 19311
subst 19293 19208 5 19211 19312
subst 19293 5 17080 19308 19313
mp 19291 19292 19314
intro 19315
mp 19289 19290 19316
intro 19317
mp 19284 3122 19318
intro 19319
gen 19320
mp 1707 3122 19321
intro 19322
dne 19323
intro 19324
gen 19325
gen 19326
mp 1805 19277 19327
intro 19328
+ 14793 1864
+ 14655 1867
= 19330 19331
imp 19332 89
all 19333
imp 19334 89
imp 19335 89
all 19336
imp 19337 89
+ 142 542
+ 19339 2626
+ 19026 1686
= 19340 19341
imp 19342 89
all 19343
imp 19344 89
imp 19345 89
all 19346
imp 19347 89
= 14816 19331
imp 19349 89
all 19350
imp 19351 89
spec 19346 5 3122
spec 19350 1 3122
= 14816 1
+ 17 1761
+ 127 14645
= 19357 1
+ 17 1762
+ 127 14516
= 19360 1
= 1 14695
= 14695 1
subst 19363 14654 14651 14694 14702
subst 19362 1753 14651 19364 14701
= 19360 128
refl 19359
law 19367
subst 19366 1762 14658 14739 19368
subst 19361 14659 14651 14670 19369
subst 19361 14651 1753 19365 19370
= 19357 128
refl 19356
law 19373
subst 19372 1761 1762 3122 19374
subst 19358 19359 1753 19371 19375
= 1 19357
subst 19372 1761 14752 14788 19374
subst 19358 14796 14750 14801 19378
subst 19377 19356 14750 19379 19374
subst 19355 14792 14750 14815 14820
subst 19355 14750 19356 19380 19381
subst 19355 19356 1753 19376 19382
mp 1754 19354 19383
intro 19384
mp 19352 19353 19385
intro 19386
mp 19348 3122 19387
intro 19388
gen 19389
mp 1765 3122 19390
intro 19391
dne 19392
mp 19338 3122 19393
intro 19394
gen 19395
mp 1768 3122 19396
intro 19397
dne 19398
intro 19399
gen 19400
gen 19401
gen 19402
gen 19403
mp 1802 19329 19404
intro 19405
spec 14522 1 3122
= 1777 1776
spec 16108 5 3122
= 1 13201
refl 1776
law 19411
subst 19410 1776 1777 3122 19412
mp 19408 19409 19413
intro 19414
mp 16110 19407 19415
intro 19416
mp 14524 3122 19417
intro 19418
gen 19419
mp 1780 3122 19420
intro 19421
dne 19422
mp 16113 3122 19423
intro 19424
gen 19425
mp 1783 3122 19426
intro 19427
dne 19428
intro 19429
gen 19430
gen 19431
gen 19432
mp 1797 19406 19433
intro 19434
+ 394 1686
= 14578 19436
imp 19437 89
all 19438
imp 19439 89
imp 19440 89
all 19441
imp 19442 89
= 14645 2329
imp 19444 89
all 19445
imp 19446 89
spec 19441 5 3122
spec 19445 1 3122
= 19356 19359
+ 1 14645
+ 1 14516
= 19451 19452
= 14645 14516
imp 19453 19454
+ 1 17681
= 19456 13
= 17681 5
imp 19457 19458
all 19459
spec 46 1761 3122
spec 19460 1762 19461
spec 19455 17 19462
= 1 19360
subst 19464 19359 14651 19370 19368
subst 19363 14651 19359 19465 19364
subst 19355 1753 19359 19466 3122
= 1 14816
subst 19468 1750 14750 19381 14819
subst 19358 14750 1750 19469 19379
subst 19358 1750 19359 19467 19470
mp 19450 19463 19471
mp 1763 19449 19472
intro 19473
mp 19447 19448 19474
intro 19475
mp 19443 3122 19476
intro 19477
gen 19478
mp 1756 3122 19479
intro 19480
dne 19481
mp 2336 3122 19482
intro 19483
gen 19484
mp 1759 3122 19485
intro 19486
dne 19487
intro 19488
gen 19489
gen 19490
gen 19491
gen 19492
mp 1774 19435 19493
intro 19494
+ 127 161
= 1688 19496
imp 19497 89
all 19498
imp 19499 89
= 1688 161
imp 19501 89
all 19502
imp 19503 89
= 1752 14686
imp 19505 89
all 19506
imp 19507 89
= 1752 142
imp 19509 89
all 19510
imp 19511 89
imp 19508 19512
imp 14908 19513
= 1867 18
imp 19515 89
all 19516
imp 19517 89
= 1867 17
imp 19519 89
all 19520
imp 19521 89
imp 19518 19522
imp 15024 19523
all 19524
spec 1734 127 3122
spec 19525 17 19526
spec 19514 163 19527
= 163 163
spec 19502 5 3122
refl 163
law 19531
mp 19529 19530 19532
intro 19533
mp 19504 19528 19534
= 268 1736
spec 19498 1 3122
= 1775 1
= 1 19496
refl 1736
law 19540
subst 19539 1736 1737 3122 19541
+ 0 1775
= 1 19543
= 19543 1
+ 0 2853
spec 3 2853 3122
= 19543 2
refl 1737
law 19549
subst 19548 268 2853 13184 19550
subst 19545 19546 2853 19547 19551
subst 19544 1737 2853 19552 19550
subst 19538 2853 1737 19553 13184
subst 19538 1737 1736 19542 19554
mp 19536 19537 19555
intro 19556
mp 19500 19535 19557
mp 2008 3122 19558
intro 19559
gen 19560
mp 1740 3122 19561
intro 19562
dne 19563
mp 272 3122 19564
intro 19565
gen 19566
mp 1743 3122 19567
intro 19568
dne 19569
intro 19570
gen 19571
gen 19572
mp 1747 19495 19573
intro 19574
= 268 18923
imp 19576 89
all 19577
imp 19578 89
= 1688 18
imp 19580 89
all 19581
imp 19582 89
imp 19583 1852
imp 15710 19584
= 1752 18
imp 19586 89
all 19587
imp 19588 89
imp 19589 14908
imp 15292 19590
all 19591
spec 1729 17 3122
spec 19592 1 19593
spec 19585 5 19594
mp 1725 19595 3122
spec 16387 1 16388
subst 1852 8 13 19597 3122
mp 19579 19596 19598
intro 19599
intro 19600
gen 19601
gen 19602
gen 19603
mp 1735 19575 19604
intro 19605
= 1688 1806
imp 19607 89
all 19608
+ 14366 1
= 19610 142
imp 19611 89
all 19612
imp 19613 89
spec 102 142 3122
subst 15024 0 17 17060 19615
intro 19616
= 128 0
imp 19618 89
all 19619
imp 19620 89
spec 1716 17 3122
= 14683 12342
imp 19623 89
all 19624
imp 19625 89
+ 0 5
= 14687 19627
imp 19628 89
all 19629
imp 19630 89
= 143 0
imp 19632 89
all 19633
imp 19634 89
imp 19631 19635
+ 505 1
= 19637 18
imp 19638 89
all 19639
imp 19640 89
= 14761 17
imp 19642 89
all 19643
imp 19644 89
imp 19641 19645
all 19646
spec 181 17 3122
spec 19647 0 19648
spec 19636 127 19649
= 19610 12342
imp 19651 89
all 19652
imp 19653 89
= 14683 14366
imp 19655 89
all 19656
imp 19657 89
= 19027 14446
imp 19659 89
all 19660
imp 19661 89
+ 14446 1
= 19663 5
imp 19664 89
all 19665
imp 19666 89
imp 19667 19039
imp 19662 19668
+ 0 127
spec 19054 1806 19055
spec 19669 19670 19671
= 1751 1806
= 14655 1
imp 19674 19039
spec 125 1751 3122
spec 19675 1806 19676
= 1 14366
refl 1806
law 19679
subst 19678 1806 1751 14705 19680
mp 19673 19677 19681
mp 19658 19672 19682
= 143 12342
imp 19684 89
all 19685
imp 19686 89
= 19663 394
imp 19688 89
all 19689
imp 19690 89
imp 18364 19667
imp 19691 19692
+ 14474 1
= 19694 17
imp 19695 89
all 19696
imp 19697 89
= 19694 5
imp 19699 89
all 19700
imp 19701 89
imp 123 19702
imp 19698 19703
all 19704
spec 140 1806 3122
spec 19705 127 19706
spec 19693 19670 19707
mp 19614 19708 3122
= 127 19670
imp 7699 18364
spec 125 127 3122
spec 19711 19670 19712
= 1 12342
spec 3 127 3122
refl 19670
law 19716
subst 19714 19670 127 19715 19717
mp 19710 19713 19718
mp 19687 19709 19719
mp 19654 19683 19720
mp 19626 19650 19721
mp 19621 19622 19722
mp 1922 19617 19723
intro 19724
= 16526 142
imp 19726 89
all 19727
imp 19728 89
= 19610 1749
imp 19730 89
all 19731
imp 19732 89
= 19663 13197
imp 19734 89
all 19735
imp 19736 89
+ 13197 1
= 19738 5
imp 19739 89
all 19740
imp 19741 89
imp 19742 19667
imp 19737 19743
spec 19705 1688 19706
spec 19744 127 19745
= 1806 1688
= 14366 1
imp 19748 19667
spec 125 1806 3122
spec 19749 1688 19750
= 1 1749
refl 1688
law 19753
subst 19752 1688 1806 3122 19754
mp 19747 19751 19755
mp 19733 19746 19756
= 16317 142
imp 19758 89
all 19759
imp 19760 89
= 16526 13200
imp 19762 89
all 19763
imp 19764 89
= 19738 13185
imp 19766 89
all 19767
imp 19768 89
+ 13185 1
= 19770 5
imp 19771 89
all 19772
imp 19773 89
imp 19774 19742
imp 19769 19775
+ 13228 1
= 19777 17
imp 19778 89
all 19779
imp 19780 89
= 19777 5
imp 19782 89
all 19783
imp 19784 89
imp 123 19785
imp 19781 19786
all 19787
spec 140 1688 3122
spec 19788 1775 19789
spec 19776 127 19790
= 16743 542
imp 19792 89
all 19793
imp 19794 89
= 19738 1864
imp 19796 89
all 19797
imp 19798 89
imp 123 19799
imp 19795 19800
= 7605 549
imp 19802 89
all 19803
imp 19804 89
+ 17545 1
= 19806 2626
imp 19807 89
all 19808
imp 19809 89
imp 123 19810
imp 19805 19811
all 19812
= 6849 127
imp 19814 89
all 19815
imp 19816 89
+ 17685 1
= 19818 163
imp 19819 89
all 19820
imp 19821 89
imp 123 19822
imp 19817 19823
all 19824
all 19825
spec 172 142 3122
spec 19826 142 19827
spec 19813 1 19828
spec 19801 5 19829
spec 107 142 3122
mp 19071 19830 19831
imp 302 294
spec 221 5 3122
spec 19833 1 19834
mp 215 19835 3122
mp 219 19832 19836
mp 19765 19791 19837
= 1775 127
= 13200 1
imp 19840 19774
spec 125 1775 3122
spec 19841 127 19842
mp 19839 19843 3122
mp 19761 19838 19844
mp 19729 19757 19845
mp 19614 19725 19846
mp 15714 3122 19847
intro 19848
= 1867 142
imp 19850 89
all 19851
imp 19852 89
spec 19851 1 3122
= 16106 14366
= 14703 14676
= 1864 142
imp 19856 19857
+ 1 17545
= 19859 13
= 17545 5
imp 19860 19861
all 19862
spec 46 1752 3122
spec 19863 127 19864
spec 19858 142 19865
= 2328 1
+ 13200 1752
+ 13185 1864
= 19869 1
* 394 25
* 542 150
= 19872 1
= 19872 1867
refl 19871
law 19875
subst 19874 25 5 3122 19876
subst 19873 1749 14366 3122 19877
= 1 19872
* 542 128
+ 13185 1867
= 19880 19881
* 549 8
+ 2626 1686
= 19883 19884
all 19885
spec 74 394 3122
spec 19886 17 19887
spec 19882 1 19888
subst 19879 19871 19868 19889 19876
subst 19870 19871 14366 19878 19890
= 2328 14703
= 1 13185
refl 13200
law 19894
subst 19893 13200 142 3122 19895
refl 16106
law 19897
subst 19892 142 13200 19896 19898
subst 19867 19868 14366 19891 19899
mp 19855 19866 19900
mp 15711 19854 19901
intro 19902
mp 19853 3122 19903
intro 19904
gen 19905
mp 122 3122 19906
intro 19907
dne 19908
mp 15714 3122 19909
intro 19910
mp 215 19849 19911
intro 19912
dne 19913
mp 15714 3122 19914
intro 19915
gen 19916
mp 19609 3122 19917
intro 19918
dne 19919
mp 15710 3122 19920
intro 19921
gen 19922
mp 271 3122 19923
intro 19924
dne 19925
intro 19926
intro 19927
gen 19928
gen 19929
gen 19930
mp 1730 19606 19931
intro 19932
spec 229 1 3122
spec 228 0 19934
mp 1715 19935 3122
mp 112 19936 16965
intro 19937
gen 19938
mp 1717 19933 19939
intro 19940
= 16216 17
imp 19942 89
all 19943
imp 19944 89
= 128 163
imp 19946 89
all 19947
imp 19948 89
= 143 161
imp 19950 89
all 19951
imp 19952 89
= 162 5
imp 19954 89
all 19955
imp 19956 89
imp 19957 665
imp 19953 19958
imp 123 18364
imp 19645 19960
all 19961
spec 140 17 3122
spec 19962 70 19963
spec 19959 5 19964
= 143 1775
imp 19966 89
all 19967
imp 19968 89
imp 259 19969
spec 289 17 3122
spec 19970 1 19971
mp 259 19972 16970
mp 19949 19965 19973
imp 19294 19957
spec 125 70 3122
spec 19975 5 19976
mp 1705 19977 3122
mp 19945 19974 19978
intro 19979
= 163 268
subst 19981 1 0 3122 15136
subst 19294 14344 0 16270 19982
subst 2090 70 0 19983 19307
mp 788 3122 19984
intro 19985
mp 207 19980 19986
mp 132 3122 19987
intro 19988
gen 19989
mp 1707 3122 19990
intro 19991
dne 19992
intro 19993
intro 19994
gen 19995
gen 19996
mp 1712 19941 19997
intro 19998
imp 616 1580
all 20000
all 20001
imp 2408 1606
all 20003
all 20004
all 20005
imp 20006 6742
imp 20007 89
imp 20008 89
imp 896 20009
imp 20010 89
imp 20011 89
all 20012
imp 20013 89
imp 20014 89
all 20015
imp 20016 89
imp 2408 1657
all 20018
all 20019
all 20020
= 592 2417
imp 20022 89
all 20023
imp 20024 89
+ 2422 142
= 17 20026
imp 20027 89
all 20028
imp 20029 89
imp 20030 89
imp 20025 20031
imp 20032 89
imp 20033 89
imp 20021 20034
imp 20035 89
imp 20036 89
imp 896 20037
imp 20038 89
imp 20039 89
all 20040
imp 20041 89
imp 20042 89
all 20043
imp 20044 89
imp 6961 2498
imp 20046 89
imp 20047 89
imp 896 20048
imp 20049 89
imp 20050 89
all 20051
imp 20052 89
imp 20053 89
all 20054
imp 20055 89
imp 20056 1690
imp 20045 20057
imp 20017 20058
all 20059
all 20060
all 20061
imp 20002 20062
imp 1697 20063
all 20064
imp 777 1388
imp 2700 20066
all 20067
all 20068
imp 6167 6469
all 20070
all 20071
all 20072
imp 20073 9244
imp 20074 89
imp 20075 89
imp 896 20076
imp 20077 89
imp 20078 89
all 20079
imp 20080 89
imp 20081 89
all 20082
imp 20083 89
imp 6167 1564
all 20085
all 20086
all 20087
imp 20088 6219
imp 20089 89
imp 20090 89
imp 896 20091
imp 20092 89
imp 20093 89
all 20094
imp 20095 89
imp 20096 89
all 20097
imp 20098 89
imp 6325 954
imp 20100 89
imp 20101 89
imp 896 20102
imp 20103 89
imp 20104 89
all 20105
imp 20106 89
imp 20107 89
all 20108
imp 20109 89
+ 5 268
= 2348 20111
imp 20110 20112
imp 20099 20113
imp 20084 20114
all 20115
all 20116
all 20117
imp 20069 20118
ind 1697
imp 9569 89
all 20121
imp 4266 89
all 20123
imp 20124 89
= 1066 348
imp 20126 89
all 20127
imp 20128 89
imp 20129 89
imp 337 20130
imp 20131 89
imp 20132 89
all 20133
imp 20134 89
all 20135
spec 365 720 3122
spec 20136 549 20137
spec 20125 0 20138
= 17189 1785
+ 12339 1
= 127 20141
+ 12389 1
= 17 20143
= 13211 1762
* 720 0
+ 1 20146
* 394 0
+ 127 20148
= 20147 20149
subst 792 127 20141 3122 5404
+ 9510 5
+ 20152 20146
+ 1 20148
= 20153 20154
subst 1923 17 20143 3122 6791
= 20153 1
* 142 0
+ 20143 20158
* 0 720
+ 20160 5
+ 20161 20148
= 1 20162
= 20162 1
add0 1
law 20165
+ 1 20158
+ 5 20148
= 20168 8
mul0 142
law 20170
refl 20167
law 20172
subst 20169 20158 0 20171 20173
= 20162 20154
= 20161 1
= 20161 13
spec 49 549 3122
refl 20143
law 20179
subst 20177 12389 0 20178 20180
subst 20176 2 1 6299 20181
refl 20159
law 20183
subst 20175 20143 1 20182 20184
subst 20164 20167 8906 20174 20185
subst 20164 8906 1 20166 20186
subst 20163 20159 1 20187 20184
* 549 0
+ 1 20189
+ 5 20146
= 20191 8
mul0 549
law 20193
refl 20190
law 20195
subst 20192 20189 0 20194 20196
= 20153 20147
= 20152 1
= 20152 13
spec 49 142 3122
refl 20141
law 20202
subst 20200 12339 0 20201 20203
subst 20199 2 1 6299 20204
+ 20141 20189
refl 20206
law 20207
subst 20198 20141 1 20205 20208
subst 20157 20190 8906 20197 20209
subst 20157 8906 1 20166 20210
subst 20157 1 20159 20188 20211
subst 20155 20143 17 20156 20212
subst 20150 20141 127 20151 20213
subst 20145 0 5 9029 20214
intro 20215
imp 6167 1657
all 20217
all 20218
all 20219
* 0 976
+ 20221 127
s 20222
+ 20223 1
= 20224 6173
imp 20225 89
all 20226
imp 20227 89
+ 6178 20222
= 17 20229
imp 20230 89
all 20231
imp 20232 89
imp 20233 89
imp 20228 20234
imp 20235 89
imp 20236 89
imp 20220 20237
imp 20238 89
imp 20239 89
imp 896 20240
imp 20241 89
imp 20242 89
all 20243
imp 20244 89
imp 20245 89
all 20246
imp 20247 89
imp 20220 9244
imp 20249 89
imp 20250 89
imp 896 20251
imp 20252 89
imp 20253 89
all 20254
imp 20255 89
imp 20256 89
all 20257
imp 20258 89
imp 5729 11036
imp 499 20260
imp 6167 20261
all 20262
all 20263
all 20264
= 7199 6173
imp 20266 89
all 20267
imp 20268 89
+ 6178 542
= 17 20270
imp 20271 89
all 20272
imp 20273 89
imp 20274 89
imp 20269 20275
imp 20276 89
imp 20277 89
imp 20265 20278
imp 20279 89
imp 20280 89
imp 896 20281
imp 20282 89
imp 20283 89
all 20284
imp 20285 89
imp 20286 89
all 20287
imp 20288 89
imp 20265 6187
imp 20290 89
imp 20291 89
imp 896 20292
imp 20293 89
imp 20294 89
all 20295
imp 20296 89
imp 20297 89
all 20298
imp 20299 89
imp 20300 7310
imp 20289 20301
imp 9359 11113
imp 499 20303
imp 6167 20304
all 20305
all 20306
all 20307
imp 20308 6219
imp 20309 89
imp 20310 89
imp 896 20311
imp 20312 89
imp 20313 89
all 20314
imp 20315 89
imp 20316 89
all 20317
imp 20318 89
imp 20308 6187
imp 20320 89
imp 20321 89
imp 896 20322
imp 20323 89
imp 20324 89
all 20325
imp 20326 89
imp 20327 89
all 20328
imp 20329 89
imp 20330 119
imp 20319 20331
all 20332
imp 9961 13984
imp 499 20334
imp 1146 20335
all 20336
all 20337
all 20338
imp 20339 1166
imp 20340 89
imp 20341 89
imp 896 20342
imp 20343 89
imp 20344 89
all 20345
imp 20346 89
imp 20347 89
all 20348
imp 20349 89
imp 20339 1190
imp 20351 89
imp 20352 89
imp 896 20353
imp 20354 89
imp 20355 89
all 20356
imp 20357 89
imp 20358 89
all 20359
imp 20360 89
imp 20361 119
imp 20350 20362
all 20363
all 20364
spec 12271 549 12314
spec 20365 51 20366
spec 20333 17 20367
spec 20302 20143 20368
mp 20259 20369 3122
imp 900 1657
all 20371
all 20372
all 20373
imp 20374 1283
imp 20375 89
imp 20376 89
imp 896 20377
imp 20378 89
imp 20379 89
all 20380
imp 20381 89
imp 20382 89
all 20383
imp 20384 89
imp 900 20261
all 20386
all 20387
all 20388
imp 20389 1283
imp 20390 89
imp 20391 89
imp 896 20392
imp 20393 89
imp 20394 89
all 20395
imp 20396 89
imp 20397 89
all 20398
imp 20399 89
* 0 983
+ 20401 127
s 20402
+ 20403 1
= 20404 6173
imp 20405 89
all 20406
imp 20407 89
+ 6178 20402
= 17 20409
imp 20410 89
all 20411
imp 20412 89
imp 20413 89
imp 20408 20414
imp 20415 89
imp 20416 89
imp 20265 20417
imp 20418 89
imp 20419 89
imp 896 20420
imp 20421 89
imp 20422 89
all 20423
imp 20424 89
imp 20425 89
all 20426
imp 20427 89
imp 11960 20428
imp 20400 20429
imp 900 20304
all 20431
all 20432
all 20433
imp 20434 6261
imp 20435 89
imp 20436 89
imp 896 20437
imp 20438 89
imp 20439 89
all 20440
imp 20441 89
imp 20442 89
all 20443
imp 20444 89
* 142 1066
+ 20446 127
s 20447
+ 20448 1
= 20449 6173
imp 20450 89
all 20451
imp 20452 89
+ 6178 20447
= 17 20454
imp 20455 89
all 20456
imp 20457 89
imp 20458 89
imp 20453 20459
imp 20460 89
imp 20461 89
imp 20308 20462
imp 20463 89
imp 20464 89
imp 896 20465
imp 20466 89
imp 20467 89
all 20468
imp 20469 89
imp 20470 89
all 20471
imp 20472 89
imp 11988 20473
imp 20445 20474
all 20475
imp 975 20335
all 20477
all 20478
all 20479
* 142 1346
+ 20481 127
s 20482
+ 20483 1
= 20484 1017
imp 20485 89
all 20486
imp 20487 89
+ 1022 20482
= 17 20489
imp 20490 89
all 20491
imp 20492 89
imp 20493 89
imp 20488 20494
imp 20495 89
imp 20496 89
imp 20480 20497
imp 20498 89
imp 20499 89
imp 896 20500
imp 20501 89
imp 20502 89
all 20503
imp 20504 89
imp 20505 89
all 20506
imp 20507 89
imp 1355 20508
imp 20350 20509
all 20510
all 20511
spec 12512 549 12542
spec 20512 0 20513
spec 20476 0 20514
spec 20430 1 20515
spec 12563 549 12590
mp 20385 20516 20517
mp 9569 20518 3122
mp 20248 20370 20519
mp 20144 20216 20520
intro 20521
imp 6167 1606
all 20523
all 20524
all 20525
imp 20526 12405
imp 20527 89
imp 20528 89
imp 896 20529
imp 20530 89
imp 20531 89
all 20532
imp 20533 89
imp 20534 89
all 20535
imp 20536 89
imp 20526 20278
imp 20538 89
imp 20539 89
imp 896 20540
imp 20541 89
imp 20542 89
all 20543
imp 20544 89
imp 20545 89
all 20546
imp 20547 89
imp 6167 13677
all 20549
all 20550
all 20551
imp 20552 12138
imp 20553 89
imp 20554 89
imp 896 20555
imp 20556 89
imp 20557 89
all 20558
imp 20559 89
imp 20560 89
all 20561
imp 20562 89
imp 20552 6187
imp 20564 89
imp 20565 89
imp 896 20566
imp 20567 89
imp 20568 89
all 20569
imp 20570 89
imp 20571 89
all 20572
imp 20573 89
imp 20574 7699
imp 20563 20575
imp 6167 13759
all 20577
all 20578
all 20579
imp 20580 6219
imp 20581 89
imp 20582 89
imp 896 20583
imp 20584 89
imp 20585 89
all 20586
imp 20587 89
imp 20588 89
all 20589
imp 20590 89
imp 20580 6187
imp 20592 89
imp 20593 89
imp 896 20594
imp 20595 89
imp 20596 89
all 20597
imp 20598 89
imp 20599 89
all 20600
imp 20601 89
imp 20602 119
imp 20591 20603
all 20604
imp 1146 13853
all 20606
all 20607
all 20608
imp 20609 1166
imp 20610 89
imp 20611 89
imp 896 20612
imp 20613 89
imp 20614 89
all 20615
imp 20616 89
imp 20617 89
all 20618
imp 20619 89
imp 20609 1190
imp 20621 89
imp 20622 89
imp 896 20623
imp 20624 89
imp 20625 89
all 20626
imp 20627 89
imp 20628 89
all 20629
imp 20630 89
imp 20631 119
imp 20620 20632
all 20633
all 20634
spec 12271 142 12314
spec 20635 51 20636
spec 20605 127 20637
spec 20576 20141 20638
mp 20548 20639 3122
imp 900 1606
all 20641
all 20642
all 20643
imp 20644 1283
imp 20645 89
imp 20646 89
imp 896 20647
imp 20648 89
imp 20649 89
all 20650
imp 20651 89
imp 20652 89
all 20653
imp 20654 89
imp 900 13677
all 20656
all 20657
all 20658
imp 20659 1283
imp 20660 89
imp 20661 89
imp 896 20662
imp 20663 89
imp 20664 89
all 20665
imp 20666 89
imp 20667 89
all 20668
imp 20669 89
+ 20160 127
s 20671
+ 20672 1
= 20673 6173
imp 20674 89
all 20675
imp 20676 89
+ 6178 20671
= 17 20678
imp 20679 89
all 20680
imp 20681 89
imp 20682 89
imp 20677 20683
imp 20684 89
imp 20685 89
imp 20552 20686
imp 20687 89
imp 20688 89
imp 896 20689
imp 20690 89
imp 20691 89
all 20692
imp 20693 89
imp 20694 89
all 20695
imp 20696 89
imp 11960 20697
imp 20670 20698
imp 900 13759
all 20700
all 20701
all 20702
imp 20703 6261
imp 20704 89
imp 20705 89
imp 896 20706
imp 20707 89
imp 20708 89
all 20709
imp 20710 89
imp 20711 89
all 20712
imp 20713 89
= 5636 6173
imp 20715 89
all 20716
imp 20717 89
+ 6178 5634
= 17 20719
imp 20720 89
all 20721
imp 20722 89
imp 20723 89
imp 20718 20724
imp 20725 89
imp 20726 89
imp 20580 20727
imp 20728 89
imp 20729 89
imp 896 20730
imp 20731 89
imp 20732 89
all 20733
imp 20734 89
imp 20735 89
all 20736
imp 20737 89
imp 11988 20738
imp 20714 20739
all 20740
imp 975 13853
all 20742
all 20743
all 20744
imp 20745 5699
imp 20746 89
imp 20747 89
imp 896 20748
imp 20749 89
imp 20750 89
all 20751
imp 20752 89
imp 20753 89
all 20754
imp 20755 89
imp 1355 20756
imp 20620 20757
all 20758
all 20759
spec 12512 142 12542
spec 20760 0 20761
spec 20741 0 20762
spec 20699 1 20763
spec 12563 142 12590
mp 20655 20764 20765
mp 9569 20766 3122
mp 20537 20640 20767
mp 20142 20522 20768
intro 20769
imp 900 1373
all 20771
all 20772
all 20773
imp 20774 954
imp 20775 89
imp 20776 89
imp 896 20777
imp 20778 89
imp 20779 89
all 20780
imp 20781 89
imp 20782 89
all 20783
imp 20784 89
imp 20785 206
imp 900 2459
all 20787
all 20788
all 20789
imp 20790 954
imp 20791 89
imp 20792 89
imp 896 20793
imp 20794 89
imp 20795 89
all 20796
imp 20797 89
imp 20798 89
all 20799
imp 20800 89
imp 20801 206
all 20802
imp 900 4416
all 20804
all 20805
all 20806
imp 20807 954
imp 20808 89
imp 20809 89
imp 896 20810
imp 20811 89
imp 20812 89
all 20813
imp 20814 89
imp 20815 89
all 20816
imp 20817 89
imp 20818 206
all 20819
all 20820
spec 969 542 3122
spec 20821 394 20822
spec 20803 142 20823
spec 20786 5 20824
mp 6381 20825 3122
mp 788 20770 20826
mp 20140 3122 20827
intro 20828
gen 20829
mp 20122 20139 20830
intro 20831
dne 20832
intro 20833
intro 20834
intro 20835
gen 20836
gen 20837
gen 20838
intro 20839
mp 20119 20120 20840
* 1015 976
s 20842
= 7 20843
imp 20844 89
all 20845
imp 20846 89
* 1 20843
+ 20848 5
= 983 20849
imp 20850 89
all 20851
imp 20852 89
imp 20853 89
imp 20847 20854
imp 20855 89
imp 20856 89
all 20857
imp 8352 89
all 20859
imp 20860 89
= 1346 348
imp 20862 89
all 20863
imp 20864 89
imp 20865 89
imp 337 20866
imp 20867 89
imp 20868 89
all 20869
imp 20870 89
all 20871
spec 365 753 3122
spec 20872 720 20873
spec 20861 313 20874
= 13210 2555
* 1098 720
s 20877
= 7 20878
imp 20879 89
all 20880
imp 20881 89
* 1 20878
+ 20883 5
= 753 20884
imp 20885 89
all 20886
imp 20887 89
imp 20888 89
imp 20882 20889
imp 20890 89
imp 20891 89
all 20892
imp 4168 89
all 20894
imp 20895 89
= 983 348
imp 20897 89
all 20898
imp 20899 89
imp 20900 89
imp 337 20901
imp 20902 89
imp 20903 89
all 20904
imp 20905 89
all 20906
spec 365 549 3122
spec 20907 542 20908
spec 20896 142 20909
* 753 17
+ 142 20911
= 20912 13198
imp 3708 13853
all 20914
all 20915
all 20916
imp 20917 12940
imp 20918 89
imp 20919 89
imp 896 20920
imp 20921 89
imp 20922 89
all 20923
imp 20924 89
imp 20925 89
all 20926
imp 20927 89
+ 17409 17
= 394 20929
imp 20930 89
imp 20928 20931
imp 20932 89
imp 20933 89
all 20934
* 1612 983
s 20936
= 184 20937
imp 20938 89
all 20939
imp 20940 89
* 1 20937
+ 20942 17
= 1066 20943
imp 20944 89
all 20945
imp 20946 89
imp 20947 89
imp 20941 20948
imp 20949 89
imp 7073 13759
all 20951
all 20952
all 20953
= 5004 7080
imp 20955 89
all 20956
imp 20957 89
+ 7085 549
= 17 20959
imp 20960 89
all 20961
imp 20962 89
imp 20963 89
imp 20958 20964
imp 20965 89
imp 20966 89
imp 20954 20967
imp 20968 89
imp 20969 89
imp 896 20970
imp 20971 89
imp 20972 89
all 20973
imp 20974 89
imp 20975 89
all 20976
imp 20977 89
imp 13545 13853
all 20979
all 20980
all 20981
= 5009 13554
imp 20983 89
all 20984
imp 20985 89
+ 13559 720
= 17 20987
imp 20988 89
all 20989
imp 20990 89
imp 20991 89
imp 20986 20992
imp 20993 89
imp 20994 89
imp 20982 20995
imp 20996 89
imp 20997 89
imp 896 20998
imp 20999 89
imp 21000 89
all 21001
imp 21002 89
imp 21003 89
all 21004
imp 21005 89
* 2997 1066
s 21007
= 7 21008
imp 21009 89
all 21010
imp 21011 89
* 1 21008
+ 21013 5
= 1346 21014
imp 21015 89
all 21016
imp 21017 89
imp 21018 89
imp 21012 21019
imp 21020 89
imp 10940 11036
imp 499 21022
imp 3283 21023
all 21024
all 21025
all 21026
imp 21027 3304
imp 21028 89
imp 21029 89
imp 896 21030
imp 21031 89
imp 21032 89
all 21033
imp 21034 89
imp 21035 89
all 21036
imp 21037 89
+ 8255 5
= 542 21039
imp 21040 89
imp 21038 21041
imp 21042 89
imp 21043 89
all 21044
imp 21045 89
imp 21021 21046
imp 21006 21047
imp 13615 21023
all 21049
all 21050
all 21051
imp 21052 13664
imp 21053 89
imp 21054 89
imp 896 21055
imp 21056 89
imp 21057 89
all 21058
imp 21059 89
imp 21060 89
all 21061
imp 21062 89
* 4959 1346
s 21064
= 7 21065
imp 21066 89
all 21067
imp 21068 89
* 1 21065
+ 21070 5
= 1537 21071
imp 21072 89
all 21073
imp 21074 89
imp 21075 89
imp 21069 21076
imp 21077 89
imp 11020 11113
imp 499 21079
imp 2590 21080
all 21081
all 21082
all 21083
imp 21084 2614
imp 21085 89
imp 21086 89
imp 896 21087
imp 21088 89
imp 21089 89
all 21090
imp 21091 89
imp 21092 89
all 21093
imp 21094 89
* 1 753
+ 21096 5
= 17 21097
imp 21098 89
imp 21095 21099
imp 21100 89
imp 21101 89
all 21102
imp 21103 89
imp 21078 21104
imp 21063 21105
all 21106
imp 975 21080
all 21108
all 21109
all 21110
imp 21111 1031
imp 21112 89
imp 21113 89
imp 896 21114
imp 21115 89
imp 21116 89
all 21117
imp 21118 89
imp 21119 89
all 21120
imp 21121 89
imp 11097 13984
imp 499 21123
imp 1059 21124
all 21125
all 21126
all 21127
imp 21128 1114
imp 21129 89
imp 21130 89
imp 896 21131
imp 21132 89
imp 21133 89
all 21134
imp 21135 89
imp 21136 89
all 21137
imp 21138 89
* 1 976
+ 21140 5
= 17 21141
imp 21142 89
imp 21139 21143
imp 21144 89
imp 21145 89
all 21146
imp 21147 89
imp 1604 21148
imp 21122 21149
all 21150
all 21151
imp 11097 1008
imp 499 21153
imp 975 21154
all 21155
all 21156
all 21157
imp 21158 1031
imp 21159 89
imp 21160 89
imp 896 21161
imp 21162 89
imp 21163 89
all 21164
imp 21165 89
imp 21166 89
all 21167
imp 21168 89
imp 1059 13953
all 21170
all 21171
all 21172
imp 21173 1114
imp 21174 89
imp 21175 89
imp 896 21176
imp 21177 89
imp 21178 89
all 21179
imp 21180 89
imp 21181 89
all 21182
imp 21183 89
imp 21184 1129
imp 21185 89
imp 21186 89
all 21187
imp 21188 89
imp 5729 21189
imp 21169 21190
all 21191
all 21192
all 21193
= 10460 985
imp 21195 89
all 21196
imp 21197 89
imp 21198 89
imp 982 21199
imp 21200 89
imp 21201 1008
imp 499 21202
imp 975 21203
all 21204
all 21205
all 21206
imp 21207 1031
imp 21208 89
imp 21209 89
imp 896 21210
imp 21211 89
imp 21212 89
all 21213
imp 21214 89
imp 21215 89
all 21216
imp 21217 89
= 3718 1048
imp 21219 89
all 21220
imp 21221 89
imp 21222 89
imp 1046 21223
imp 21224 89
= 10537 1068
imp 21226 89
all 21227
imp 21228 89
imp 21229 89
imp 1065 21230
imp 21231 89
imp 21232 1091
imp 499 21233
imp 1059 21234
all 21235
all 21236
all 21237
imp 21238 1114
imp 21239 89
imp 21240 89
imp 896 21241
imp 21242 89
imp 21243 89
all 21244
imp 21245 89
imp 21246 89
all 21247
imp 21248 89
imp 21249 1129
imp 21250 89
imp 21251 89
all 21252
imp 21253 89
imp 21225 21254
imp 21218 21255
all 21256
all 21257
all 21258
all 21259
spec 1141 983 3122
spec 21260 976 21261
spec 21194 542 21262
spec 21152 593 21263
spec 21107 142 21264
spec 21048 5 21265
mp 20978 21266 3122
mp 20950 21267 3122
* 976 127
+ 394 21269
= 21270 13229
imp 10940 14087
imp 499 21272
imp 3283 21273
all 21274
all 21275
all 21276
imp 21277 3304
imp 21278 89
imp 21279 89
imp 896 21280
imp 21281 89
imp 21282 89
all 21283
imp 21284 89
imp 21285 89
all 21286
imp 21287 89
* 1 983
+ 21289 127
= 394 21290
imp 21291 89
imp 21288 21292
imp 21293 89
imp 21294 89
all 21295
= 695 21008
imp 21297 89
all 21298
imp 21299 89
+ 21013 127
= 1346 21301
imp 21302 89
all 21303
imp 21304 89
imp 21305 89
imp 21300 21306
imp 21307 89
imp 13545 20335
all 21309
all 21310
all 21311
= 5004 13554
imp 21313 89
all 21314
imp 21315 89
+ 13559 549
= 17 21317
imp 21318 89
all 21319
imp 21320 89
imp 21321 89
imp 21316 21322
imp 21323 89
imp 21324 89
imp 21312 21325
imp 21326 89
imp 21327 89
imp 896 21328
imp 21329 89
imp 21330 89
all 21331
imp 21332 89
imp 21333 89
all 21334
imp 21335 89
imp 13615 21273
all 21337
all 21338
all 21339
= 5009 13622
imp 21341 89
all 21342
imp 21343 89
+ 13627 720
= 17 21345
imp 21346 89
all 21347
imp 21348 89
imp 21349 89
imp 21344 21350
imp 21351 89
imp 21352 89
imp 21340 21353
imp 21354 89
imp 21355 89
imp 896 21356
imp 21357 89
imp 21358 89
all 21359
imp 21360 89
imp 21361 89
all 21362
imp 21363 89
* 17 3793
+ 21365 5
s 21366
+ 21367 1
= 21368 922
imp 21369 89
all 21370
imp 21371 89
+ 927 21366
= 394 21373
imp 21374 89
all 21375
imp 21376 89
imp 21377 89
imp 21372 21378
imp 21379 89
imp 11020 21380
imp 499 21381
imp 2590 21382
all 21383
all 21384
all 21385
imp 21386 2614
imp 21387 89
imp 21388 89
imp 896 21389
imp 21390 89
imp 21391 89
all 21392
imp 21393 89
imp 21394 89
all 21395
imp 21396 89
* 1 1066
+ 21398 5
= 542 21399
imp 21400 89
imp 21397 21401
imp 21402 89
imp 21403 89
all 21404
imp 21405 89
imp 21078 21406
imp 21364 21407
imp 9099 21382
all 21409
all 21410
all 21411
imp 21412 13746
imp 21413 89
imp 21414 89
imp 896 21415
imp 21416 89
imp 21417 89
all 21418
imp 21419 89
imp 21420 89
all 21421
imp 21422 89
* 2404 1537
s 21424
= 7 21425
imp 21426 89
all 21427
imp 21428 89
* 1 21425
+ 21430 5
= 1595 21431
imp 21432 89
all 21433
imp 21434 89
imp 21435 89
imp 21429 21436
imp 21437 89
* 17 9990
+ 21439 5
s 21440
+ 21441 1
= 21442 922
imp 21443 89
all 21444
imp 21445 89
+ 927 21440
= 394 21447
imp 21448 89
all 21449
imp 21450 89
imp 21451 89
imp 21446 21452
imp 21453 89
imp 11097 21454
imp 499 21455
imp 3539 21456
all 21457
all 21458
all 21459
imp 21460 3561
imp 21461 89
imp 21462 89
imp 896 21463
imp 21464 89
imp 21465 89
all 21466
imp 21467 89
imp 21468 89
all 21469
imp 21470 89
* 1 1346
+ 21472 5
= 17 21473
imp 21474 89
imp 21471 21475
imp 21476 89
imp 21477 89
all 21478
imp 21479 89
imp 21438 21480
imp 21423 21481
all 21482
imp 975 21456
all 21484
all 21485
all 21486
imp 21487 1031
imp 21488 89
imp 21489 89
imp 896 21490
imp 21491 89
imp 21492 89
all 21493
imp 21494 89
imp 21495 89
all 21496
imp 21497 89
* 17 10213
+ 21499 5
s 21500
+ 21501 1
= 21502 922
imp 21503 89
all 21504
imp 21505 89
+ 927 21500
= 394 21507
imp 21508 89
all 21509
imp 21510 89
imp 21511 89
imp 21506 21512
imp 21513 89
imp 11233 21514
imp 499 21515
imp 1059 21516
all 21517
all 21518
all 21519
imp 21520 1114
imp 21521 89
imp 21522 89
imp 896 21523
imp 21524 89
imp 21525 89
all 21526
imp 21527 89
imp 21528 89
all 21529
imp 21530 89
* 1 1537
+ 21532 5
= 17 21533
imp 21534 89
imp 21531 21535
imp 21536 89
imp 21537 89
all 21538
imp 21539 89
imp 5729 21540
imp 21498 21541
all 21542
all 21543
imp 975 11235
all 21545
all 21546
all 21547
imp 21548 1031
imp 21549 89
imp 21550 89
imp 896 21551
imp 21552 89
imp 21553 89
all 21554
imp 21555 89
imp 21556 89
all 21557
imp 21558 89
imp 1059 14056
all 21560
all 21561
all 21562
imp 21563 1114
imp 21564 89
imp 21565 89
imp 896 21566
imp 21567 89
imp 21568 89
all 21569
imp 21570 89
imp 21571 89
all 21572
imp 21573 89
imp 21574 1129
imp 21575 89
imp 21576 89
all 21577
imp 21578 89
imp 9359 21579
imp 21559 21580
all 21581
all 21582
all 21583
= 10537 985
imp 21585 89
all 21586
imp 21587 89
imp 21588 89
imp 982 21589
imp 21590 89
imp 21591 1008
imp 499 21592
imp 975 21593
all 21594
all 21595
all 21596
imp 21597 1031
imp 21598 89
imp 21599 89
imp 896 21600
imp 21601 89
imp 21602 89
all 21603
imp 21604 89
imp 21605 89
all 21606
imp 21607 89
= 3793 1048
imp 21609 89
all 21610
imp 21611 89
imp 21612 89
imp 1046 21613
imp 21614 89
= 10606 1068
imp 21616 89
all 21617
imp 21618 89
imp 21619 89
imp 1065 21620
imp 21621 89
imp 21622 1091
imp 499 21623
imp 1059 21624
all 21625
all 21626
all 21627
imp 21628 1114
imp 21629 89
imp 21630 89
imp 896 21631
imp 21632 89
imp 21633 89
all 21634
imp 21635 89
imp 21636 89
all 21637
imp 21638 89
imp 21639 1129
imp 21640 89
imp 21641 89
all 21642
imp 21643 89
imp 21615 21644
imp 21608 21645
all 21646
all 21647
all 21648
all 21649
spec 1141 1066 3122
spec 21650 983 21651
spec 21584 976 21652
spec 21544 1098 21653
spec 21483 142 21654
spec 21408 17 21655
mp 21336 21656 3122
mp 21308 21657 3122
* 983 142
+ 542 21659
+ 394 17683
= 21660 21661
imp 5523 20304
all 21663
all 21664
all 21665
imp 21666 4206
imp 21667 89
imp 21668 89
imp 896 21669
imp 21670 89
imp 21671 89
all 21672
imp 21673 89
imp 21674 89
all 21675
imp 21676 89
+ 21096 127
= 394 21678
imp 21679 89
imp 21677 21680
imp 21681 89
imp 21682 89
all 21683
* 971 976
s 21685
= 695 21686
imp 21687 89
all 21688
imp 21689 89
* 1 21686
+ 21691 127
= 983 21692
imp 21693 89
all 21694
imp 21695 89
imp 21696 89
imp 21690 21697
imp 21698 89
imp 3283 20261
all 21700
all 21701
all 21702
= 5004 3290
imp 21704 89
all 21705
imp 21706 89
+ 3295 549
= 17 21708
imp 21709 89
all 21710
imp 21711 89
imp 21712 89
imp 21707 21713
imp 21714 89
imp 21715 89
imp 21703 21716
imp 21717 89
imp 21718 89
imp 896 21719
imp 21720 89
imp 21721 89
all 21722
imp 21723 89
imp 21724 89
all 21725
imp 21726 89
imp 2590 20304
all 21728
all 21729
all 21730
= 5009 2600
imp 21732 89
all 21733
imp 21734 89
+ 2605 720
= 17 21736
imp 21737 89
all 21738
imp 21739 89
imp 21740 89
imp 21735 21741
imp 21742 89
imp 21743 89
imp 21731 21744
imp 21745 89
imp 21746 89
imp 896 21747
imp 21748 89
imp 21749 89
all 21750
imp 21751 89
imp 21752 89
all 21753
imp 21754 89
* 1584 983
s 21756
= 7 21757
imp 21758 89
all 21759
imp 21760 89
* 1 21757
+ 21762 5
= 1066 21763
imp 21764 89
all 21765
imp 21766 89
imp 21767 89
imp 21761 21768
imp 21769 89
imp 5585 20335
all 21771
all 21772
all 21773
imp 21774 4304
imp 21775 89
imp 21776 89
imp 896 21777
imp 21778 89
imp 21779 89
all 21780
imp 21781 89
imp 21782 89
all 21783
imp 21784 89
= 542 21141
imp 21786 89
imp 21785 21787
imp 21788 89
imp 21789 89
all 21790
imp 21791 89
imp 21770 21792
imp 21755 21793
imp 3539 20335
all 21795
all 21796
all 21797
= 592 3547
imp 21799 89
all 21800
imp 21801 89
+ 3552 142
= 17 21803
imp 21804 89
all 21805
imp 21806 89
imp 21807 89
imp 21802 21808
imp 21809 89
imp 21810 89
imp 21798 21811
imp 21812 89
imp 21813 89
imp 896 21814
imp 21815 89
imp 21816 89
all 21817
imp 21818 89
imp 21819 89
all 21820
imp 21821 89
* 2985 1066
s 21823
= 7 21824
imp 21825 89
all 21826
imp 21827 89
* 1 21824
+ 21829 5
= 1346 21830
imp 21831 89
all 21832
imp 21833 89
imp 21834 89
imp 21828 21835
imp 21836 89
= 695 3635
imp 21838 89
all 21839
imp 21840 89
imp 21841 21273
all 21842
all 21843
all 21844
imp 21845 4396
imp 21846 89
imp 21847 89
imp 896 21848
imp 21849 89
imp 21850 89
all 21851
imp 21852 89
imp 21853 89
all 21854
imp 21855 89
+ 21289 5
= 17 21857
imp 21858 89
imp 21856 21859
imp 21860 89
imp 21861 89
all 21862
imp 21863 89
imp 21837 21864
imp 21822 21865
all 21866
imp 975 21273
all 21868
all 21869
all 21870
imp 21871 1031
imp 21872 89
imp 21873 89
imp 896 21874
imp 21875 89
imp 21876 89
all 21877
imp 21878 89
imp 21879 89
all 21880
imp 21881 89
imp 1059 21382
all 21883
all 21884
all 21885
imp 21886 1114
imp 21887 89
imp 21888 89
imp 896 21889
imp 21890 89
imp 21891 89
all 21892
imp 21893 89
imp 21894 89
all 21895
imp 21896 89
= 17 21399
imp 21898 89
imp 21897 21899
imp 21900 89
imp 21901 89
all 21902
imp 21903 89
imp 1546 21904
imp 21882 21905
all 21906
all 21907
imp 11020 1008
imp 499 21909
imp 975 21910
all 21911
all 21912
all 21913
imp 21914 1031
imp 21915 89
imp 21916 89
imp 896 21917
imp 21918 89
imp 21919 89
all 21920
imp 21921 89
imp 21922 89
all 21923
imp 21924 89
imp 1059 13884
all 21926
all 21927
all 21928
imp 21929 1114
imp 21930 89
imp 21931 89
imp 896 21932
imp 21933 89
imp 21934 89
all 21935
imp 21936 89
imp 21937 89
all 21938
imp 21939 89
imp 21940 1129
imp 21941 89
imp 21942 89
all 21943
imp 21944 89
imp 1604 21945
imp 21925 21946
all 21947
all 21948
all 21949
= 10361 985
imp 21951 89
all 21952
imp 21953 89
imp 21954 89
imp 982 21955
imp 21956 89
imp 21957 1008
imp 499 21958
imp 975 21959
all 21960
all 21961
all 21962
imp 21963 1031
imp 21964 89
imp 21965 89
imp 896 21966
imp 21967 89
imp 21968 89
all 21969
imp 21970 89
imp 21971 89
all 21972
imp 21973 89
= 3635 1048
imp 21975 89
all 21976
imp 21977 89
imp 21978 89
imp 1046 21979
imp 21980 89
= 10460 1068
imp 21982 89
all 21983
imp 21984 89
imp 21985 89
imp 1065 21986
imp 21987 89
imp 21988 1091
imp 499 21989
imp 1059 21990
all 21991
all 21992
all 21993
imp 21994 1114
imp 21995 89
imp 21996 89
imp 896 21997
imp 21998 89
imp 21999 89
all 22000
imp 22001 89
imp 22002 89
all 22003
imp 22004 89
imp 22005 1129
imp 22006 89
imp 22007 89
all 22008
imp 22009 89
imp 21981 22010
imp 21974 22011
all 22012
all 22013
all 22014
all 22015
spec 1141 976 3122
spec 22016 753 22017
spec 21950 720 22018
spec 21908 549 22019
spec 21867 142 22020
spec 21794 17 22021
mp 21727 22022 3122
mp 21699 22023 3122
* 1066 394
+ 549 22025
* 753 394
+ 542 22027
= 22026 22028
+ 5 4851
= 13323 22030
* 1346 542
+ 720 22032
= 22033 1
+ 993 142
* 1066 21097
+ 22035 22036
* 127 976
+ 22038 394
+ 5238 17
* 1346 22040
+ 22039 22041
= 22042 1
* 5 1066
+ 22044 142
* 753 21097
+ 22045 22046
* 976 542
+ 549 22048
= 1 22049
+ 1 22048
+ 1640 394
* 976 22040
+ 22052 22053
= 22051 22054
subst 2936 542 22045 3122 12015
+ 22052 12108
= 22057 22054
refl 394
law 22059
subst 810 394 21678 3122 22060
+ 5238 1
* 976 22062
+ 22052 22063
= 22064 22054
subst 792 127 5 3122 5404
refl 22047
law 22067
subst 22065 5 127 22066 22068
subst 22058 21678 394 22061 22069
subst 22055 22045 542 22056 22070
refl 22028
law 22072
subst 22050 22028 22047 22071 22073
* 13323 753
+ 142 10330
+ 22075 22076
+ 127 10251
* 22078 976
* 1346 17
+ 394 22080
+ 22079 22081
= 22082 1
* 22030 753
+ 22084 22076
* 12107 976
+ 22086 22081
= 22087 1
* 753 753
* 1 22089
+ 5186 22045
+ 22090 22091
= 1 22054
= 22054 1
+ 22090 5186
+ 22045 22095
* 976 976
* 5 22097
+ 22098 1076
+ 22052 22099
= 22100 1
+ 5186 142
+ 22090 22102
+ 22044 22103
+ 1076 394
+ 22098 22105
+ 1640 22106
= 22107 1
+ 22044 22102
+ 22090 22109
+ 1640 22105
+ 22098 22111
+ 22098 1
= 22112 22113
+ 1076 1
+ 1640 22115
+ 1640 1
+ 1076 22117
= 22116 22118
* 127 1537
+ 22120 8
+ 22120 1
+ 5 22122
= 22121 22123
all 22124
spec 34 22044 3122
spec 22125 5186 22126
spec 22119 142 22127
refl 22110
law 22129
subst 22114 22109 22091 22128 22130
+ 1640 22113
+ 22098 22117
= 22132 22133
spec 22125 22090 22126
spec 22134 22102 22135
subst 22108 22110 22092 22131 22136
+ 142 22095
+ 22044 22138
+ 394 22099
+ 1640 22140
= 22141 22117
= 22140 1
+ 142 5186
+ 22090 22144
+ 394 1076
+ 22098 22146
= 22147 22113
spec 14762 5186 14763
refl 22145
law 22150
subst 22148 22144 22102 22149 22151
+ 394 22113
+ 22098 14761
= 22153 22154
spec 17728 22090 17729
spec 22155 5186 22156
subst 22143 22145 22103 22152 22157
refl 22139
law 22159
subst 22142 22138 22103 22158 22160
+ 22052 1
+ 1640 14761
= 22162 22163
+ 22120 5
+ 22165 1
= 22166 22121
all 22167
spec 23 22044 3122
spec 22168 142 22169
spec 22164 22095 22170
subst 22101 22139 22104 22161 22171
subst 22101 22104 22092 22137 22172
= 22054 22162
= 22053 1
* 753 21096
+ 22176 9828
* 976 5238
* 976 17
+ 22178 22179
= 22180 1
+ 22090 9828
+ 22098 22179
= 22183 22113
= 12108 21140
spec 66 753 3122
spec 22185 5 22186
refl 22182
law 22188
subst 22184 9828 5186 22187 22189
+ 1 22179
= 22180 22191
= 22178 1
* 21096 753
* 5238 1
* 5 12108
= 22195 22196
spec 85 753 15630
spec 22197 753 22198
* 4851 753
* 12106 976
= 22201 21140
spec 22185 1 22186
refl 22200
law 22204
subst 22202 4851 21096 22203 22205
= 1 22201
* 12106 1
* 976 59
= 22208 22209
* 10284 1
* 983 59
= 22211 22212
all 22213
spec 86 753 3122
spec 22214 1 22215
spec 22210 753 22216
subst 22207 22200 22176 22217 22205
subst 22193 22200 22194 22206 22218
subst 22193 22194 22090 22199 22219
refl 22177
law 22221
subst 22192 22176 22090 22220 22222
subst 22181 22182 22095 22190 22223
+ 22178 12108
= 22063 22225
* 983 8
+ 10284 10286
= 22227 22228
all 22229
spec 74 753 3122
spec 22230 21096 22231
spec 22226 5 22232
subst 22175 22177 22095 22224 22233
subst 22174 22046 22095 22234 22068
subst 22094 22096 22092 22173 22235
subst 22093 22047 22092 22236 22068
+ 22095 22045
+ 22099 1
+ 22098 22115
= 22239 22240
* 983 983
* 17 22242
+ 22243 5
+ 22244 1
+ 22243 8
= 22245 22246
all 22247
spec 23 22090 3122
spec 22248 5186 22249
spec 22241 22045 22250
+ 22095 22076
+ 22099 22081
= 22253 22239
= 22081 1
+ 142 22044
spec 14762 22044 14763
= 22081 14761
= 10253 21472
spec 66 1066 3122
spec 22259 5 22260
refl 22076
law 22262
subst 22258 10330 22044 22261 22263
subst 22255 22256 22045 22257 22264
refl 22252
law 22266
subst 22254 22076 22045 22265 22267
+ 1 22081
= 22087 22269
= 22086 1
* 21097 753
* 22040 976
= 22273 1
+ 22194 5186
* 5238 976
+ 22276 1076
+ 1 1076
= 22277 22278
refl 22275
law 22280
subst 22279 22194 22090 22199 22281
* 22040 1
+ 22195 70
= 22283 22284
* 1357 1
* 1356 1
+ 22287 59
= 22286 22288
all 22289
spec 80 21096 3122
spec 22290 5 22291
spec 22285 753 22292
subst 22274 22275 22095 22282 22293
= 22086 21140
= 12107 1
+ 5 21096
spec 16387 21096 16388
= 12107 25
refl 22030
law 22300
subst 22299 4851 21096 22203 22301
subst 22296 22297 21097 22298 22302
refl 22084
law 22304
subst 22295 22030 21097 22303 22305
subst 22271 22272 22095 22294 22306
refl 22085
law 22308
subst 22270 22084 22095 22307 22309
subst 22088 22252 22238 22268 22310
subst 22088 22238 22092 22251 22311
subst 22088 22092 22047 22237 22312
+ 21140 22081
= 22082 22314
refl 22077
law 22316
subst 22315 13323 22030 3122 22317
subst 22083 22085 22047 22313 22318
* 753 1066
* 1 22320
+ 22044 22035
+ 22321 22322
= 1 22082
+ 22321 993
+ 22325 22045
* 976 1346
* 5 22327
+ 22328 22038
+ 22329 22052
= 22330 1
+ 993 22045
+ 22321 22332
+ 22038 22052
+ 22328 22334
+ 22328 1
= 22335 22336
+ 22038 22117
+ 22038 1
+ 1640 22339
= 22338 22340
* 142 983
+ 22342 8
+ 22342 1
+ 5 22344
= 22343 22345
all 22346
spec 34 993 3122
spec 22347 22044 22348
spec 22341 142 22349
refl 22333
law 22351
subst 22337 22332 22322 22350 22352
+ 22329 1
+ 22328 22339
= 22354 22355
* 983 1537
* 17 22357
+ 22358 5
+ 22359 1
+ 22358 8
= 22360 22361
all 22362
spec 23 22321 3122
spec 22363 993 22364
spec 22356 22045 22365
subst 22331 22333 22323 22353 22366
+ 22325 22076
+ 22329 22081
= 22369 22354
refl 22368
law 22371
subst 22370 22076 22045 22265 22372
= 22082 22269
= 22079 1
+ 21398 17
* 22376 753
* 5 1346
+ 22378 127
* 22379 976
= 22380 1
* 21398 753
+ 22382 993
* 22378 976
+ 22384 22038
+ 1 22038
= 22385 22386
= 22384 1
* 1066 753
* 1 22389
* 1346 976
* 5 22391
= 22392 59
spec 22259 753 22260
refl 22390
law 22395
subst 22393 22389 22320 22394 22396
* 22378 1
* 5 10253
= 22398 22399
spec 85 1066 15630
spec 22400 753 22401
subst 22388 22390 22321 22397 22402
refl 22383
law 22404
subst 22387 22382 22321 22403 22405
* 22379 1
+ 22398 268
= 22407 22408
* 11022 1
* 11021 1
+ 22411 59
= 22410 22412
all 22413
spec 80 21398 3122
spec 22414 17 22415
spec 22409 753 22416
subst 22381 22383 22325 22406 22417
= 22079 21140
= 22078 1
+ 17 21398
spec 17769 21398 17770
= 22078 128
spec 22259 1 22260
refl 13323
law 22425
subst 22423 10332 21398 22424 22426
subst 22420 22421 22376 22422 22427
refl 22075
law 22429
subst 22419 13323 22376 22428 22430
subst 22375 22377 22325 22418 22431
subst 22374 22075 22325 22432 22317
subst 22083 22368 22326 22373 22433
subst 22083 22326 22323 22367 22434
subst 22324 22077 22323 22435 22317
+ 22321 22044
+ 22035 22437
+ 22328 1640
+ 22039 22439
= 22440 1
+ 22321 22045
+ 993 22442
+ 22328 22052
+ 22038 22444
= 22445 1
+ 22038 22336
= 22447 22355
spec 22347 22321 22348
spec 22448 22045 22449
subst 22446 22333 22323 22353 22450
+ 142 22437
+ 993 22452
+ 394 22439
+ 22038 22454
= 22455 22339
= 22454 1
+ 22321 22256
+ 394 1640
+ 22328 22459
= 22460 22336
refl 22458
law 22462
subst 22461 22256 22045 22257 22463
+ 394 22336
+ 22328 14761
= 22465 22466
spec 17728 22321 17729
spec 22467 22044 22468
subst 22457 22458 22442 22464 22469
refl 22453
law 22471
subst 22456 22452 22442 22470 22472
+ 22039 1
+ 22038 14761
= 22474 22475
+ 22342 5
+ 22477 1
= 22478 22343
all 22479
spec 23 993 3122
spec 22480 142 22481
spec 22476 22437 22482
subst 22441 22453 22443 22473 22483
subst 22441 22443 22323 22451 22484
= 22042 22474
= 22041 1
* 1066 21096
+ 22488 10330
* 1346 5238
+ 22490 22080
= 22491 1
+ 22321 10330
+ 22328 22080
= 22494 22336
refl 22493
law 22496
subst 22495 10330 22044 22261 22497
+ 1 22080
= 22491 22499
= 22490 1
* 10332 753
* 10251 976
= 22503 21140
refl 22502
law 22505
subst 22504 10332 21398 22424 22506
= 1 22503
* 10251 1
* 1346 59
= 22509 22510
* 10399 1
* 1537 59
= 22512 22513
all 22514
spec 86 1066 3122
spec 22515 1 22516
spec 22511 753 22517
subst 22508 22502 22488 22518 22506
subst 22501 22502 22382 22507 22519
subst 22501 22382 22390 22402 22520
subst 22501 22390 22321 22397 22521
refl 22489
law 22523
subst 22500 22488 22321 22522 22524
subst 22492 22493 22437 22498 22525
* 1346 22062
+ 22490 10253
= 22527 22528
* 1537 8
+ 10399 10401
= 22530 22531
all 22532
spec 74 1066 3122
spec 22533 21096 22534
spec 22529 5 22535
subst 22487 22489 22437 22526 22536
refl 22037
law 22538
subst 22486 22036 22437 22537 22539
subst 22043 22438 22323 22485 22540
subst 22043 22323 22077 22436 22541
subst 22043 22077 22047 22319 22542
subst 22043 22047 22028 22074 22543
+ 1 22032
= 22545 22042
subst 3935 549 22035 3122 5483
+ 22039 10253
= 22548 22042
+ 22039 22527
= 22550 22042
subst 22551 5 127 22066 22539
subst 22549 21678 394 22061 22552
subst 22546 22035 549 22547 22553
subst 22034 22037 22028 22544 22554
intro 22555
= 592 2600
imp 22557 89
all 22558
imp 22559 89
+ 2605 142
= 17 22561
imp 22562 89
all 22563
imp 22564 89
imp 22565 89
imp 22560 22566
imp 22567 89
imp 22568 89
imp 21386 22569
imp 22570 89
imp 22571 89
imp 896 22572
imp 22573 89
imp 22574 89
all 22575
imp 22576 89
imp 22577 89
all 22578
imp 22579 89
= 1611 2600
imp 22581 89
all 22582
imp 22583 89
+ 2605 394
= 17 22585
imp 22586 89
all 22587
imp 22588 89
imp 22589 89
imp 22584 22590
imp 22591 89
imp 22592 89
imp 21084 22593
imp 22594 89
imp 22595 89
imp 896 22596
imp 22597 89
imp 22598 89
all 22599
imp 22600 89
imp 22601 89
all 22602
imp 22603 89
imp 3539 21124
all 22605
all 22606
all 22607
= 7199 3547
imp 22609 89
all 22610
imp 22611 89
+ 3552 542
= 17 22613
imp 22614 89
all 22615
imp 22616 89
imp 22617 89
imp 22612 22618
imp 22619 89
imp 22620 89
imp 22608 22621
imp 22622 89
imp 22623 89
imp 896 22624
imp 22625 89
imp 22626 89
all 22627
imp 22628 89
imp 22629 89
all 22630
imp 22631 89
= 1611 3547
imp 22633 89
all 22634
imp 22635 89
+ 3552 394
= 17 22637
imp 22638 89
all 22639
imp 22640 89
imp 22641 89
imp 22636 22642
imp 22643 89
imp 22644 89
imp 21460 22645
imp 22646 89
imp 22647 89
imp 896 22648
imp 22649 89
imp 22650 89
all 22651
imp 22652 89
imp 22653 89
all 22654
imp 22655 89
+ 127 10253
= 22657 13000
imp 21785 22658
imp 22656 22659
imp 22632 22660
imp 11233 14087
imp 499 22662
imp 3640 22663
all 22664
all 22665
all 22666
= 5004 3649
imp 22668 89
all 22669
imp 22670 89
+ 3654 549
= 17 22672
imp 22673 89
all 22674
imp 22675 89
imp 22676 89
imp 22671 22677
imp 22678 89
imp 22679 89
imp 22667 22680
imp 22681 89
imp 22682 89
imp 896 22683
imp 22684 89
imp 22685 89
all 22686
imp 22687 89
imp 22688 89
all 22689
imp 22690 89
imp 3640 21516
all 22692
all 22693
all 22694
= 592 3649
imp 22696 89
all 22697
imp 22698 89
+ 3654 142
= 17 22700
imp 22701 89
all 22702
imp 22703 89
imp 22704 89
imp 22699 22705
imp 22706 89
imp 22707 89
imp 22695 22708
imp 22709 89
imp 22710 89
imp 896 22711
imp 22712 89
imp 22713 89
all 22714
imp 22715 89
imp 22716 89
all 22717
imp 22718 89
+ 142 10401
+ 5 10286
= 22720 22721
imp 21856 22722
imp 22719 22723
imp 22691 22724
all 22725
imp 11360 21380
imp 499 22727
imp 3723 22728
all 22729
all 22730
all 22731
= 1611 3739
imp 22733 89
all 22734
imp 22735 89
+ 3744 394
= 17 22737
imp 22738 89
all 22739
imp 22740 89
imp 22741 89
imp 22736 22742
imp 22743 89
imp 22744 89
imp 22732 22745
imp 22746 89
imp 22747 89
imp 896 22748
imp 22749 89
imp 22750 89
all 22751
imp 22752 89
imp 22753 89
all 22754
imp 22755 89
* 17 10361
+ 22757 5
s 22758
+ 22759 1
= 22760 922
imp 22761 89
all 22762
imp 22763 89
+ 927 22758
= 394 22765
imp 22766 89
all 22767
imp 22768 89
imp 22769 89
imp 22764 22770
imp 22771 89
imp 11360 22772
imp 499 22773
imp 3723 22774
all 22775
all 22776
all 22777
= 592 3739
imp 22779 89
all 22780
imp 22781 89
+ 3744 142
= 17 22783
imp 22784 89
all 22785
imp 22786 89
imp 22787 89
imp 22782 22788
imp 22789 89
imp 22790 89
imp 22778 22791
imp 22792 89
imp 22793 89
imp 896 22794
imp 22795 89
imp 22796 89
all 22797
imp 22798 89
imp 22799 89
all 22800
imp 22801 89
= 695 3718
imp 22803 89
all 22804
imp 22805 89
imp 22806 21382
all 22807
all 22808
all 22809
imp 22810 4499
imp 22811 89
imp 22812 89
imp 896 22813
imp 22814 89
imp 22815 89
all 22816
imp 22817 89
imp 22818 89
all 22819
imp 22820 89
+ 17 10501
+ 5 10332
= 22822 22823
imp 22821 22824
imp 22802 22825
imp 22756 22826
all 22827
all 22828
imp 1302 21516
all 22830
all 22831
all 22832
imp 22833 1323
imp 22834 89
imp 22835 89
imp 896 22836
imp 22837 89
imp 22838 89
all 22839
imp 22840 89
imp 22841 89
all 22842
imp 22843 89
imp 10855 22844
imp 5947 22845
all 22846
all 22847
imp 975 22774
all 22849
all 22850
all 22851
imp 22852 6637
imp 22853 89
imp 22854 89
imp 896 22855
imp 22856 89
imp 22857 89
all 22858
imp 22859 89
imp 22860 89
all 22861
imp 22862 89
imp 1604 22863
imp 3708 22864
* 183 1595
s 22866
= 7 22867
imp 22868 89
all 22869
imp 22870 89
* 1 22867
+ 22872 5
= 3635 22873
imp 22874 89
all 22875
imp 22876 89
imp 22877 89
imp 22871 22878
imp 22879 89
* 17 10460
+ 22881 5
s 22882
+ 22883 1
= 22884 922
imp 22885 89
all 22886
imp 22887 89
+ 927 22882
= 394 22889
imp 22890 89
all 22891
imp 22892 89
imp 22893 89
imp 22888 22894
imp 22895 89
imp 11481 22896
imp 499 22897
imp 1302 22898
all 22899
all 22900
all 22901
imp 22902 1323
imp 22903 89
imp 22904 89
imp 896 22905
imp 22906 89
imp 22907 89
all 22908
imp 22909 89
imp 22910 89
all 22911
imp 22912 89
imp 22880 22913
imp 3787 22914
all 22915
spec 22916 5 3122
spec 22865 1 22917
+ 983 1
= 22919 2597
imp 22920 89
all 22921
imp 22922 89
= 695 1066
imp 22924 89
all 22925
imp 22926 89
+ 1066 1
= 22928 5
imp 22929 89
all 22930
imp 22931 89
imp 22932 4994
imp 22927 22933
spec 7622 976 7623
spec 22934 2985 22935
mp 5947 22936 3122
+ 2597 1
= 22938 2597
imp 22939 89
all 22940
imp 22941 89
= 22928 3544
imp 22943 89
all 22944
imp 22945 89
+ 3544 1
= 22947 5
imp 22948 89
all 22949
imp 22950 89
imp 22951 22932
imp 22946 22952
+ 1346 1
= 22954 17
imp 22955 89
all 22956
imp 22957 89
= 22954 5
imp 22959 89
all 22960
imp 22961 89
imp 123 22962
imp 22958 22963
all 22964
spec 140 976 3122
spec 22965 2985 22966
spec 22953 2985 22967
spec 117 976 3122
mp 22923 22968 22969
spec 107 2985 3122
mp 22942 22970 22971
mp 22923 22937 22972
mp 3629 22918 22973
mp 10855 22974 3122
intro 22975
intro 22976
gen 22977
gen 22978
mp 22848 3122 22979
spec 22829 17 22980
spec 22726 5 22981
spec 22661 1 22982
mp 22604 22983 3122
mp 22580 22984 3122
mp 21677 22985 3122
mp 22031 22556 22986
intro 22987
= 7199 2600
imp 22989 89
all 22990
imp 22991 89
+ 2605 542
= 17 22993
imp 22994 89
all 22995
imp 22996 89
imp 22997 89
imp 22992 22998
imp 22999 89
imp 23000 89
imp 21386 23001
imp 23002 89
imp 23003 89
imp 896 23004
imp 23005 89
imp 23006 89
all 23007
imp 23008 89
imp 23009 89
all 23010
imp 23011 89
= 5004 3547
imp 23013 89
all 23014
imp 23015 89
+ 3552 549
= 17 23017
imp 23018 89
all 23019
imp 23020 89
imp 23021 89
imp 23016 23022
imp 23023 89
imp 23024 89
imp 21460 23025
imp 23026 89
imp 23027 89
imp 896 23028
imp 23029 89
imp 23030 89
all 23031
imp 23032 89
imp 23033 89
all 23034
imp 23035 89
imp 21471 7699
imp 23036 23037
imp 22695 3663
imp 23039 89
imp 23040 89
imp 896 23041
imp 23042 89
imp 23043 89
all 23044
imp 23045 89
imp 23046 89
all 23047
imp 23048 89
imp 23049 119
imp 22719 23050
all 23051
imp 1146 22774
all 23053
all 23054
all 23055
imp 23056 1166
imp 23057 89
imp 23058 89
imp 896 23059
imp 23060 89
imp 23061 89
all 23062
imp 23063 89
imp 23064 89
all 23065
imp 23066 89
imp 23056 1190
imp 23068 89
imp 23069 89
imp 896 23070
imp 23071 89
imp 23072 89
all 23073
imp 23074 89
imp 23075 89
all 23076
imp 23077 89
imp 23078 119
imp 23067 23079
all 23080
all 23081
imp 1146 11483
all 23083
all 23084
all 23085
imp 23086 1166
imp 23087 89
imp 23088 89
imp 896 23089
imp 23090 89
imp 23091 89
all 23092
imp 23093 89
imp 23094 89
all 23095
imp 23096 89
imp 23086 1190
imp 23098 89
imp 23099 89
imp 896 23100
imp 23101 89
imp 23102 89
all 23103
imp 23104 89
imp 23105 89
all 23106
imp 23107 89
imp 23108 119
imp 23097 23109
all 23110
all 23111
all 23112
= 10672 985
imp 23114 89
all 23115
imp 23116 89
imp 23117 89
imp 982 23118
imp 23119 89
imp 23120 1008
imp 499 23121
imp 1146 23122
all 23123
all 23124
all 23125
imp 23126 1166
imp 23127 89
imp 23128 89
imp 896 23129
imp 23130 89
imp 23131 89
all 23132
imp 23133 89
imp 23134 89
all 23135
imp 23136 89
imp 23126 1190
imp 23138 89
imp 23139 89
imp 896 23140
imp 23141 89
imp 23142 89
all 23143
imp 23144 89
imp 23145 89
all 23146
imp 23147 89
imp 23148 119
imp 23137 23149
all 23150
all 23151
all 23152
all 23153
spec 1208 1537 3122
spec 23154 1346 23155
spec 23113 1066 23156
spec 23082 971 23157
spec 23052 127 23158
spec 23038 5 23159
= 592 21757
imp 23161 89
all 23162
imp 23163 89
+ 21762 142
= 1066 23165
imp 23166 89
all 23167
imp 23168 89
imp 23169 89
imp 23164 23170
imp 23171 89
+ 2985 1
= 23173 2985
imp 23174 89
all 23175
imp 23176 89
imp 21837 21471
imp 23177 23178
imp 3629 22845
all 23180
spec 23181 720 3122
spec 23179 127 23182
spec 107 971 3122
mp 5432 23183 23184
mp 23172 23185 3122
mp 23012 23160 23186
mp 22580 23187 3122
mp 2089 22988 23188
intro 23189
mp 21679 3122 3122
intro 23191
intro 23192
mp 21681 3122 23193
intro 23194
dne 23195
mp 21679 23190 23196
intro 23197
mp 21677 3122 3122
intro 23199
intro 23200
mp 21681 3122 23201
intro 23202
dne 23203
mp 21677 23198 23204
intro 23205
mp 21682 23206 3122
mp 22029 3122 23207
intro 23208
gen 23209
mp 21684 22024 23210
intro 23211
dne 23212
intro 23213
mp 21291 3122 3122
intro 23215
intro 23216
mp 21293 3122 23217
intro 23218
dne 23219
mp 21291 23214 23220
intro 23221
mp 21288 3122 3122
intro 23223
intro 23224
mp 21293 3122 23225
intro 23226
dne 23227
mp 21288 23222 23228
intro 23229
mp 21294 23230 3122
mp 21662 3122 23231
intro 23232
gen 23233
mp 21296 21658 23234
intro 23235
dne 23236
intro 23237
mp 20930 3122 3122
intro 23239
intro 23240
mp 20932 3122 23241
intro 23242
dne 23243
mp 20930 23238 23244
intro 23245
mp 20928 3122 3122
intro 23247
intro 23248
mp 20932 3122 23249
intro 23250
dne 23251
mp 20928 23246 23252
intro 23253
mp 20933 23254 3122
mp 21271 3122 23255
intro 23256
gen 23257
mp 20935 21268 23258
intro 23259
dne 23260
mp 20913 3122 23261
intro 23262
gen 23263
mp 20893 20910 23264
intro 23265
dne 23266
mp 20876 3122 23267
intro 23268
gen 23269
mp 20858 20875 23270
intro 23271
dne 23272
intro 23273
intro 23274
intro 23275
gen 23276
gen 23277
gen 23278
intro 23279
intro 23280
gen 23281
mp 20065 20841 23282
gen 23283
gen 23284
gen 23285
gen 23286
gen 23287
gen 23288
mp 1704 19999 23289
intro 23290
imp 18252 1486
all 23292
imp 838 1504
all 23294
all 23295
imp 23296 89
all 23297
imp 23298 89
imp 23299 89
all 23300
imp 23301 89
imp 23293 23302
imp 1514 23303
all 23304
= 7 0
imp 23306 89
all 23307
imp 23308 89
= 7 2705
imp 23310 89
all 23311
imp 23312 89
+ 2710 5
= 142 23314
imp 23315 89
all 23316
imp 23317 89
imp 23318 89
imp 23313 23319
imp 23320 89
imp 23321 89
all 23322
imp 23323 89
imp 23309 23324
all 23325
= 7 8204
imp 23327 89
all 23328
imp 23329 89
+ 8209 5
= 542 23331
imp 23332 89
all 23333
imp 23334 89
imp 23335 89
imp 23330 23336
imp 23337 89
imp 355 23338
imp 2700 23339
all 23340
all 23341
imp 23342 89
all 23343
imp 23344 89
imp 23345 89
all 23346
imp 23347 89
imp 23326 23348
ind 1514
= 0 348
imp 23351 89
all 23352
imp 23353 89
imp 23354 89
imp 337 23355
imp 23356 89
imp 23357 1483
imp 2700 23358
all 23359
all 23360
imp 23361 89
all 23362
imp 23363 89
spec 23346 0 3122
* 183 0
s 23366
= 7 23367
imp 23368 89
all 23369
imp 23370 89
* 1 23367
+ 23372 5
= 0 23373
imp 23374 89
all 23375
imp 23376 89
imp 23377 89
imp 23371 23378
imp 23379 89
imp 23380 23321
imp 2700 23381
all 23382
all 23383
spec 23362 0 3122
mp 23384 23385 8966
intro 23386
mp 23364 23365 23387
intro 23388
intro 23389
mp 23349 23350 23390
imp 23338 89
all 23392
imp 23393 89
imp 317 23394
spec 23395 1 3122
imp 136 201
imp 770 23397
spec 15888 5 15889
spec 23398 6 23399
mp 409 23400 3122
mp 18994 23401 19011
mp 18252 23396 23402
intro 23403
gen 23404
mp 1488 3122 23405
imp 355 10076
imp 2769 23407
all 23408
all 23409
imp 23410 89
all 23411
imp 23412 89
imp 23413 89
all 23414
imp 23415 89
imp 355 10096
imp 2934 23417
all 23418
all 23419
imp 23420 89
all 23421
imp 23422 89
imp 23423 89
all 23424
imp 23425 89
* 1307 394
s 23427
= 7 23428
imp 23429 89
all 23430
imp 23431 89
* 1 23428
+ 23433 5
= 542 23434
imp 23435 89
all 23436
imp 23437 89
imp 23438 89
imp 23432 23439
imp 23440 89
imp 23441 89
all 23442
= 695 313
imp 23444 89
all 23445
imp 23446 89
imp 1503 89
all 23448
imp 23449 89
imp 3262 23450
spec 23451 17 3122
mp 23447 23452 6047
imp 2585 10052
all 23454
all 23455
imp 23456 89
all 23457
imp 23458 89
imp 23459 89
all 23460
imp 23461 89
imp 3161 8049
all 23463
all 23464
imp 23465 89
imp 1113 23466
imp 23467 89
imp 23468 89
all 23469
imp 23470 89
imp 23471 89
all 23472
imp 2954 730
all 23474
all 23475
imp 23476 89
imp 2972 23477
imp 23478 89
imp 23479 89
all 23480
imp 23481 89
imp 23482 89
all 23483
imp 23484 89
imp 762 355
imp 713 23486
all 23487
all 23488
imp 23489 89
imp 709 23490
imp 23491 89
imp 23492 89
all 23493
imp 23494 89
imp 23495 89
all 23496
imp 23497 89
all 23498
= 976 722
imp 23500 89
all 23501
imp 23502 89
imp 23503 89
imp 719 23504
imp 23505 89
imp 23506 355
imp 713 23507
all 23508
all 23509
imp 23510 89
imp 709 23511
imp 23512 89
imp 23513 89
all 23514
imp 23515 89
imp 23516 89
all 23517
imp 23518 89
all 23519
all 23520
spec 745 17 3122
spec 23521 5 23522
spec 23499 127 23523
spec 23485 1 23524
imp 2574 10117
all 23526
all 23527
imp 23528 89
all 23529
imp 23530 89
imp 23531 89
all 23532
imp 23533 89
imp 355 12033
imp 3525 23535
all 23536
all 23537
imp 23538 89
all 23539
imp 23540 89
imp 23541 89
all 23542
imp 23543 89
imp 3453 10116
imp 2574 23545
all 23546
all 23547
imp 23548 89
all 23549
imp 23550 89
spec 23542 5 3122
spec 23549 1 3122
imp 1260 10751
imp 1059 23554
imp 762 12033
imp 5910 23556
all 23557
spec 23558 5 3122
spec 23555 1 23559
mp 3161 23560 3122
imp 762 1530
imp 5910 23562
all 23563
all 23564
imp 4168 558
imp 5947 23566
all 23567
all 23568
imp 654 1260
imp 1059 23570
imp 23569 23571
imp 4266 729
imp 4033 23573
all 23574
all 23575
imp 1530 762
imp 5910 23577
imp 23576 23578
all 23579
imp 8352 762
imp 541 23581
all 23582
all 23583
imp 558 4168
imp 770 23585
imp 23584 23586
all 23587
all 23588
imp 8391 8359
imp 541 23590
all 23591
all 23592
imp 8370 4266
imp 770 23594
imp 23593 23595
all 23596
all 23597
all 23598
imp 10855 558
imp 541 23600
all 23601
all 23602
imp 777 8352
imp 770 23604
imp 23603 23605
all 23606
all 23607
all 23608
all 23609
= 1595 755
imp 23611 89
all 23612
imp 23613 89
imp 23614 89
imp 752 23615
imp 23616 89
imp 23617 558
imp 541 23618
all 23619
all 23620
= 1346 551
imp 23622 89
all 23623
imp 23624 89
imp 23625 89
imp 548 23626
imp 23627 89
imp 777 23628
imp 770 23629
imp 23621 23630
all 23631
all 23632
all 23633
all 23634
all 23635
spec 786 542 3122
spec 23636 394 23637
spec 23610 127 23638
spec 23599 17 23639
spec 23589 549 23640
spec 23580 5 23641
spec 23572 1 23642
mp 23565 23643 3122
mp 3161 23644 3122
mp 355 23645 3122
mp 558 23561 23646
intro 23647
mp 3161 23648 8459
mp 10051 3122 23649
intro 23650
* 4987 976
s 23652
= 184 23653
imp 23654 89
all 23655
imp 23656 89
* 1 23653
+ 23658 17
= 983 23659
imp 23660 89
all 23661
imp 23662 89
imp 23663 89
imp 23657 23664
imp 23665 89
* 2404 976
s 23667
= 7 23668
imp 23669 89
all 23670
imp 23671 89
* 1 23668
+ 23673 5
= 983 23674
imp 23675 89
all 23676
imp 23677 89
imp 23678 89
imp 23672 23679
imp 23680 89
= 1611 8497
imp 23682 89
all 23683
imp 23684 89
+ 8502 394
= 142 23686
imp 23687 89
all 23688
imp 23689 89
imp 23690 89
imp 23685 23691
imp 23692 89
= 7199 8524
imp 23694 89
all 23695
imp 23696 89
+ 8529 542
= 394 23698
imp 23699 89
all 23700
imp 23701 89
imp 23702 89
imp 23697 23703
imp 23704 89
imp 8549 12995
imp 23705 23706
spec 8582 142 8620
spec 23707 1 23708
mp 23693 23709 3122
mp 8510 23710 8673
subst 23681 142 1 23711 3122
subst 23666 549 5 8480 23712
mp 10051 3122 23713
intro 23714
mp 3937 23651 23715
intro 23716
dne 23717
intro 23718
intro 23719
gen 23720
gen 23721
mp 23456 23553 23722
intro 23723
mp 23551 23552 23724
intro 23725
intro 23726
mp 23465 3122 3122
intro 23728
intro 23729
mp 23467 3122 23730
intro 23731
dne 23732
mp 23465 23727 23733
intro 23734
mp 1113 3122 3122
intro 23736
intro 23737
mp 23467 3122 23738
intro 23739
dne 23740
mp 1113 23735 23741
intro 23742
mp 23468 23743 3122
mp 23544 3122 23744
intro 23745
gen 23746
mp 23470 3122 23747
intro 23748
dne 23749
mp 23534 3122 23750
intro 23751
gen 23752
mp 23473 23525 23753
intro 23754
dne 23755
mp 23462 3122 23756
intro 23757
gen 23758
mp 23443 23453 23759
intro 23760
dne 23761
mp 23426 3122 23762
intro 23763
gen 23764
mp 1509 3122 23765
intro 23766
dne 23767
mp 23416 3122 23768
intro 23769
gen 23770
mp 1512 23406 23771
intro 23772
dne 23773
intro 23774
intro 23775
gen 23776
mp 23305 23391 23777
gen 23778
gen 23779
mp 1517 23291 23780
intro 23781
imp 1302 1093
all 23783
all 23784
all 23785
imp 23786 1323
imp 23787 89
imp 23788 89
imp 896 23789
imp 23790 89
imp 23791 89
all 23792
imp 23793 89
imp 23794 89
all 23795
imp 23796 89
imp 23797 89
all 23798
imp 23799 89
imp 409 23800
all 23801
imp 355 1579
imp 541 23803
all 23804
all 23805
imp 23806 89
all 23807
imp 23808 89
imp 23809 89
all 23810
imp 23811 89
imp 23802 23812
imp 1355 1008
imp 499 23814
imp 1302 23815
all 23816
all 23817
all 23818
imp 23819 1323
imp 23820 89
imp 23821 89
imp 896 23822
imp 23823 89
imp 23824 89
all 23825
imp 23826 89
imp 23827 89
all 23828
imp 23829 89
imp 23830 89
all 23831
imp 23832 89
imp 409 23833
all 23834
imp 1604 1371
imp 499 23836
imp 1302 23837
all 23838
all 23839
all 23840
imp 23841 1323
imp 23842 89
imp 23843 89
imp 896 23844
imp 23845 89
imp 23846 89
all 23847
imp 23848 89
imp 23849 89
all 23850
imp 23851 89
imp 355 23852
imp 541 23853
all 23854
all 23855
imp 23856 89
all 23857
imp 23858 89
imp 23859 89
all 23860
imp 23861 89
imp 23835 23862
all 23863
= 1537 985
imp 23865 89
all 23866
imp 23867 89
imp 23868 89
imp 982 23869
imp 23870 89
imp 23871 1008
imp 499 23872
imp 1302 23873
all 23874
all 23875
all 23876
imp 23877 1323
imp 23878 89
imp 23879 89
imp 896 23880
imp 23881 89
imp 23882 89
all 23883
imp 23884 89
imp 23885 89
all 23886
imp 23887 89
imp 23888 89
all 23889
imp 23890 89
imp 409 23891
all 23892
imp 3730 1371
imp 499 23894
imp 1302 23895
all 23896
all 23897
all 23898
imp 23899 1323
imp 23900 89
imp 23901 89
imp 896 23902
imp 23903 89
imp 23904 89
all 23905
imp 23906 89
imp 23907 89
all 23908
imp 23909 89
imp 355 23910
imp 541 23911
all 23912
all 23913
imp 23914 89
all 23915
imp 23916 89
imp 23917 89
all 23918
imp 23919 89
imp 23893 23920
all 23921
all 23922
spec 1402 127 3122
spec 23923 17 23924
spec 23864 5 23925
spec 23813 1 23926
imp 1407 1093
all 23928
all 23929
all 23930
imp 23931 1445
imp 23932 89
imp 23933 89
imp 896 23934
imp 23935 89
imp 23936 89
all 23937
imp 23938 89
imp 23939 89
all 23940
imp 23941 89
imp 23942 89
all 23943
imp 23944 89
imp 1407 4068
all 23946
all 23947
all 23948
imp 23949 1445
imp 23950 89
imp 23951 89
imp 896 23952
imp 23953 89
imp 23954 89
all 23955
imp 23956 89
imp 23957 89
all 23958
imp 23959 89
imp 23960 89
all 23961
imp 23962 89
all 23963
= 1537 1415
imp 23965 89
all 23966
imp 23967 89
imp 23968 89
imp 1413 23969
imp 23970 89
imp 23971 1438
imp 499 23972
imp 1407 23973
all 23974
all 23975
all 23976
imp 23977 1445
imp 23978 89
imp 23979 89
imp 896 23980
imp 23981 89
imp 23982 89
all 23983
imp 23984 89
imp 23985 89
all 23986
imp 23987 89
imp 23988 89
all 23989
imp 23990 89
all 23991
all 23992
spec 1462 142 3122
spec 23993 127 23994
spec 23964 17 23995
spec 23945 208 23996
imp 975 1093
all 23998
all 23999
all 24000
imp 24001 6637
imp 24002 89
imp 24003 89
imp 896 24004
imp 24005 89
imp 24006 89
all 24007
imp 24008 89
imp 24009 89
all 24010
imp 24011 89
imp 24012 89
all 24013
imp 24014 89
spec 24013 1 3122
mp 1334 24016 3122
intro 24017
mp 24015 3122 24018
intro 24019
gen 24020
mp 1336 23997 24021
intro 24022
dne 24023
intro 24024
gen 24025
mp 1339 23927 24026
gen 24027
gen 24028
gen 24029
gen 24030
mp 1467 23782 24031
intro 24032
imp 2916 89
all 24034
imp 24035 89
imp 1459 24036
all 24037
imp 965 89
all 24039
imp 24040 89
ind 1459
spec 24039 0 3122
imp 915 1276
imp 499 24044
imp 900 24045
all 24046
all 24047
all 24048
imp 24049 1283
imp 24050 89
imp 24051 89
imp 896 24052
imp 24053 89
imp 24054 89
all 24055
imp 24056 89
imp 24057 89
all 24058
imp 24059 89
= 976 1253
imp 24061 89
all 24062
imp 24063 89
imp 24064 89
imp 1251 24065
imp 24066 89
imp 24067 1276
imp 499 24068
imp 900 24069
all 24070
all 24071
all 24072
imp 24073 1283
imp 24074 89
imp 24075 89
imp 896 24076
imp 24077 89
imp 24078 89
all 24079
imp 24080 89
imp 24081 89
all 24082
imp 24083 89
all 24084
spec 1296 17 3122
spec 24085 5 24086
spec 24060 1 24087
mp 1294 24043 24088
intro 24089
mp 24041 24042 24090
imp 1014 6637
imp 24092 89
imp 24093 89
imp 896 24094
imp 24095 89
imp 24096 89
all 24097
imp 24098 89
imp 24099 89
all 24100
imp 24101 89
imp 24102 89
all 24103
imp 24104 89
imp 1055 89
all 24106
imp 558 89
all 24108
imp 24109 89
= 720 348
imp 24111 89
all 24112
imp 24113 89
imp 24114 89
imp 337 24115
imp 24116 89
imp 24117 89
all 24118
imp 24119 89
all 24120
spec 365 142 3122
spec 24121 127 24122
spec 24110 5 24123
imp 20056 89
all 24125
imp 24126 89
+ 8845 1
spec 24125 24128 3122
= 1611 1100
imp 24130 89
all 24131
imp 24132 89
+ 1105 394
= 17 24134
imp 24135 89
all 24136
imp 24137 89
imp 24138 89
imp 24133 24139
imp 24140 89
imp 24141 89
imp 1097 24142
imp 24143 89
imp 24144 89
imp 896 24145
imp 24146 89
imp 24147 89
all 24148
imp 24149 89
imp 24150 89
all 24151
imp 24152 89
* 591 542
s 24154
= 7 24155
imp 24156 89
all 24157
imp 24158 89
* 1 24155
+ 24160 5
= 549 24161
imp 24162 89
all 24163
imp 24164 89
imp 24165 89
imp 24159 24166
imp 24167 89
+ 8010 127
s 24169
+ 24170 1
= 24171 1614
imp 24172 89
all 24173
imp 24174 89
+ 1619 24169
= 17 24176
imp 24177 89
all 24178
imp 24179 89
imp 24180 89
imp 24175 24181
imp 24182 89
imp 24183 89
imp 6961 24184
imp 24185 89
imp 24186 89
imp 896 24187
imp 24188 89
imp 24189 89
all 24190
imp 24191 89
imp 24192 89
all 24193
imp 24194 89
imp 24168 24195
imp 24153 24196
= 695 976
imp 24198 89
all 24199
imp 24200 89
imp 24201 1373
all 24202
all 24203
all 24204
= 592 2959
imp 24206 89
all 24207
imp 24208 89
+ 2964 142
= 17 24210
imp 24211 89
all 24212
imp 24213 89
imp 24214 89
imp 24209 24215
imp 24216 89
imp 24217 89
imp 24205 24218
imp 24219 89
imp 24220 89
imp 896 24221
imp 24222 89
imp 24223 89
all 24224
imp 24225 89
imp 24226 89
all 24227
imp 24228 89
* 593 549
s 24230
= 7 24231
imp 24232 89
all 24233
imp 24234 89
* 1 24231
+ 24236 5
= 720 24237
imp 24238 89
all 24239
imp 24240 89
imp 24241 89
imp 24235 24242
imp 24243 89
= 6439 2999
imp 24245 89
all 24246
imp 24247 89
+ 3004 6437
= 17 24249
imp 24250 89
all 24251
imp 24252 89
imp 24253 89
imp 24248 24254
imp 24255 89
imp 24256 89
imp 6976 24257
imp 24258 89
imp 24259 89
imp 896 24260
imp 24261 89
imp 24262 89
all 24263
imp 24264 89
imp 24265 89
all 24266
imp 24267 89
imp 24244 24268
imp 24229 24269
all 24270
imp 1146 1564
all 24272
all 24273
all 24274
imp 24275 1166
imp 24276 89
imp 24277 89
imp 896 24278
imp 24279 89
imp 24280 89
all 24281
imp 24282 89
imp 24283 89
all 24284
imp 24285 89
imp 975 1564
all 24287
all 24288
all 24289
imp 24290 12477
imp 24291 89
imp 24292 89
imp 896 24293
imp 24294 89
imp 24295 89
all 24296
imp 24297 89
imp 24298 89
all 24299
imp 24300 89
imp 915 24301
imp 24286 24302
all 24303
all 24304
imp 1146 2384
all 24306
all 24307
all 24308
imp 24309 1166
imp 24310 89
imp 24311 89
imp 896 24312
imp 24313 89
imp 24314 89
all 24315
imp 24316 89
imp 24317 89
all 24318
imp 24319 89
imp 975 2384
all 24321
all 24322
all 24323
imp 24324 1226
imp 24325 89
imp 24326 89
imp 896 24327
imp 24328 89
imp 24329 89
all 24330
imp 24331 89
imp 24332 89
all 24333
imp 24334 89
imp 1422 24335
imp 24320 24336
all 24337
all 24338
all 24339
= 3635 985
imp 24341 89
all 24342
imp 24343 89
imp 24344 89
imp 982 24345
imp 24346 89
imp 24347 1008
imp 499 24348
imp 1146 24349
all 24350
all 24351
all 24352
imp 24353 1166
imp 24354 89
imp 24355 89
imp 896 24356
imp 24357 89
imp 24358 89
all 24359
imp 24360 89
imp 24361 89
all 24362
imp 24363 89
= 983 1048
imp 24365 89
all 24366
imp 24367 89
imp 24368 89
imp 1046 24369
imp 24370 89
imp 975 24349
all 24372
all 24373
all 24374
imp 24375 1226
imp 24376 89
imp 24377 89
imp 896 24378
imp 24379 89
imp 24380 89
all 24381
imp 24382 89
imp 24383 89
all 24384
imp 24385 89
imp 24371 24386
imp 24364 24387
all 24388
all 24389
all 24390
all 24391
spec 1244 394 3122
spec 24392 142 24393
spec 24340 127 24394
spec 24305 17 24395
spec 24271 5 24396
spec 24197 1 24397
mp 1177 24398 3122
mp 1055 24399 3122
mp 1237 24129 24400
intro 24401
mp 24127 3122 24402
intro 24403
gen 24404
mp 24107 24124 24405
intro 24406
dne 24407
mp 24105 3122 24408
intro 24409
gen 24410
mp 1458 3122 24411
intro 24412
dne 24413
intro 24414
gen 24415
mp 24038 24091 24416
gen 24417
gen 24418
gen 24419
mp 1463 24033 24420
intro 24421
imp 18252 1337
all 24423
imp 838 1389
all 24425
all 24426
imp 24427 89
all 24428
imp 24429 89
imp 24430 89
all 24431
imp 24432 89
imp 24424 24433
imp 1399 24434
all 24435
imp 23309 24036
all 24437
imp 355 23797
imp 2700 24439
all 24440
all 24441
imp 24442 89
all 24443
imp 24444 89
imp 24445 89
all 24446
imp 24447 89
imp 24438 24448
ind 1399
imp 23357 1334
imp 2700 24451
all 24452
all 24453
imp 24454 89
all 24455
imp 24456 89
spec 24446 0 3122
imp 23380 2916
imp 2700 24459
all 24460
all 24461
spec 24455 0 3122
mp 24462 24463 8966
intro 24464
mp 24457 24458 24465
intro 24466
intro 24467
mp 24449 24450 24468
imp 317 23800
spec 24470 1 3122
mp 18252 24471 23402
intro 24472
gen 24473
mp 1339 3122 24474
imp 2769 23803
all 24476
all 24477
imp 24478 89
all 24479
imp 24480 89
imp 24481 89
all 24482
imp 24483 89
imp 1302 1657
all 24485
all 24486
all 24487
imp 24488 1323
imp 24489 89
imp 24490 89
imp 896 24491
imp 24492 89
imp 24493 89
all 24494
imp 24495 89
imp 24496 89
all 24497
imp 24498 89
imp 355 24499
imp 2934 24500
all 24501
all 24502
imp 24503 89
all 24504
imp 24505 89
imp 24506 89
all 24507
imp 24508 89
imp 1388 89
all 24510
imp 24511 89
imp 3262 24512
spec 24513 17 3122
mp 23447 24514 6047
imp 1302 20261
all 24516
all 24517
all 24518
imp 24519 1323
imp 24520 89
imp 24521 89
imp 896 24522
imp 24523 89
imp 24524 89
all 24525
imp 24526 89
imp 24527 89
all 24528
imp 24529 89
imp 355 24530
imp 2585 24531
all 24532
all 24533
imp 24534 89
all 24535
imp 24536 89
imp 24537 89
all 24538
imp 24539 89
imp 1302 20304
all 24541
all 24542
all 24543
imp 24544 1323
imp 24545 89
imp 24546 89
imp 896 24547
imp 24548 89
imp 24549 89
all 24550
imp 24551 89
imp 24552 89
all 24553
imp 24554 89
imp 355 24555
imp 2574 24556
all 24557
all 24558
imp 24559 89
all 24560
imp 24561 89
imp 24562 89
all 24563
imp 24564 89
imp 1302 20335
all 24566
all 24567
all 24568
imp 24569 1323
imp 24570 89
imp 24571 89
imp 896 24572
imp 24573 89
imp 24574 89
all 24575
imp 24576 89
imp 24577 89
all 24578
imp 24579 89
imp 355 24580
imp 3525 24581
all 24582
all 24583
imp 24584 89
all 24585
imp 24586 89
imp 24587 89
all 24588
imp 24589 89
imp 3453 24555
imp 2574 24591
all 24592
all 24593
imp 24594 89
all 24595
imp 24596 89
spec 24588 5 3122
spec 24595 1 3122
imp 975 20304
all 24600
all 24601
all 24602
imp 24603 6637
imp 24604 89
imp 24605 89
imp 896 24606
imp 24607 89
imp 24608 89
all 24609
imp 24610 89
imp 24611 89
all 24612
imp 24613 89
imp 1260 24614
imp 1059 24615
imp 762 24580
imp 5910 24617
all 24618
spec 24619 5 3122
spec 24616 1 24620
mp 3161 24621 3122
mp 558 24622 23646
intro 24623
mp 3161 24624 8459
mp 24530 3122 24625
intro 24626
= 695 1098
imp 24628 89
all 24629
imp 24630 89
imp 24631 20304
all 24632
all 24633
all 24634
imp 24635 5140
imp 24636 89
imp 24637 89
imp 896 24638
imp 24639 89
imp 24640 89
all 24641
imp 24642 89
imp 24643 89
all 24644
imp 24645 89
imp 21731 2614
imp 24647 89
imp 24648 89
imp 896 24649
imp 24650 89
imp 24651 89
all 24652
imp 24653 89
imp 24654 89
all 24655
imp 24656 89
subst 24657 142 1 23711 3122
subst 24646 549 5 8480 24658
mp 24530 3122 24659
intro 24660
mp 3937 24627 24661
intro 24662
dne 24663
intro 24664
intro 24665
gen 24666
gen 24667
mp 24534 24599 24668
intro 24669
mp 24597 24598 24670
intro 24671
intro 24672
mp 23465 24673 23733
intro 24674
mp 1113 24675 23741
intro 24676
mp 23468 24677 3122
mp 24590 3122 24678
intro 24679
gen 24680
mp 23470 3122 24681
intro 24682
dne 24683
mp 24565 3122 24684
intro 24685
gen 24686
mp 23473 23525 24687
intro 24688
dne 24689
mp 24540 3122 24690
intro 24691
gen 24692
mp 24126 24515 24693
intro 24694
dne 24695
mp 24509 3122 24696
intro 24697
gen 24698
mp 1394 3122 24699
intro 24700
dne 24701
mp 24484 3122 24702
intro 24703
gen 24704
mp 1397 24475 24705
intro 24706
dne 24707
intro 24708
intro 24709
gen 24710
mp 24436 24469 24711
gen 24712
gen 24713
gen 24714
mp 1403 24422 24715
intro 24716
= 0 889
imp 24718 89
all 24719
imp 24720 89
imp 24721 89
imp 887 24722
imp 24723 89
= 0 492
imp 24725 89
all 24726
imp 24727 89
imp 24728 89
imp 490 24729
imp 24730 89
s 5398
+ 24732 1
= 24733 922
imp 24734 89
all 24735
imp 24736 89
+ 927 5398
= 0 24738
imp 24739 89
all 24740
imp 24741 89
imp 24742 89
imp 24737 24743
imp 24744 89
imp 8278 24745
imp 24731 24746
imp 900 24747
all 24748
all 24749
all 24750
imp 24724 89
imp 24751 24752
imp 24753 89
imp 24754 89
imp 24724 24755
imp 24756 89
imp 24757 89
all 24758
imp 24759 89
spec 1292 0 3122
* 51 0
s 24762
= 246 24763
imp 24764 89
all 24765
imp 24766 89
* 1 24763
+ 24768 0
= 0 24769
imp 24770 89
all 24771
imp 24772 89
imp 24773 89
imp 24767 24774
imp 24775 89
* 313 0
s 24777
= 184 24778
imp 24779 89
all 24780
imp 24781 89
* 1 24778
+ 24783 17
= 0 24784
imp 24785 89
all 24786
imp 24787 89
imp 24788 89
imp 24782 24789
imp 24790 89
+ 2215 5
s 24792
+ 24793 1
* 920 0
s 24795
= 24794 24796
imp 24797 89
all 24798
imp 24799 89
* 1 24796
+ 24801 24792
= 0 24802
imp 24803 89
all 24804
imp 24805 89
imp 24806 89
imp 24800 24807
imp 24808 89
imp 1055 24809
imp 24791 24810
imp 900 24811
all 24812
all 24813
all 24814
imp 24776 89
imp 24815 24816
imp 24817 89
imp 24818 89
imp 24776 24819
imp 24820 89
spec 24758 0 3122
spec 250 24762 3122
mp 24767 3122 24823
* 0 24763
+ 24825 0
= 0 24826
spec 24771 0 3122
= 1 24826
= 24826 1
+ 0 0
add0 0
law 24832
= 24826 8906
= 24825 1
* 0 51
spec 49 51 3122
= 24825 48
= 24763 208
mul0 51
law 24840
refl 24763
law 24842
subst 24839 24762 0 24841 24843
refl 24825
law 24845
subst 24838 24763 51 24844 24846
subst 24835 24836 0 24837 24847
refl 24826
law 24849
subst 24834 24825 0 24848 24850
subst 24830 24831 0 24833 24851
subst 24829 24826 0 24852 24850
mp 24827 24828 24853
intro 24854
mp 24773 24824 24855
intro 24856
mp 24776 3122 24857
= 695 127
imp 24859 89
all 24860
imp 24861 89
spec 196 17 3122
= 592 0
imp 24864 89
all 24865
imp 24866 89
imp 112 6046
imp 24867 24868
= 1611 17
imp 24870 89
all 24871
imp 24872 89
imp 123 7196
imp 24873 24874
all 24875
spec 140 183 3122
spec 24876 0 24877
spec 24869 17 24878
mp 900 24879 3122
mp 15903 24880 15908
mp 24862 24863 24881
intro 24882
dne 24883
intro 24884
intro 24885
intro 24886
gen 24887
gen 24888
gen 24889
mp 24815 3122 24890
mp 24776 24891 24857
intro 24892
mp 24818 24858 24893
intro 24894
mp 24821 24822 24895
intro 24896
mp 24760 24761 24897
intro 24898
gen 24899
gen 24900
gen 24901
mp 1297 24717 24902
intro 24903
+ 8010 142
s 24905
+ 24906 1
= 24907 1614
imp 24908 89
all 24909
imp 24910 89
+ 1619 24905
= 17 24912
imp 24913 89
all 24914
imp 24915 89
imp 24916 89
imp 24911 24917
imp 24918 89
imp 24919 89
imp 6961 24920
imp 24921 89
imp 24922 89
imp 896 24923
imp 24924 89
imp 24925 89
all 24926
imp 24927 89
imp 24928 89
all 24929
imp 24930 89
+ 8091 394
s 24932
+ 24933 1
= 24934 2999
imp 24935 89
all 24936
imp 24937 89
+ 3004 24932
= 17 24939
imp 24940 89
all 24941
imp 24942 89
imp 24943 89
imp 24938 24944
imp 24945 89
imp 24946 89
imp 6976 24947
imp 24948 89
imp 24949 89
imp 896 24950
imp 24951 89
imp 24952 89
all 24953
imp 24954 89
imp 24955 89
all 24956
imp 24957 89
imp 2574 8037
all 24959
all 24960
imp 24961 89
imp 24946 24962
imp 24963 89
imp 24964 89
all 24965
imp 24966 89
imp 24967 89
all 24968
imp 3525 8049
all 24970
all 24971
imp 24972 89
imp 12832 24973
imp 24974 89
imp 24975 89
all 24976
imp 24977 89
imp 24978 89
all 24979
imp 24980 89
+ 1863 17
spec 743 591 8085
spec 24981 24982 24983
+ 8121 542
s 24985
+ 24986 1
= 24987 5096
imp 24988 89
all 24989
imp 24990 89
+ 5101 24985
= 17 24992
imp 24993 89
all 24994
imp 24995 89
imp 24996 89
imp 24991 24997
imp 24998 89
imp 24999 89
imp 7030 25000
imp 25001 89
imp 25002 89
imp 896 25003
imp 25004 89
imp 25005 89
all 25006
imp 25007 89
imp 25008 89
all 25009
imp 25010 89
imp 3708 1657
all 25012
all 25013
all 25014
* 720 976
+ 25016 549
s 25017
+ 25018 1
= 25019 5290
imp 25020 89
all 25021
imp 25022 89
+ 5295 25017
= 17 25024
imp 25025 89
all 25026
imp 25027 89
imp 25028 89
imp 25023 25029
imp 25030 89
imp 25031 89
imp 25015 25032
imp 25033 89
imp 25034 89
imp 896 25035
imp 25036 89
imp 25037 89
all 25038
imp 25039 89
imp 25040 89
all 25041
imp 25042 89
= 127 889
imp 25044 89
all 25045
imp 25046 89
imp 25047 89
imp 887 25048
imp 25049 89
= 542 1555
imp 25051 89
all 25052
imp 25053 89
imp 25054 89
imp 1554 25055
imp 25056 89
imp 1546 25057
imp 7349 25058
imp 3625 25059
all 25060
all 25061
all 25062
= 127 24992
imp 25064 89
all 25065
imp 25066 89
imp 25067 89
imp 24991 25068
imp 25069 89
imp 25070 89
imp 25063 25071
imp 25072 89
imp 25073 89
imp 25050 25074
imp 25075 89
imp 25076 89
all 25077
imp 25078 89
spec 25041 5 3122
spec 25077 1 3122
= 246 7314
imp 25082 89
all 25083
imp 25084 89
+ 7319 0
= 142 25086
imp 25087 89
all 25088
imp 25089 89
imp 25090 89
imp 25085 25091
imp 25092 89
= 246 971
imp 25094 89
all 25095
imp 25096 89
imp 25097 8196
spec 24960 0 3122
spec 25098 0 25099
spec 250 542 3122
mp 3920 25100 25101
mp 25093 25102 3122
mp 896 3122 25103
= 17 753
imp 25105 89
= 1359 8227
imp 25107 89
all 25108
imp 25109 89
+ 8232 1357
= 549 25111
imp 25112 89
all 25113
imp 25114 89
imp 25115 89
imp 25110 25116
imp 25117 89
= 4958 2985
imp 25119 89
all 25120
imp 25121 89
= 4975 2597
imp 25123 89
all 25124
imp 25125 89
* 1307 549
s 25127
= 7 25128
imp 25129 89
all 25130
imp 25131 89
* 1 25128
+ 25133 5
= 720 25134
imp 25135 89
all 25136
imp 25137 89
imp 25138 89
imp 25132 25139
imp 25140 89
imp 25141 23441
imp 25126 25142
imp 3712 763
all 25144
spec 25145 183 3122
spec 25143 22062 25146
spec 10869 753 10870
mp 24201 25148 3122
mp 25122 25147 25149
= 592 983
imp 25151 89
all 25152
imp 25153 89
* 591 549
s 25155
= 695 25156
imp 25157 89
all 25158
imp 25159 89
* 1 25156
+ 25161 127
= 720 25162
imp 25163 89
all 25164
imp 25165 89
imp 25166 89
imp 25160 25167
imp 25168 89
* 591 1346
s 25170
= 7 25171
imp 25172 89
all 25173
imp 25174 89
* 1 25171
+ 25176 5
= 1537 25177
imp 25178 89
all 25179
imp 25180 89
imp 25181 89
imp 25175 25182
imp 25183 89
* 127 1066
+ 25185 5
s 25186
+ 25187 1
= 25188 25128
imp 25189 89
all 25190
imp 25191 89
+ 25133 25186
= 720 25193
imp 25194 89
all 25195
imp 25196 89
imp 25197 89
imp 25192 25198
imp 25199 89
imp 25184 25200
imp 25169 25201
imp 25154 25202
= 1611 1066
imp 25204 89
all 25205
imp 25206 89
* 593 720
s 25208
= 184 25209
imp 25210 89
all 25211
imp 25212 89
* 1 25209
+ 25214 17
= 753 25215
imp 25216 89
all 25217
imp 25218 89
imp 25219 89
imp 25213 25220
imp 25221 89
* 593 1537
s 25223
= 7 25224
imp 25225 89
all 25226
imp 25227 89
* 1 25224
+ 25229 5
= 1595 25230
imp 25231 89
all 25232
imp 25233 89
imp 25234 89
imp 25228 25235
imp 25236 89
* 1015 720
s 25238
= 1643 25239
imp 25240 89
all 25241
imp 25242 89
* 1 25239
+ 25244 1641
= 753 25245
imp 25246 89
all 25247
imp 25248 89
imp 25249 89
imp 25243 25250
imp 25251 89
imp 25237 25252
imp 25222 25253
imp 25207 25254
all 25255
= 184 1409
imp 25257 89
all 25258
imp 25259 89
+ 1414 17
= 976 25261
imp 25262 89
all 25263
imp 25264 89
imp 25265 89
imp 25260 25266
imp 25267 89
* 920 753
s 25269
= 11024 25270
imp 25271 89
all 25272
imp 25273 89
* 1 25270
+ 25275 11022
= 976 25276
imp 25277 89
all 25278
imp 25279 89
imp 25280 89
imp 25274 25281
imp 25282 89
imp 5729 25283
imp 25268 25284
imp 5491 25285
all 25286
all 25287
spec 25288 17 3122
spec 25256 5 25289
spec 25203 1 25290
mp 24201 25291 3122
all 25145
imp 3787 8321
all 25294
all 25295
= 592 2597
imp 25297 89
all 25298
imp 25299 89
= 7 25156
imp 25301 89
all 25302
imp 25303 89
+ 25161 5
= 720 25305
imp 25306 89
all 25307
imp 25308 89
imp 25309 89
imp 25304 25310
imp 25311 89
imp 4009 25312
imp 25300 25313
imp 25296 25314
imp 4460 8329
all 25316
all 25317
imp 3712 8333
imp 25318 25319
all 25320
imp 8352 4168
imp 541 25322
all 25323
all 25324
imp 729 4168
imp 770 25326
imp 25325 25327
all 25328
all 25329
= 983 551
imp 25331 89
all 25332
imp 25333 89
imp 25334 89
imp 548 25335
imp 25336 89
imp 8391 25337
imp 541 25338
all 25339
all 25340
= 753 673
imp 25342 89
all 25343
imp 25344 89
imp 25345 89
imp 671 25346
imp 25347 89
imp 25348 4266
imp 770 25349
imp 25341 25350
all 25351
all 25352
all 25353
spec 23610 142 23638
spec 25354 127 25355
spec 25330 1584 25356
spec 25321 17 25357
spec 25315 5 25358
mp 25293 25359 3122
mp 2989 25360 3122
mp 499 25361 3122
mp 8594 25292 25362
mp 1355 25363 3122
mp 25118 25150 25364
intro 25365
= 128 976
imp 25367 89
all 25368
imp 25369 89
imp 16548 6046
imp 665 25371
spec 225 17 3122
spec 25372 753 25373
imp 16722 665
spec 282 17 3122
spec 25375 753 25376
mp 2989 25377 3122
mp 25370 25374 25378
mp 25106 25379 3122
mp 24201 25366 25380
mp 1371 3122 25381
intro 25382
* 753 983
+ 25384 720
= 25385 1
+ 5238 549
+ 1356 720
+ 1356 1
= 25388 25389
= 5009 21824
imp 25391 89
all 25392
imp 25393 89
+ 21829 720
= 1346 25395
imp 25396 89
all 25397
imp 25398 89
imp 25399 89
imp 25394 25400
imp 25401 89
* 2597 1346
s 25403
= 5428 25404
imp 25405 89
all 25406
imp 25407 89
* 1 25404
+ 25409 753
= 1537 25410
imp 25411 89
all 25412
imp 25413 89
imp 25414 89
imp 25408 25415
imp 25416 89
= 7 25404
imp 25418 89
all 25419
imp 25420 89
+ 25409 5
= 1537 25422
imp 25423 89
all 25424
imp 25425 89
imp 25426 89
imp 25421 25427
imp 25428 89
= 720 1
imp 25429 25430
imp 25417 25431
* 3544 1537
s 25433
= 184 25434
imp 25435 89
all 25436
imp 25437 89
* 1 25434
+ 25439 17
= 1595 25440
imp 25441 89
all 25442
imp 25443 89
imp 25444 89
imp 25438 25445
imp 25446 89
= 7 25434
imp 25448 89
all 25449
imp 25450 89
+ 25439 5
= 1595 25452
imp 25453 89
all 25454
imp 25455 89
imp 25456 89
imp 25451 25457
imp 25458 89
imp 25459 119
imp 25447 25460
all 25461
= 184 5716
imp 25463 89
all 25464
imp 25465 89
+ 5721 17
= 3635 25467
imp 25468 89
all 25469
imp 25470 89
imp 25471 89
imp 25466 25472
imp 25473 89
imp 5729 119
imp 25474 25475
all 25476
all 25477
= 3718 492
imp 25479 89
all 25480
imp 25481 89
imp 25482 89
imp 490 25483
imp 25484 89
= 3718 647
imp 25486 89
all 25487
imp 25488 89
imp 25489 89
imp 646 25490
imp 25491 89
imp 25492 119
imp 25485 25493
all 25494
all 25495
all 25496
spec 660 1066 3122
spec 25497 983 25498
spec 25478 753 25499
spec 25462 549 25500
spec 25432 1 25501
mp 25402 25502 3122
* 6 1346
s 25504
= 184 25505
imp 25506 89
all 25507
imp 25508 89
* 1 25505
+ 25510 17
= 1537 25511
imp 25512 89
all 25513
imp 25514 89
imp 25515 89
imp 25509 25516
imp 25517 89
subst 25518 17 753 3122 3122
mp 21837 25503 25519
refl 25387
law 25521
subst 25390 549 1 25520 25522
+ 21289 720
= 25385 25524
* 2985 142
s 25526
= 184 25527
imp 25528 89
all 25529
imp 25530 89
* 1 25527
+ 25532 17
= 394 25533
imp 25534 89
all 25535
imp 25536 89
imp 25537 89
imp 25531 25538
imp 25539 89
= 5428 25527
imp 25541 89
all 25542
imp 25543 89
+ 25532 753
= 394 25545
imp 25546 89
all 25547
imp 25548 89
imp 25549 89
imp 25544 25550
imp 25551 89
* 2597 394
s 25553
= 23173 25554
imp 25555 89
all 25556
imp 25557 89
* 1 25554
+ 25559 976
= 542 25560
imp 25561 89
all 25562
imp 25563 89
imp 25564 89
imp 25558 25565
imp 25566 89
= 7 25554
imp 25568 89
all 25569
imp 25570 89
+ 25559 5
= 542 25572
imp 25573 89
all 25574
imp 25575 89
imp 25576 89
imp 25571 25577
imp 25578 89
= 753 1
imp 25579 25580
imp 25567 25581
* 3544 542
s 25583
= 184 25584
imp 25585 89
all 25586
imp 25587 89
* 1 25584
+ 25589 17
= 549 25590
imp 25591 89
all 25592
imp 25593 89
imp 25594 89
imp 25588 25595
imp 25596 89
= 7 25584
imp 25598 89
all 25599
imp 25600 89
+ 25589 5
= 549 25602
imp 25603 89
all 25604
imp 25605 89
imp 25606 89
imp 25601 25607
imp 25608 89
imp 25609 119
imp 25597 25610
all 25611
= 184 1247
imp 25613 89
all 25614
imp 25615 89
+ 1252 17
= 720 25617
imp 25618 89
all 25619
imp 25620 89
imp 25621 89
imp 25616 25622
imp 25623 89
imp 1260 119
imp 25624 25625
all 25626
all 25627
= 753 492
imp 25629 89
all 25630
imp 25631 89
imp 25632 89
imp 490 25633
imp 25634 89
= 753 647
imp 25636 89
all 25637
imp 25638 89
imp 25639 89
imp 646 25640
imp 25641 89
imp 25642 119
imp 25635 25643
all 25644
all 25645
all 25646
spec 660 142 3122
spec 25647 127 25648
spec 25628 753 25649
spec 25612 720 25650
spec 25582 5 25651
* 2985 542
s 25653
= 5428 25654
imp 25655 89
all 25656
imp 25657 89
* 1 25654
+ 25659 753
= 549 25660
imp 25661 89
all 25662
imp 25663 89
imp 25664 89
imp 25658 25665
imp 25666 89
* 2597 549
s 25668
= 7 25669
imp 25670 89
all 25671
imp 25672 89
* 1 25669
+ 25674 5
= 720 25675
imp 25676 89
all 25677
imp 25678 89
imp 25679 89
imp 25673 25680
imp 25681 89
imp 25682 25579
imp 22942 25683
spec 25145 753 3122
spec 25684 720 25685
spec 107 1584 3122
mp 23177 25686 25687
mp 25667 25688 3122
mp 25552 25652 25689
s 16825
= 695 25691
imp 25692 89
all 25693
imp 25694 89
* 1 25691
+ 25696 127
= 542 25697
imp 25698 89
all 25699
imp 25700 89
imp 25701 89
imp 25695 25702
imp 25703 89
subst 25704 17 753 3122 3122
mp 25540 25690 25705
refl 25017
law 25707
subst 25525 720 5 25706 25708
subst 25386 25387 22062 25523 25709
* 976 1066
+ 25711 753
s 25712
+ 25713 1
* 4987 394
s 25715
= 25714 25716
imp 25717 89
all 25718
imp 25719 89
* 1 25716
+ 25721 25712
= 542 25722
imp 25723 89
all 25724
imp 25725 89
imp 25726 89
imp 25720 25727
imp 25728 89
subst 1923 17 753 3122 6791
subst 25729 753 17 25730 3122
subst 23441 25017 22062 25710 25731
mp 1371 3122 25732
intro 25733
mp 25106 25383 25734
intro 25735
dne 25736
intro 25737
intro 25738
intro 25739
gen 25740
gen 25741
gen 25742
mp 6976 3122 25743
mp 24946 25744 3122
intro 25745
mp 24949 25104 25746
intro 25747
mp 24952 25081 25748
intro 25749
mp 25079 25080 25750
intro 25751
intro 25752
mp 24961 3122 3122
intro 25754
intro 25755
mp 24963 3122 25756
intro 25757
dne 25758
mp 24961 25753 25759
intro 25760
mp 24946 3122 3122
intro 25762
intro 25763
mp 24963 3122 25764
intro 25765
dne 25766
mp 24946 25761 25767
intro 25768
mp 24964 25769 3122
mp 25043 3122 25770
intro 25771
gen 25772
mp 24966 3122 25773
intro 25774
dne 25775
mp 25011 3122 25776
intro 25777
gen 25778
mp 24969 24984 25779
intro 25780
dne 25781
intro 25782
mp 1165 3122 3122
intro 25784
intro 25785
mp 1167 3122 25786
intro 25787
dne 25788
mp 1165 25783 25789
intro 25790
mp 1150 3122 3122
intro 25792
intro 25793
mp 1167 3122 25794
intro 25795
dne 25796
mp 1150 25791 25797
intro 25798
mp 1168 3122 3122
intro 25800
intro 25801
mp 1170 3122 25802
intro 25803
dne 25804
mp 1168 25799 25805
intro 25806
mp 896 3122 3122
intro 25808
intro 25809
mp 1170 3122 25810
intro 25811
dne 25812
mp 896 25807 25813
intro 25814
mp 1171 25815 3122
mp 24958 3122 25816
intro 25817
gen 25818
mp 1173 3122 25819
intro 25820
dne 25821
mp 24931 3122 25822
intro 25823
gen 25824
mp 1176 3122 25825
intro 25826
dne 25827
intro 25828
intro 25829
gen 25830
gen 25831
gen 25832
gen 25833
gen 25834
gen 25835
mp 1245 24904 25836
intro 25837
imp 24102 119
imp 1042 25839
all 25840
all 25841
imp 1205 25842
all 25843
imp 6310 6261
imp 25845 89
imp 25846 89
imp 896 25847
imp 25848 89
imp 25849 89
all 25850
imp 25851 89
imp 25852 89
all 25853
imp 25854 89
imp 6310 954
imp 25856 89
imp 25857 89
imp 896 25858
imp 25859 89
imp 25860 89
all 25861
imp 25862 89
imp 25863 89
all 25864
imp 25865 89
imp 25866 119
imp 25855 25867
all 25868
all 25869
ind 1205
imp 20110 206
imp 900 2481
all 25873
all 25874
all 25875
imp 25876 954
imp 25877 89
imp 25878 89
imp 896 25879
imp 25880 89
imp 25881 89
all 25882
imp 25883 89
imp 25884 89
all 25885
imp 25886 89
imp 25887 206
all 25888
= 1346 908
imp 25890 89
all 25891
imp 25892 89
imp 25893 89
imp 906 25894
imp 25895 89
imp 25896 935
imp 499 25897
imp 900 25898
all 25899
all 25900
all 25901
imp 25902 954
imp 25903 89
imp 25904 89
imp 896 25905
imp 25906 89
imp 25907 89
all 25908
imp 25909 89
imp 25910 89
all 25911
imp 25912 89
imp 25913 206
all 25914
all 25915
spec 969 142 3122
spec 25916 127 25917
spec 25889 17 25918
spec 25872 1 25919
mp 25866 25920 3122
subst 2675 1 0 25921 4017
spec 25872 5 25919
mp 25855 25923 3122
subst 2090 0 1 25922 25924
intro 25925
intro 25926
gen 25927
gen 25928
mp 25870 25871 25929
imp 24168 89
all 25931
spec 5335 17 5348
imp 24205 2973
imp 25934 89
imp 25935 89
imp 896 25936
imp 25937 89
imp 25938 89
all 25939
imp 25940 89
imp 25941 89
all 25942
imp 25943 89
+ 5268 5
= 127 25945
imp 25946 89
imp 25944 25947
imp 25948 89
imp 25949 89
all 25950
imp 6961 1628
imp 25952 89
imp 25953 89
imp 896 25954
imp 25955 89
imp 25956 89
all 25957
imp 25958 89
imp 25959 89
all 25960
imp 25961 89
= 7199 2999
imp 25963 89
all 25964
imp 25965 89
+ 3004 542
= 17 25967
imp 25968 89
all 25969
imp 25970 89
imp 25971 89
imp 25966 25972
imp 25973 89
imp 25974 89
imp 6976 25975
imp 25976 89
imp 25977 89
imp 896 25978
imp 25979 89
imp 25980 89
all 25981
imp 25982 89
imp 25983 89
all 25984
imp 25985 89
= 695 983
imp 25987 89
all 25988
imp 25989 89
imp 25990 1564
all 25991
all 25992
all 25993
imp 25994 7468
imp 25995 89
imp 25996 89
imp 896 25997
imp 25998 89
imp 25999 89
all 26000
imp 26001 89
imp 26002 89
all 26003
imp 26004 89
+ 7480 5
= 142 26006
imp 26007 89
imp 26005 26008
imp 26009 89
imp 26010 89
all 26011
imp 26012 89
imp 24244 26013
imp 25986 26014
imp 22927 1657
all 26016
all 26017
all 26018
s 3408
= 695 26020
imp 26021 89
all 26022
imp 26023 89
* 1 26020
+ 26025 127
= 17 26026
imp 26027 89
all 26028
imp 26029 89
imp 26030 89
imp 26024 26031
imp 26032 89
imp 26033 89
imp 26019 26034
imp 26035 89
imp 26036 89
imp 896 26037
imp 26038 89
imp 26039 89
all 26040
imp 26041 89
imp 26042 89
all 26043
imp 26044 89
+ 17409 5
= 17 26046
imp 26047 89
imp 26045 26048
imp 26049 89
imp 26050 89
all 26051
imp 26052 89
imp 20891 26053
imp 7054 26054
all 26055
imp 5682 1031
imp 26057 89
imp 26058 89
imp 896 26059
imp 26060 89
imp 26061 89
all 26062
imp 26063 89
imp 26064 89
all 26065
imp 26066 89
imp 1059 20261
all 26068
all 26069
all 26070
imp 26071 1114
imp 26072 89
imp 26073 89
imp 896 26074
imp 26075 89
imp 26076 89
all 26077
imp 26078 89
imp 26079 89
all 26080
imp 26081 89
= 17 21039
imp 26083 89
imp 26082 26084
imp 26085 89
imp 26086 89
all 26087
imp 26088 89
imp 1422 26089
imp 26067 26090
all 26091
all 26092
imp 5750 1031
imp 26094 89
imp 26095 89
imp 896 26096
imp 26097 89
imp 26098 89
all 26099
imp 26100 89
imp 26101 89
all 26102
imp 26103 89
imp 1059 13547
all 26105
all 26106
all 26107
imp 26108 1114
imp 26109 89
imp 26110 89
imp 896 26111
imp 26112 89
imp 26113 89
all 26114
imp 26115 89
imp 26116 89
all 26117
imp 26118 89
imp 26119 1129
imp 26120 89
imp 26121 89
all 26122
imp 26123 89
imp 992 26124
imp 26104 26125
all 26126
all 26127
all 26128
imp 5801 1031
imp 26130 89
imp 26131 89
imp 896 26132
imp 26133 89
imp 26134 89
all 26135
imp 26136 89
imp 26137 89
all 26138
imp 26139 89
= 3793 1068
imp 26141 89
all 26142
imp 26143 89
imp 26144 89
imp 1065 26145
imp 26146 89
imp 26147 1091
imp 499 26148
imp 1059 26149
all 26150
all 26151
all 26152
imp 26153 1114
imp 26154 89
imp 26155 89
imp 896 26156
imp 26157 89
imp 26158 89
all 26159
imp 26160 89
imp 26161 89
all 26162
imp 26163 89
imp 26164 1129
imp 26165 89
imp 26166 89
all 26167
imp 26168 89
imp 5797 26169
imp 26140 26170
all 26171
all 26172
all 26173
all 26174
spec 1141 542 3122
spec 26175 394 26176
spec 26129 142 26177
spec 26093 127 26178
spec 26056 17 26179
spec 26015 1 26180
mp 25962 26181 3122
mp 24168 26182 3122
= 127 17
+ 7480 17
= 127 26185
imp 26186 89
imp 26005 26187
imp 26188 89
imp 26189 89
all 26190
= 184 24231
imp 26192 89
all 26193
imp 26194 89
+ 24236 17
= 720 26196
imp 26197 89
all 26198
imp 26199 89
imp 26200 89
imp 26195 26201
imp 26202 89
= 7199 5096
imp 26204 89
all 26205
imp 26206 89
+ 5101 542
= 17 26208
imp 26209 89
all 26210
imp 26211 89
imp 26212 89
imp 26207 26213
imp 26214 89
imp 26215 89
imp 7030 26216
imp 26217 89
imp 26218 89
imp 896 26219
imp 26220 89
imp 26221 89
all 26222
imp 26223 89
imp 26224 89
all 26225
imp 26226 89
= 142 26046
imp 26228 89
imp 26045 26229
imp 26230 89
imp 26231 89
all 26232
imp 26233 89
imp 20891 26234
imp 26227 26235
= 592 5290
imp 26237 89
all 26238
imp 26239 89
+ 5295 142
= 17 26241
imp 26242 89
all 26243
imp 26244 89
imp 26245 89
imp 26240 26246
imp 26247 89
imp 26248 89
imp 25015 26249
imp 26250 89
imp 26251 89
imp 896 26252
imp 26253 89
imp 26254 89
all 26255
imp 26256 89
imp 26257 89
all 26258
imp 26259 89
* 1298 753
s 26261
= 7 26262
imp 26263 89
all 26264
imp 26265 89
* 1 26262
+ 26267 5
= 976 26268
imp 26269 89
all 26270
imp 26271 89
imp 26272 89
imp 26266 26273
imp 26274 89
imp 5491 20261
all 26276
all 26277
all 26278
imp 26279 4051
imp 26280 89
imp 26281 89
imp 896 26282
imp 26283 89
imp 26284 89
all 26285
imp 26286 89
imp 26287 89
all 26288
imp 26289 89
imp 26290 26084
imp 26291 89
imp 26292 89
all 26293
imp 26294 89
imp 26275 26295
imp 26260 26296
all 26297
imp 975 20261
all 26299
all 26300
all 26301
imp 26302 1031
imp 26303 89
imp 26304 89
imp 896 26305
imp 26306 89
imp 26307 89
all 26308
imp 26309 89
imp 26310 89
all 26311
imp 26312 89
imp 1059 20304
all 26314
all 26315
all 26316
imp 26317 1114
imp 26318 89
imp 26319 89
imp 896 26320
imp 26321 89
imp 26322 89
all 26323
imp 26324 89
imp 26325 89
all 26326
imp 26327 89
imp 26328 21099
imp 26329 89
imp 26330 89
all 26331
imp 26332 89
imp 992 26333
imp 26313 26334
all 26335
all 26336
imp 9632 1031
imp 26338 89
imp 26339 89
imp 896 26340
imp 26341 89
imp 26342 89
all 26343
imp 26344 89
imp 26345 89
all 26346
imp 26347 89
imp 9961 1091
imp 499 26349
imp 1059 26350
all 26351
all 26352
all 26353
imp 26354 1114
imp 26355 89
imp 26356 89
imp 896 26357
imp 26358 89
imp 26359 89
all 26360
imp 26361 89
imp 26362 89
all 26363
imp 26364 89
imp 26365 1129
imp 26366 89
imp 26367 89
all 26368
imp 26369 89
imp 1075 26370
imp 26348 26371
all 26372
all 26373
all 26374
imp 9659 1031
imp 26376 89
imp 26377 89
imp 896 26378
imp 26379 89
imp 26380 89
all 26381
imp 26382 89
imp 26383 89
all 26384
imp 26385 89
= 9990 1068
imp 26387 89
all 26388
imp 26389 89
imp 26390 89
imp 1065 26391
imp 26392 89
imp 26393 1091
imp 499 26394
imp 1059 26395
all 26396
all 26397
all 26398
imp 26399 1114
imp 26400 89
imp 26401 89
imp 896 26402
imp 26403 89
imp 26404 89
all 26405
imp 26406 89
imp 26407 89
all 26408
imp 26409 89
imp 26410 1129
imp 26411 89
imp 26412 89
all 26413
imp 26414 89
imp 9655 26415
imp 26386 26416
all 26417
all 26418
all 26419
all 26420
spec 1141 549 3122
spec 26421 542 26422
spec 26375 394 26423
spec 26337 142 26424
spec 26298 17 26425
spec 26236 5 26426
mp 7000 26427 3122
mp 26203 26428 3122
+ 2865 17
+ 916 127
= 26431 1
subst 792 127 26185 3122 5404
+ 17409 127
= 26431 26434
= 592 7454
imp 26436 89
all 26437
imp 26438 89
+ 7459 142
= 17 26440
imp 26441 89
all 26442
imp 26443 89
imp 26444 89
imp 26439 26445
imp 26446 89
imp 26447 89
imp 25994 26448
imp 26449 89
imp 26450 89
imp 896 26451
imp 26452 89
imp 26453 89
all 26454
imp 26455 89
imp 26456 89
all 26457
imp 26458 89
= 1611 26020
imp 26460 89
all 26461
imp 26462 89
+ 26025 394
= 17 26464
imp 26465 89
all 26466
imp 26467 89
imp 26468 89
imp 26463 26469
imp 26470 89
imp 26471 89
imp 26019 26472
imp 26473 89
imp 26474 89
imp 896 26475
imp 26476 89
imp 26477 89
all 26478
imp 26479 89
imp 26480 89
all 26481
imp 26482 89
imp 26045 2090
imp 26483 26484
imp 26279 5508
imp 26486 89
imp 26487 89
imp 896 26488
imp 26489 89
imp 26490 89
all 26491
imp 26492 89
imp 26493 89
all 26494
imp 26495 89
imp 26290 119
imp 26496 26497
all 26498
spec 26499 5 3122
spec 26485 1 26500
mp 26459 26501 3122
mp 26005 26502 3122
refl 26430
law 26504
subst 26435 5 1 26503 26505
subst 26432 26185 127 26433 26506
subst 12995 26430 127 26507 3122
intro 26508
mp 26186 3122 3122
intro 26510
intro 26511
mp 26188 3122 26512
intro 26513
dne 26514
mp 26186 26509 26515
intro 26516
mp 26005 3122 3122
intro 26518
intro 26519
mp 26188 3122 26520
intro 26521
dne 26522
mp 26005 26517 26523
intro 26524
mp 26189 26525 3122
mp 12960 3122 26526
intro 26527
gen 26528
mp 26191 26429 26529
intro 26530
dne 26531
intro 26532
mp 25946 3122 3122
intro 26534
intro 26535
mp 25948 3122 26536
intro 26537
dne 26538
mp 25946 26533 26539
intro 26540
mp 25944 3122 3122
intro 26542
intro 26543
mp 25948 3122 26544
intro 26545
dne 26546
mp 25944 26541 26547
intro 26548
mp 25949 26549 3122
mp 26184 3122 26550
intro 26551
gen 26552
mp 25951 26183 26553
intro 26554
dne 26555
mp 37 3122 26556
intro 26557
gen 26558
mp 25932 25933 26559
intro 26560
dne 26561
intro 26562
intro 26563
gen 26564
gen 26565
intro 26566
gen 26567
mp 25844 25930 26568
gen 26569
gen 26570
gen 26571
mp 1209 25838 26572
intro 26573
+ 5268 17
= 127 26575
imp 26576 89
imp 25944 26577
imp 26578 89
imp 26579 89
all 26580
imp 26581 89
+ 7480 127
= 142 26583
imp 26584 89
imp 26005 26585
imp 26586 89
imp 26587 89
all 26588
imp 26589 89
* 1098 17
s 26591
= 7 26592
imp 26593 89
all 26594
imp 26595 89
* 1 26592
+ 26597 5
= 127 26598
imp 26599 89
all 26600
imp 26601 89
imp 26602 89
imp 26596 26603
imp 26604 89
imp 26605 89
all 26606
spec 363 142 7449
= 394 17781
imp 26609 89
imp 26045 26610
imp 26611 89
imp 26612 89
all 26613
imp 26614 89
spec 26613 1 3122
= 142 889
imp 26617 89
all 26618
imp 26619 89
imp 26620 89
imp 887 26621
imp 26622 89
= 549 1364
imp 26624 89
all 26625
imp 26626 89
imp 26627 89
imp 1363 26628
imp 26629 89
imp 1355 26630
imp 7754 26631
imp 24201 26632
all 26633
all 26634
all 26635
= 184 2959
imp 26637 89
all 26638
imp 26639 89
+ 2964 17
= 142 26641
imp 26642 89
all 26643
imp 26644 89
imp 26645 89
imp 26640 26646
imp 26647 89
imp 26648 89
imp 26636 26649
imp 26650 89
imp 26651 89
imp 26623 26652
imp 26653 89
imp 26654 89
all 26655
imp 26656 89
spec 26003 17 3122
= 246 7284
imp 26659 89
all 26660
imp 26661 89
+ 7289 0
= 127 26663
imp 26664 89
all 26665
imp 26666 89
imp 26667 89
imp 26662 26668
imp 26669 89
= 1079 7572
imp 26671 89
all 26672
imp 26673 89
+ 7577 1077
= 542 26675
imp 26676 89
all 26677
imp 26678 89
imp 26679 89
imp 26674 26680
imp 26681 89
imp 1075 26682
imp 7743 26683
imp 1059 26684
all 26685
all 26686
all 26687
imp 26688 26606
imp 26689 89
imp 26690 89
imp 26670 26691
imp 26692 89
spec 26655 5 3122
mp 26670 3122 3122
= 592 2985
imp 26696 89
all 26697
imp 26698 89
= 695 24155
imp 26700 89
all 26701
imp 26702 89
+ 24160 127
= 549 26704
imp 26705 89
all 26706
imp 26707 89
imp 26708 89
imp 26703 26709
imp 26710 89
* 591 1066
s 26712
= 7 26713
imp 26714 89
all 26715
imp 26716 89
* 1 26713
+ 26718 5
= 1346 26719
imp 26720 89
all 26721
imp 26722 89
imp 26723 89
imp 26717 26724
imp 26725 89
* 127 983
+ 26727 5
s 26728
+ 26729 1
= 26730 6709
imp 26731 89
all 26732
imp 26733 89
+ 6714 26728
= 549 26735
imp 26736 89
all 26737
imp 26738 89
imp 26739 89
imp 26734 26740
imp 26741 89
imp 26726 26742
imp 26711 26743
imp 26699 26744
= 1611 2597
imp 26746 89
all 26747
imp 26748 89
* 593 1346
s 26750
= 7 26751
imp 26752 89
all 26753
imp 26754 89
* 1 26751
+ 26756 5
= 1537 26757
imp 26758 89
all 26759
imp 26760 89
imp 26761 89
imp 26755 26762
imp 26763 89
= 1550 6817
imp 26765 89
all 26766
imp 26767 89
+ 6822 1548
= 720 26769
imp 26770 89
all 26771
imp 26772 89
imp 26773 89
imp 26768 26774
imp 26775 89
imp 26764 26776
imp 26203 26777
imp 26749 26778
all 26779
= 184 902
imp 26781 89
all 26782
imp 26783 89
+ 907 17
= 753 26785
imp 26786 89
all 26787
imp 26788 89
imp 26789 89
imp 26784 26790
imp 26791 89
= 1643 10180
imp 26793 89
all 26794
imp 26795 89
+ 10185 1641
= 753 26797
imp 26798 89
all 26799
imp 26800 89
imp 26801 89
imp 26796 26802
imp 26803 89
imp 1604 26804
imp 26792 26805
imp 3708 26806
all 26807
all 26808
spec 26809 17 3122
spec 26780 5 26810
spec 26745 1 26811
= 592 976
imp 26813 89
all 26814
imp 26815 89
imp 6906 6046
imp 26816 26817
spec 24876 720 24877
spec 26818 971 26819
mp 1059 26820 3122
= 6898 2985
imp 26822 89
all 26823
imp 26824 89
= 23173 5
imp 26826 89
all 26827
imp 26828 89
imp 26829 6906
imp 26825 26830
= 22919 17
imp 26832 89
all 26833
imp 26834 89
= 22919 5
imp 26836 89
all 26837
imp 26838 89
imp 123 26839
imp 26835 26840
all 26841
spec 140 720 3122
spec 26842 971 26843
spec 26831 971 26844
spec 117 720 3122
mp 6891 26845 26846
mp 5432 26847 23184
mp 6891 26821 26848
mp 1588 26812 26849
mp 7743 26850 3122
mp 1075 26851 3122
intro 26852
intro 26853
intro 26854
gen 26855
gen 26856
gen 26857
mp 26688 3122 26858
mp 26605 26859 3122
intro 26860
mp 26690 26695 26861
intro 26862
mp 26693 26694 26863
intro 26864
mp 26657 26658 26865
intro 26866
mp 26005 3122 26867
+ 2736 142
s 26869
+ 26870 1
* 1612 17
s 26872
= 26871 26873
imp 26874 89
all 26875
imp 26876 89
* 1 26873
+ 26878 26869
= 127 26879
imp 26880 89
all 26881
imp 26882 89
imp 26883 89
imp 26877 26884
imp 26885 89
= 1611 26873
imp 26887 89
all 26888
imp 26889 89
+ 26878 394
= 127 26891
imp 26892 89
all 26893
imp 26894 89
imp 26895 89
imp 26890 26896
imp 26897 89
* 2997 127
s 26899
= 7199 26900
imp 26901 89
all 26902
imp 26903 89
* 1 26900
+ 26905 542
= 142 26906
imp 26907 89
all 26908
imp 26909 89
imp 26910 89
imp 26904 26911
imp 26912 89
= 7 26900
imp 26914 89
all 26915
imp 26916 89
+ 26905 5
= 142 26918
imp 26919 89
all 26920
imp 26921 89
imp 26922 89
imp 26917 26923
imp 26924 89
imp 26925 12995
imp 26913 26926
* 4959 142
s 26928
= 184 26929
imp 26930 89
all 26931
imp 26932 89
* 1 26929
+ 26934 17
= 394 26935
imp 26936 89
all 26937
imp 26938 89
imp 26939 89
imp 26933 26940
imp 26941 89
= 7 26929
imp 26943 89
all 26944
imp 26945 89
+ 26934 5
= 394 26947
imp 26948 89
all 26949
imp 26950 89
imp 26951 89
imp 26946 26952
imp 26953 89
imp 26954 119
imp 26942 26955
all 26956
spec 7747 593 7768
spec 26957 142 26958
spec 26927 26583 26959
mp 26898 26960 3122
= 592 20878
imp 26962 89
all 26963
imp 26964 89
+ 20883 142
= 753 26966
imp 26967 89
all 26968
imp 26969 89
imp 26970 89
imp 26965 26971
imp 26972 89
= 5004 1298
imp 26974 89
all 26975
imp 26976 89
* 1298 127
s 26978
= 184 26979
imp 26980 89
all 26981
imp 26982 89
* 1 26979
+ 26984 17
= 142 26985
imp 26986 89
all 26987
imp 26988 89
imp 26989 89
imp 26983 26990
imp 26991 89
= 1426 26900
imp 26993 89
all 26994
imp 26995 89
+ 26905 1424
= 142 26997
imp 26998 89
all 26999
imp 27000 89
imp 27001 89
imp 26996 27002
imp 27003 89
imp 26275 27004
imp 26992 27005
imp 26977 27006
* 971 142
s 27008
= 184 27009
imp 27010 89
all 27011
imp 27012 89
* 1 27009
+ 27014 17
= 394 27015
imp 27016 89
all 27017
imp 27018 89
imp 27019 89
imp 27013 27020
imp 27021 89
= 7 21686
imp 27023 89
all 27024
imp 27025 89
+ 21691 5
= 983 27027
imp 27028 89
all 27029
imp 27030 89
imp 27031 89
imp 27026 27032
imp 27033 89
= 996 26929
imp 27035 89
all 27036
imp 27037 89
+ 26934 994
= 394 27039
imp 27040 89
all 27041
imp 27042 89
imp 27043 89
imp 27038 27044
imp 27045 89
imp 27034 27046
imp 27022 27047
imp 5427 27048
all 27049
imp 1588 26684
all 27051
all 27052
spec 27053 394 3122
spec 27050 1 27054
spec 27007 127 27055
spec 107 593 3122
mp 7776 27056 27057
mp 26605 27058 3122
mp 26973 27059 3122
mp 26886 26961 27060
mp 26584 26868 27061
intro 27062
mp 26587 26616 27063
intro 27064
mp 26615 3122 27065
intro 27066
gen 27067
mp 26607 26608 27068
intro 27069
dne 27070
intro 27071
mp 1030 3122 3122
intro 27073
intro 27074
mp 1032 3122 27075
intro 27076
dne 27077
mp 1030 27072 27078
intro 27079
mp 1014 3122 3122
intro 27081
intro 27082
mp 1032 3122 27083
intro 27084
dne 27085
mp 1014 27080 27086
intro 27087
mp 1033 3122 3122
intro 27089
intro 27090
mp 1035 3122 27091
intro 27092
dne 27093
mp 1033 27088 27094
intro 27095
mp 1035 3122 25810
intro 27097
dne 27098
mp 896 27096 27099
intro 27100
mp 1036 27101 3122
mp 26590 3122 27102
intro 27103
gen 27104
mp 1038 3122 27105
intro 27106
dne 27107
mp 26582 3122 27108
intro 27109
gen 27110
mp 1041 3122 27111
intro 27112
dne 27113
intro 27114
intro 27115
gen 27116
gen 27117
gen 27118
gen 27119
gen 27120
gen 27121
mp 1142 26574 27122
intro 27123
spec 7312 0 7358
mp 953 27125 3122
mp 896 27126 3122
intro 27127
mp 955 3122 7365
intro 27129
dne 27130
mp 953 27128 27131
intro 27132
mp 941 3122 3122
intro 27134
intro 27135
mp 955 3122 27136
intro 27137
dne 27138
mp 941 27133 27139
intro 27140
mp 956 3122 3122
intro 27142
intro 27143
mp 958 3122 27144
intro 27145
dne 27146
mp 956 27141 27147
intro 27148
mp 958 3122 25810
intro 27150
dne 27151
mp 896 27149 27152
intro 27153
mp 959 27154 3122
mp 1922 3122 27155
intro 27156
gen 27157
mp 961 3122 27158
intro 27159
dne 27160
mp 788 3122 27161
intro 27162
gen 27163
mp 964 3122 27164
intro 27165
dne 27166
intro 27167
gen 27168
gen 27169
gen 27170
gen 27171
mp 970 27124 27172
intro 27173
imp 18252 867
all 27175
imp 838 870
all 27177
all 27178
imp 27179 89
all 27180
imp 27181 89
imp 27182 89
all 27183
imp 27184 89
imp 27176 27185
imp 880 27186
all 27187
imp 23309 867
all 27189
imp 2700 870
all 27191
all 27192
imp 27193 89
all 27194
imp 27195 89
imp 27196 89
all 27197
imp 27198 89
imp 27190 27199
ind 880
imp 23357 864
imp 2700 27202
all 27203
all 27204
imp 27205 89
all 27206
imp 27207 89
spec 27197 0 3122
imp 23380 864
imp 2700 27210
all 27211
all 27212
spec 27206 0 3122
mp 27213 27214 8966
intro 27215
mp 27208 27209 27216
intro 27217
intro 27218
mp 27200 27201 27219
imp 317 867
spec 27221 1 3122
mp 18252 27222 23402
intro 27223
gen 27224
mp 869 3122 27225
imp 2769 870
all 27227
all 27228
imp 27229 89
all 27230
imp 27231 89
imp 27232 89
all 27233
imp 27234 89
imp 3258 89
imp 3096 89
all 27237
spec 3263 17 3122
mp 23447 27239 6047
imp 2585 870
all 27241
all 27242
imp 27243 89
all 27244
imp 27245 89
imp 27246 89
all 27247
imp 27248 89
imp 2574 870
all 27250
all 27251
imp 27252 89
all 27253
imp 27254 89
imp 27255 89
all 27256
imp 27257 89
imp 3525 870
all 27259
all 27260
imp 27261 89
all 27262
imp 27263 89
imp 27264 89
all 27265
imp 27266 89
imp 3453 864
imp 2574 27268
all 27269
all 27270
imp 27271 89
all 27272
imp 27273 89
spec 27265 5 3122
spec 27272 1 3122
imp 1260 3042
imp 1059 27277
imp 762 864
imp 5910 27279
all 27280
spec 27281 5 3122
spec 27278 1 27282
mp 3161 27283 3122
mp 558 27284 23646
intro 27285
mp 3161 27286 8459
mp 864 3122 27287
intro 27288
subst 3494 142 1 23711 3122
subst 209 549 5 8480 27290
mp 864 3122 27291
intro 27292
mp 3937 27289 27293
intro 27294
dne 27295
intro 27296
intro 27297
gen 27298
gen 27299
mp 27243 27276 27300
intro 27301
mp 27274 27275 27302
intro 27303
intro 27304
mp 23465 27305 23733
intro 27306
mp 1113 27307 23741
intro 27308
mp 23468 27309 3122
mp 27267 3122 27310
intro 27311
gen 27312
mp 23470 3122 27313
intro 27314
dne 27315
mp 27258 3122 27316
intro 27317
gen 27318
mp 23473 23525 27319
intro 27320
dne 27321
mp 27249 3122 27322
intro 27323
gen 27324
mp 27238 27240 27325
intro 27326
dne 27327
mp 27236 3122 27328
intro 27329
gen 27330
mp 875 3122 27331
intro 27332
dne 27333
mp 27235 3122 27334
intro 27335
gen 27336
mp 878 27226 27337
intro 27338
dne 27339
intro 27340
intro 27341
gen 27342
mp 27188 27220 27343
mp 881 27174 27344
intro 27345
imp 2128 1923
imp 16514 206
imp 794 27348
imp 27349 89
imp 27347 27350
imp 27351 89
imp 27352 89
imp 790 27353
imp 27354 89
imp 27355 89
all 27356
imp 27357 89
imp 18252 27358
all 27359
imp 791 840
imp 27361 798
imp 27362 89
imp 27363 89
imp 790 27364
imp 27365 89
imp 27366 89
all 27367
imp 27368 89
imp 409 27369
all 27370
imp 809 2936
imp 27372 815
imp 27373 89
imp 27374 89
imp 790 27375
imp 27376 89
imp 355 27377
imp 541 27378
all 27379
all 27380
imp 27381 89
all 27382
imp 27383 89
imp 27384 89
all 27385
imp 27386 89
imp 27371 27387
all 27388
spec 833 5 3122
spec 27389 1 27390
spec 831 208 27391
imp 2675 89
= 0 51
imp 206 27394
imp 2675 15898
imp 27393 3900
imp 207 27397
imp 27398 89
imp 27396 27399
imp 27400 89
imp 27401 89
imp 27395 27402
imp 27403 89
spec 27356 0 3122
mp 206 3122 3122
intro 27406
dne 27407
intro 27408
mp 27395 3122 27409
mp 2675 3122 3122
intro 27411
dne 27412
intro 27413
mp 27396 3122 27414
intro 17026
mp 27398 27415 27416
intro 27417
mp 27401 27410 27418
intro 27419
mp 27404 27405 27420
intro 27421
mp 27358 3122 27422
intro 27423
imp 206 7282
= 17 17
imp 2675 27426
imp 27393 1922
imp 207 27428
imp 27429 89
imp 27427 27430
imp 27431 89
imp 27432 89
imp 27425 27433
imp 27434 89
spec 27356 17 3122
mp 27425 3122 27409
intro 6791
mp 27427 3122 27438
intro 27414
mp 27429 27439 27440
intro 27441
mp 27432 27437 27442
intro 27443
mp 27435 27436 27444
intro 27445
mp 27358 3122 27446
intro 27447
mp 27393 27424 27448
intro 27449
dne 27450
mp 27358 3122 27451
intro 27452
= 51 51
imp 206 27454
= 51 17
imp 2675 27456
= 51 0
imp 27393 27458
imp 207 27459
imp 27460 89
imp 27457 27461
imp 27462 89
imp 27463 89
imp 27455 27464
imp 27465 89
spec 27356 51 3122
refl 51
law 27468
intro 27469
mp 27455 3122 27470
spec 5078 5 5079
mp 255 27472 3122
subst 5076 1 5 3122 9048
mp 11989 27473 27474
intro 27475
dne 27476
intro 27477
mp 27457 3122 27478
intro 27409
mp 27460 27479 27480
intro 27481
mp 27463 27471 27482
intro 27483
mp 27466 27467 27484
intro 27485
mp 27358 3122 27486
intro 27487
mp 207 27453 27488
intro 27489
dne 27490
intro 27491
gen 27492
mp 27360 27392 27493
intro 27494
gen 27495
gen 27496
mp 863 27346 27497
intro 27498
imp 18252 806
all 27500
imp 838 821
all 27502
all 27503
imp 27504 89
all 27505
imp 27506 89
imp 27507 89
all 27508
imp 27509 89
imp 27501 27510
imp 831 27511
all 27512
imp 23309 27358
all 27514
imp 2700 851
all 27516
all 27517
imp 27518 89
all 27519
imp 27520 89
imp 27521 89
all 27522
imp 27523 89
imp 27515 27524
ind 831
imp 23357 803
imp 2700 27527
all 27528
all 27529
imp 27530 89
all 27531
imp 27532 89
spec 27522 0 3122
imp 23380 27355
imp 2700 27535
all 27536
all 27537
spec 27531 0 3122
mp 27538 27539 8966
intro 27540
mp 27533 27534 27541
intro 27542
intro 27543
mp 27525 27526 27544
imp 850 89
all 27546
imp 27547 89
imp 317 27548
spec 27549 1 3122
mp 18252 27550 23402
intro 27551
gen 27552
mp 808 3122 27553
imp 355 2946
imp 2769 27555
all 27556
all 27557
imp 27558 89
all 27559
imp 27560 89
imp 27561 89
all 27562
imp 27563 89
imp 355 3945
imp 2934 27565
all 27566
all 27567
imp 27568 89
all 27569
imp 27570 89
imp 27571 89
all 27572
imp 27573 89
imp 2127 789
= 127 142
imp 27576 840
imp 27576 89
imp 27578 206
imp 15402 27579
imp 27580 89
imp 27577 27581
imp 27582 89
imp 27583 89
imp 27575 27584
imp 27585 89
imp 27586 89
all 27587
imp 820 89
all 27589
imp 27590 89
imp 3262 27591
spec 27592 17 3122
mp 23447 27593 6047
= 5 720
imp 27595 5451
imp 27595 89
imp 27597 206
imp 794 27598
imp 27599 89
imp 27596 27600
imp 27601 89
imp 27602 89
imp 790 27603
imp 27604 89
imp 355 27605
imp 2585 27606
all 27607
all 27608
imp 27609 89
all 27610
imp 27611 89
imp 27612 89
all 27613
imp 27614 89
imp 355 4141
imp 2574 27616
all 27617
all 27618
imp 27619 89
all 27620
imp 27621 89
imp 27622 89
all 27623
imp 27624 89
imp 355 4180
imp 3525 27626
all 27627
all 27628
imp 27629 89
all 27630
imp 27631 89
imp 27632 89
all 27633
imp 27634 89
imp 3453 4141
imp 2574 27636
all 27637
all 27638
imp 27639 89
all 27640
imp 27641 89
spec 27633 5 3122
spec 27640 1 3122
imp 1922 789
imp 25105 4131
imp 25106 206
imp 2183 27647
imp 27648 89
imp 27646 27649
imp 27650 89
imp 27651 89
imp 27645 27652
imp 27653 89
imp 1260 27654
imp 1059 27655
imp 762 4180
imp 5910 27657
all 27658
spec 27659 5 3122
spec 27656 1 27660
mp 3161 27661 3122
mp 558 27662 23646
intro 27663
mp 3161 27664 8459
mp 27605 3122 27665
intro 27666
imp 206 7281
imp 5451 4169
imp 5451 89
imp 27670 788
imp 207 27671
imp 27672 89
imp 27669 27673
imp 27674 89
imp 27675 89
imp 27668 27676
imp 27677 89
= 720 753
imp 27679 4131
imp 27679 89
imp 27681 206
imp 5453 27682
imp 27683 89
imp 27680 27684
imp 27685 89
imp 27686 89
imp 5449 27687
imp 27688 89
subst 27689 142 1 23711 3122
subst 27678 549 5 8480 27690
mp 27605 3122 27691
intro 27692
mp 3937 27667 27693
intro 27694
dne 27695
intro 27696
intro 27697
gen 27698
gen 27699
mp 27609 27644 27700
intro 27701
mp 27642 27643 27702
intro 27703
intro 27704
mp 23465 27705 23733
intro 27706
mp 1113 27707 23741
intro 27708
mp 23468 27709 3122
mp 27635 3122 27710
intro 27711
gen 27712
mp 23470 3122 27713
intro 27714
dne 27715
mp 27625 3122 27716
intro 27717
gen 27718
mp 23473 23525 27719
intro 27720
dne 27721
mp 27615 3122 27722
intro 27723
gen 27724
mp 27588 27594 27725
intro 27726
dne 27727
mp 27574 3122 27728
intro 27729
gen 27730
mp 826 3122 27731
intro 27732
dne 27733
mp 27564 3122 27734
intro 27735
gen 27736
mp 829 27554 27737
intro 27738
dne 27739
intro 27740
intro 27741
gen 27742
mp 27513 27545 27743
gen 27744
gen 27745
mp 834 27499 27746
intro 27747
imp 1260 89
all 27749
spec 10164 5 10177
* 591 720
s 27752
= 7 27753
imp 27754 89
all 27755
imp 27756 89
* 1 27753
+ 27758 5
= 753 27759
imp 27760 89
all 27761
imp 27762 89
imp 27763 89
imp 27757 27764
imp 27765 89
= 184 24155
imp 27767 89
all 27768
imp 27769 89
+ 24160 17
= 549 27771
imp 27772 89
all 27773
imp 27774 89
imp 27775 89
imp 27770 27776
imp 27777 89
imp 24168 119
imp 27778 27779
imp 24244 119
imp 26203 27781
all 27782
imp 915 119
imp 26792 27784
all 27785
all 27786
= 976 492
imp 27788 89
all 27789
imp 27790 89
imp 27791 89
imp 490 27792
imp 27793 89
= 976 647
imp 27795 89
all 27796
imp 27797 89
imp 27798 89
imp 646 27799
imp 27800 89
imp 27801 119
imp 27794 27802
all 27803
all 27804
all 27805
spec 660 394 3122
spec 27806 142 27807
spec 27787 17 27808
spec 27783 1 27809
spec 27780 5 27810
= 592 394
imp 27812 89
all 27813
imp 27814 89
imp 27766 24168
imp 27815 27816
imp 713 8321
all 27818
spec 27819 17 3122
spec 27817 1 27820
mp 18873 27821 3122
mp 1260 27822 3122
mp 1055 27811 27823
mp 7743 27824 3122
subst 27766 1 5 27825 3122
mp 25624 3122 27826
intro 27827
gen 27828
mp 27750 27751 27829
intro 27830
dne 27831
intro 27832
intro 27833
intro 27834
gen 27835
gen 27836
gen 27837
gen 27838
gen 27839
gen 27840
gen 27841
mp 787 27748 27842
intro 27843
imp 393 298
imp 259 27845
all 27846
= 19072 5
imp 27848 89
all 27849
imp 27850 89
imp 27851 89
imp 27847 27852
imp 27853 89
imp 27854 89
imp 259 27855
imp 27856 89
imp 27857 89
all 27858
+ 13281 1
= 27860 5
imp 27861 89
all 27862
imp 27863 89
imp 27864 89
imp 301 27865
imp 27866 89
imp 27867 89
imp 259 27868
imp 27869 89
imp 27870 89
all 27871
imp 27872 89
spec 311 128 3122
spec 27873 5 27874
imp 2822 23486
all 27876
all 27877
imp 27878 89
imp 1165 27879
imp 27880 89
imp 27881 89
all 27882
imp 27883 89
imp 27884 89
all 27885
imp 27886 89
imp 729 680
imp 713 27888
all 27889
all 27890
imp 27891 89
all 27892
imp 18369 298
imp 259 27894
all 27895
imp 762 680
imp 2822 27897
all 27898
all 27899
imp 27900 89
all 27901
imp 27902 89
imp 16747 27903
imp 27896 27904
imp 259 27905
= 7605 5
imp 27907 89
all 27908
imp 27909 89
imp 4168 680
imp 541 27911
all 27912
all 27913
imp 27914 89
all 27915
imp 27916 89
imp 27910 27917
imp 301 27918
imp 259 27919
all 27920
imp 25337 680
imp 541 27922
all 27923
all 27924
imp 27925 89
all 27926
imp 27927 89
imp 7613 27928
imp 301 27929
imp 259 27930
all 27931
all 27932
spec 693 142 3122
spec 27933 127 27934
spec 27921 17 27935
spec 27906 1 27936
mp 259 27937 3122
mp 27847 27938 3122
= 14761 13231
imp 27940 89
all 27941
imp 27942 89
= 16743 13281
imp 27944 89
all 27945
imp 27946 89
imp 27864 16747
imp 27947 27948
= 7605 17
imp 27950 89
all 27951
imp 27952 89
imp 123 27910
imp 27953 27954
all 27955
spec 140 142 3122
spec 27956 14686 27957
spec 27949 1 27958
= 14686 14686
spec 27941 5 3122
refl 14686
law 27962
mp 27960 27961 27963
intro 27964
mp 27943 27959 27965
mp 27851 27966 3122
mp 18364 27939 27967
imp 4168 355
imp 3161 27969
all 27970
all 27971
imp 27972 89
imp 24141 27973
imp 27974 89
imp 27975 89
all 27976
imp 27977 89
imp 27978 89
all 27979
imp 27980 89
* 593 127
s 27982
= 592 27983
imp 27984 89
all 27985
imp 27986 89
* 1 27983
+ 27988 142
= 5 27989
imp 27990 89
all 27991
imp 27992 89
imp 27993 89
imp 27987 27994
imp 27995 89
= 142 1523
imp 27997 89
all 27998
imp 27999 89
imp 28000 89
imp 1521 28001
imp 28002 89
= 127 1523
imp 28004 89
all 28005
imp 28006 89
imp 28007 89
imp 1521 28008
imp 28009 89
imp 28003 28010
imp 2822 28011
all 28012
all 28013
imp 28014 89
imp 27996 28015
imp 28016 89
imp 28017 89
all 28018
imp 18369 446
imp 259 28020
all 28021
imp 16751 527
imp 259 28023
all 28024
* 1098 142
s 28026
= 184 28027
imp 28028 89
all 28029
imp 28030 89
* 1 28027
+ 28032 17
= 5 28033
imp 28034 89
all 28035
imp 28036 89
imp 28037 89
imp 28031 28038
imp 28039 89
= 394 551
imp 28041 89
all 28042
imp 28043 89
imp 28044 89
imp 548 28045
imp 28046 89
imp 28047 565
imp 3161 28048
all 28049
all 28050
imp 28051 89
imp 28040 28052
imp 28053 89
imp 28054 89
all 28055
imp 28056 89
imp 294 28057
imp 28025 28058
imp 523 28059
imp 294 398
imp 259 28061
all 28062
= 5 7736
imp 28064 89
all 28065
imp 28066 89
imp 28067 89
imp 7735 28068
imp 28069 89
= 542 722
imp 28071 89
all 28072
imp 28073 89
imp 28074 89
imp 719 28075
imp 28076 89
= 127 722
imp 28078 89
all 28079
imp 28080 89
imp 28081 89
imp 719 28082
imp 28083 89
imp 28077 28084
imp 541 28085
all 28086
all 28087
imp 28088 89
imp 28070 28089
imp 28090 89
imp 28091 89
all 28092
imp 28093 89
imp 393 28094
imp 28063 28095
imp 389 28096
all 28097
spec 581 1 3122
spec 580 5 28099
spec 28098 127 28100
spec 28060 17 28101
mp 255 28102 3122
mp 28022 28103 3122
= 27860 17
imp 28105 89
all 28106
imp 28107 89
= 128 13281
imp 28109 89
all 28110
imp 28111 89
+ 549 142
= 143 28113
imp 28114 89
all 28115
imp 28116 89
+ 28113 1
= 28118 5
imp 28119 89
all 28120
imp 28121 89
imp 28122 665
imp 28117 28123
spec 19962 13231 19963
spec 28124 5 28125
= 14393 13231
spec 28110 394 3122
spec 17769 394 17770
mp 28127 28128 28129
intro 28130
mp 28112 28126 28131
mp 28108 28132 3122
mp 132 28104 28133
= 7199 2959
imp 28135 89
all 28136
imp 28137 89
+ 2964 542
= 17 28139
imp 28140 89
all 28141
imp 28142 89
imp 28143 89
imp 28138 28144
imp 28145 89
imp 4266 355
imp 2954 28147
all 28148
all 28149
imp 28150 89
imp 28146 28151
imp 28152 89
imp 28153 89
all 28154
imp 28155 89
imp 28156 89
all 28157
imp 28158 89
spec 28157 1 3122
imp 762 28010
imp 2822 28161
all 28162
all 28163
imp 28164 89
imp 27996 28165
imp 28166 89
spec 27976 17 3122
mp 27996 3122 3122
= 394 8271
imp 28170 89
all 28171
imp 28172 89
imp 28173 89
imp 8269 28174
imp 28175 89
= 142 8271
imp 28177 89
all 28178
imp 28179 89
imp 28180 89
imp 8269 28181
imp 28182 89
imp 28176 28183
imp 1146 28184
= 394 722
imp 28186 89
all 28187
imp 28188 89
imp 28189 89
imp 719 28190
imp 28191 89
imp 28077 28192
imp 2954 28193
all 28194
spec 28195 5 3122
spec 28185 1 28196
mp 2822 28197 3122
imp 1422 28176
imp 1146 28199
imp 4266 28077
imp 2954 28201
all 28202
spec 28203 5 3122
spec 28200 1 28204
mp 2822 28205 3122
mp 762 28206 3122
mp 28003 28198 28207
intro 28208
intro 28209
gen 28210
gen 28211
mp 28164 28169 28212
intro 28213
mp 28167 28168 28214
intro 28215
mp 27978 28160 28216
intro 28217
intro 28218
mp 28014 3122 3122
intro 28220
intro 28221
mp 28016 3122 28222
intro 28223
dne 28224
mp 28014 28219 28225
intro 28226
intro 28169
intro 28228
mp 28016 3122 28229
intro 28230
dne 28231
mp 27996 28227 28232
intro 28233
mp 28017 28234 3122
mp 28159 3122 28235
intro 28236
gen 28237
mp 28019 28134 28238
intro 28239
dne 28240
mp 27981 3122 28241
intro 28242
gen 28243
mp 27893 27968 28244
intro 28245
dne 28246
intro 28247
mp 27851 3122 3122
intro 28249
intro 28250
mp 27853 3122 28251
intro 28252
dne 28253
mp 27851 28248 28254
intro 28255
mp 27847 3122 3122
intro 28257
intro 28258
mp 27853 3122 28259
intro 28260
dne 28261
mp 27847 28256 28262
intro 28263
mp 27854 3122 3122
intro 28265
intro 28266
mp 27856 3122 28267
intro 28268
dne 28269
mp 27854 28264 28270
intro 28271
mp 259 3122 3122
intro 28273
intro 28274
mp 27856 3122 28275
intro 28276
dne 28277
mp 259 28272 28278
intro 28279
mp 27857 28280 3122
mp 27887 3122 28281
intro 28282
gen 28283
mp 27859 27875 28284
intro 28285
dne 28286
gen 28287
gen 28288
gen 28289
gen 28290
mp 746 27844 28291
intro 28292
imp 729 28010
imp 2133 28294
all 28295
all 28296
imp 28297 89
all 28298
imp 28299 89
imp 294 28300
all 28301
spec 28301 5 3122
mp 15762 28303 15788
intro 28304
imp 3052 28294
all 28306
all 28307
imp 28308 89
all 28309
imp 28310 89
imp 453 28311
imp 28301 28312
all 28313
imp 2700 681
all 28315
all 28316
imp 28317 89
all 28318
imp 28319 89
imp 8952 28320
ind 28301
imp 1530 23357
imp 2700 28323
all 28324
all 28325
spec 28318 0 3122
mp 28326 28327 8966
intro 28328
intro 28329
mp 28321 28322 28330
mp 294 3122 3122
imp 762 565
imp 838 28333
all 28334
all 28335
imp 28336 89
all 28337
imp 28338 89
imp 8278 89
all 28340
spec 5335 5 5348
imp 4168 28084
imp 2769 28343
all 28344
all 28345
imp 28346 89
all 28347
imp 28348 89
= 184 3996
imp 28350 89
all 28351
imp 28352 89
+ 4001 17
= 5 28354
imp 28355 89
all 28356
imp 28357 89
imp 28358 89
imp 28353 28359
imp 28360 89
imp 28192 28084
imp 713 28362
all 28363
all 28364
imp 28365 89
imp 28361 28366
imp 28367 89
imp 28368 89
all 28369
imp 18369 2200
imp 259 28371
all 28372
* 593 542
s 28374
= 184 28375
imp 28376 89
all 28377
imp 28378 89
* 1 28375
+ 28380 17
= 5 28381
imp 28382 89
all 28383
imp 28384 89
imp 28385 89
imp 28379 28386
imp 28387 89
= 542 755
imp 28389 89
all 28390
imp 28391 89
imp 28392 89
imp 752 28393
imp 28394 89
= 127 755
imp 28396 89
all 28397
imp 28398 89
imp 28399 89
imp 752 28400
imp 28401 89
imp 28395 28402
imp 2822 28403
all 28404
all 28405
imp 28406 89
imp 28388 28407
imp 28408 89
imp 28409 89
all 28410
imp 28411 89
imp 18369 28412
imp 28373 28413
imp 2930 28414
imp 294 15367
imp 259 28416
all 28417
= 5 25617
imp 28419 89
all 28420
imp 28421 89
imp 28422 89
imp 25616 28423
imp 28424 89
= 549 4161
imp 28426 89
all 28427
imp 28428 89
imp 28429 89
imp 4159 28430
imp 28431 89
= 127 4161
imp 28433 89
all 28434
imp 28435 89
imp 28436 89
imp 4159 28437
imp 28438 89
imp 28432 28439
imp 541 28440
all 28441
all 28442
imp 28443 89
imp 28425 28444
imp 28445 89
imp 28446 89
all 28447
imp 28448 89
imp 16751 28449
imp 28418 28450
imp 15966 28451
all 28452
= 720 551
imp 28454 89
all 28455
imp 28456 89
imp 28457 89
imp 548 28458
imp 28459 89
imp 28460 565
imp 541 28461
all 28462
all 28463
imp 28464 89
imp 537 28465
imp 28466 89
imp 28467 89
all 28468
imp 28469 89
imp 294 28470
imp 530 28471
imp 523 28472
all 28473
all 28474
spec 581 5 3122
spec 28475 127 28476
spec 28453 17 28477
spec 28415 1 28478
mp 389 28479 3122
= 8 549
imp 28481 89
all 28482
imp 28483 89
imp 28484 2200
imp 259 28485
spec 28486 1 3122
mp 259 28487 3122
= 143 542
imp 28489 89
all 28490
imp 28491 89
imp 18364 123
imp 15864 28493
spec 140 1 3122
spec 139 127 28495
spec 28494 394 28496
mp 393 28497 3122
mp 28492 28498 3122
mp 16751 28488 28499
intro 28500
intro 28501
gen 28502
mp 401 28480 28503
= 7605 142
imp 28505 89
all 28506
imp 28507 89
imp 7613 123
imp 8445 28509
spec 139 542 28495
spec 28510 127 28511
= 8 720
imp 28513 89
all 28514
imp 28515 89
imp 25312 28516
= 8 753
imp 28518 89
all 28519
imp 28520 89
imp 762 28521
all 28522
= 8 976
imp 28524 89
all 28525
imp 28526 89
imp 10171 28527
all 28528
all 28529
spec 586 542 3122
spec 28530 394 28531
spec 28523 17 28532
spec 28517 1 28533
mp 8278 28534 3122
mp 28484 28512 28535
mp 28508 28536 3122
mp 393 28504 28537
imp 4266 28402
imp 2934 28539
all 28540
all 28541
imp 28542 89
all 28543
imp 28544 89
spec 28543 1 3122
= 542 908
imp 28547 89
all 28548
imp 28549 89
imp 28550 89
imp 906 28551
imp 28552 89
= 142 908
imp 28554 89
all 28555
imp 28556 89
imp 28557 89
imp 906 28558
imp 28559 89
imp 28553 28560
imp 1407 28561
= 394 4161
imp 28563 89
all 28564
imp 28565 89
imp 28566 89
imp 4159 28567
imp 28568 89
imp 28432 28569
imp 3161 28570
all 28571
spec 28572 5 3122
spec 28562 1 28573
mp 713 28574 3122
imp 992 28553
imp 1407 28576
imp 8352 28432
imp 3161 28578
all 28579
spec 28580 5 3122
spec 28577 1 28581
mp 713 28582 3122
mp 4168 28583 3122
mp 28192 28575 28584
intro 28585
spec 8447 394 8448
spec 8454 394 8455
mp 2769 28588 3122
mp 15869 28587 28589
mp 812 28590 3122
mp 713 28586 28591
mp 28084 3122 28592
intro 28593
* 6 720
s 28595
= 184 28596
imp 28597 89
all 28598
imp 28599 89
* 1 28596
+ 28601 17
= 142 28602
imp 28603 89
all 28604
imp 28605 89
imp 28606 89
imp 28600 28607
imp 28608 89
subst 1942 5 394 3122 6292
* 1098 753
s 28611
= 7 28612
imp 28613 89
all 28614
imp 28615 89
* 1 28612
+ 28617 5
= 976 28618
imp 28619 89
all 28620
imp 28621 89
imp 28622 89
imp 28616 28623
imp 28624 89
* 1298 720
s 28626
= 7 28627
imp 28628 89
all 28629
imp 28630 89
* 1 28627
+ 28632 5
= 142 28633
imp 28634 89
all 28635
imp 28636 89
imp 28637 89
imp 28631 28638
imp 28639 89
= 592 28612
imp 28641 89
all 28642
imp 28643 89
+ 28617 142
= 976 28645
imp 28646 89
all 28647
imp 28648 89
imp 28649 89
imp 28644 28650
imp 28651 89
* 1298 976
s 28653
= 1611 28654
imp 28655 89
all 28656
imp 28657 89
* 1 28654
+ 28659 394
= 983 28660
imp 28661 89
all 28662
imp 28663 89
imp 28664 89
imp 28658 28665
imp 28666 89
= 7 28654
imp 28668 89
all 28669
imp 28670 89
+ 28659 5
= 983 28672
imp 28673 89
all 28674
imp 28675 89
imp 28676 89
imp 28671 28677
imp 28678 89
imp 28679 7699
imp 28667 28680
* 971 983
s 28682
= 184 28683
imp 28684 89
all 28685
imp 28686 89
* 1 28683
+ 28688 17
= 1066 28689
imp 28690 89
all 28691
imp 28692 89
imp 28693 89
imp 28687 28694
imp 28695 89
= 7 28683
imp 28697 89
all 28698
imp 28699 89
+ 28688 5
= 1066 28701
imp 28702 89
all 28703
imp 28704 89
imp 28705 89
imp 28700 28706
imp 28707 89
imp 28708 119
imp 28696 28709
all 28710
= 184 1341
imp 28712 89
all 28713
imp 28714 89
+ 1347 17
= 1346 28716
imp 28717 89
all 28718
imp 28719 89
imp 28720 89
imp 28715 28721
imp 28722 89
imp 1355 119
imp 28723 28724
all 28725
all 28726
= 1537 492
imp 28728 89
all 28729
imp 28730 89
imp 28731 89
imp 490 28732
imp 28733 89
= 1537 647
imp 28735 89
all 28736
imp 28737 89
imp 28738 89
imp 646 28739
imp 28740 89
imp 28741 119
imp 28734 28742
all 28743
all 28744
all 28745
spec 660 753 3122
spec 28746 720 28747
spec 28727 394 28748
spec 28711 127 28749
spec 28681 1 28750
mp 28652 28751 3122
mp 28625 28752 3122
subst 28640 127 1 28753 3122
intro 28754
* 6 976
s 28756
= 184 28757
imp 28758 89
all 28759
imp 28760 89
* 1 28757
+ 28762 17
= 983 28763
imp 28764 89
all 28765
imp 28766 89
imp 28767 89
imp 28761 28768
imp 28769 89
subst 810 394 5 28610 22060
subst 28770 5 394 28771 3122
mp 28625 28755 28772
subst 28609 394 5 28610 28773
mp 28084 3122 28774
intro 28775
mp 812 28594 28776
intro 28777
dne 28778
intro 28779
intro 28780
gen 28781
gen 28782
mp 28346 28546 28783
intro 28784
intro 28785
mp 28365 3122 3122
intro 28787
intro 28788
mp 28367 3122 28789
intro 28790
dne 28791
mp 28365 28786 28792
intro 28793
mp 28361 3122 3122
intro 28795
intro 28796
mp 28367 3122 28797
intro 28798
dne 28799
mp 28361 28794 28800
intro 28801
mp 28368 28802 3122
mp 28545 3122 28803
intro 28804
gen 28805
mp 28370 28538 28806
intro 28807
dne 28808
mp 28349 3122 28809
intro 28810
gen 28811
mp 28341 28342 28812
intro 28813
dne 28814
mp 28339 3122 28815
intro 28816
gen 28817
mp 28299 28332 28818
intro 28819
dne 28820
intro 28821
imp 201 123
imp 18994 28823
spec 139 208 28495
spec 28824 17 28825
spec 117 1 3122
mp 117 28826 28827
mp 453 28828 3122
mp 294 28822 28829
intro 28830
intro 28831
gen 28832
mp 28314 28331 28833
mp 28302 28305 28834
intro 28835
intro 28836
intro 28837
gen 28838
gen 28839
gen 28840
gen 28841
mp 694 28293 28842
intro 28843
+ 500 5
= 28845 394
imp 28846 89
all 28847
imp 28848 89
imp 28849 89
imp 646 28850
imp 28851 89
+ 500 17
= 28853 394
imp 28854 89
all 28855
imp 28856 89
imp 28857 89
imp 490 28858
imp 28859 89
= 695 3996
imp 28861 89
all 28862
imp 28863 89
* 3996 1
+ 28865 127
= 28866 542
imp 28867 89
all 28868
imp 28869 89
imp 28870 89
imp 28864 28871
imp 28872 89
+ 28865 5
= 28874 542
imp 28875 89
all 28876
imp 28877 89
imp 28878 89
imp 4000 28879
imp 28880 89
imp 28881 2090
imp 28873 28882
* 28375 1
+ 28884 17
= 28885 549
imp 28886 89
all 28887
imp 28888 89
imp 28889 89
imp 28379 28890
imp 28891 89
= 7 28375
imp 28893 89
all 28894
imp 28895 89
+ 28884 5
= 28897 549
imp 28898 89
all 28899
imp 28900 89
imp 28901 89
imp 28896 28902
imp 28903 89
imp 28904 119
imp 28892 28905
all 28906
= 617 720
imp 28908 89
all 28909
imp 28910 89
imp 28911 89
imp 616 28912
imp 28913 89
= 319 720
imp 28915 89
all 28916
imp 28917 89
imp 28918 89
imp 317 28919
imp 28920 89
imp 28921 119
imp 28914 28922
all 28923
all 28924
spec 636 142 3122
spec 28925 332 28926
spec 28907 5 28927
spec 28883 1 28928
imp 4009 28881
* 544 1
+ 28931 5
= 28932 549
imp 28933 89
all 28934
imp 28935 89
imp 28936 89
imp 548 28937
imp 28938 89
imp 558 28939
all 28940
= 339 720
imp 28942 89
all 28943
imp 28944 89
imp 28945 89
imp 337 28946
imp 28947 89
imp 24117 28948
all 28949
all 28950
spec 641 142 3122
spec 28951 127 28952
spec 28941 17 28953
spec 28930 5 28954
mp 499 28955 3122
mp 28860 28929 28956
spec 28930 1 28954
mp 654 28958 3122
mp 28852 28957 28959
intro 28960
intro 28961
gen 28962
gen 28963
gen 28964
gen 28965
gen 28966
mp 661 28844 28967
intro 28968
mp 337 3122 3122
intro 28970
intro 28971
mp 354 3122 28972
intro 28973
dne 28974
mp 337 3122 28975
mp 352 3122 3122
intro 28977
intro 28978
mp 354 3122 28979
intro 28980
dne 28981
spec 28855 1 3122
* 458 5
+ 28984 17
= 28985 1
subst 840 142 348 3122 5083
= 28985 42
= 500 491
spec 66 333 3122
spec 28989 1 28990
refl 339
law 28992
subst 28988 338 347 28991 28993
subst 28986 348 142 28987 28994
mp 340 28983 28995
intro 28996
mp 28857 3122 28997
intro 28998
gen 28999
mp 351 28982 29000
intro 29001
dne 29002
mp 343 28976 29003
intro 29004
intro 29005
gen 29006
gen 29007
gen 29008
gen 29009
mp 642 28969 29010
intro 29011
imp 603 89
all 29013
+ 598 17
= 599 29015
= 14676 9446
imp 29017 12960
spec 16870 17 16871
spec 29018 598 29019
+ 7427 142
= 29021 1
+ 3068 127
+ 7427 127
= 29023 29024
= 592 1098
imp 29026 89
all 29027
imp 29028 89
+ 1151 127
= 29030 542
+ 3068 142
= 29032 542
imp 29033 219
imp 29031 29034
imp 29029 29035
= 1611 1298
imp 29037 89
all 29038
imp 29039 89
+ 1099 142
= 29041 549
+ 3104 394
= 29043 549
imp 29044 219
imp 29042 29045
imp 29040 29046
all 29047
= 7199 971
imp 29049 89
all 29050
imp 29051 89
+ 2958 394
= 29053 720
+ 3129 17
= 29055 720
imp 29056 219
imp 29054 29057
imp 29052 29058
all 29059
all 29060
+ 3360 127
= 29062 753
+ 3362 17
= 29064 753
imp 29065 219
imp 29063 29066
imp 3994 29067
all 29068
all 29069
all 29070
all 16801
spec 611 394 3122
spec 29072 142 29073
spec 29071 17 29074
spec 29061 127 29075
spec 29048 1 29076
spec 29036 5 29077
mp 3157 29078 3122
mp 603 29079 3122
mp 600 29080 3122
mp 123 9014 29081
= 1611 1098
imp 29083 89
all 29084
imp 29085 89
= 29021 542
= 29023 542
imp 29088 294
imp 29087 29089
imp 29086 29090
= 7199 1298
imp 29092 89
all 29093
imp 29094 89
+ 1099 394
= 29096 549
+ 3104 142
= 29098 549
imp 29099 219
imp 29097 29100
imp 29095 29101
all 29102
= 5004 971
imp 29104 89
all 29105
imp 29106 89
+ 2958 542
= 29108 720
imp 29109 29057
imp 29107 29110
all 29111
all 29112
spec 29071 127 29074
spec 29113 17 29114
spec 29103 5 29115
spec 29091 1 29116
mp 597 29117 3122
mp 600 29118 3122
mp 603 29119 3122
mp 219 29082 29120
subst 1942 5 1 29121 6292
subst 2675 1 5 29122 4017
refl 29015
law 29124
subst 29025 5 1 29123 29125
= 1 29030
refl 602
law 29128
subst 29127 602 394 3122 29129
subst 11058 602 29015 29126 29130
subst 29022 394 29015 29131 3122
mp 29016 29020 29132
mp 26184 3122 29133
intro 29134
gen 29135
mp 29014 3122 29136
intro 29137
dne 29138
mp 37 3122 29139
intro 29140
gen 29141
mp 620 3122 29142
intro 29143
dne 29144
intro 29145
mp 628 3122 3122
intro 29147
intro 29148
mp 630 3122 29149
intro 29150
dne 29151
mp 628 29146 29152
intro 29153
mp 317 3122 3122
intro 29155
intro 29156
mp 630 3122 29157
intro 29158
dne 29159
mp 317 29154 29160
intro 29161
mp 631 29162 3122
intro 29163
mp 621 3122 3122
intro 29165
intro 29166
mp 623 3122 29167
intro 29168
dne 29169
mp 621 29164 29170
intro 29171
intro 18295
intro 29173
mp 623 3122 29174
intro 29175
dne 29176
mp 616 29172 29177
intro 29178
mp 624 29179 3122
intro 29180
intro 29181
gen 29182
gen 29183
gen 29184
gen 29185
mp 637 29012 29186
intro 29187
s 29021
+ 29189 1
= 29190 29021
imp 29191 89
all 29192
imp 29193 89
spec 196 599 3122
+ 29030 1
= 29196 29021
imp 29197 89
all 29198
imp 29199 89
= 29190 29030
imp 29201 89
all 29202
imp 29203 89
+ 7777 394
s 29205
+ 29206 1
+ 26591 142
= 29207 29208
imp 29209 89
all 29210
imp 29211 89
+ 29208 1
= 29213 5
imp 29214 89
all 29215
imp 29216 89
= 29207 5
imp 29218 89
all 29219
imp 29220 89
imp 29217 29221
imp 29212 29222
* 1298 142
+ 29224 542
s 29225
+ 29226 1
= 29227 17
imp 29228 89
all 29229
imp 29230 89
= 29227 5
imp 29232 89
all 29233
imp 29234 89
imp 123 29235
imp 29231 29236
all 29237
s 599
spec 140 29239 3122
spec 29238 602 29240
spec 29223 599 29241
+ 7427 593
+ 29243 1
= 29244 29030
imp 29245 89
all 29246
imp 29247 89
= 29190 29243
imp 29249 89
all 29250
imp 29251 89
+ 7777 1098
= 29207 29253
imp 29254 89
all 29255
imp 29256 89
+ 29253 1
= 29258 5
imp 29259 89
all 29260
imp 29261 89
imp 29262 29221
imp 29257 29263
+ 598 591
spec 29238 29265 29240
spec 29264 602 29266
+ 7427 591
+ 29268 1
= 29269 29243
imp 29270 89
all 29271
imp 29272 89
= 29190 29268
imp 29274 89
all 29275
imp 29276 89
+ 7777 593
= 29207 29278
imp 29279 89
all 29280
imp 29281 89
+ 29278 1
= 29283 5
imp 29284 89
all 29285
imp 29286 89
imp 29287 29221
imp 29282 29288
+ 598 313
spec 29238 29290 29240
spec 29289 29265 29291
= 29239 29290
= 29189 1
imp 29294 29221
spec 125 29239 3122
spec 29295 29290 29296
= 1 29268
addS 598 127
law 29299
refl 29290
law 29301
subst 29298 29290 29239 29300 29302
mp 29293 29297 29303
mp 29277 29292 29304
+ 7427 1
= 29306 7427
imp 29307 89
all 29308
imp 29309 89
+ 7777 1
= 29311 7777
imp 29312 89
all 29313
imp 29314 89
+ 7777 5
= 29283 29316
imp 29317 89
all 29318
imp 29319 89
imp 7196 29320
imp 29315 29321
+ 29224 1
= 29323 29224
imp 29324 89
all 29325
imp 29326 89
+ 29224 17
+ 29328 1
+ 29224 5
= 29329 29330
imp 29331 89
all 29332
imp 29333 89
imp 123 29334
imp 29327 29335
all 29336
+ 8623 1
= 29338 127
imp 29339 89
all 29340
imp 29341 89
+ 8623 17
+ 29343 1
= 29344 150
imp 29345 89
all 29346
imp 29347 89
imp 123 29348
imp 29342 29349
all 29350
all 29351
spec 159 598 3122
spec 29352 598 29353
spec 29337 313 29354
spec 29322 591 29355
spec 107 598 3122
mp 29310 29356 29357
mp 597 29358 3122
mp 29273 29305 29359
mp 29252 29267 29360
+ 1151 1
= 29362 29030
imp 29363 89
all 29364
imp 29365 89
= 29244 1151
imp 29367 89
all 29368
imp 29369 89
= 29258 26591
imp 29371 89
all 29372
imp 29373 89
+ 26591 1
= 29375 5
imp 29376 89
all 29377
imp 29378 89
imp 29379 29262
imp 29374 29380
+ 29224 1298
+ 29382 1
= 29383 17
imp 29384 89
all 29385
imp 29386 89
= 29383 5
imp 29388 89
all 29389
imp 29390 89
imp 123 29391
imp 29387 29392
all 29393
spec 140 29265 3122
spec 29394 601 29395
spec 29381 602 29396
* 593 183
+ 29398 1
= 29399 1151
imp 29400 89
all 29401
imp 29402 89
= 29244 29398
imp 29404 89
all 29405
imp 29406 89
* 1098 313
= 29258 29408
imp 29409 89
all 29410
imp 29411 89
+ 29408 1
= 29413 5
imp 29414 89
all 29415
imp 29416 89
imp 29417 29262
imp 29412 29418
* 591 6
spec 29394 29420 29395
spec 29419 601 29421
= 29265 29420
= 29243 1
imp 29424 29262
spec 125 29265 3122
spec 29425 29420 29426
= 1 29398
mulS 591 5
law 29429
refl 29420
law 29431
subst 29428 29420 29265 29430 29432
mp 29423 29427 29433
mp 29407 29422 29434
= 29413 1099
imp 29436 89
all 29437
imp 29438 89
imp 4994 29439
imp 7776 29440
* 1298 17
+ 29442 1
= 29443 2958
imp 29444 89
all 29445
imp 29446 89
imp 123 29447
imp 26977 29448
all 29449
= 5009 127
imp 29451 89
all 29452
imp 29453 89
* 971 17
+ 29455 1
= 29456 163
imp 29457 89
all 29458
imp 29459 89
imp 123 29460
imp 29454 29461
all 29462
all 29463
spec 172 591 3122
spec 29464 591 29465
spec 29450 6 29466
spec 29441 1 29467
mp 7192 29468 7810
mp 201 29469 3122
mp 29403 29435 29470
mp 29370 29397 29471
= 602 602
spec 29364 17 3122
mp 29473 29474 29129
intro 29475
mp 29366 29472 29476
mp 29248 29361 29477
mp 29204 29242 29478
= 602 599
= 29030 1
imp 29481 29217
spec 125 602 3122
spec 29482 599 29483
= 1 29021
refl 599
law 29486
subst 29485 599 394 3122 29487
subst 29481 394 599 29488 3122
mp 29480 29484 29489
mp 29200 29479 29490
mp 29194 29195 29491
intro 29492
imp 219 89
spec 589 1 3122
spec 588 5 29495
mp 29494 29496 3122
mp 201 29493 29497
intro 29498
dne 29499
intro 29500
intro 29501
intro 29502
gen 29503
gen 29504
gen 29505
gen 29506
gen 29507
gen 29508
mp 612 29188 29509
intro 29510
spec 225 1 3122
spec 224 5 29512
mp 219 29513 19836
imp 2090 136
spec 125 5 3122
spec 29515 1 29516
subst 2675 1 5 3122 4017
mp 119 29517 29518
mp 123 3122 29519
intro 29520
mp 27393 29514 29521
intro 29522
gen 29523
gen 29524
mp 590 29511 29525
intro 29526
+ 5 347
= 29528 142
spec 15862 347 3122
* 5 458
+ 17 29531
= 29532 1
spec 16387 347 16388
subst 29533 348 142 28987 29534
mp 29529 29530 29535
intro 29536
mp 15864 3122 29537
intro 29538
gen 29539
mp 351 28982 29540
intro 29541
dne 29542
intro 29543
gen 29544
gen 29545
gen 29546
gen 29547
mp 587 29527 29548
intro 29549
* 25691 1
* 3996 17
s 29552
= 29551 29553
imp 29554 89
all 29555
imp 29556 89
imp 2042 29557
all 29558
imp 29559 89
all 29560
imp 219 398
imp 259 29562
all 29563
* 6 542
s 29565
* 29566 1
* 8265 17
s 29568
= 29567 29569
imp 29570 89
all 29571
imp 29572 89
imp 453 29573
all 29574
imp 29575 89
all 29576
imp 29577 89
imp 29564 29578
imp 389 29579
spec 472 17 3122
spec 29580 5 29581
mp 523 29582 3122
mp 530 29583 3122
+ 4001 127
= 5 29585
imp 29586 89
all 29587
imp 29588 89
imp 29589 89
imp 28864 29590
imp 29591 89
imp 729 28084
imp 713 29593
all 29594
all 29595
imp 29596 89
imp 29592 29597
imp 29598 89
imp 29599 89
all 29600
imp 29601 89
s 28984
* 457 394
+ 29604 17
* 29603 29605
+ 394 29606
= 29607 492
imp 29608 89
all 29609
imp 29610 89
imp 29611 89
imp 490 29612
imp 29613 89
* 28375 127
s 29615
* 28374 549
+ 29617 142
* 29616 29618
+ 549 29619
= 29620 551
imp 29621 89
all 29622
imp 29623 89
imp 29624 89
imp 548 29625
imp 29626 89
imp 558 29627
imp 541 29628
all 29629
all 29630
imp 29631 89
imp 29614 29632
imp 29633 89
s 338
* 332 142
+ 29636 5
* 29635 29637
+ 142 29638
spec 29600 29639 3122
= 25 457
imp 29641 89
all 29642
imp 29643 89
imp 136 8453
spec 190 5 3122
spec 29645 332 29646
= 143 457
imp 29648 89
all 29649
imp 29650 89
imp 18364 136
imp 16738 29652
spec 19007 127 19008
spec 29653 332 29654
mp 15782 29655 3122
+ 3345 1
= 29657 457
imp 29658 89
all 29659
imp 29660 89
= 143 3345
imp 29662 89
all 29663
imp 29664 89
= 14761 2540
imp 29666 89
all 29667
imp 29668 89
+ 2540 1
= 29670 5
imp 29671 89
all 29672
imp 29673 89
imp 29674 18364
imp 29669 29675
= 16743 17
imp 29677 89
all 29678
imp 29679 89
imp 123 16747
imp 29680 29681
all 29682
spec 140 127 3122
spec 29683 7313 29684
spec 29676 332 29685
= 127 7313
spec 19711 7313 19712
= 1 3345
spec 56 127 3122
refl 7313
law 29691
subst 29689 7313 127 29690 29692
mp 29687 29688 29693
mp 29665 29686 29694
= 29670 598
imp 29696 89
all 29697
imp 29698 89
imp 18364 29699
imp 6935 29700
= 246 593
imp 29702 89
all 29703
imp 29704 89
+ 7283 1
= 29706 1151
imp 29707 89
all 29708
imp 29709 89
imp 123 29710
imp 29705 29711
all 29712
= 29706 163
imp 29714 89
all 29715
imp 29716 89
imp 123 29717
imp 523 29718
all 29719
all 29720
spec 172 51 3122
spec 29721 183 29722
spec 29713 127 29723
spec 29701 127 29724
spec 250 17 3122
mp 16694 29725 29726
spec 107 127 3122
mp 19061 29727 29728
mp 29661 29695 29729
mp 29651 29656 29730
mp 29644 29647 29731
mp 490 3122 29732
* 1 29637
+ 29734 142
* 29735 333
+ 29736 5
= 29639 29737
spec 29609 29735 3122
s 500
* 29740 29605
+ 394 29741
* 1 29605
+ 29743 394
* 29744 458
+ 29745 17
= 29742 29746
s 28865
* 3995 542
+ 29749 5
* 29748 29750
+ 542 29751
* 1 29750
+ 29753 542
* 29754 3996
+ 29755 5
= 29752 29756
all 29757
s 28884
* 28374 17
+ 29760 5
* 29759 29761
+ 17 29762
* 1 29761
+ 29764 17
* 29765 28375
+ 29766 5
= 29763 29767
all 29768
all 29769
spec 485 332 3122
spec 29770 142 29771
spec 29758 5 29772
spec 29747 1 29773
mp 29738 29739 29774
intro 29775
mp 29611 29733 29776
intro 29777
mp 29614 3122 29778
= 28931 29619
imp 29780 89
all 29781
imp 29782 89
* 1247 1
= 29784 5
imp 29785 89
all 29786
imp 29787 89
+ 720 5
= 29789 25617
imp 29790 89
all 29791
imp 29792 89
imp 29793 89
imp 25616 29794
imp 29795 89
imp 29788 29796
imp 25624 29797
+ 29749 127
* 29553 29799
= 184 27753
imp 29801 89
all 29802
imp 29803 89
+ 27758 17
= 753 29805
imp 29806 89
all 29807
imp 29808 89
imp 29809 89
imp 29804 29810
imp 29811 89
* 27753 1
= 29813 5
imp 29814 89
all 29815
imp 29816 89
+ 753 5
= 29818 29805
imp 29819 89
all 29820
imp 29821 89
imp 29822 89
imp 29804 29823
imp 29824 89
imp 29817 29825
imp 29812 29826
all 29827
* 1409 1
= 29829 5
imp 29830 89
all 29831
imp 29832 89
+ 976 5
= 29834 25261
imp 29835 89
all 29836
imp 29837 89
imp 29838 89
imp 25260 29839
imp 29840 89
imp 29833 29841
imp 25268 29842
all 29843
all 29844
= 983 492
imp 29846 89
all 29847
imp 29848 89
imp 29849 89
imp 490 29850
imp 29851 89
+ 983 5
= 29853 492
imp 29854 89
all 29855
imp 29856 89
imp 29857 89
imp 490 29858
imp 29859 89
imp 504 29860
imp 29852 29861
all 29862
all 29863
all 29864
spec 518 542 3122
spec 29865 394 29866
spec 29845 5 29867
spec 29828 1 29868
spec 29798 29800 29869
mp 558 29870 3122
= 28931 29616
imp 29872 89
all 29873
imp 29874 89
* 1098 549
s 29876
* 29877 142
s 29878
= 29784 29879
imp 29880 89
all 29881
imp 29882 89
* 29879 5
= 29784 29884
imp 29885 89
all 29886
imp 29887 89
imp 29883 29888
= 29813 17
imp 29890 89
all 29891
imp 29892 89
= 29813 69
imp 29894 89
all 29895
imp 29896 89
imp 29893 29897
all 29898
spec 279 25691 3122
spec 29899 29553 29900
spec 29889 29799 29901
* 6 549
s 29903
* 29904 1
= 29905 29879
imp 29906 89
all 29907
imp 29908 89
imp 9782 29909
spec 29910 5 3122
mp 541 29911 3122
mp 29875 29902 29912
mp 29783 29871 29913
intro 29914
intro 29915
gen 29916
gen 29917
mp 29631 29779 29918
intro 29919
mp 29634 29640 29920
intro 29921
mp 29602 3122 29922
intro 29923
gen 29924
mp 29561 29584 29925
intro 29926
dne 29927
intro 29928
intro 29929
intro 29930
gen 29931
gen 29932
gen 29933
gen 29934
mp 582 29550 29935
intro 29936
mp 490 3122 3122
intro 29938
intro 29939
mp 498 3122 29940
intro 29941
dne 29942
mp 490 3122 29943
mp 496 3122 3122
intro 29945
intro 29946
mp 498 3122 29947
intro 29948
dne 29949
= 13260 29585
imp 29951 89
all 29952
imp 29953 89
= 28865 17
imp 29955 89
all 29956
+ 549 127
+ 28380 142
= 29958 29959
imp 29960 89
all 29961
imp 29962 89
* 8 3996
+ 29964 127
= 13260 29965
spec 29961 8 3122
* 18 28375
+ 29968 142
= 9446 29969
* 5 3996
+ 29971 127
subst 2936 542 29972 3122 12015
* 17 28375
+ 29974 142
+ 29975 1
= 29976 29969
* 28375 5
= 1 29978
refl 28865
law 29980
subst 29979 28865 17 3122 29981
subst 1923 17 28865 29982 6791
+ 29975 29978
= 29984 1
* 1 15278
* 5 15278
+ 2701 127
+ 29987 29988
+ 5 29989
+ 5268 29990
+ 29986 29991
+ 1 29992
= 1 29969
= 29969 1
+ 29987 2701
+ 5 29996
+ 5268 29997
+ 29986 29998
+ 1 29999
+ 30000 127
* 5 15343
* 17 15343
+ 30003 1261
+ 17 30004
+ 2865 30005
+ 30002 30006
+ 5 30007
+ 30008 142
= 30009 1
+ 29999 127
+ 1 30011
+ 30007 142
+ 5 30013
= 30014 8
= 30013 1
+ 29998 127
+ 29986 30017
+ 30006 142
+ 30002 30019
+ 30002 1
= 30020 30021
= 30019 1
+ 29997 127
+ 5268 30024
+ 30005 142
+ 2865 30026
= 30027 14660
= 30026 1
+ 29996 127
+ 5 30030
+ 30004 142
+ 17 30032
= 30033 25
+ 30004 1
+ 30003 14759
= 30035 30036
* 127 18475
+ 30038 5
+ 30039 1
+ 30038 8
= 30040 30041
all 30042
spec 23 29987 3122
spec 30043 2701 30044
spec 30037 127 30045
refl 30031
law 30047
subst 30034 30030 29989 30046 30048
+ 30005 1
+ 17 30035
= 30050 30051
+ 127 8
= 174 30053
all 30054
spec 23 5 3122
spec 30055 29996 30056
spec 30052 127 30057
subst 30029 30031 29990 30049 30058
refl 30025
law 30060
subst 30028 30024 29990 30059 30061
+ 30006 1
+ 2865 30050
= 30063 30064
spec 14728 29997 14729
spec 30065 127 30066
subst 30023 30025 29991 30062 30067
refl 30018
law 30069
subst 30022 30017 29991 30068 30070
+ 30007 1
+ 30002 30063
= 30072 30073
* 17 18475
+ 30075 5
+ 30076 1
+ 30075 8
= 30077 30078
all 30079
spec 23 29986 3122
spec 30080 29998 30081
spec 30074 127 30082
subst 30016 30018 29992 30071 30083
refl 30012
law 30085
subst 30015 30011 29992 30084 30086
+ 30008 1
+ 5 30072
= 30088 30089
spec 23 1 3122
spec 22 29999 30091
spec 30090 127 30092
subst 30010 30012 29993 30087 30093
= 29969 14676
= 29968 1
+ 15278 394
+ 51 30097
* 13 30098
+ 15343 542
+ 51 30100
* 18923 30101
= 30102 1
+ 29986 5268
+ 1 30104
+ 30105 29997
+ 30002 2865
+ 5 30107
+ 30108 30005
= 30109 1
+ 30104 29997
+ 1 30111
+ 30107 30005
+ 5 30113
= 30114 8
+ 30107 1
+ 30002 14660
= 30116 30117
spec 30080 5268 30081
spec 30118 29997 30119
refl 30112
law 30121
subst 30115 30111 29999 30120 30122
+ 30108 1
+ 5 30116
= 30124 30125
spec 22 30104 30091
spec 30126 29997 30127
subst 30110 30112 30000 30123 30128
* 1 30098
* 5 30098
+ 30130 30131
* 5 30101
* 17 30101
+ 30133 30134
= 30135 1
+ 30105 30131
+ 30108 30134
= 30138 30124
= 30134 1
* 5 51
* 5 30097
+ 30141 30142
* 17 30100
+ 15041 30144
= 30145 1
+ 5 30142
+ 17 30144
= 30148 25
+ 15343 1
* 17 30150
+ 30003 70
= 30151 30152
all 18539
spec 74 5 3122
spec 30154 15278 30155
spec 30153 394 30156
refl 30147
law 30158
subst 30149 30142 29996 30157 30159
+ 1 30144
= 30145 30161
spec 53 5 3122
refl 30143
law 30164
subst 30162 30141 5 30163 30165
subst 30146 30147 29997 30160 30166
* 17 246
+ 15041 70
= 30168 30169
spec 30154 51 30155
spec 30170 30097 30171
subst 30140 30143 29997 30167 30172
refl 30137
law 30174
subst 30139 30131 29997 30173 30175
+ 1 30134
= 30135 30177
= 30133 1
* 1 30097
+ 52 30180
* 5 30100
+ 30141 30182
= 30183 1
+ 1 30180
+ 5 30182
= 30186 8
* 5 30150
+ 30002 59
= 30188 30189
spec 74 1 3122
spec 73 15278 30191
spec 30190 394 30192
refl 30185
law 30194
subst 30187 30180 30104 30193 30195
+ 1 30182
= 30183 30197
spec 53 1 3122
refl 30181
law 30200
subst 30198 52 1 30199 30201
subst 30184 30185 30105 30196 30202
* 5 246
+ 30141 59
= 30204 30205
spec 73 51 30191
spec 30206 30097 30207
subst 30179 30181 30105 30203 30208
refl 30132
law 30210
subst 30178 30130 30105 30209 30211
subst 30136 30137 30106 30176 30212
* 18923 1
+ 59 70
= 30214 30215
spec 80 1 3122
spec 79 5 30217
spec 30216 30098 30218
subst 30103 30132 30106 30213 30219
subst 30103 30106 30000 30129 30220
* 13 3996
* 18923 28375
= 30223 30214
= 28375 1
+ 30097 51
+ 30100 51
= 30227 1
+ 51 394
+ 15278 30229
+ 15343 246
+ 51 30150
= 30231 30232
+ 18475 8
+ 18475 1
+ 5 30235
= 30234 30236
all 30237
spec 34 15278 3122
spec 30238 51 30239
spec 30233 394 30240
+ 394 51
+ 15278 30242
+ 542 51
+ 15343 30244
= 30245 30150
spec 17837 51 17838
refl 30243
law 30248
subst 30246 30242 30229 30247 30249
+ 30100 1
+ 15343 16743
= 30251 30252
+ 18475 5
+ 30254 1
= 30255 30234
all 30256
spec 23 15278 3122
spec 30257 394 30258
spec 30253 51 30259
subst 30228 30243 30230 30250 30260
subst 30228 30230 30098 30241 30261
s 30097
= 1 30227
+ 30097 0
s 30265
+ 30100 0
s 30267
= 30268 208
add0 30097
law 30270
refl 30266
law 30272
subst 30269 30265 30097 30271 30273
addS 30097 0
law 30275
subst 30228 30266 30263 30274 30276
refl 30226
law 30278
subst 30264 30226 30263 30277 30279
= 28375 208
= 28374 1
+ 51 142
* 30283 394
* 30229 542
= 30285 1
+ 394 15278
spec 17837 15278 17838
+ 2540 15278
+ 3501 15343
+ 1 15343
= 30290 30291
spec 56 394 3122
refl 30289
law 30294
subst 30292 2540 394 30293 30295
* 30229 1
+ 55 1752
= 30297 30298
spec 4858 142 4859
spec 30299 394 30300
subst 30286 30289 30287 30296 30301
subst 30286 30287 30097 30288 30302
= 28374 7480
= 593 1
+ 142 51
spec 14762 51 14763
= 1 30242
= 30242 1
s 19243
+ 394 0
s 30311
= 30312 208
add0 142
law 30314
refl 30310
law 30316
subst 30313 19243 142 30315 30317
addS 142 0
law 30319
subst 30309 30310 591 30318 30320
refl 30306
law 30322
subst 30308 30306 591 30321 30323
subst 30305 30306 30283 30307 30324
refl 3995
law 30326
subst 30304 591 30283 30325 30327
subst 30282 30284 30097 30303 30328
refl 3996
law 30330
subst 30281 3995 30097 30329 30331
subst 30225 30263 30226 30280 30332
subst 30225 30226 30098 30262 30333
refl 30222
law 30335
subst 30224 3996 30098 30334 30336
= 29968 28380
refl 29964
law 30339
subst 30338 8 13 19597 30340
subst 30096 30222 30099 30337 30341
subst 30096 30099 30000 30221 30342
refl 29965
law 30344
subst 30095 29964 30000 30343 30345
subst 29995 30001 29993 30094 30346
subst 29994 29965 29993 30347 30345
+ 29990 30105
+ 1261 142
+ 30003 30350
+ 17 30351
+ 30352 30108
= 30353 1
+ 5268 29989
+ 29986 30355
+ 1 30356
+ 5 30357
+ 2865 30351
+ 30002 30359
+ 5 30360
+ 17 30361
= 30362 1
+ 5 30356
+ 1 30364
+ 17 30360
+ 5 30366
= 30367 8
= 30366 1
+ 5 30355
+ 29986 30370
+ 17 30359
+ 30002 30372
= 30373 30021
+ 17 14660
+ 2865 25
= 30375 30376
+ 5 128
= 30053 30378
all 30379
spec 34 5 3122
spec 30380 5268 30381
spec 30377 29989 30382
refl 30371
law 30384
subst 30374 30370 29991 30383 30385
+ 17 30021
+ 30002 25
= 30387 30388
spec 30380 29986 30381
spec 30389 30355 30390
subst 30369 30371 29992 30386 30391
refl 30365
law 30393
subst 30368 30364 29992 30392 30394
spec 30380 1 30381
spec 32 30356 30396
subst 30363 30365 29993 30395 30397
+ 29989 30105
+ 5 30399
+ 30351 30108
+ 17 30401
= 30402 25
= 30401 1
+ 5268 29988
+ 29986 30405
+ 1 30406
+ 29987 30407
+ 2865 30350
+ 30002 30409
+ 5 30410
+ 30003 30411
= 30412 1
+ 29987 30406
+ 1 30414
+ 30003 30410
+ 5 30416
= 30417 8
= 30416 1
+ 29987 30405
+ 29986 30420
+ 30003 30409
+ 30002 30422
= 30423 30021
+ 30003 14660
+ 30003 1
+ 2865 30426
= 30425 30427
+ 30038 1
+ 5 30429
= 30041 30430
all 30431
spec 34 29987 3122
spec 30432 5268 30433
spec 30428 29988 30434
refl 30421
law 30436
subst 30424 30420 30355 30435 30437
+ 30003 30021
+ 30002 30426
= 30439 30440
spec 30432 29986 30433
spec 30441 30405 30442
subst 30419 30421 30356 30438 30443
refl 30415
law 30445
subst 30418 30414 30356 30444 30446
+ 30003 8
+ 5 30426
= 30448 30449
spec 30432 1 30433
spec 30450 30406 30451
subst 30413 30415 30357 30447 30452
+ 29988 30105
+ 29987 30454
+ 30350 30108
+ 30003 30456
= 30457 30426
= 30456 1
+ 29986 14658
+ 1 30460
+ 2701 30461
+ 30002 14713
+ 5 30463
+ 1261 30464
= 30465 1
+ 2701 30460
+ 1 30467
+ 1261 30463
+ 5 30469
= 30470 8
= 30469 1
+ 2701 14658
+ 29986 30473
+ 1261 14713
+ 30002 30475
= 30476 30021
+ 1261 14660
+ 2865 14759
= 30478 30479
+ 7934 1
+ 5 30481
= 14773 30482
all 30483
spec 34 2701 3122
spec 30484 5268 30485
spec 30480 127 30486
refl 30474
law 30488
subst 30477 30473 30405 30487 30489
+ 1261 30021
+ 30002 14759
= 30491 30492
spec 30484 29986 30485
spec 30493 14658 30494
subst 30472 30474 30406 30490 30495
refl 30468
law 30497
subst 30471 30467 30406 30496 30498
+ 1261 8
+ 5 14759
= 30500 30501
spec 30484 1 30485
spec 30502 30460 30503
subst 30466 30468 30407 30499 30504
+ 127 30105
+ 2701 30506
+ 142 30108
+ 1261 30508
= 30509 14759
= 30508 1
+ 127 30104
+ 1 30512
+ 142 30107
+ 5 30514
= 30515 8
= 30514 1
+ 29986 14671
+ 30002 14673
= 30519 30021
refl 30518
law 30521
subst 30520 14671 14658 14679 30522
+ 142 30021
+ 30002 143
= 30524 30525
+ 394 8
+ 5 14761
= 30527 30528
all 30529
spec 34 127 3122
spec 30530 29986 30531
spec 30526 5268 30532
subst 30517 30518 30460 30523 30533
refl 30513
law 30535
subst 30516 30512 30460 30534 30536
spec 30530 1 30531
spec 14666 30104 30538
subst 30511 30513 30461 30537 30539
refl 30507
law 30541
subst 30510 30506 30461 30540 30542
+ 30350 1
+ 1261 143
= 30544 30545
spec 14775 127 14776
spec 30546 30105 30547
subst 30459 30507 30462 30543 30548
subst 30459 30462 30407 30505 30549
refl 30455
law 30551
subst 30458 30454 30407 30550 30552
+ 30351 1
+ 30003 30544
= 30554 30555
spec 30043 29988 30044
spec 30556 30105 30557
subst 30404 30455 30408 30553 30558
subst 30404 30408 30357 30453 30559
refl 30400
law 30561
subst 30403 30399 30357 30560 30562
+ 30352 1
+ 17 30554
= 30564 30565
spec 30055 29989 30056
spec 30566 30105 30567
subst 30354 30400 30358 30563 30568
subst 30354 30358 29993 30398 30569
+ 29990 28865
+ 30352 29978
= 30572 30564
= 29978 1
* 30098 1
* 30101 5
= 30576 1
* 30097 1
+ 55 30578
* 30100 5
+ 882 30580
= 30581 1
+ 1 30578
+ 5 30580
= 30584 8
= 30580 1
+ 15560 1752
* 15343 5
+ 30588 1864
= 30589 1
+ 29986 1752
+ 30002 1864
= 30592 30021
refl 30591
law 30594
subst 30593 1752 5268 14699 30595
= 30589 14703
= 30588 1
* 142 5268
* 394 2865
= 30600 1
* 1126 394
* 2701 1
* 5 1752
= 30603 30604
spec 85 142 15630
spec 30605 394 30606
* 1688 394
* 1749 542
= 30609 7480
refl 30608
law 30611
subst 30610 1688 1126 13196 30612
= 1 30609
spec 15732 1 15733
spec 15545 394 30615
subst 30614 30608 30599 30616 30612
subst 30601 30608 30602 30613 30617
subst 30601 30602 29986 30607 30618
* 394 1864
= 30620 1752
refl 15561
law 30622
subst 30621 1752 5268 14699 30623
* 15343 1
* 394 1867
= 30625 30626
spec 15732 394 15733
spec 30627 1 30628
subst 30598 15561 30599 30624 30629
subst 30598 30599 29986 30619 30630
refl 30587
law 30632
subst 30597 15560 29986 30631 30633
subst 30590 30591 30104 30596 30634
* 30100 1
+ 30625 1867
= 30636 30637
* 30254 1
* 18475 1
+ 30640 59
= 30639 30641
all 30642
spec 80 15278 3122
spec 30643 394 30644
spec 30638 1 30645
subst 30586 30587 30104 30635 30646
refl 30583
law 30648
subst 30585 30578 30104 30647 30649
+ 1 30580
= 30581 30651
spec 56 1 3122
refl 30579
law 30654
subst 30652 55 1 30653 30655
subst 30582 30583 30105 30650 30656
* 30101 1
+ 55 30636
= 30658 30659
spec 4858 30097 4859
spec 30660 1 30661
subst 30577 30579 30105 30657 30662
= 29978 64
subst 30664 3996 30098 30334 29981
subst 30574 30575 30105 30663 30665
refl 30571
law 30667
subst 30573 28865 30105 30666 30668
+ 1 29978
= 29984 30670
= 29975 1
= 29975 14676
= 29974 1
= 29974 70
refl 29971
law 30676
subst 30675 3996 30098 30334 30677
subst 30674 30131 29997 30173 30678
refl 29972
law 30680
subst 30673 29971 29997 30679 30681
subst 30672 30024 29990 30059 30682
+ 29972 28865
refl 30684
law 30685
subst 30671 29972 29990 30683 30686
subst 29985 30571 30349 30669 30687
subst 29985 30349 29993 30570 30688
subst 29985 29993 29965 30348 30689
subst 29977 28865 17 29983 30690
subst 29970 29972 542 29973 30691
mp 29966 29967 30692
intro 30693
mp 29963 3122 30694
intro 30695
gen 30696
mp 29957 3122 30697
intro 30698
dne 30699
mp 29954 3122 30700
intro 30701
gen 30702
mp 495 29950 30703
intro 30704
dne 30705
mp 509 29944 30706
intro 30707
intro 30708
intro 30709
gen 30710
gen 30711
gen 30712
gen 30713
gen 30714
mp 519 29937 30715
intro 30716
* 696 2075
+ 127 30718
= 30719 1
* 1 8845
* 127 127
* 17 30722
* 1 30723
+ 17 2220
+ 5 30725
+ 30724 30726
+ 15613 30727
+ 30721 30728
+ 64 30729
* 5 2075
+ 30731 127
* 30732 591
+ 30733 17
= 1 30734
= 30734 1
+ 30724 30725
+ 15613 30737
+ 30721 30738
+ 64 30739
+ 30740 5
* 5 2215
* 142 142
* 127 30743
* 5 30744
+ 127 1866
+ 30745 30746
+ 15515 30747
+ 30742 30748
+ 14991 30749
+ 30750 17
= 30751 1
+ 30739 5
+ 64 30753
+ 30749 17
+ 14991 30755
+ 14991 1
= 30756 30757
= 30755 1
+ 30738 5
+ 30721 30760
+ 30748 17
+ 30742 30762
+ 30742 1
= 30763 30764
= 30762 1
+ 30737 5
+ 15613 30767
+ 30747 17
+ 15515 30769
+ 15515 1
= 30770 30771
= 30769 1
+ 30725 5
+ 30724 30774
+ 30746 17
+ 30745 30776
+ 30745 1
= 30777 30778
= 30776 1
+ 5 2220
+ 17 30781
+ 127 25
+ 17 128
= 30783 30784
spec 14667 5 14668
spec 30785 2220 30786
+ 2220 5
+ 17 30788
+ 1866 17
+ 127 30790
= 30791 128
spec 18553 5 18554
refl 30789
law 30794
subst 30792 30788 30781 30793 30795
+ 30746 1
+ 127 18456
= 30797 30798
spec 14689 2220 14690
spec 30799 5 30800
subst 30780 30789 30782 30796 30801
subst 30780 30782 30726 30787 30802
refl 30775
law 30804
subst 30779 30774 30726 30803 30805
+ 30747 1
+ 30745 30797
= 30807 30808
* 394 394
* 142 30810
* 17 30811
+ 30812 5
+ 30813 1
+ 30812 8
= 30814 30815
all 30816
spec 23 30724 3122
spec 30817 30725 30818
spec 30809 5 30819
subst 30773 30775 30727 30806 30820
refl 30768
law 30822
subst 30772 30767 30727 30821 30823
+ 30748 1
+ 15515 30807
= 30825 30826
* 17 15278
+ 30828 5
+ 30829 1
+ 30828 8
= 30830 30831
all 30832
spec 23 15613 3122
spec 30833 30737 30834
spec 30827 5 30835
subst 30766 30768 30728 30824 30836
refl 30761
law 30838
subst 30765 30760 30728 30837 30839
+ 30749 1
+ 30742 30825
= 30841 30842
* 17 1863
+ 30844 5
+ 30845 1
+ 30844 8
= 30846 30847
all 30848
spec 23 30721 3122
spec 30849 30738 30850
spec 30843 5 30851
subst 30759 30761 30729 30840 30852
refl 30754
law 30854
subst 30758 30753 30729 30853 30855
+ 30750 1
+ 14991 30841
= 30857 30858
+ 30788 1
+ 2220 8
= 30860 30861
all 30862
spec 23 64 3122
spec 30863 30739 30864
spec 30859 5 30865
subst 30752 30754 30730 30856 30866
= 30734 42
= 30733 1
+ 15613 17
+ 64 30870
+ 51 127
* 30871 30872
+ 15515 127
+ 14991 30874
* 30875 30283
= 30876 1
+ 64 30721
+ 30878 30738
+ 14991 30742
+ 30880 1
+ 14991 30764
= 30881 30882
spec 30863 30721 30864
spec 30883 30738 30884
* 64 30872
* 30870 30872
+ 30886 30887
* 14991 30283
* 30874 30283
+ 30889 30890
= 30891 1
+ 30878 30887
+ 30880 30890
= 30894 30881
= 30890 1
+ 15613 30724
+ 30897 30725
+ 15515 30745
+ 30899 1
+ 15515 30778
= 30900 30901
spec 30833 30724 30834
spec 30902 30725 30903
* 15613 30872
* 17 30872
+ 30905 30906
* 15515 30283
* 127 30283
+ 30908 30909
= 30910 1
+ 30897 30906
+ 30899 30909
= 30913 30900
= 30909 1
+ 15041 2220
* 127 51
+ 30917 1866
= 30918 18532
refl 30916
law 30920
subst 30919 15041 17 15042 30921
* 127 246
+ 30917 268
= 30923 30924
spec 18543 51 18544
spec 30925 127 30926
subst 30915 30916 30725 30922 30927
refl 30912
law 30929
subst 30914 30906 30725 30928 30930
+ 1 30909
= 30910 30932
= 30908 1
* 15613 51
* 15613 127
+ 30935 30936
* 15515 51
* 15515 142
+ 30938 30939
= 30940 1
+ 15613 30936
+ 15515 30939
= 30943 30771
= 30939 1
* 2220 127
* 1 30946
* 1866 142
* 5 30948
= 30949 59
spec 15681 127 15682
refl 30947
law 30952
subst 30950 30946 30723 30951 30953
* 15515 1
* 5 15679
= 30955 30956
spec 85 2220 15630
spec 30957 127 30958
subst 30945 30947 30724 30954 30959
refl 30942
law 30961
subst 30944 30936 30724 30960 30962
+ 1 30939
= 30940 30964
spec 53 15613 3122
refl 30937
law 30967
subst 30965 30935 15613 30966 30968
subst 30941 30942 30897 30963 30969
* 15515 246
+ 30938 30955
= 30971 30972
* 30828 8
* 30828 5
* 30828 1
+ 30975 30976
= 30974 30977
all 30978
spec 74 15613 3122
spec 30979 51 30980
spec 30973 127 30981
subst 30934 30937 30897 30970 30982
refl 30907
law 30984
subst 30933 30905 30897 30983 30985
subst 30911 30912 30898 30931 30986
* 30874 1
+ 30955 268
= 30988 30989
* 30829 1
+ 30976 59
= 30991 30992
all 30993
spec 80 15613 3122
spec 30994 17 30995
spec 30990 30872 30996
subst 30896 30907 30898 30987 30997
subst 30896 30898 30738 30904 30998
refl 30893
law 31000
subst 30895 30887 30738 30999 31001
+ 1 30890
= 30891 31003
= 30889 1
* 64 51
* 64 127
+ 31006 31007
* 14991 51
* 14991 142
+ 31009 31010
= 31011 1
+ 64 31007
+ 14991 31010
= 31014 30757
* 14991 1
* 5 70
= 31016 31017
spec 85 5 15630
spec 31018 127 31019
refl 31013
law 31021
subst 31015 31007 30721 31020 31022
+ 1 31010
= 31011 31024
spec 53 64 3122
refl 31008
law 31027
subst 31025 31006 64 31026 31028
subst 31012 31013 30878 31023 31029
* 14991 246
+ 31009 31016
= 31031 31032
* 2220 8
* 2220 5
+ 31035 15651
= 31034 31036
all 31037
spec 74 64 3122
spec 31038 51 31039
spec 31033 127 31040
subst 31005 31008 30878 31030 31041
refl 30888
law 31043
subst 31004 30886 30878 31042 31044
subst 30892 30893 30879 31002 31045
* 30875 1
+ 31016 30988
= 31047 31048
* 30788 1
+ 15651 59
= 31050 31051
all 31052
spec 80 64 3122
spec 31053 30870 31054
spec 31049 30872 31055
subst 30877 30888 30879 31046 31056
subst 30877 30879 30740 30885 31057
* 30871 313
* 30875 591
= 31060 31047
+ 127 51
spec 14677 51 14678
= 1 30306
= 30306 1
s 16265
= 30310 208
refl 31066
law 31068
subst 31067 16265 127 16267 31069
addS 127 0
law 31071
subst 31065 31066 313 31070 31072
refl 31062
law 31074
subst 31064 31062 313 31073 31075
subst 6946 31062 30872 31063 31076
refl 31059
law 31078
subst 31061 313 30872 31077 31079
* 1 591
= 30733 31081
= 30732 1
+ 64 15613
+ 31084 17
+ 14991 15515
+ 31086 1
+ 14991 30771
= 31087 31088
spec 30863 15613 30864
spec 31089 17 31090
= 30732 9446
= 30731 1
* 1 30781
* 5 25
+ 14991 59
= 31095 31096
spec 73 5 30191
spec 31097 2220 31098
= 30731 59
= 2075 1
= 2075 42
refl 475
law 31103
subst 31102 378 2220 15622 31104
subst 31101 30788 30781 30793 31105
refl 478
law 31107
subst 31100 475 30781 31106 31108
subst 31093 31094 31084 31099 31109
refl 479
law 31111
subst 31092 478 31084 31110 31112
subst 31083 31085 30871 31091 31113
refl 480
law 31115
subst 31082 479 30871 31114 31116
subst 30869 31059 30873 31080 31117
subst 30869 30873 30740 31058 31118
refl 481
law 31120
subst 30868 480 30740 31119 31121
subst 30736 30741 30730 30867 31122
subst 30735 481 30730 31123 31121
+ 30724 30781
+ 15613 31125
+ 30721 31126
+ 64 31127
+ 17 31128
+ 17 1866
+ 30745 31130
+ 15515 31131
+ 30742 31132
+ 14991 31133
+ 127 31134
= 31135 1
+ 17 31127
+ 64 31137
+ 127 31133
+ 14991 31139
= 31140 30757
= 31139 1
+ 17 31126
+ 30721 31143
+ 127 31132
+ 30742 31145
= 31146 30764
= 31145 1
+ 17 31125
+ 15613 31149
+ 127 31131
+ 15515 31151
= 31152 30771
= 31151 1
+ 30724 30782
+ 127 31130
+ 30745 31156
= 31157 30778
refl 31155
law 31159
subst 31158 30782 30726 30787 31160
+ 127 30778
+ 30745 128
= 31162 31163
spec 14667 30724 14668
spec 31164 30781 31165
subst 31154 31155 30727 31161 31166
refl 31150
law 31168
subst 31153 31149 30727 31167 31169
+ 127 30771
+ 15515 128
= 31171 31172
spec 14667 15613 14668
spec 31173 31125 31174
subst 31148 31150 30728 31170 31175
refl 31144
law 31177
subst 31147 31143 30728 31176 31178
+ 127 30764
+ 30742 128
= 31180 31181
spec 14667 30721 14668
spec 31182 31126 31183
subst 31142 31144 30729 31179 31184
refl 31138
law 31186
subst 31141 31137 30729 31185 31187
+ 127 30757
+ 14991 128
= 31189 31190
spec 14667 64 14668
spec 31191 31127 31192
subst 31136 31138 30730 31188 31193
= 30719 128
= 30718 1
+ 1 2853
+ 51 31197
* 31198 30781
+ 5 5396
+ 51 31200
* 31201 31130
= 31202 1
+ 30721 30897
+ 64 31204
+ 30781 31205
+ 30742 30899
+ 14991 31207
+ 31130 31208
= 31209 1
+ 30724 2220
+ 15613 31211
+ 30721 31212
+ 64 31213
+ 5 31214
+ 30745 1866
+ 15515 31216
+ 30742 31217
+ 14991 31218
+ 17 31219
= 31220 1
+ 5 31213
+ 64 31222
+ 17 31218
+ 14991 31224
= 31225 30757
= 31224 1
+ 5 31212
+ 30721 31228
+ 17 31217
+ 30742 31230
= 31231 30764
= 31230 1
+ 5 31211
+ 15613 31234
+ 17 31216
+ 15515 31236
= 31237 30771
+ 17 30778
+ 30745 25
= 31239 31240
spec 30380 30724 30381
spec 31241 2220 31242
refl 31235
law 31244
subst 31238 31234 31125 31243 31245
+ 17 30771
+ 15515 25
= 31247 31248
spec 30380 15613 30381
spec 31249 31211 31250
subst 31233 31235 31126 31246 31251
refl 31229
law 31253
subst 31232 31228 31126 31252 31254
+ 17 30764
+ 30742 25
= 31256 31257
spec 30380 30721 30381
spec 31258 31212 31259
subst 31227 31229 31127 31255 31260
refl 31223
law 31262
subst 31226 31222 31127 31261 31263
+ 17 30757
+ 14991 25
= 31265 31266
spec 30380 64 30381
spec 31267 31213 31268
subst 31221 31223 31128 31264 31269
+ 2220 31205
+ 5 31271
+ 1866 31208
+ 17 31273
= 31274 25
= 31273 1
+ 2220 31204
+ 64 31277
+ 1866 31207
+ 14991 31279
= 31280 30757
= 31279 1
+ 2220 30897
+ 30721 31283
+ 1866 30899
+ 30742 31285
= 31286 30764
= 31285 1
+ 2220 30724
+ 15613 31289
+ 1866 30745
+ 15515 31291
= 31292 30771
spec 18553 30724 18554
refl 31290
law 31295
subst 31293 31289 31211 31294 31296
+ 1866 30771
+ 15515 18456
= 31298 31299
+ 15278 8
+ 5 18473
= 31301 31302
all 31303
spec 34 2220 3122
spec 31304 15613 31305
spec 31300 30724 31306
subst 31288 31290 31212 31297 31307
refl 31284
law 31309
subst 31287 31283 31212 31308 31310
+ 1866 30764
+ 30742 18456
= 31312 31313
spec 31304 30721 31305
spec 31314 30897 31315
subst 31282 31284 31213 31311 31316
refl 31278
law 31318
subst 31281 31277 31213 31317 31319
+ 1866 30757
+ 14991 18456
= 31321 31322
spec 31304 64 31305
spec 31323 31204 31324
subst 31276 31278 31214 31320 31325
refl 31272
law 31327
subst 31275 31271 31214 31326 31328
+ 31130 1
+ 17 18456
= 31330 31331
spec 30055 2220 30056
spec 31332 31205 31333
subst 31210 31272 31215 31329 31334
subst 31210 31215 31128 31270 31335
* 51 30781
* 31197 30781
+ 31337 31338
* 51 31130
* 31200 31130
+ 31340 31341
= 31342 1
+ 30781 31338
+ 31130 31341
= 31345 31330
= 31341 1
+ 30721 30724
+ 31084 31348
+ 30742 30745
+ 31086 31350
= 31351 1
+ 15613 31348
+ 64 31353
+ 15515 31350
+ 14991 31355
= 31356 30757
+ 15515 30764
+ 30742 30771
= 31358 31359
+ 30828 1
+ 5 31361
= 30831 31362
all 31363
spec 34 15613 3122
spec 31364 30721 31365
spec 31360 30724 31366
refl 31354
law 31368
subst 31357 31353 31204 31367 31369
spec 31089 31348 31090
subst 31352 31354 31205 31370 31371
* 2853 30781
+ 31094 31373
* 5 31130
* 5396 31130
+ 31375 31376
= 31377 1
+ 31084 31373
+ 31086 31376
= 31380 31087
= 31376 1
* 2853 5
* 2853 2220
+ 31383 31384
* 5396 17
* 5396 1866
+ 31386 31387
= 31388 1
+ 30721 31384
+ 30742 31387
= 31391 30764
= 31387 1
* 127 2220
* 1 31394
* 142 1866
* 5 31396
= 31397 59
= 31396 1
* 378 127
* 2074 142
= 31401 1126
refl 31400
law 31403
subst 31402 378 2220 15622 31404
= 1 31401
* 142 268
= 15600 31407
spec 15546 17 15547
spec 31408 127 31409
subst 31406 31400 31394 31410 31404
subst 31399 31400 30946 31405 31411
subst 31399 30946 30723 30951 31412
refl 31395
law 31414
subst 31398 31394 30723 31413 31415
spec 15629 2220 15631
subst 31393 31395 30724 31416 31417
refl 31390
law 31419
subst 31392 31384 30724 31418 31420
+ 1 31387
= 31388 31422
= 31386 1
* 1 163
* 5 161
= 31426 59
refl 31425
law 31428
subst 31427 163 8845 15536 31429
spec 15629 5 15631
subst 31424 31425 30721 31430 31431
refl 31385
law 31433
subst 31423 31383 30721 31432 31434
subst 31389 31390 31348 31421 31435
* 5396 25
+ 31386 15627
= 31437 31438
* 2210 8
* 2210 5
* 2210 1
+ 31441 31442
= 31440 31443
all 31444
spec 74 2853 3122
spec 31445 5 31446
spec 31439 2220 31447
subst 31382 31385 31348 31436 31448
refl 31379
law 31450
subst 31381 31373 31348 31449 31451
+ 1 31376
= 31377 31453
refl 31374
law 31455
subst 31454 31094 31084 31099 31456
subst 31378 31379 31349 31452 31457
* 31200 1
+ 59 15627
= 31459 31460
spec 79 2853 30217
spec 31461 30781 31462
subst 31347 31374 31349 31458 31463
subst 31347 31349 31205 31372 31464
refl 31344
law 31466
subst 31346 31338 31205 31465 31467
+ 1 31341
= 31342 31469
= 31340 1
* 51 2220
+ 882 31472
* 51 1866
+ 7283 31474
= 31475 1
+ 5 31472
+ 17 31474
= 31478 25
spec 56 2220 3122
refl 31477
law 31481
subst 31479 31472 2220 31480 31482
+ 1 31474
= 31475 31484
spec 56 5 3122
refl 31473
law 31487
subst 31485 882 5 31486 31488
subst 31476 31477 30781 31483 31489
* 51 25
+ 7283 55
= 31491 31492
* 51 8
+ 882 55
= 31494 31495
all 31496
spec 74 51 3122
spec 31497 5 31498
spec 31493 2220 31499
subst 31471 31473 30781 31490 31500
refl 31339
law 31502
subst 31470 31337 30781 31501 31503
subst 31343 31344 31206 31468 31504
* 31201 1
+ 55 31459
= 31506 31507
spec 4858 31197 4859
spec 31508 30781 31509
subst 31203 31339 31206 31505 31510
subst 31203 31206 31128 31336 31511
* 31198 475
* 31201 2075
= 31514 31506
refl 31513
law 31516
subst 31515 475 30781 31106 31517
* 1 2075
= 30718 31519
= 696 1
+ 31197 51
+ 31200 51
= 31523 1
+ 51 2853
+ 1 31525
+ 5 246
+ 51 8
= 31527 31528
spec 34 1 3122
spec 33 51 31530
spec 31529 2853 31531
+ 2853 51
+ 1 31533
+ 5396 51
+ 5 31535
= 31536 8
+ 1 5396
= 5397 31538
spec 15 2853 3122
spec 31539 51 31540
refl 31534
law 31542
subst 31537 31533 31525 31541 31543
+ 31200 1
+ 5 5397
= 31545 31546
spec 22 2853 30091
spec 31547 51 31548
subst 31524 31534 31526 31544 31549
subst 31524 31526 31198 31532 31550
s 31197
= 1 31523
+ 31197 0
s 31554
+ 31200 0
s 31556
= 31557 208
add0 31197
law 31559
refl 31555
law 31561
subst 31558 31554 31197 31560 31562
addS 31197 0
law 31564
subst 31524 31555 31552 31563 31565
refl 31522
law 31567
subst 31553 31522 31552 31566 31568
= 696 208
= 598 1
* 30872 1
* 30283 5
= 31573 1
+ 55 268
+ 882 1775
= 31576 1
+ 1 268
+ 5 1775
= 31579 8
refl 31578
law 31581
subst 31580 268 2853 13184 31582
+ 1 1775
= 31576 31584
refl 31575
law 31586
subst 31585 55 1 30653 31587
subst 31577 31578 31197 31583 31588
* 30283 1
+ 55 1688
= 31590 31591
spec 4858 127 4859
spec 31592 1 31593
subst 31574 31575 31197 31589 31594
= 598 64
refl 318
law 31597
subst 31596 313 30872 31077 31598
subst 31571 31572 31197 31595 31599
refl 474
law 31601
subst 31570 318 31197 31600 31602
subst 31521 31552 31522 31569 31603
subst 31521 31522 31198 31551 31604
refl 476
law 31606
subst 31520 474 31198 31605 31607
subst 31196 31513 31199 31518 31608
subst 31196 31199 31128 31512 31609
refl 477
law 31611
subst 31195 476 31128 31610 31612
subst 30720 31129 30730 31194 31613
subst 30720 30730 481 31124 31614
gen 31615
gen 31616
gen 31617
gen 31618
mp 486 30717 31619
intro 31620
imp 453 29557
all 31622
imp 31623 89
all 31624
imp 31625 89
imp 219 31626
all 31627
spec 31627 1 3122
spec 107 1 3122
mp 107 31629 31630
intro 31631
imp 317 29557
all 31633
imp 31634 89
all 31635
imp 31636 89
imp 409 31637
imp 31627 31638
all 31639
imp 23309 464
all 31641
imp 31642 89
all 31643
imp 31644 89
imp 112 31645
ind 31627
s 16760
* 31648 1
* 333 0
s 31650
= 31649 31651
imp 31652 89
all 31653
imp 31654 89
imp 23309 31655
all 31656
spec 31643 0 3122
spec 196 1 3122
imp 112 201
imp 2700 31660
spec 15888 0 15889
spec 31661 1 31662
mp 23309 31663 3122
mp 112 31664 16965
mp 195 31659 31665
intro 31666
dne 31667
intro 31668
gen 31669
mp 31657 31658 31670
intro 31671
intro 31672
mp 31646 31647 31673
spec 28824 5 28825
mp 117 31675 28827
mp 409 31676 3122
mp 219 3122 31677
* 28375 17
s 31679
= 29567 31680
imp 31681 89
all 31682
imp 31683 89
imp 3262 31684
all 31685
imp 31686 89
all 31687
imp 31688 89
* 414 5
= 31690 29748
imp 31691 89
all 31692
imp 31693 89
imp 31694 89
all 31695
* 544 5
= 31697 29759
imp 31698 89
all 31699
imp 31700 89
imp 31701 89
all 31702
imp 31703 89
imp 2042 31704
imp 19061 31705
imp 28373 31706
imp 2930 31707
imp 16751 15367
imp 259 31709
all 31710
* 715 5
s 29784
= 31712 31713
imp 31714 89
all 31715
imp 31716 89
imp 31717 89
all 31718
imp 31719 89
imp 409 31720
imp 15864 31721
imp 31711 31722
imp 15966 31723
all 31724
imp 393 13039
imp 259 31726
all 31727
* 748 5
* 902 1
s 31730
= 31729 31731
imp 31732 89
all 31733
imp 31734 89
imp 31735 89
all 31736
imp 31737 89
imp 409 31738
imp 405 31739
imp 31728 31740
imp 16004 31741
all 31742
all 31743
spec 430 127 3122
spec 31744 17 31745
spec 31725 17 31746
spec 31708 5 31747
mp 389 31748 3122
mp 401 31749 3122
mp 15766 31750 19097
mp 770 31751 3122
* 29877 17
s 31753
= 29905 31754
imp 31755 89
all 31756
imp 31757 89
imp 18279 31758
all 31759
imp 31760 89
all 31761
imp 31762 89
= 7 1098
imp 31764 89
all 31765
imp 31766 89
* 28596 1
* 28627 17
s 31769
= 31768 31770
imp 31771 89
all 31772
imp 31773 89
imp 31767 31774
all 31775
imp 31776 89
all 31777
imp 31778 89
* 142 31754
+ 31780 17
* 29877 31781
s 31782
= 29905 31783
imp 31784 89
all 31785
imp 31786 89
imp 18279 31787
all 31788
* 17 29748
+ 31790 1
spec 31777 31791 3122
* 748 1
= 31793 5
imp 31794 89
all 31795
imp 31796 89
s 29978
* 29616 31798
* 127 31798
+ 31800 5
* 28375 31801
s 31802
= 1 31783
* 29877 1
s 31805
* 142 31806
+ 31807 1
* 29877 31808
s 31809
* 29879 31806
= 31810 31811
* 28627 1
s 31813
* 5 31814
+ 31815 1
* 28627 31816
s 31817
* 28627 5
s 31819
* 31820 31814
= 31818 31821
all 31822
spec 441 28375 3122
spec 31823 127 31824
spec 31812 5 31825
refl 31803
law 31827
subst 31804 31803 31799 31826 31828
imp 792 89
* 29879 31754
= 29905 31831
imp 31832 89
all 31833
imp 31834 89
* 28627 394
s 31836
= 31793 31837
imp 31838 89
all 31839
imp 31840 89
* 31837 5
= 31793 31842
imp 31843 89
all 31844
imp 31845 89
imp 31841 31846
= 29829 17
imp 31848 89
all 31849
imp 31850 89
= 29829 69
imp 31852 89
all 31853
imp 31854 89
imp 31851 31855
all 31856
* 208 542
s 31858
spec 279 31859 3122
spec 31857 29616 31860
spec 31847 31798 31861
= 31768 31837
imp 31863 89
all 31864
imp 31865 89
imp 9782 31866
spec 31867 1 3122
spec 224 142 29512
spec 281 142 15874
mp 18279 31870 3122
mp 18369 31869 31871
mp 31830 31872 3122
mp 2083 31868 31873
mp 29909 31862 31874
mp 31835 3122 31875
intro 31876
* 28627 127
s 31878
* 31837 31879
= 31768 31880
imp 31881 89
all 31882
imp 31883 89
subst 2675 1 142 3122 4017
* 20878 1
= 31886 5
imp 31887 89
all 31888
imp 31889 89
* 31798 29616
= 1 31831
* 29879 1
* 1 29879
= 31893 31894
spec 66 29616 3122
spec 31895 31798 31896
refl 31799
law 31898
subst 31892 31799 31891 31897 31899
* 24231 1
= 31901 31754
imp 31902 89
all 31903
imp 31904 89
= 31886 31879
imp 31906 89
all 31907
imp 31908 89
* 31879 5
= 31886 31910
imp 31911 89
all 31912
imp 31913 89
imp 31909 31914
* 26262 1
= 31916 17
imp 31917 89
all 31918
imp 31919 89
= 31916 69
imp 31921 89
all 31922
imp 31923 89
imp 31920 31924
all 31925
spec 279 24155 3122
spec 31926 31798 31927
spec 31915 29616 31928
* 24155 17
= 31930 31798
spec 31903 17 3122
mp 31931 31932 3122
intro 31933
mp 31905 31929 31934
subst 31890 31891 31799 31900 31935
subst 31884 142 1 31885 31936
mp 31835 3122 31937
intro 31938
mp 31830 31877 31939
intro 31940
dne 31941
subst 31797 31799 31803 31829 31942
intro 31943
gen 31944
mp 31789 31792 31945
intro 31946
mp 31779 3122 31947
intro 31948
gen 31949
mp 31693 3122 31950
intro 31951
dne 31952
mp 31763 3122 31953
intro 31954
gen 31955
mp 31696 31752 31956
intro 31957
dne 31958
mp 31689 3122 31959
intro 31960
gen 31961
mp 31625 31678 31962
intro 31963
dne 31964
intro 31965
intro 31966
gen 31967
mp 31640 31674 31968
mp 31628 31632 31969
intro 31970
intro 31971
gen 31972
gen 31973
mp 473 31621 31974
intro 31975
s 163
* 17 31977
+ 31978 5
* 127 31979
s 31980
= 31981 1
* 17 17
* 5 31983
* 1 31984
+ 7890 14991
+ 31985 31986
+ 51 31987
s 378
* 31989 31977
= 1 31990
= 31990 1
+ 51 14991
+ 51 7890
* 31993 31994
+ 51 2220
+ 51 8845
* 31996 31997
= 31998 1
+ 31985 14991
+ 31994 32000
* 5 30723
+ 32002 2220
+ 31997 32003
= 32004 1
+ 7890 32000
+ 51 32006
+ 8845 32003
+ 51 32008
= 32009 246
+ 32002 1
+ 8845 32011
+ 32002 24128
= 32012 32013
+ 2215 8
+ 2215 1
+ 5 32016
= 32015 32017
all 32018
spec 34 7890 3122
spec 32019 31985 32020
spec 32014 14991 32021
refl 32007
law 32023
subst 32010 32006 31987 32022 32024
+ 31997 1
+ 51 24128
= 32026 32027
+ 4854 1
= 32029 31528
all 32030
spec 23 51 3122
spec 32031 7890 32032
spec 32028 32000 32033
subst 32005 32007 31988 32025 32034
* 51 31994
* 14991 31994
+ 32036 32037
* 51 31997
* 2220 31997
+ 32039 32040
= 32041 1
+ 31994 32037
+ 31997 32040
= 32044 32026
= 32040 1
+ 14991 31985
+ 2220 1
+ 1 2220
= 32048 32049
spec 15 14991 3122
spec 32050 31985 32051
* 14991 7890
+ 31009 32053
* 2220 51
* 2220 8845
+ 32055 32056
= 32057 1
+ 14991 32053
+ 2220 32056
= 32060 32048
= 32056 1
* 1 31983
* 5 32063
* 5 30722
* 17 32065
= 32066 1
* 64 31983
spec 31018 31983 31019
* 59 31983
* 69 30722
* 1 30722
= 32071 32072
refl 32070
law 32074
subst 32073 59 64 15027 32075
= 1 32071
spec 15530 1 15531
spec 84 31983 32078
subst 32077 32070 32064 32079 32075
subst 32067 32070 32068 32076 32080
subst 32067 32068 31985 32069 32081
* 17 7890
* 5 32083
* 127 8845
* 17 32085
= 32086 70
= 32085 1
* 7890 17
spec 15658 17 15659
* 70 17
* 163 127
= 32092 2853
refl 32091
law 32094
subst 32093 70 7890 15134 32095
= 1 32092
spec 15529 17 15669
subst 32097 32091 32083 32098 32095
subst 32088 32091 32089 32096 32099
subst 32088 32089 32063 32090 32100
refl 32084
law 32102
subst 32087 32083 32063 32101 32103
spec 17527 7890 17528
subst 32062 32084 32064 32104 32105
subst 32062 32064 31985 32082 32106
refl 32059
law 32108
subst 32061 32053 31985 32107 32109
+ 1 32056
= 32057 32111
spec 53 14991 3122
refl 32054
law 32114
subst 32112 31009 14991 32113 32115
subst 32058 32059 32047 32110 32116
* 2220 246
+ 32055 15651
= 32118 32119
* 1866 8
+ 15517 15679
= 32121 32122
all 32123
spec 74 14991 3122
spec 32124 51 32125
spec 32120 7890 32126
subst 32046 32054 32047 32117 32127
subst 32046 32047 32000 32052 32128
refl 32043
law 32130
subst 32045 32037 32000 32129 32131
+ 1 32040
= 32041 32133
= 32039 1
* 51 7890
+ 4830 32136
* 51 8845
+ 4830 32138
= 32139 1
+ 51 32136
+ 51 32138
= 32142 246
spec 56 7890 3122
refl 32141
law 32145
subst 32143 32136 7890 32144 32146
+ 1 32138
= 32139 32148
refl 32137
law 32150
subst 32149 4830 51 4845 32151
subst 32140 32141 31994 32147 32152
* 51 246
+ 4830 55
= 32154 32155
spec 31497 51 31498
spec 32156 7890 32157
subst 32135 32137 31994 32153 32158
refl 32038
law 32160
subst 32134 32036 31994 32159 32161
subst 32042 32043 32001 32132 32162
* 31996 1
+ 55 15651
= 32164 32165
spec 4858 14991 4859
spec 32166 31994 32167
subst 31999 32038 32001 32163 32168
subst 31999 32001 31988 32035 32169
* 31993 432
* 31996 31977
= 32172 32164
= 31977 1
+ 7890 51
+ 1 8845
= 24128 32176
spec 15 7890 3122
spec 32177 51 32178
s 7890
+ 8845 51
= 1 32181
= 32181 1
+ 7890 0
s 32184
+ 8845 0
s 32186
= 32187 208
add0 7890
law 32189
refl 32185
law 32191
subst 32188 32184 7890 32190 32192
addS 7890 0
law 32194
subst 32183 32185 32180 32193 32195
refl 32175
law 32197
subst 32182 32175 32180 32196 32198
= 31977 208
refl 432
law 32201
subst 32200 70 7890 15134 32202
subst 32174 32180 32175 32199 32203
subst 32174 32175 31994 32179 32204
refl 32171
law 32206
subst 32173 432 31994 32205 32207
* 1 31977
= 31990 32209
= 31989 1
+ 14991 51
spec 32050 51 32051
s 14991
+ 2220 51
= 1 32215
= 32215 1
+ 14991 0
s 32218
+ 2220 0
s 32220
= 32221 208
add0 14991
law 32223
refl 32219
law 32225
subst 32222 32218 14991 32224 32226
addS 14991 0
law 32228
subst 32217 32219 32214 32227 32229
refl 32212
law 32231
subst 32216 32212 32214 32230 32232
= 31989 208
refl 437
law 32235
subst 32234 69 14991 17533 32236
subst 32211 32214 32212 32233 32237
subst 32211 32212 31993 32213 32238
refl 438
law 32240
subst 32210 437 31993 32239 32241
subst 31992 32171 31995 32208 32242
subst 31992 31995 31988 32170 32243
subst 31991 438 31988 32244 32241
+ 31987 51
+ 8845 2220
+ 32002 32247
+ 32248 51
= 32249 1
+ 51 31986
+ 31985 32251
+ 32002 246
+ 51 32011
= 32253 32254
* 17 30744
+ 32256 8
+ 32256 1
+ 5 32258
= 32257 32259
all 32260
spec 34 31985 3122
spec 32261 51 32262
spec 32255 31986 32263
+ 31986 51
+ 31985 32265
+ 32247 51
+ 32002 32267
= 32268 32011
= 32267 1
+ 7890 31993
+ 8845 246
= 32272 32027
spec 32019 51 32020
spec 32273 14991 32274
+ 7890 32212
+ 8845 32215
= 32277 24128
refl 32276
law 32279
subst 32278 32212 31993 32213 32280
+ 32247 1
+ 8845 32048
= 32282 32283
+ 24792 1
= 32285 32015
all 32286
spec 23 7890 3122
spec 32287 14991 32288
spec 32284 51 32289
subst 32270 32276 32271 32281 32290
subst 32270 32271 32251 32275 32291
refl 32266
law 32293
subst 32269 32265 32251 32292 32294
+ 32248 1
+ 32002 32282
= 32296 32297
+ 32256 5
+ 32299 1
= 32300 32257
all 32301
spec 23 31985 3122
spec 32302 31986 32303
spec 32298 51 32304
subst 32250 32266 32252 32295 32305
subst 32250 32252 31988 32264 32306
s 31987
= 1 32249
+ 31987 0
s 32310
+ 32248 0
s 32312
= 32313 208
add0 31987
law 32315
refl 32311
law 32317
subst 32314 32310 31987 32316 32318
addS 31987 0
law 32320
subst 32250 32311 32308 32319 32321
refl 32246
law 32323
subst 32309 32246 32308 32322 32324
= 31981 208
= 31980 1
* 1 14991
+ 32328 5
+ 1 32329
* 17 32330
* 5 2220
+ 32332 17
+ 5 32333
* 127 32334
= 32335 1
* 17 32329
+ 70 32337
* 127 32333
+ 163 32339
= 32340 1
+ 7890 32337
+ 8845 32339
= 32343 24128
= 32339 1
* 17 32328
+ 32346 69
* 127 32332
+ 32348 378
= 32349 1
+ 31985 69
+ 32002 378
= 32352 32011
refl 32351
law 32354
subst 32353 69 14991 17533 32355
+ 1 378
= 32349 32357
= 32348 1
* 17 14991
* 1 32360
* 5 31394
= 32362 59
= 31394 1
* 14991 17
spec 17527 17 17528
* 69 17
= 31400 2853
refl 32367
law 32369
subst 32368 69 14991 17533 32370
= 1 31400
spec 17538 17 17539
subst 32372 32367 32360 32373 32370
subst 32364 32367 32365 32371 32374
subst 32364 32365 31984 32366 32375
refl 32361
law 32377
subst 32363 32360 31984 32376 32378
* 7890 14991
spec 15658 14991 15659
* 70 14991
* 163 2220
= 32383 15613
refl 32382
law 32385
subst 32384 70 7890 15134 32386
= 1 32383
spec 15529 14991 15669
subst 32388 32382 32346 32389 32386
subst 32359 32382 32380 32387 32390
subst 32359 32380 32361 32381 32391
subst 32359 32361 31985 32379 32392
refl 32347
law 32394
subst 32358 32346 31985 32393 32395
subst 32350 32351 32000 32356 32396
+ 32332 1
* 127 32398
+ 32348 268
= 32399 32400
spec 18543 32328 18544
spec 32401 5 32402
subst 32345 32347 32000 32397 32403
refl 32342
law 32405
subst 32344 32337 32000 32404 32406
+ 1 32339
= 32340 32408
refl 32338
law 32410
subst 32409 70 7890 15134 32411
subst 32341 32342 32006 32407 32412
spec 18539 32329 18545
subst 32336 32338 32006 32413 32414
subst 32336 32006 31987 32022 32415
= 31980 268
= 31979 1
+ 32329 1
+ 32333 5
= 32420 1
+ 32328 13
+ 32332 8
+ 5 32398
= 32423 32424
* 17 1866
+ 32426 8
+ 32426 1
+ 5 32428
= 32427 32429
all 32430
spec 34 32328 3122
spec 32431 1 32432
spec 32425 5 32433
+ 32328 8
+ 32332 18
= 32436 32398
refl 32435
law 32438
subst 32437 8 13 19597 32439
+ 32333 1
+ 32332 25
= 32441 32442
+ 32426 5
+ 32444 1
= 32445 32427
all 32446
spec 23 32328 3122
spec 32447 5 32448
spec 32443 1 32449
subst 32421 32435 32422 32440 32450
subst 32421 32422 32330 32434 32451
= 31979 13
= 31978 1
* 5 31994
* 17 31997
= 32456 1
+ 5 32328
spec 16387 32328 16388
* 5 7890
+ 30141 32460
* 17 8845
+ 15041 32462
= 32463 1
+ 5 32460
+ 17 32462
= 32466 25
= 32462 1
* 64 17
spec 31018 17 31019
* 59 17
* 69 127
= 32472 2853
refl 32471
law 32474
subst 32473 59 64 15027 32475
= 1 32472
spec 84 17 32078
subst 32477 32471 32460 32478 32475
subst 32468 32471 32469 32476 32479
subst 32468 32469 32328 32470 32480
refl 32465
law 32482
subst 32467 32460 32328 32481 32483
+ 1 32462
= 32463 32485
refl 32461
law 32487
subst 32486 30141 5 30163 32488
subst 32464 32465 32458 32484 32489
spec 30170 7890 30171
subst 32457 32461 32458 32490 32491
subst 32457 32458 32329 32459 32492
= 31978 70
refl 433
law 32495
subst 32494 432 31994 32205 32496
subst 32454 32455 32329 32493 32497
refl 434
law 32499
subst 32453 433 32329 32498 32500
subst 32418 32419 32330 32452 32501
refl 435
law 32503
subst 32417 434 32330 32502 32504
subst 32327 32331 31987 32416 32505
refl 436
law 32507
subst 32326 435 31987 32506 32508
subst 31982 32308 32246 32325 32509
subst 31982 32246 31988 32307 32510
subst 31982 31988 438 32245 32511
gen 32512
gen 32513
gen 32514
mp 442 31976 32515
intro 32516
* 8265 5
* 24155 1
s 32519
= 32518 32520
imp 32521 89
all 32522
imp 32523 89
imp 32524 89
all 32525
imp 32526 89
= 58 394
imp 32528 89
all 32529
spec 28372 208 3122
spec 250 1 3122
mp 250 32531 32532
imp 18360 89
spec 15881 127 15890
+ 208 5
= 32536 17
spec 451 5 3122
+ 6 17
= 32539 1
+ 51 13
+ 183 5
= 1 32542
= 32542 1
+ 4730 5
= 32545 1
+ 51 18
= 32547 246
refl 31528
law 32549
subst 32548 8 13 19597 32550
+ 4730 1
+ 51 25
= 32552 32553
spec 32031 5 32032
spec 32554 1 32555
subst 32546 31528 32541 32551 32556
= 32542 13
= 183 1
+ 5 51
spec 16387 51 16388
+ 17 51
= 1 32562
= 32562 1
s 19208
s 19118
= 32566 208
refl 32565
law 32568
subst 32567 19208 5 19211 32569
addS 5 0
law 32571
subst 32564 32565 6 32570 32572
refl 32560
law 32574
subst 32563 32560 6 32573 32575
subst 32559 32560 4854 32561 32576
refl 7
law 32578
subst 32558 6 4854 32577 32579
subst 32544 32029 32541 32557 32580
subst 32543 7 32541 32581 32579
+ 246 5
spec 32031 1 32032
spec 32030 5 32584
= 32539 42
= 6 1
spec 15 1 3122
spec 14 51 32588
= 1 32560
= 32560 1
s 8906
= 32565 208
refl 32592
law 32594
subst 32593 8906 1 20166 32595
addS 1 0
law 32597
subst 32591 32592 208 32596 32598
refl 8924
law 32600
subst 32590 8924 208 32599 32601
subst 32587 8924 246 32589 32602
refl 32536
law 32604
subst 32586 208 246 32603 32605
subst 32540 32583 32541 32585 32606
subst 32540 32541 7 32582 32607
subst 32540 7 17 3122 32608
mp 32537 32538 32609
intro 32610
mp 453 32535 32611
mp 32534 32612 3122
mp 2042 32533 32613
* 25156 5
s 31901
= 32615 32616
imp 32617 89
all 32618
imp 32619 89
imp 32620 89
all 32621
imp 32622 89
* 8265 1
* 8264 8264
* 8264 32625
s 32626
= 32624 32627
imp 32628 89
all 32629
= 246 8264
imp 32631 89
all 32632
imp 32633 89
spec 376 410 3122
= 246 598
imp 32636 89
all 32637
imp 32638 89
imp 259 32639
imp 6935 32640
spec 266 183 3122
spec 32641 394 32642
mp 16694 32643 29726
mp 15966 32644 3122
mp 32634 32635 32645
* 25209 5
s 31886
= 32647 32648
imp 32649 89
all 32650
imp 32651 89
imp 32652 89
all 32653
imp 32654 89
* 591 17
* 591 25155
* 32656 32657
+ 32658 5
* 25156 32659
= 32660 32616
imp 32661 89
all 32662
imp 32663 89
* 313 8264
* 5833 32665
+ 32666 1
spec 32653 32667 3122
* 8265 32667
* 24155 32666
s 32670
= 32669 32671
spec 32662 32666 3122
= 32660 1
* 8265 32666
+ 32675 32624
* 25156 32658
+ 32677 32615
= 32678 1
+ 32675 32627
* 25155 25155
* 25155 32681
s 32682
+ 32677 32683
= 32684 1
* 543 32666
s 32686
+ 32675 32687
* 1246 32658
s 32689
+ 32677 32690
= 32691 1
+ 8265 543
* 32693 32666
s 32694
+ 25156 1246
* 32696 32658
s 32697
* 1 32658
s 32699
= 32698 32700
= 1 24231
= 24231 1
+ 313 183
* 32704 542
s 32705
+ 591 313
* 32707 549
s 32708
= 32709 1
+ 8264 543
s 32711
= 1 32696
+ 25156 1
+ 25155 1
s 32715
= 32714 32716
spec 11 8264 3122
spec 32717 543 32718
refl 32693
law 32720
subst 32713 32693 32712 32719 32721
= 32709 208
* 32707 1
+ 601 318
= 32724 32725
+ 593 5
* 32727 1
+ 3068 59
= 32728 32729
all 32730
spec 80 313 3122
spec 32731 183 32732
spec 32726 542 32733
refl 32706
law 32735
subst 32723 32705 32711 32734 32736
subst 32710 32712 32693 32722 32737
s 17409
= 24231 32739
+ 313 17
s 32741
= 1 32707
addS 313 17
law 32744
refl 32704
law 32746
subst 32743 32704 32742 32745 32747
= 593 208
+ 591 127
= 1 32750
refl 32741
law 32752
subst 32751 32741 142 3122 32753
refl 591
law 32755
subst 32749 142 32741 32754 32756
subst 30305 32742 32704 32748 32757
refl 24155
law 32759
subst 32740 591 32704 32758 32760
subst 32703 32706 32693 32738 32761
subst 32702 24155 32693 32762 32760
refl 32695
law 32764
subst 32701 32693 24155 32763 32765
+ 32675 32686
s 32767
+ 32677 32689
s 32769
= 32770 208
= 1 32697
* 32696 1
* 25156 1
* 1246 1
+ 32774 32775
= 32773 32776
+ 25209 5
* 32778 1
* 25209 1
+ 32780 59
= 32779 32781
all 32782
spec 80 8265 3122
spec 32783 543 32784
spec 32777 32666 32785
refl 32694
law 32787
subst 32772 32694 32767 32786 32788
refl 32768
law 32790
subst 32771 32767 32694 32789 32791
addS 32675 32686
law 32793
subst 32692 32768 32695 32792 32794
subst 32692 32695 32671 32766 32795
+ 32677 208
= 32684 32797
= 1 32689
= 32689 1
* 183 5833
* 542 32665
* 32801 32802
* 549 32657
* 1 32804
= 32805 32682
* 313 32656
= 1 32807
= 32807 1
* 313 16772
* 313 17
* 591 32811
= 32812 601
refl 32810
law 32814
subst 32813 16772 542 3122 32815
+ 32332 8845
+ 14991 32817
+ 5 32818
= 1 32812
= 32812 1
+ 5 14991
* 30872 32822
* 30283 30725
= 32824 1
+ 32822 32817
+ 30725 1
+ 17 32048
= 32827 32828
spec 30055 14991 30056
spec 32829 32817 32830
* 51 32822
* 127 32822
+ 32832 32833
* 51 30725
* 142 30725
+ 32835 32836
= 32837 1
+ 32822 32833
+ 30725 32836
= 32840 32827
= 32836 1
+ 8845 32332
+ 1 2215
= 32016 32844
spec 15 8845 3122
spec 32845 32332 32846
* 127 14991
+ 163 32848
* 142 2220
+ 161 32850
= 32851 1
+ 8845 32848
+ 2215 32850
= 32854 32016
= 32850 1
* 5 378
* 17 2074
= 32858 70
refl 32857
law 32860
subst 32859 378 2220 15622 32861
* 8845 17
spec 15526 17 15532
* 163 17
* 161 127
= 32866 2853
refl 32865
law 32868
subst 32867 163 8845 15536 32869
= 1 32866
spec 15542 17 15548
subst 32871 32865 32848 32872 32869
subst 32856 32865 32863 32870 32873
subst 32856 32863 32857 32864 32874
subst 32856 32857 32332 32862 32875
refl 32853
law 32877
subst 32855 32848 32332 32876 32878
+ 1 32850
= 32851 32880
refl 32849
law 32882
subst 32881 163 8845 15536 32883
subst 32852 32853 32843 32879 32884
* 142 25
+ 161 1688
= 32886 32887
* 394 8
+ 1749 1752
= 32889 32890
all 32891
spec 74 127 3122
spec 32892 5 32893
spec 32888 14991 32894
subst 32842 32849 32843 32885 32895
subst 32842 32843 32817 32847 32896
refl 32839
law 32898
subst 32841 32833 32817 32897 32899
+ 1 32836
= 32837 32901
= 32835 1
* 51 14991
+ 882 32904
+ 7283 31472
= 32906 1
+ 5 32904
+ 17 31472
= 32909 25
spec 56 14991 3122
refl 32908
law 32912
subst 32910 32904 14991 32911 32913
+ 1 31472
= 32906 32915
refl 32905
law 32917
subst 32916 882 5 31486 32918
subst 32907 32908 32822 32914 32919
spec 31493 14991 31499
subst 32903 32905 32822 32920 32921
refl 32834
law 32923
subst 32902 32832 32822 32922 32924
subst 32838 32839 32826 32900 32925
spec 31592 32822 31593
subst 32825 32834 32826 32926 32927
subst 32825 32826 32819 32831 32928
* 30872 16772
* 30283 32811
= 32931 31590
= 32811 1
* 4730 5
* 30872 17
= 32935 1
+ 882 69
+ 7283 378
= 32938 1
+ 5 69
+ 17 378
= 32941 25
refl 32940
law 32943
subst 32942 69 14991 17533 32944
= 32938 32357
refl 32937
law 32947
subst 32946 882 5 31486 32948
subst 32939 32940 32822 32945 32949
= 31572 31575
spec 4858 17 4859
spec 32951 5 32952
subst 32936 32937 32822 32950 32953
= 32811 7890
spec 17769 51 17770
= 1 31062
= 31062 1
= 31066 208
refl 32566
law 32960
subst 32959 19118 17 19127 32961
addS 17 0
law 32963
subst 32958 32566 183 32962 32964
refl 32562
law 32966
subst 32957 32562 183 32965 32967
subst 3981 32562 4730 32956 32968
refl 16772
law 32970
subst 32955 183 4730 32969 32971
subst 32933 32934 32822 32954 32972
refl 32930
law 32974
subst 32932 16772 32822 32973 32975
* 1 32811
= 32812 32977
subst 32978 313 30872 31077 32815
subst 32821 32930 32823 32976 32979
subst 32821 32823 32819 32929 32980
subst 32820 32810 32819 32981 32815
+ 5 8845
* 4730 32983
+ 17 2215
* 30872 32985
= 32986 1
+ 14991 32332
+ 32983 32988
+ 2220 32426
+ 32985 32990
= 32991 1
+ 8845 32988
+ 5 32993
+ 2215 32990
+ 17 32995
= 32996 25
= 32995 1
+ 14991 32843
+ 2215 32426
+ 2220 33000
= 33001 32048
refl 32999
law 33003
subst 33002 32843 32817 32847 33004
+ 2215 32048
+ 2220 32016
= 33006 33007
+ 1863 8
+ 5 18670
= 33009 33010
all 33011
spec 34 8845 3122
spec 33012 14991 33013
spec 33008 32332 33014
subst 32998 32999 32818 33005 33015
refl 32994
law 33017
subst 32997 32993 32818 33016 33018
+ 32985 1
+ 17 32016
= 33020 33021
spec 30055 8845 30056
spec 33022 32988 33023
subst 32992 32994 32819 33019 33024
* 51 32983
* 17 32983
+ 33026 33027
* 51 32985
* 127 32985
+ 33029 33030
= 33031 1
+ 32983 33027
+ 32985 33030
= 33034 33020
= 33030 1
+ 69 32462
* 127 2215
+ 378 33038
= 33039 1
+ 14991 32462
+ 2220 33038
= 33042 32048
= 33038 1
* 14991 127
spec 17527 127 17528
* 378 142
= 33047 1126
refl 32472
law 33049
subst 33048 69 14991 17533 33050
= 1 33047
spec 17538 127 17539
subst 33052 32472 32462 33053 33050
subst 33044 32472 33045 33051 33054
subst 33044 33045 32332 33046 33055
refl 33041
law 33057
subst 33043 32462 32332 33056 33058
+ 1 33038
= 33039 33060
refl 33037
law 33062
subst 33061 69 14991 17533 33063
subst 33040 33041 32988 33059 33064
* 127 25
+ 378 268
= 33066 33067
spec 18543 5 18544
spec 33068 8845 33069
subst 33036 33037 32988 33065 33070
refl 33033
law 33072
subst 33035 33027 32988 33071 33073
+ 1 33030
= 33031 33075
= 33029 1
+ 882 32138
* 51 2215
+ 7283 33079
= 33080 1
+ 5 32138
+ 17 33079
= 33083 25
spec 56 8845 3122
refl 33082
law 33086
subst 33084 32138 8845 33085 33087
+ 1 33079
= 33080 33089
refl 33078
law 33091
subst 33090 882 5 31486 33092
subst 33081 33082 32983 33088 33093
spec 31493 8845 31499
subst 33077 33078 32983 33094 33095
refl 33028
law 33097
subst 33076 33026 32983 33096 33098
subst 33032 33033 32989 33074 33099
spec 32951 32983 32952
subst 32987 33028 32989 33100 33101
subst 32987 32989 32819 33025 33102
* 4730 5833
* 30872 32656
= 33105 31572
= 32656 1
* 30872 5
* 30283 17
= 33109 1
+ 882 163
+ 7283 161
= 33112 1
+ 5 163
+ 17 161
= 33115 25
refl 33114
law 33117
subst 33116 163 8845 15536 33118
+ 1 161
= 33112 33120
refl 33111
law 33122
subst 33121 882 5 31486 33123
subst 33113 33114 32983 33119 33124
spec 31592 5 31593
subst 33110 33111 32983 33125 33126
= 32656 7890
refl 5833
law 33129
subst 33128 313 30872 31077 33130
subst 33107 33108 32983 33127 33131
refl 33104
law 33133
subst 33106 5833 32983 33132 33134
* 1 32656
= 32807 33136
refl 32801
law 33138
subst 33137 183 4730 32969 33139
subst 32809 33104 32984 33135 33140
subst 32809 32984 32819 33103 33141
subst 32809 32819 32810 32982 33142
subst 32809 32810 8264 32816 33143
subst 32808 32801 8264 33144 33139
* 25155 1
= 33146 32682
= 1 32804
= 32804 1
* 542 313
* 33150 8264
* 549 591
* 33152 25155
* 1 25155
= 33153 33154
spec 17410 313 17411
refl 33151
law 33157
subst 33155 33150 8264 33156 33158
= 1 33153
* 33152 1
* 549 601
= 33161 33162
spec 17436 313 17437
spec 33163 8264 33164
subst 33160 33151 32802 33165 33158
subst 33149 33151 32625 33159 33166
refl 32802
law 33168
subst 33148 32802 32625 33167 33169
refl 32626
law 33171
subst 33147 32625 32802 33170 33172
subst 32806 8264 32801 33145 33173
* 32656 1
* 1246 33175
* 32807 1686
= 33176 33177
* 27752 59
* 598 9223
= 33179 33180
all 33181
* 7427 59
* 1151 70
= 33183 33184
all 33185
all 33186
spec 384 183 3122
spec 33187 542 33188
spec 33182 5833 33189
spec 33178 32665 33190
subst 32800 32803 32626 33174 33191
refl 32686
law 33193
subst 32799 32686 32626 33192 33194
refl 32680
law 33196
subst 32798 32626 32686 33195 33197
subst 32685 32688 32671 32796 33198
+ 32677 1
= 32678 33200
refl 32676
law 33202
subst 33201 32624 32627 3122 33203
subst 32679 32680 32671 33199 33204
+ 32658 1
* 25156 33206
+ 32677 32774
= 33207 33208
* 25209 8
+ 32647 32780
= 33210 33211
all 33212
spec 74 8265 3122
spec 33213 32666 33214
spec 33209 1 33215
subst 32674 32676 32671 33205 33216
mp 32672 32673 33217
intro 33218
mp 32664 32668 33219
intro 33220
mp 32655 3122 33221
intro 33222
gen 33223
mp 32630 32646 33224
intro 33225
dne 33226
mp 32623 3122 33227
intro 33228
gen 33229
mp 32530 32614 33230
intro 33231
dne 33232
mp 32527 3122 33233
intro 33234
gen 33235
mp 408 3122 33236
intro 33237
dne 33238
intro 33239
intro 33240
intro 33241
intro 33242
gen 33243
gen 33244
gen 33245
gen 33246
mp 431 32517 33247
intro 33248
* 2074 69
= 33250 1
* 127 83
* 127 69
* 142 33253
= 33254 1
* 127 31017
* 161 163
= 1 33257
spec 15542 70 15548
refl 380
law 33260
subst 33258 380 33256 33259 33261
= 33254 1688
= 33253 1
* 17 163
= 1 33265
= 33265 1
= 33265 70
refl 31017
law 33269
subst 33268 70 7890 15134 33270
subst 33267 32460 32328 32481 33271
subst 33266 31017 32328 33272 33270
* 17 64
= 32848 1
* 1 69
= 32857 59
refl 33276
law 33278
subst 33277 69 14991 17533 33279
* 7890 5
spec 15658 5 15659
* 70 5
= 32865 7890
refl 33283
law 33285
subst 33284 70 7890 15134 33286
= 1 32865
spec 15529 5 15669
subst 33288 33283 33274 33289 33286
subst 33275 33283 33281 33287 33290
subst 33275 33281 33276 33282 33291
subst 33275 33276 32328 33280 33292
= 33253 268
refl 83
law 33295
subst 33294 59 64 15027 33296
subst 33264 33274 32328 33293 33297
subst 33264 32328 31017 33273 33298
refl 33252
law 33300
subst 33263 83 31017 33299 33301
subst 33255 33256 380 33262 33302
spec 31408 59 31409
subst 33251 33252 380 33303 33304
gen 33305
gen 33306
gen 33307
gen 33308
mp 385 33249 33309
intro 33310
* 17 31983
s 33312
= 16775 33313
imp 33314 89
all 33315
imp 33316 89
s 59
* 6 33318
= 33319 371
spec 33315 33318 3122
s 64
* 208 33322
* 1 1
* 1 33324
s 33325
= 33323 33326
* 6 5
s 33328
* 4987 33329
= 33330 1
+ 33324 33325
+ 33324 33332
+ 33324 33333
+ 1 33334
+ 1 33335
+ 1 33336
+ 51 33337
+ 51 33338
* 208 208
* 208 33340
s 33341
* 6 6
* 6 33343
s 33344
= 1 33345
= 33345 1
+ 33338 51
+ 369 370
+ 369 33349
+ 369 33350
+ 5 33351
+ 5 33352
+ 5 33353
+ 51 33354
+ 33355 51
= 33356 1
+ 33337 51
+ 51 33358
+ 33354 51
+ 51 33360
= 33361 246
= 33360 1
+ 51 33336
+ 1 33364
spec 31529 33336 31531
+ 33336 51
+ 1 33367
+ 33353 51
+ 5 33369
= 33370 8
= 33369 1
+ 51 33335
+ 1 33373
spec 31529 33335 31531
+ 33335 51
+ 1 33376
+ 33352 51
+ 5 33378
= 33379 8
= 33378 1
+ 51 33334
+ 1 33382
spec 31529 33334 31531
+ 33334 51
+ 1 33385
+ 33351 51
+ 5 33387
= 33388 8
= 33387 1
+ 51 33333
+ 33324 33391
+ 369 246
+ 369 1
+ 51 33394
= 33393 33395
+ 31983 8
+ 31983 1
+ 5 33398
= 33397 33399
all 33400
spec 34 33324 3122
spec 33401 51 33402
spec 33396 33333 33403
+ 33333 51
+ 33324 33405
+ 33350 51
+ 369 33407
= 33408 33394
= 33407 1
+ 51 33332
+ 33324 33411
spec 33396 33332 33403
+ 33332 51
+ 33324 33414
+ 33349 51
+ 369 33416
= 33417 33394
= 33416 1
+ 51 33325
+ 33324 33420
spec 33396 33325 33403
+ 33325 51
+ 33324 33423
+ 370 51
+ 369 33425
= 33426 33394
+ 370 1
+ 1 370
= 33428 33429
spec 15 33325 3122
spec 33430 51 33431
refl 33424
law 33433
subst 33427 33423 33420 33432 33434
+ 33349 1
+ 369 33428
= 33436 33437
+ 31983 5
+ 33439 1
= 33440 33397
all 33441
spec 23 33324 3122
spec 33442 33325 33443
spec 33438 51 33444
subst 33419 33424 33421 33435 33445
subst 33419 33421 33411 33422 33446
refl 33415
law 33448
subst 33418 33414 33411 33447 33449
+ 33350 1
+ 369 33436
= 33451 33452
spec 33442 33332 33443
spec 33453 51 33454
subst 33410 33415 33412 33450 33455
subst 33410 33412 33391 33413 33456
refl 33406
law 33458
subst 33409 33405 33391 33457 33459
+ 33351 1
+ 369 33451
= 33461 33462
spec 33442 33333 33443
spec 33463 51 33464
subst 33390 33406 33392 33460 33465
subst 33390 33392 33382 33404 33466
refl 33386
law 33468
subst 33389 33385 33382 33467 33469
+ 33352 1
+ 5 33461
= 33471 33472
spec 22 33334 30091
spec 33473 51 33474
subst 33381 33386 33383 33470 33475
subst 33381 33383 33373 33384 33476
refl 33377
law 33478
subst 33380 33376 33373 33477 33479
+ 33353 1
+ 5 33471
= 33481 33482
spec 22 33335 30091
spec 33483 51 33484
subst 33372 33377 33374 33480 33485
subst 33372 33374 33364 33375 33486
refl 33368
law 33488
subst 33371 33367 33364 33487 33489
+ 33354 1
+ 5 33481
= 33491 33492
spec 22 33336 30091
spec 33493 51 33494
subst 33363 33368 33365 33490 33495
subst 33363 33365 33338 33366 33496
refl 33359
law 33498
subst 33362 33358 33338 33497 33499
+ 33355 1
+ 51 33491
= 33501 33502
spec 32031 33337 32032
spec 33503 51 33504
subst 33357 33359 33339 33500 33505
s 33338
= 1 33356
+ 33338 0
s 33509
+ 33355 0
s 33511
= 33512 208
add0 33338
law 33514
refl 33510
law 33516
subst 33513 33509 33338 33515 33517
addS 33338 0
law 33519
subst 33357 33510 33507 33518 33520
refl 33348
law 33522
subst 33508 33348 33507 33521 33523
= 33345 208
= 33344 1
+ 1 33324
+ 1 33527
+ 51 33528
* 246 33529
+ 5 369
+ 5 33531
+ 51 33532
* 4854 33533
= 33534 1
+ 1 33333
+ 33529 33536
+ 5 33350
+ 33533 33538
= 33539 1
+ 33528 33536
+ 51 33541
+ 33532 33538
+ 51 33543
= 33544 246
= 33543 1
+ 33527 33536
+ 1 33547
+ 33531 33538
+ 5 33549
= 33550 8
= 33549 1
+ 33324 33536
+ 1 33553
+ 369 33538
+ 5 33555
= 33556 8
+ 369 8
+ 5 33394
= 33558 33559
spec 33401 1 33402
spec 33560 33333 33561
refl 33554
law 33563
subst 33557 33553 33335 33562 33564
+ 33531 1
= 33566 33559
spec 22 33324 30091
spec 33567 33536 33568
subst 33552 33554 33336 33565 33569
refl 33548
law 33571
subst 33551 33547 33336 33570 33572
+ 33532 1
+ 5 33566
= 33574 33575
spec 22 33527 30091
spec 33576 33536 33577
subst 33546 33548 33337 33573 33578
refl 33542
law 33580
subst 33545 33541 33337 33579 33581
+ 33533 1
+ 51 33574
= 33583 33584
spec 32031 33528 32032
spec 33585 33536 33586
subst 33540 33542 33338 33582 33587
* 51 33529
* 1 33529
+ 33589 33590
* 51 33533
* 5 33533
+ 33592 33593
= 33594 1
+ 33529 33590
+ 33533 33593
= 33597 33583
= 33593 1
* 1 33528
+ 52 33600
* 5 33532
+ 30141 33602
= 33603 1
+ 1 33600
+ 5 33602
= 33606 8
= 33602 1
* 1 33527
+ 33324 33609
* 5 33531
+ 369 33611
= 33612 33394
* 5 8
+ 369 59
= 33614 33615
spec 73 1 30191
spec 33616 33324 33617
refl 33610
law 33619
subst 33613 33609 33332 33618 33620
spec 33616 33527 33617
subst 33608 33610 33333 33621 33622
refl 33605
law 33624
subst 33607 33600 33333 33623 33625
+ 1 33602
= 33603 33627
refl 33601
law 33629
subst 33628 52 1 30199 33630
subst 33604 33605 33536 33626 33631
spec 30206 33528 30207
subst 33599 33601 33536 33632 33633
refl 33596
law 33635
subst 33598 33590 33536 33634 33636
+ 1 33593
= 33594 33638
= 33592 1
* 51 33528
+ 4830 33641
* 51 33532
+ 4830 33643
= 33644 1
+ 51 33641
+ 51 33643
= 33647 246
= 33643 1
* 51 33527
+ 55 33650
* 51 33531
+ 882 33652
= 33653 1
+ 1 33650
+ 5 33652
= 33656 8
= 33652 1
* 51 33324
+ 55 33659
* 51 369
+ 882 33661
= 33662 1
+ 1 33659
+ 5 33661
= 33665 8
spec 56 33324 3122
refl 33664
law 33668
subst 33666 33659 33324 33667 33669
+ 1 33661
= 33662 33671
refl 33660
law 33673
subst 33672 55 1 30653 33674
subst 33663 33664 33527 33670 33675
spec 31497 1 31498
spec 31496 33324 33677
subst 33658 33660 33527 33676 33678
refl 33655
law 33680
subst 33657 33650 33527 33679 33681
+ 1 33652
= 33653 33683
refl 33651
law 33685
subst 33684 55 1 30653 33686
subst 33654 33655 33528 33682 33687
spec 31496 33527 33677
subst 33649 33651 33528 33688 33689
refl 33646
law 33691
subst 33648 33641 33528 33690 33692
+ 1 33643
= 33644 33694
refl 33642
law 33696
subst 33695 4830 51 4845 33697
subst 33645 33646 33529 33693 33698
spec 32156 33528 32157
subst 33640 33642 33529 33699 33700
refl 33591
law 33702
subst 33639 33589 33529 33701 33703
subst 33595 33596 33537 33637 33704
spec 4858 1 4859
spec 4857 33529 33706
subst 33535 33591 33537 33705 33707
subst 33535 33537 33338 33588 33708
* 246 33340
* 4854 33343
= 33711 4855
= 33343 1
* 246 246
* 4854 4854
= 33715 1
+ 246 33527
spec 32030 33527 32584
* 1 246
+ 32154 33719
* 51 4854
* 5 4854
+ 33721 33722
= 33723 1
+ 246 33719
+ 4854 33722
= 33726 32029
= 33722 1
+ 52 33324
+ 30141 369
+ 1 369
= 33730 33731
refl 33729
law 33733
subst 33732 52 1 30199 33734
spec 30206 1 30207
subst 33728 33729 33527 33735 33736
refl 33725
law 33738
subst 33727 33719 33527 33737 33739
+ 1 33722
= 33723 33741
= 33721 1
+ 4830 882
= 33744 1
+ 51 55
+ 51 882
= 33747 246
refl 33746
law 33749
subst 33748 55 1 30653 33750
+ 1 882
= 33744 33752
refl 32155
law 33754
subst 33753 4830 51 4845 33755
subst 33745 33746 246 33751 33756
spec 32156 1 32157
subst 33743 32155 246 33757 33758
refl 33720
law 33760
subst 33742 32154 246 33759 33761
subst 33724 33725 33717 33740 33762
spec 4857 246 33706
subst 33716 33720 33717 33763 33764
subst 33716 33717 33529 33718 33765
* 246 208
* 4854 6
= 33768 4855
refl 33767
law 33770
subst 33769 208 246 32603 33771
* 1 6
= 33343 33773
refl 33340
law 33775
subst 33774 208 246 32603 33776
subst 33713 33767 33714 33772 33777
subst 33713 33714 33529 33766 33778
refl 33710
law 33780
subst 33712 33340 33529 33779 33781
* 1 33343
= 33344 33783
refl 33341
law 33785
subst 33784 208 246 32603 33786
subst 33526 33710 33530 33782 33787
subst 33526 33530 33338 33709 33788
refl 33342
law 33790
subst 33525 33341 33338 33789 33791
subst 33347 33507 33348 33524 33792
subst 33347 33348 33339 33506 33793
subst 33346 33342 33339 33794 33791
+ 51 246
+ 51 33527
* 33796 33797
+ 51 4854
+ 51 33531
* 33799 33800
= 33801 1
+ 1 33536
+ 51 33803
+ 33797 33804
+ 5 33538
+ 51 33806
+ 33800 33807
= 33808 1
+ 33527 33804
+ 51 33810
+ 33531 33807
+ 51 33812
= 33813 246
= 33812 1
+ 33324 33804
+ 1 33816
+ 369 33807
+ 5 33818
= 33819 8
= 33818 1
+ 33324 33803
+ 51 33822
+ 369 33806
+ 51 33824
= 33825 246
= 33824 1
spec 33560 33536 33561
subst 33827 33554 33336 33565 33828
refl 33823
law 33830
subst 33826 33822 33336 33829 33831
spec 33396 33803 33403
subst 33821 33823 33364 33832 33833
refl 33817
law 33835
subst 33820 33816 33364 33834 33836
spec 33567 33804 33568
subst 33815 33817 33365 33837 33838
subst 33815 33365 33338 33366 33839
refl 33811
law 33841
subst 33814 33810 33338 33840 33842
+ 33800 1
+ 51 33566
= 33844 33845
spec 32031 33527 32032
spec 33846 33804 33847
subst 33809 33811 33339 33843 33848
* 51 33797
* 246 33797
+ 33850 33851
* 51 33800
* 4854 33800
+ 33853 33854
= 33855 1
+ 33797 33851
+ 33800 33854
= 33858 33844
= 33854 1
+ 1 33332
+ 33797 33861
+ 5 33349
+ 33800 33863
= 33864 1
+ 33527 33861
+ 51 33866
+ 33531 33863
+ 51 33868
= 33869 246
= 33868 1
+ 33324 33861
+ 1 33872
+ 369 33863
+ 5 33874
= 33875 8
spec 33560 33332 33561
refl 33873
law 33878
subst 33876 33872 33536 33877 33879
spec 33567 33861 33568
subst 33871 33873 33803 33880 33881
refl 33867
law 33883
subst 33870 33866 33803 33882 33884
spec 33846 33861 33847
subst 33865 33867 33804 33885 33886
* 1 33797
+ 33850 33888
* 5 33800
+ 33853 33890
= 33891 1
+ 33797 33888
+ 33800 33890
= 33894 33844
= 33890 1
+ 52 33609
+ 30141 33611
= 33898 1
+ 1 33609
+ 5 33611
= 33901 8
refl 33900
law 33903
subst 33902 33609 33332 33618 33904
+ 1 33611
= 33898 33906
refl 33897
law 33908
subst 33907 52 1 30199 33909
subst 33899 33900 33861 33905 33910
spec 30206 33527 30207
subst 33896 33897 33861 33911 33912
refl 33893
law 33914
subst 33895 33888 33861 33913 33915
+ 1 33890
= 33891 33917
= 33853 1
+ 4830 33650
+ 4830 33652
= 33921 1
+ 51 33650
+ 51 33652
= 33924 246
refl 33923
law 33926
subst 33925 33650 33527 33679 33927
= 33921 33683
refl 33920
law 33930
subst 33929 4830 51 4845 33931
subst 33922 33923 33797 33928 33932
spec 32156 33527 32157
subst 33919 33920 33797 33933 33934
refl 33889
law 33936
subst 33918 33850 33797 33935 33937
subst 33892 33893 33862 33916 33938
spec 4857 33797 33706
subst 33860 33889 33862 33939 33940
subst 33860 33862 33804 33887 33941
refl 33857
law 33943
subst 33859 33851 33804 33942 33944
+ 1 33854
= 33855 33946
refl 33852
law 33948
subst 33947 33850 33797 33935 33949
subst 33856 33857 33805 33945 33950
* 33799 1
+ 55 4855
= 33952 33953
spec 4858 246 4859
spec 33954 33797 33955
subst 33802 33852 33805 33951 33956
subst 33802 33805 33339 33849 33957
* 208 1
s 33959
* 33796 33960
* 33799 33329
= 33962 33952
= 33329 1
+ 33527 51
+ 33531 51
= 33966 1
+ 51 33324
+ 1 33968
spec 31529 33324 31531
+ 33324 51
+ 1 33971
+ 369 51
+ 5 33973
= 33974 8
= 33394 33731
spec 15 33324 3122
spec 33976 51 33977
refl 33972
law 33979
subst 33975 33971 33968 33978 33980
spec 33567 51 33568
subst 33967 33972 33969 33981 33982
subst 33967 33969 33797 33970 33983
s 33527
= 1 33966
+ 33527 0
s 33987
+ 33531 0
s 33989
= 33990 208
add0 33527
law 33992
refl 33988
law 33994
subst 33991 33987 33527 33993 33995
addS 33527 0
law 33997
subst 33967 33988 33985 33996 33998
refl 33965
law 34000
subst 33986 33965 33985 33999 34001
= 33329 208
= 33328 1
* 246 1
* 4854 5
= 34006 1
+ 55 33324
+ 882 369
= 34009 33731
refl 34008
law 34011
subst 34010 55 1 30653 34012
spec 4857 1 33706
subst 34007 34008 33527 34013 34014
= 33328 64
refl 33959
law 34017
subst 34016 208 246 32603 34018
subst 34004 34005 33527 34015 34019
refl 33960
law 34021
subst 34003 33959 33527 34020 34022
subst 33964 33985 33965 34002 34023
subst 33964 33965 33797 33984 34024
refl 33961
law 34026
subst 33963 33960 33797 34025 34027
* 1 33329
= 33330 34029
s 208
= 4987 1
+ 246 51
+ 4854 51
= 34034 1
+ 51 8924
+ 51 32560
= 34037 246
refl 34036
law 34039
subst 34038 8924 246 32589 34040
spec 32030 51 32584
subst 34035 34036 33796 34041 34042
s 246
= 1 34034
+ 246 0
s 34046
+ 4854 0
s 34048
= 34049 208
add0 246
law 34051
refl 34047
law 34053
subst 34050 34046 246 34052 34054
addS 246 0
law 34056
subst 34035 34047 34044 34055 34057
refl 34033
law 34059
subst 34045 34033 34044 34058 34060
= 4987 208
refl 34031
law 34063
subst 34062 208 246 32603 34064
subst 34032 34044 34033 34061 34065
subst 34032 34033 33796 34043 34066
* 34031 33960
refl 34068
law 34069
subst 34030 34031 33796 34067 34070
subst 33331 33961 33798 34028 34071
subst 33331 33798 33339 33958 34072
subst 33331 33339 33342 33795 34073
subst 33327 208 5 18248 34074
mp 33320 33321 34075
intro 34076
mp 33317 3122 34077
intro 34078
gen 34079
mp 211 18241 34080
intro 34081
dne 34082
intro 34083
gen 34084
mp 377 33311 34085
intro 34086
spec 213 1 3122
mp 207 34088 17031
intro 34089
gen 34090
mp 368 34087 34091
intro 34092
imp 346 89
all 34094
= 28845 17
imp 34096 89
all 34097
imp 34098 89
imp 34099 89
imp 646 34100
imp 34101 89
imp 34102 89
all 34103
imp 34104 89
* 208 5
spec 330 34106 3122
spec 34105 17 34107
imp 654 89
all 34109
imp 34110 89
spec 34109 1 3122
imp 28852 654
* 411 1
+ 34114 5
= 34115 542
imp 34116 89
all 34117
imp 34118 89
imp 34119 89
imp 1521 34120
imp 34121 89
imp 34122 1530
all 34123
= 339 549
imp 34125 89
all 34126
imp 34127 89
imp 34128 89
imp 337 34129
imp 34130 89
imp 34131 3869
all 34132
all 34133
spec 359 127 3122
spec 34134 17 34135
spec 34124 5 34136
spec 34113 1 34137
mp 346 34138 3122
mp 355 34112 34139
intro 34140
mp 34111 3122 34141
intro 34142
gen 34143
mp 34095 34108 34144
intro 34145
dne 34146
gen 34147
gen 34148
gen 34149
mp 366 34093 34150
intro 34151
mp 345 3122 28972
intro 34153
dne 34154
mp 337 3122 34155
mp 343 3122 3122
intro 34157
intro 34158
mp 345 3122 34159
intro 34160
dne 34161
spec 494 1 3122
= 1 28985
subst 34164 339 142 3122 28993
subst 12995 339 348 28994 34165
mp 349 34163 34166
intro 34167
mp 496 3122 34168
intro 34169
gen 34170
mp 342 34162 34171
intro 34172
dne 34173
mp 352 34156 34174
intro 34175
intro 34176
gen 34177
gen 34178
gen 34179
gen 34180
mp 360 34152 34181
intro 34182
= 319 183
imp 34184 89
all 34185
imp 34186 89
imp 34187 89
imp 317 34188
imp 34189 89
imp 34190 89
all 34191
imp 34192 89
imp 329 34193
all 34194
= 18253 0
imp 34196 89
all 34197
imp 34198 89
imp 34199 89
imp 18252 34200
imp 34201 89
imp 34202 89
all 34203
imp 34204 89
ind 329
+ 58 0
= 34207 0
imp 34208 89
all 34209
imp 34210 89
imp 34211 89
imp 250 34212
imp 34213 89
spec 34203 0 3122
mp 250 3122 32532
* 208 0
+ 34217 0
= 34218 0
spec 34209 0 3122
* 6 0
+ 34221 0
= 34222 1
mul0 208
law 34224
add0 34217
law 34226
subst 34223 34217 0 34225 34227
mp 34219 34220 34228
intro 34229
mp 34211 34216 34230
intro 34231
mp 34214 34215 34232
intro 34233
mp 34205 34206 34234
+ 601 5
= 34236 313
imp 34237 89
all 34238
imp 34239 89
imp 34240 89
imp 3262 34241
imp 34242 89
imp 34243 89
all 34244
imp 34245 89
mp 323 3122 3122
intro 34247
intro 34248
mp 325 3122 34249
intro 34250
dne 34251
+ 3068 5
= 34253 591
imp 34254 89
all 34255
imp 34256 89
imp 34257 89
imp 18279 34258
imp 34259 89
imp 34260 89
all 34261
imp 34262 89
= 6 313
imp 34264 89
= 4953 591
imp 34266 89
all 34267
imp 34268 89
+ 601 183
= 34270 313
imp 34271 89
all 34272
imp 34273 89
imp 34274 89
imp 34269 34275
imp 34276 89
spec 34261 6 3122
imp 32559 89
imp 34279 4972
imp 4994 34280
spec 225 6 3122
spec 34281 313 34282
mp 3052 34283 3122
mp 34265 34284 3122
mp 34269 3122 34285
+ 318 6
= 34287 183
spec 34272 1 3122
+ 598 183
= 34290 1
s 319
s 29015
= 34293 208
refl 34292
law 34295
subst 34294 319 17 3122 34296
addS 318 5
law 34298
subst 34291 34292 183 34297 34299
mp 34288 34289 34300
intro 34301
mp 34274 34286 34302
intro 34303
mp 34277 34278 34304
intro 34305
mp 34263 3122 34306
intro 34307
+ 601 0
= 34309 313
imp 34310 89
all 34311
imp 34312 89
imp 34313 89
imp 6935 34314
imp 34315 89
spec 34261 0 3122
mp 6935 3122 6937
* 313 208
+ 34319 0
= 34320 183
spec 34311 208 3122
+ 29420 0
= 34323 1
+ 318 313
= 29265 1
+ 64 1
+ 64 183
= 34327 34328
refl 6
law 34330
subst 3042 6 313 3122 34331
subst 6939 313 6 34332 6941
+ 58 6
refl 34334
law 34335
subst 34329 6 313 34333 34336
subst 34326 34287 183 34300 34337
mulS 313 1
law 34339
add0 34319
law 34341
subst 34324 34319 34325 34340 34342
subst 34324 34325 183 34338 34343
mp 34321 34322 34344
intro 34345
mp 34313 34318 34346
intro 34347
mp 34316 34317 34348
intro 34349
mp 34263 3122 34350
intro 34351
mp 34265 34308 34352
intro 34353
dne 34354
mp 34263 3122 34355
intro 34356
gen 34357
mp 322 34252 34358
intro 34359
dne 34360
intro 34361
mp 325 3122 29157
intro 34363
dne 34364
mp 317 34362 34365
mp 34246 3122 34366
intro 34367
gen 34368
mp 328 3122 34369
intro 34370
dne 34371
intro 34372
gen 34373
mp 34195 34235 34374
gen 34375
mp 331 34183 34376
intro 34377
= 8 313
imp 34379 89
all 34380
imp 34381 89
imp 34382 298
imp 259 34383
all 34384
imp 34385 302
imp 34386 89
imp 34387 89
imp 259 34388
imp 34389 89
imp 34390 89
all 34391
imp 34392 89
imp 310 34393
all 34394
imp 1715 298
imp 259 34396
all 34397
imp 34398 215
imp 34399 89
imp 34400 89
imp 259 34401
imp 34402 89
imp 34403 89
all 34404
imp 34405 89
ind 310
= 59 183
imp 34408 89
all 34409
imp 34410 89
imp 1715 34411
imp 259 34412
all 34413
imp 117 89
imp 34414 34415
imp 34416 89
imp 34417 89
imp 250 34418
imp 34419 89
spec 34404 208 3122
= 246 0
imp 34422 89
all 34423
imp 34424 89
spec 196 0 3122
spec 16699 1 16700
spec 16698 0 34427
mp 259 34428 3122
mp 1715 34429 3122
mp 34425 34426 34430
intro 34431
dne 34432
intro 34433
intro 34434
gen 34435
mp 34414 3122 34436
mp 117 34437 28827
intro 34438
mp 34417 34216 34439
intro 34440
mp 34420 34421 34441
intro 34442
mp 34406 34407 34443
= 8 591
imp 34445 89
all 34446
imp 34447 89
imp 34448 298
imp 259 34449
all 34450
imp 665 89
imp 34451 34452
imp 34453 89
imp 34454 89
imp 259 34455
imp 34456 89
imp 34457 89
all 34458
imp 34459 89
* 5 183
= 246 34461
imp 34462 89
all 34463
imp 34464 89
* 17 313
= 59 34466
imp 34467 89
all 34468
imp 34469 89
imp 34382 34470
imp 259 34471
all 34472
= 128 34461
imp 34474 89
all 34475
imp 34476 89
imp 34477 89
imp 34473 34478
imp 34479 89
imp 34480 89
imp 34465 34481
imp 34482 89
spec 34458 33773 3122
spec 266 1 3122
spec 265 6 34485
mp 259 34486 3122
mp 11907 34487 5027
mp 34465 3122 34488
imp 3042 89
= 70 163
imp 34491 89
all 34492
imp 34493 89
imp 18121 34494
spec 278 5 15154
spec 34495 183 34496
imp 393 446
imp 259 34498
spec 34499 1 3122
mp 259 34500 3122
spec 281 17 15874
spec 224 183 29512
mp 34382 34503 3122
mp 34490 34504 3122
mp 317 34502 34505
mp 294 34501 34506
mp 298 34497 34507
mp 34470 3122 34508
intro 34509
= 64 34461
spec 34468 5 3122
= 7890 34466
subst 2675 1 183 3122 4017
* 1 313
= 318 34515
spec 66 183 3122
spec 34516 5 34517
subst 34513 183 1 34514 34518
mp 34511 34512 34519
intro 34520
mp 34470 3122 34521
intro 34522
mp 34490 34510 34523
intro 34524
dne 34525
intro 34526
intro 34527
gen 34528
mp 34473 3122 34529
= 8 34461
imp 34531 89
all 34532
imp 34533 89
spec 19962 1 19963
spec 19006 33773 34535
mp 136 34536 3122
spec 289 1 3122
spec 288 6 34538
mp 11907 34539 5027
mp 34534 34537 34540
mp 34477 34530 34541
intro 34542
mp 34480 34489 34543
intro 34544
mp 34483 34484 34545
intro 34546
intro 34547
mp 136 3122 3122
intro 34549
intro 34550
mp 303 3122 34551
intro 34552
dne 34553
mp 136 34548 34554
intro 34555
mp 301 3122 3122
intro 34557
intro 34558
mp 303 3122 34559
intro 34560
dne 34561
mp 301 34556 34562
intro 34563
mp 304 3122 3122
intro 34565
intro 34566
mp 306 3122 34567
intro 34568
dne 34569
mp 304 34564 34570
intro 34571
mp 306 3122 28275
intro 34573
dne 34574
mp 259 34572 34575
intro 34576
mp 307 34577 3122
mp 34460 3122 34578
intro 34579
gen 34580
mp 309 3122 34581
intro 34582
dne 34583
intro 34584
gen 34585
mp 34395 34444 34586
gen 34587
mp 312 34378 34588
intro 34589
+ 15041 1
= 34591 69
imp 34592 89
all 34593
imp 34594 89
= 25 15041
imp 34596 89
all 34597
imp 34598 89
= 128 30917
imp 34600 89
all 34601
imp 34602 89
+ 30917 1
= 34604 5
imp 34605 89
all 34606
imp 34607 89
imp 34608 136
imp 34603 34609
spec 19007 30141 19008
spec 34610 59 34611
= 5 30141
spec 29515 30141 29516
= 1 15041
refl 30141
law 34616
subst 34615 30141 5 30163 34617
mp 34613 34614 34618
mp 34599 34612 34619
= 34604 163
imp 34621 89
all 34622
imp 34623 89
imp 259 34624
imp 15766 34625
= 162 1775
imp 34627 89
all 34628
imp 34629 89
imp 123 34630
imp 19061 34631
all 34632
= 16317 163
imp 34634 89
all 34635
imp 34636 89
imp 123 34637
imp 16742 34638
all 34639
all 34640
spec 172 5 3122
spec 34641 5 34642
spec 34633 51 34643
spec 34626 1 34644
mp 15762 34645 15788
mp 259 34646 3122
mp 34595 34620 34647
intro 34648
gen 34649
gen 34650
mp 290 34590 34651
intro 34652
+ 32562 1
= 34654 32560
imp 34655 89
all 34656
imp 34657 89
= 14687 18
imp 34659 89
all 34660
imp 34661 89
imp 34662 19004
all 34663
spec 181 5 3122
spec 34664 1 34665
spec 179 51 34666
= 184 32560
imp 34668 89
all 34669
imp 34670 89
= 34654 183
imp 34672 89
all 34673
imp 34674 89
+ 31062 1
= 34676 313
imp 34677 89
all 34678
imp 34679 89
= 34676 5
imp 34681 89
all 34682
imp 34683 89
imp 4994 34684
imp 34680 34685
+ 30306 1
= 34687 17
imp 34688 89
all 34689
imp 34690 89
= 34687 5
imp 34692 89
all 34693
imp 34694 89
imp 123 34695
imp 34691 34696
all 34697
spec 140 32560 3122
spec 34698 6 34699
spec 34686 8924 34700
= 32560 6
imp 32564 34684
spec 125 32560 3122
spec 34703 6 34704
subst 3042 6 4854 32577 34331
subst 32564 4854 6 34706 32561
mp 34702 34705 34707
mp 34675 34701 34708
= 7 32560
imp 34710 89
all 34711
imp 34712 89
imp 201 4994
imp 16759 34714
spec 7622 208 7623
spec 34715 8924 34716
mp 188 34717 3122
= 208 8924
imp 32587 201
spec 125 208 3122
spec 34720 8924 34721
subst 32590 8924 246 32589 32601
subst 32587 246 8924 34723 32603
mp 34719 34722 34724
mp 34713 34718 34725
mp 34671 34709 34726
mp 34658 34667 34727
intro 34728
gen 34729
gen 34730
mp 283 34653 34731
intro 34732
= 1688 378
imp 34734 89
all 34735
imp 34736 89
* 127 64
= 34738 69
spec 34735 64 3122
* 142 14991
= 34741 1
* 268 5
* 1775 17
= 34744 7890
refl 34743
law 34746
subst 34745 268 17 3122 34747
= 1 34744
spec 15641 5 15642
subst 34749 34743 34738 34750 34747
subst 34742 34743 69 34748 34751
mp 34739 34740 34752
intro 34753
mp 34737 3122 34754
intro 34755
gen 34756
mp 271 3122 34757
intro 34758
dne 34759
intro 34760
gen 34761
gen 34762
gen 34763
mp 280 34733 34764
intro 34765
+ 4830 1
= 34767 69
imp 34768 89
all 34769
imp 34770 89
= 246 4830
imp 34772 89
all 34773
imp 34774 89
= 34767 5
imp 34776 89
all 34777
imp 34778 89
imp 34779 259
imp 34775 34780
spec 16699 4830 16700
spec 34781 59 34782
= 51 4830
imp 8979 259
spec 125 51 3122
spec 34785 4830 34786
= 1 4830
refl 4830
law 34789
subst 34788 4830 51 4845 34790
mp 34784 34787 34791
mp 34775 34783 34792
= 34767 163
imp 34794 89
all 34795
imp 34796 89
imp 259 34797
imp 523 34798
= 29706 1775
imp 34800 89
all 34801
imp 34802 89
imp 123 34803
imp 389 34804
all 34805
spec 29721 5 29722
spec 34806 51 34807
spec 34799 1 34808
mp 255 34809 3122
mp 259 34810 3122
mp 34771 34793 34811
intro 34812
intro 34813
gen 34814
gen 34815
mp 267 34766 34816
intro 34817
gen 17053
mp 251 34818 34819
intro 34820
imp 132 89
= 236 235
= 235 15492
imp 34824 15937
imp 32534 34825
= 15492 236
imp 34827 2089
imp 19004 34828
all 34829
spec 241 5 3122
spec 34830 17 34831
spec 34826 1 34832
imp 34452 393
spec 221 17 3122
spec 34834 5 34835
mp 34822 34836 3122
mp 405 34833 34837
* 127 6
= 1 34839
refl 235
law 34841
subst 34840 235 236 3122 34842
mp 34823 34838 34843
subst 1942 5 17 34844 6292
mp 37 3122 34845
intro 34846
= 15492 235
imp 34848 26184
imp 147 34849
* 142 208
= 34851 236
imp 34852 16531
imp 19645 34853
all 34854
spec 241 17 3122
spec 34855 5 34856
spec 34850 1 34857
mp 132 34858 3122
mp 237 34859 3122
mp 37 3122 34860
intro 34861
mp 34822 34847 34862
intro 34863
dne 34864
intro 34865
gen 34866
gen 34867
gen 34868
mp 245 34821 34869
intro 34870
= 33773 0
= 142 143
= 1 19243
refl 16265
law 34875
subst 34874 16265 127 16267 34876
subst 34873 0 1 9048 34877
subst 7699 128 17 3122 34878
intro 34879
= 34327 0
= 30757 0
imp 34882 206
spec 233 64 3122
spec 34883 1 34884
+ 14991 5
= 34886 1
= 1 34461
mulS 1 5
law 34889
refl 33773
law 34891
subst 34888 33773 34327 34890 34892
subst 34887 33773 0 3122 34893
mp 34881 34885 34894
mp 206 34880 34895
intro 34896
+ 34839 33773
+ 34839 0
= 34898 34899
+ 1 34461
= 34901 8906
= 34461 0
imp 34902 34903
+ 1 34466
= 34905 13
= 34466 5
imp 34906 34907
all 34908
spec 46 33773 3122
spec 34909 0 34910
spec 34904 34839 34911
* 142 183
+ 34913 34461
= 34914 1
* 128 6
* 14686 183
= 34917 1
* 17 6
* 127 183
= 34920 1
+ 34913 0
= 1 34922
add0 34839
law 34924
refl 34899
law 34926
subst 34923 34899 34839 34925 34927
= 1 34913
refl 34839
law 34930
subst 34929 34839 34919 3122 34931
subst 34921 34839 34899 34928 34932
* 1 183
= 34917 34934
refl 34916
law 34936
subst 34935 128 17 3122 34937
subst 34918 34919 34899 34933 34938
+ 8845 127
+ 64 34940
+ 1 34941
= 1 34917
* 9446 4854
* 18527 4730
= 34945 1
+ 1 64
+ 34947 34940
+ 32822 1
+ 5 30757
= 34949 34950
spec 22 64 30091
spec 34951 34940 34952
* 1 4854
* 127 4854
+ 34954 34955
* 5 4730
* 142 4730
+ 34957 34958
= 34959 1
+ 34947 34955
+ 32822 34958
= 34962 34949
= 34958 1
+ 127 8845
spec 14677 8845 14678
+ 30917 163
+ 15077 161
= 34968 1
+ 127 163
+ 142 161
= 34971 143
refl 34970
law 34973
subst 34972 163 8845 15536 34974
= 34968 33120
spec 53 127 3122
refl 34967
law 34978
subst 34976 30917 127 34977 34979
subst 34969 34970 34965 34975 34980
* 142 246
+ 15077 1688
= 34982 34983
spec 32892 51 32893
spec 34984 5 34985
subst 34964 34967 34965 34981 34986
subst 34964 34965 34940 34966 34987
refl 34961
law 34989
subst 34963 34955 34940 34988 34990
+ 1 34958
= 34959 34992
= 34957 1
+ 52 64
+ 30141 14991
+ 1 14991
= 34996 34997
refl 34995
law 34999
subst 34998 52 1 30199 35000
spec 30206 5 30207
subst 34994 34995 34947 35001 35002
refl 34956
law 35004
subst 34993 34954 34947 35003 35005
subst 34960 34961 34948 34991 35006
* 18527 1
+ 59 1688
= 35008 35009
spec 79 127 30217
spec 35010 4854 35011
subst 34946 34956 34948 35007 35012
subst 34946 34948 34942 34953 35013
* 9446 6
* 18527 183
= 35016 35008
refl 35015
law 35018
subst 35017 6 4854 32577 35019
subst 34935 128 9446 18548 34937
subst 34918 35015 34944 35020 35021
subst 34918 34944 34942 35014 35022
subst 34943 34916 34942 35023 34937
+ 34940 34947
+ 2215 142
+ 35026 32822
= 35027 1
+ 64 127
+ 1 35029
+ 8845 35030
+ 14991 142
+ 5 35032
+ 2215 35033
= 35034 1
+ 8845 35029
+ 1 35036
+ 2215 35032
+ 5 35038
= 35039 8
+ 2215 30757
+ 14991 32016
= 35041 35042
spec 33012 64 33013
spec 35043 127 35044
refl 35037
law 35046
subst 35040 35036 34941 35045 35047
spec 33012 1 33013
spec 32018 35029 35049
subst 35035 35037 34942 35048 35050
+ 127 34947
+ 8845 35052
+ 142 32822
+ 2215 35054
= 35055 32016
= 35054 1
+ 127 64
+ 1 35058
+ 142 14991
+ 5 35060
= 35061 8
spec 14677 64 14678
refl 35059
law 35064
subst 35062 35058 35029 35063 35065
spec 14666 64 30538
subst 35057 35059 35030 35066 35067
refl 35053
law 35069
subst 35056 35052 35030 35068 35070
+ 35026 1
+ 2215 143
= 35072 35073
+ 1863 5
+ 35075 1
= 35076 33009
all 35077
spec 23 8845 3122
spec 35078 127 35079
spec 35074 34947 35080
subst 35028 35053 35031 35071 35081
subst 35028 35031 34942 35051 35082
+ 34940 33773
+ 35026 34461
= 35085 35072
= 34461 1
= 34461 59
subst 35088 6 4854 32577 34892
subst 35087 34954 34947 35003 35089
refl 35084
law 35091
subst 35086 33773 34947 35090 35092
= 34914 34901
= 34913 1
= 34913 1688
subst 35096 6 4854 32577 34931
subst 35095 34955 34940 34988 35097
refl 34898
law 35099
subst 35094 34839 34940 35098 35100
subst 34915 35084 35025 35093 35101
subst 34915 35025 34942 35083 35102
subst 34915 34942 34916 35024 35103
subst 34915 34916 34899 34939 35104
mp 34900 34912 35105
mp 34872 34897 35106
mp 26184 3122 35107
intro 35108
gen 35109
mp 131 3122 35110
intro 35111
dne 35112
intro 35113
intro 35114
gen 35115
gen 35116
gen 35117
mp 242 34871 35118
intro 35119
+ 5 208
= 35121 0
= 208 0
imp 35122 35123
imp 232 35124
all 35125
= 8906 0
imp 35127 3900
ind 232
mp 35128 35129 17026
= 9 0
nz 8
law 35132
s 18
= 35134 1
+ 17 6
= 1 35136
addS 5 1
law 35138
refl 35121
law 35140
subst 35137 35121 9 35139 35141
subst 35135 35121 0 3122 35142
mp 35131 35133 35143
intro 35144
dne 35145
intro 35146
intro 35147
gen 35148
mp 35126 35130 35149
gen 35150
mp 234 35120 35151
intro 35152
spec 7622 1 7623
spec 15887 5 35154
spec 8447 1 8448
mp 123 35156 3122
mp 202 35157 3122
mp 201 35155 35158
mp 219 35159 3122
mp 8947 8948 35160
intro 35161
dne 35162
intro 35163
intro 35164
gen 35165
gen 35166
mp 230 35153 35167
intro 35168
mp 207 34088 3122
= 592 127
imp 35171 89
all 35172
imp 35173 89
spec 35172 1 3122
+ 591 5
= 35176 1
= 1 148
refl 150
law 35179
subst 35178 150 17 3122 35180
subst 1923 17 150 35181 6791
= 35176 143
+ 51 9446
+ 127 208
+ 142 6
= 1 35186
= 35186 1
+ 127 246
+ 142 4854
= 35190 1
+ 51 128
+ 51 14686
= 35193 246
refl 35192
law 35195
subst 35194 128 9446 18548 35196
+ 142 246
+ 51 143
= 35198 35199
spec 30530 51 30531
spec 35200 1 35201
subst 35191 35192 35184 35197 35202
= 35186 143
refl 35185
law 35205
subst 35204 208 246 32603 35206
subst 35188 35189 35184 35203 35207
subst 35187 35185 35184 35208 35206
+ 30872 1
+ 30283 5
= 35211 1
+ 30283 1
= 35213 35199
spec 32031 127 32032
spec 35214 1 35215
subst 35212 35192 35184 35197 35216
= 35176 13
refl 695
law 35219
subst 35218 313 30872 31077 35220
subst 35177 35210 35184 35217 35221
subst 35177 35184 35185 35209 35222
subst 35183 208 5 18248 35223
subst 35177 150 17 35182 35224
mp 15882 35175 35225
intro 35226
mp 35174 3122 35227
intro 35228
gen 35229
mp 211 35170 35230
intro 35231
dne 35232
mp 15885 3122 35233
intro 35234
= 127 128
subst 35236 0 1 9048 19128
subst 7310 25 5 3122 35237
mp 37 3122 35238
intro 35239
dne 35240
mp 15885 3122 35241
intro 35242
mp 207 35235 35243
intro 35244
dne 35245
mp 15885 3122 35246
intro 35247
gen 35248
mp 122 3122 35249
intro 35250
dne 35251
intro 35252
intro 35253
gen 35254
gen 35255
mp 226 35169 35256
intro 35257
imp 201 89
= 8 183
imp 35260 89
all 35261
imp 35262 89
imp 35259 35263
all 35264
imp 221 35265
all 35266
imp 112 89
imp 35268 1715
all 35269
ind 221
mp 112 3122 16965
intro 35272
dne 35273
intro 35274
gen 35275
mp 35270 35271 35276
spec 190 1 3122
spec 189 17 35278
spec 34834 1 3122
imp 665 16722
spec 190 17 3122
spec 35281 1 35282
mp 136 35283 3122
subst 6046 208 5 18248 35284
mp 15885 3122 35285
intro 35286
mp 302 35280 35287
mp 294 35279 35288
subst 34448 208 5 18248 35289
mp 15797 3122 35290
intro 35291
gen 35292
mp 211 35170 35293
intro 35294
dne 35295
mp 35263 3122 35296
intro 35297
spec 112 6 3122
subst 34382 0 1 9048 35299
mp 35263 3122 35300
intro 35301
mp 207 35298 35302
intro 35303
dne 35304
intro 35305
gen 35306
intro 35307
gen 35308
mp 35267 35277 35309
mp 222 35258 35310
intro 35311
imp 35123 89
= 6 208
imp 35314 89
all 35315
imp 35316 89
imp 35313 35317
imp 213 35318
all 35319
= 0 208
imp 35321 89
all 35322
imp 35323 89
imp 3904 35324
ind 213
mp 3900 3122 3961
intro 35327
dne 35328
intro 35329
mp 35325 35326 35330
spec 35315 1 3122
mp 3266 35332 3269
intro 35333
intro 35334
intro 35335
gen 35336
mp 35320 35331 35337
mp 214 35312 35338
intro 35339
mp 201 35155 3122
spec 125 1 3122
spec 124 5 35342
subst 1942 5 1 3122 6292
mp 2675 35343 35344
mp 219 35341 35345
mp 8947 8948 35346
intro 35347
intro 35348
gen 35349
gen 35350
mp 205 35340 35351
intro 35352
nz 1
law 35354
= 35121 19208
+ 1 6
= 35357 8906
= 6 0
imp 35358 35359
+ 1 183
= 35361 13
= 183 5
imp 35362 35363
all 35364
spec 46 208 3122
spec 35365 0 35366
spec 35360 5 35367
= 35136 1
subst 32544 5 19208 19214 3122
+ 17 4854
= 35371 1
+ 17 246
= 35373 32553
spec 30380 51 30381
spec 35374 1 35375
subst 35372 31528 32541 32551 35376
= 35136 25
subst 35378 208 246 32603 35141
subst 35369 31527 32541 35377 35379
subst 35369 32541 7 32582 35380
subst 35369 7 19208 35370 35381
mp 35356 35368 35382
mp 35123 35355 35383
mp 89 3122 35384
intro 35385
gen 35386
mp 194 3122 35387
intro 35388
dne 35389
intro 35390
gen 35391
mp 197 35353 35392
intro 35393
spec 16757 1 3122
+ 313 5
= 35396 208
subst 1942 5 25 18826 6292
= 35396 1
+ 51 42
s 25
s 150
= 1 35402
= 35402 1
+ 42 51
+ 1833 51
= 35406 1
+ 1 4730
spec 31529 17 31531
+ 1 32562
+ 5 31062
= 35411 8
refl 35410
law 35413
subst 35412 32562 4730 32956 35414
= 18942 30378
spec 22 17 30091
spec 35416 51 35417
subst 35407 35410 35408 35415 35418
subst 35407 35408 35400 35409 35419
s 42
= 1 35406
+ 42 0
s 35423
+ 1833 0
s 35425
= 35426 208
add0 42
law 35428
refl 35424
law 35430
subst 35427 35423 42 35429 35431
addS 42 0
law 35433
subst 35407 35424 35421 35432 35434
refl 35405
law 35436
subst 35422 35405 35421 35435 35437
= 35402 208
refl 35401
law 35440
subst 35439 25 42 17771 35441
subst 35404 35421 35405 35438 35442
subst 35404 35405 35400 35420 35443
subst 35403 35401 35400 35444 35441
+ 30872 5
= 35446 1
+ 51 150
= 35448 246
refl 32553
law 35450
subst 35449 25 42 17771 35451
= 35210 35192
spec 32031 17 32032
spec 35453 1 35454
subst 35447 32553 35400 35452 35455
= 35396 13
refl 184
law 35458
subst 35457 183 4730 32969 35459
subst 35399 32552 35400 35456 35460
subst 35399 35400 35401 35445 35461
subst 35397 25 5 35398 35462
mp 185 35395 35463
intro 35464
mp 16759 3122 35465
intro 35466
gen 35467
mp 122 3122 35468
intro 35469
dne 35470
intro 35471
gen 35472
gen 35473
mp 191 35394 35474
intro 35475
spec 145 1 3122
+ 128 5
= 35478 18
= 14687 128
= 14686 127
imp 35480 35481
= 19072 8
= 13231 5
imp 35483 35484
all 35485
spec 40 128 3122
spec 35486 17 35487
spec 35482 5 35488
+ 14686 17
= 35490 1
+ 1 1833
+ 148 5
= 1 35493
= 35493 1
+ 1748 5
= 35496 1
+ 5 9446
spec 32 127 30396
+ 17 14686
= 35500 25
refl 30378
law 35502
subst 35501 128 9446 18548 35503
+ 17 143
= 18951 35505
spec 30055 127 30056
spec 35506 1 35507
subst 35497 30378 35498 35504 35508
subst 35497 35498 35492 35499 35509
= 35493 13
refl 174
law 35512
subst 35511 150 1833 18052 35513
subst 35495 18942 35492 35510 35514
subst 35494 174 35492 35515 35513
+ 9446 5
+ 18527 17
= 35518 1
+ 1 150
+ 5 148
= 35521 8
refl 35520
law 35523
subst 35522 150 1833 18052 35524
+ 18527 1
= 35526 14665
spec 22 127 30091
spec 35527 5 35528
subst 35519 35520 35492 35525 35529
= 35490 42
refl 35478
law 35532
subst 35531 128 9446 18548 35533
subst 35491 35517 35492 35530 35534
subst 35491 35492 174 35516 35535
subst 35491 174 18 3122 35536
mp 35479 35489 35537
mp 129 35477 35538
intro 35539
mp 147 3122 35540
intro 35541
gen 35542
mp 177 3122 35543
intro 35544
dne 35545
intro 35546
gen 35547
gen 35548
gen 35549
mp 182 35476 35550
intro 35551
+ 15496 1
= 35553 161
imp 35554 89
all 35555
imp 35556 89
* 542 142
+ 35558 1
= 35559 15496
imp 35560 89
all 35561
imp 35562 89
+ 8845 1688
+ 15496 35564
= 35565 161
spec 35561 35564 3122
+ 2215 64
+ 35558 35568
= 35569 2853
= 1 13260
refl 505
law 35572
subst 35571 505 142 3122 35573
subst 840 142 505 35574 5083
* 13260 5
+ 2215 35576
+ 35558 35577
* 13260 1
= 35578 35579
= 1 14686
refl 128
law 35582
subst 35581 128 17 3122 35583
subst 1923 17 128 35584 6791
= 35578 1
+ 8845 1863
+ 5268 35587
+ 64 35588
* 505 128
* 13260 14686
= 1 35591
= 35591 1
* 18718 9446
+ 17 542
* 35595 18527
= 35596 1
+ 64 8845
+ 5268 1863
+ 35598 35599
+ 14991 2215
+ 2865 1210
+ 35601 35602
= 35603 1
+ 8845 35599
+ 64 35605
+ 2215 35602
+ 14991 35607
= 35608 30757
+ 2215 14660
+ 2865 32016
= 35610 35611
spec 33012 5268 33013
spec 35612 1863 35613
refl 35606
law 35615
subst 35609 35605 35588 35614 35616
+ 35601 1
= 35618 35042
spec 30863 8845 30864
spec 35619 35599 35620
subst 35604 35606 35589 35617 35621
* 5 9446
* 394 9446
+ 35623 35624
* 17 18527
* 542 18527
+ 35626 35627
= 35628 1
+ 35598 35624
+ 35601 35627
= 35631 35618
= 35627 1
+ 1752 15496
+ 1864 35558
= 35635 1
+ 5268 15496
+ 2865 35558
= 35638 14660
spec 14697 127 14698
refl 35637
law 35641
subst 35639 15496 1863 35640 35642
+ 1 35558
= 35635 35644
refl 35634
law 35646
subst 35645 1752 5268 14699 35647
subst 35636 35637 35599 35643 35648
* 542 8
+ 1864 1867
= 35650 35651
spec 19886 1 19887
spec 35652 127 35653
subst 35633 35634 35599 35649 35654
refl 35630
law 35656
subst 35632 35624 35599 35655 35657
+ 1 35627
= 35628 35659
= 35626 1
+ 59 8845
+ 69 2215
= 35663 32844
refl 35662
law 35665
subst 35664 59 64 15027 35666
spec 30154 1 30155
spec 72 127 35668
subst 35661 35662 35598 35667 35669
refl 35625
law 35671
subst 35660 35623 35598 35670 35672
subst 35629 35630 35600 35658 35673
* 35595 1
+ 70 1867
= 35675 35676
* 150 1
+ 268 59
= 35678 35679
all 35680
spec 80 5 3122
spec 35681 394 35682
spec 35677 9446 35683
subst 35597 35625 35600 35674 35684
subst 35597 35600 35589 35622 35685
* 18718 128
* 35595 14686
= 35688 35675
refl 35687
law 35690
subst 35689 128 9446 18548 35691
* 1 14686
= 35591 35693
spec 17837 5 17838
refl 35590
law 35696
subst 35694 505 18718 35695 35697
subst 35593 35687 35594 35692 35698
subst 35593 35594 35589 35686 35699
subst 35592 35590 35589 35700 35697
+ 5268 8845
+ 64 35702
+ 1863 35703
+ 2865 2215
+ 14991 35705
+ 1210 35706
= 35707 1
+ 1863 35702
+ 64 35709
+ 1210 35705
+ 14991 35711
= 35712 30757
= 35711 1
+ 1863 8845
+ 5268 35715
+ 1210 2215
+ 2865 35717
= 35718 14660
+ 1 1210
= 18686 35720
spec 15 1863 3122
spec 35721 8845 35722
refl 35716
law 35724
subst 35719 35715 35587 35723 35725
+ 1210 14660
+ 2865 18686
= 35727 35728
+ 8010 8
+ 8010 1
+ 5 35731
= 35730 35732
all 35733
spec 34 1863 3122
spec 35734 5268 35735
spec 35729 8845 35736
subst 35714 35716 35588 35726 35737
refl 35710
law 35739
subst 35713 35709 35588 35738 35740
+ 1210 30757
+ 14991 18686
= 35742 35743
spec 35734 64 35735
spec 35744 35702 35745
subst 35708 35710 35589 35741 35746
* 505 1
+ 8845 35748
+ 1863 35749
+ 1210 35577
= 35751 18686
= 35577 1
+ 64 5268
+ 8845 35754
+ 14991 2865
+ 2215 35756
= 35757 1
+ 8845 5268
+ 64 35759
+ 2215 2865
+ 14991 35761
= 35762 30757
spec 32845 5268 32846
refl 35760
law 35765
subst 35763 35759 35702 35764 35766
spec 35043 5268 35044
subst 35758 35760 35703 35767 35768
= 35577 32016
= 35576 1
* 18718 1
* 35595 5
= 35773 1
+ 59 1752
+ 69 1864
= 35776 1
+ 64 1752
+ 14991 1864
= 35779 30757
refl 35778
law 35781
subst 35780 1752 5268 14699 35782
= 35776 14703
refl 35775
law 35785
subst 35784 59 64 15027 35786
subst 35777 35778 35754 35783 35787
spec 35677 1 35683
subst 35774 35775 35754 35788 35789
= 35576 64
refl 35748
law 35792
subst 35791 505 18718 35695 35793
subst 35771 35772 35754 35790 35794
refl 35749
law 35796
subst 35770 35748 35754 35795 35797
subst 35753 35755 35703 35769 35798
refl 35750
law 35800
subst 35752 35749 35703 35799 35801
+ 1 35577
= 35578 35803
+ 15496 35749
refl 35805
law 35806
subst 35804 15496 1863 35640 35807
subst 35586 35750 35704 35802 35808
subst 35586 35704 35589 35747 35809
subst 35586 35589 35590 35701 35810
subst 35580 128 17 35585 35811
subst 35570 505 142 35575 35812
mp 35566 35567 35813
intro 35814
mp 35563 3122 35815
intro 35816
gen 35817
mp 131 3122 35818
intro 35819
dne 35820
mp 35557 3122 35821
intro 35822
gen 35823
mp 146 3122 35824
intro 35825
dne 35826
intro 35827
intro 35828
gen 35829
gen 35830
gen 35831
gen 35832
mp 173 35552 35833
intro 35834
+ 2337 1
= 35836 148
imp 35837 89
all 35838
imp 35839 89
+ 14448 1
= 35841 2337
imp 35842 89
all 35843
imp 35844 89
+ 2337 8
= 35846 148
spec 35843 8 3122
+ 14448 18
= 35849 9446
= 35849 19084
= 35849 1
+ 5 14793
+ 1 35853
+ 505 128
+ 13260 14686
= 1 35856
= 35856 1
+ 18718 9446
+ 35595 18527
= 35860 1
+ 1 14793
+ 5 35862
spec 32 14793 30396
+ 394 9446
+ 5 35865
+ 542 18527
+ 17 35867
= 35868 25
= 35867 1
+ 1 2337
+ 5 14448
= 35872 8
spec 17837 127 17838
refl 35871
law 35875
subst 35873 2337 14793 35874 35876
+ 549 8
+ 5 7605
= 35878 35879
all 35880
spec 34 394 3122
spec 35881 1 35882
spec 17727 127 35883
subst 35870 35871 35862 35877 35884
refl 35866
law 35886
subst 35869 35865 35862 35885 35887
+ 35595 1
+ 17 16743
= 35889 35890
spec 30055 394 30056
spec 35891 9446 35892
subst 35861 35866 35863 35888 35893
subst 35861 35863 35854 35864 35894
+ 18718 128
+ 35595 14686
= 35897 35889
refl 35896
law 35899
subst 35898 128 9446 18548 35900
+ 1 14686
= 35856 35902
refl 35855
law 35904
subst 35903 505 18718 35695 35905
subst 35858 35896 35859 35901 35906
subst 35858 35859 35854 35895 35907
subst 35857 35855 35854 35908 35905
+ 14793 13
+ 19339 18923
= 35911 1
+ 1 18718
+ 127 35913
+ 5 35595
+ 142 35915
= 35916 1
+ 127 18718
+ 1 35918
+ 142 35595
+ 5 35920
= 35921 8
+ 142 25
= 35923 35505
spec 30530 5 30531
spec 35924 394 35925
refl 35919
law 35927
subst 35922 35918 35853 35926 35928
spec 14666 18718 30538
subst 35917 35919 35854 35929 35930
+ 394 13
+ 127 35932
+ 542 18923
+ 142 35934
= 35935 143
= 35934 1
+ 1 505
+ 5 13260
= 35939 8
refl 35938
law 35941
subst 35940 505 18718 35695 35942
spec 17727 5 35883
subst 35937 35938 35913 35943 35944
refl 35933
law 35946
subst 35936 35932 35913 35945 35947
+ 19339 1
+ 142 16743
= 35949 35950
= 19637 30527
all 35952
spec 23 127 3122
spec 35953 394 35954
spec 35951 13 35955
subst 35912 35933 35914 35948 35956
subst 35912 35914 35854 35931 35957
+ 14793 8
+ 19339 18
= 35960 35949
refl 35959
law 35962
subst 35961 8 13 19597 35963
+ 1 18
= 35849 35965
refl 35846
law 35967
subst 35966 2337 14793 35874 35968
subst 35852 35959 35910 35964 35969
subst 35852 35910 35854 35958 35970
subst 35852 35854 35855 35909 35971
subst 35851 128 17 35585 35972
subst 35850 505 142 35575 35973
mp 35847 35848 35974
intro 35975
mp 35845 3122 35976
intro 35977
gen 35978
mp 131 3122 35979
intro 35980
dne 35981
mp 35840 3122 35982
intro 35983
gen 35984
mp 146 3122 35985
intro 35986
dne 35987
intro 35988
intro 35989
gen 35990
gen 35991
gen 35992
gen 35993
mp 160 35835 35994
intro 35995
= 14664 17
spec 16740 8 3122
+ 394 18
= 35999 1
= 35999 13
= 1 13231
subst 36002 14686 127 3122 27963
subst 792 127 14686 36003 5404
+ 1 18527
+ 13231 5
= 1 36006
= 36006 1
+ 14393 5
= 36009 1
+ 5 14676
spec 32 142 30396
+ 17 505
= 36013 25
refl 14665
law 36015
subst 36014 143 14676 18730 36016
+ 17 14761
= 18963 36018
spec 30055 142 30056
spec 36019 1 36020
subst 36010 14665 36011 36017 36021
subst 36010 36011 36005 36012 36022
= 36006 13
spec 14762 5 14763
refl 14687
law 36026
subst 36024 14686 18527 36025 36027
subst 36008 35526 36005 36023 36028
subst 36007 14687 36005 36029 36027
+ 142 13
+ 394 18923
= 36032 1
+ 5 13231
= 36034 8
refl 35902
law 36036
subst 36035 14686 18527 36025 36037
spec 17728 1 17729
spec 30529 5 36039
subst 36033 35902 36005 36038 36040
= 35999 14761
refl 14664
law 36043
subst 36042 8 13 19597 36044
subst 36000 36031 36005 36041 36045
subst 36000 36005 14687 36030 36046
subst 36001 14686 127 36004 36047
subst 36000 128 17 35585 36048
mp 35997 35998 36049
intro 36050
mp 16742 3122 36051
intro 36052
gen 36053
mp 131 3122 36054
intro 36055
dne 36056
mp 19004 3122 36057
intro 36058
gen 36059
mp 131 3122 36060
intro 36061
dne 36062
intro 36063
intro 36064
gen 36065
gen 36066
gen 36067
mp 141 35996 36068
intro 36069
= 19208 1
spec 121 0 3122
= 19118 1
subst 36073 5 1 3122 19211
mp 36071 36072 36074
intro 36075
intro 36076
gen 36077
gen 36078
mp 126 36070 36079
intro 36080
= 8924 208
spec 115 51 3122
subst 864 208 246 32603 3269
subst 32591 246 208 36084 32589
mp 36082 36083 36085
intro 36086
gen 36087
mp 118 36081 36088
intro 36089
spec 110 1 3122
mp 3 36091 6299
intro 36092
gen 36093
mp 113 36090 36094
intro 36095
= 8906 1
spec 105 0 3122
mp 36097 36098 20166
intro 36099
gen 36100
mp 108 36096 36101
intro 36102
= 4909 0
spec 100 0 3122
mul0 1
law 36106
mp 36104 36105 36107
intro 36108
gen 36109
mp 103 36103 36110
intro 36111
spec 95 1 3122
mp 56 36113 30653
intro 36114
gen 36115
mp 98 36112 36116
intro 36117
spec 90 51 3122
mp 53 36119 30199
intro 36120
gen 36121
mp 93 36118 36122
intro 36123
* 69 208
* 17 236
= 36125 36126
imp 84 36127
all 36128
* 59 0
* 5 4909
= 36130 36131
ind 84
* 69 0
= 36134 1
= 14344 70
= 1 14352
refl 4909
law 36138
subst 36137 4909 0 36107 36139
refl 14352
law 36141
subst 36136 0 4909 36140 36142
= 1 14344
mul0 5
law 36145
subst 36144 14352 0 36146 36142
subst 5076 14352 36131 36143 36147
mul0 59
law 36149
subst 36135 0 36131 36148 36150
mp 36132 36133 36151
* 378 6
= 36153 1
+ 82 69
* 378 5
+ 36156 378
= 36157 1
+ 83 69
+ 33253 378
= 36160 1
+ 59 5
* 17 36162
+ 69 17
* 127 36164
= 36165 268
= 1 34919
mulS 5 1
law 36168
refl 236
law 36170
subst 36167 236 36162 36169 36171
refl 36163
law 36173
subst 36166 36162 236 36172 36174
= 1 36165
* 127 1908
+ 33253 268
= 36177 36178
spec 18543 59 18544
spec 36179 5 36180
subst 36176 36163 36159 36181 36174
subst 36161 36163 36126 36175 36182
= 36157 32357
refl 36155
law 36185
subst 36184 82 83 3122 36186
subst 36158 36159 36126 36183 36187
mulS 69 1
law 36189
subst 36154 36155 36126 36188 36190
intro 36191
gen 36192
mp 36129 36152 36193
gen 36194
gen 36195
mp 87 36124 36196
intro 36197
* 1806 5
= 36199 1
* 1 18
* 5 1806
= 36202 1
+ 7890 64
+ 8845 14991
= 36205 1
+ 70 64
+ 163 14991
= 36208 16216
spec 66 1 3122
spec 65 5 36210
refl 36207
law 36212
subst 36209 64 59 36211 36213
= 36205 34997
spec 65 17 36210
refl 36204
law 36217
subst 36215 7890 70 36216 36218
subst 36206 36207 77 36214 36219
* 5 128
+ 8845 59
= 36221 36222
spec 73 17 30191
spec 36223 5 36224
subst 36203 36204 77 36220 36225
* 1806 1
* 1 1806
= 36227 36228
spec 66 18 3122
spec 36229 1 36230
subst 36200 36201 77 36226 36231
gen 36232
gen 36233
gen 36234
mp 81 36198 36235
intro 36236
* 17 35121
+ 69 235
= 36238 36239
imp 72 36240
all 36241
* 5 8906
+ 59 14352
= 36243 36244
ind 72
* 17 19208
= 36247 1
= 69 1
+ 59 0
+ 69 0
= 36251 1908
refl 36250
law 36253
subst 36252 0 14352 36147 36254
= 1 36251
add0 59
law 36257
subst 36256 36250 59 36258 36254
subst 36249 36250 36244 36255 36259
= 36247 70
refl 36243
law 36262
subst 36261 8906 1 20166 36263
subst 36248 59 36244 36260 36264
mp 36245 36246 36265
* 127 35136
= 36267 1
* 17 9
* 127 35134
= 36270 1
+ 68 17
* 127 18
+ 36273 127
= 36274 1
+ 71 17
+ 378 163
+ 36277 127
= 36278 1
+ 70 17
+ 69 36280
+ 163 127
+ 378 36282
= 36283 2043
mulS 17 1
law 36285
subst 34840 235 36280 36286 34842
refl 36281
law 36288
subst 36284 36280 235 36287 36289
+ 36277 1
+ 378 16216
= 36291 36292
+ 16516 1
+ 2074 8
= 36294 36295
all 36296
spec 23 69 3122
spec 36297 70 36298
spec 36293 17 36299
subst 36279 36281 36239 36290 36300
= 36274 9446
refl 36272
law 36303
subst 36302 68 71 3122 36304
subst 36275 36276 36239 36301 36305
mulS 17 8
law 36307
subst 36271 36272 36239 36306 36308
= 36267 268
refl 36238
law 36311
subst 36310 35121 9 35139 36312
subst 36268 36269 36239 36309 36313
intro 36314
gen 36315
mp 36242 36266 36316
gen 36317
gen 36318
mp 75 36237 36319
intro 36320
= 236 34106
imp 65 36322
all 36323
= 4909 48
ind 65
= 14352 1
subst 9068 48 0 9066 9070
subst 36327 0 48 36328 36107
mp 36325 36326 36329
= 34919 1
= 36164 1
+ 64 5
* 6 17
= 1 36334
spec 62 1 3122
spec 61 5 36336
refl 34106
law 36338
subst 36335 34106 36333 36337 36339
= 36164 42
refl 36162
law 36342
subst 36341 59 64 3122 36343
subst 36332 36333 34106 36340 36344
subst 36331 36162 34106 36345 36169
intro 36346
gen 36347
mp 36324 36330 36348
gen 36349
mp 67 36321 36350
intro 36351
* 6 208
+ 236 208
= 36353 36354
imp 61 36355
all 36356
+ 4909 0
= 34217 36358
ind 61
= 34221 1
+ 14352 0
= 1 36362
add0 4909
law 36364
refl 36358
law 36366
subst 36363 36358 4909 36365 36367
subst 5076 4909 36358 36368 36140
subst 36361 0 36358 36369 34225
mp 36359 36360 36370
* 183 6
= 36372 1
+ 16772 183
= 36374 1
+ 60 6
+ 69 5
+ 36377 183
= 36378 1
+ 60 5
s 36380
+ 36377 17
s 36382
= 36383 1
+ 36162 1
s 36385
+ 36164 5
s 36387
= 36388 1
+ 36162 208
+ 36164 6
= 36391 35357
refl 36390
law 36393
subst 36392 36162 236 36172 36394
= 1 36391
addS 36162 1
law 36397
subst 36396 36390 36386 36398 36394
subst 36389 36390 36354 36395 36399
= 36383 208
+ 36377 1
+ 1908 5
= 36402 36403
+ 475 1
+ 2043 5
= 36405 36406
all 36407
spec 29 59 3122
spec 36408 1 36409
spec 36404 5 36410
refl 36381
law 36412
subst 36401 36380 36385 36411 36413
subst 36384 36386 36354 36400 36414
addS 60 5
law 36416
subst 36379 36381 36354 36415 36417
= 36374 35361
subst 36419 58 60 3122 34336
subst 36375 36376 36354 36418 36420
mulS 6 1
law 36422
subst 36373 34334 36354 36421 36423
intro 36424
gen 36425
mp 36357 36371 36426
gen 36427
mp 63 36352 36428
intro 36429
* 51 208
= 36431 208
imp 56 36432
all 36433
= 24762 0
ind 56
mp 36435 36436 24841
* 51 6
= 36438 1
+ 55 51
+ 882 51
= 36441 1
+ 55 0
s 36443
+ 882 0
s 36445
= 36446 1
s 55
= 883 208
refl 36448
law 36450
subst 36449 55 1 3122 36451
= 36446 208
add0 55
law 36454
refl 36444
law 36456
subst 36453 36443 55 36455 36457
subst 36447 36448 208 36452 36458
addS 55 0
law 36460
subst 36442 36444 208 36459 36461
mulS 51 1
law 36463
subst 36439 36440 208 36462 36464
intro 36465
gen 36466
mp 36434 36437 36467
mp 57 36430 36468
intro 36469
= 30141 1
+ 4909 1
+ 14352 5
= 36473 1
= 36473 13
refl 36472
law 36476
subst 36475 4909 0 36107 36477
subst 36474 2 1 6299 36478
mulS 1 0
law 36480
subst 36471 36472 1 36479 36481
gen 36482
mp 54 36470 36483
intro 36484
* 0 208
= 36486 0
imp 49 36487
all 36488
* 0 0
= 36490 0
ind 49
mul0 0
law 36493
mp 36491 36492 36494
* 0 6
= 36496 1
+ 48 0
+ 9067 0
= 36499 1
add0 48
law 36501
subst 36500 48 0 3122 36502
mulS 0 1
law 36504
subst 36497 36498 0 36503 36505
intro 36506
gen 36507
mp 36489 36495 36508
mp 50 36485 36509
intro 36510
= 128 25
imp 36512 26184
= 143 8
imp 36514 16531
all 36515
spec 40 17 3122
spec 36516 5 36517
spec 36513 1 36518
= 1833 1
spec 14 5 32588
subst 36520 13 8 36521 3122
subst 19107 42 8 36522 17771
mp 36 36519 36523
intro 36524
gen 36525
gen 36526
gen 36527
mp 47 36511 36528
intro 36529
+ 17 208
= 36531 35121
imp 36532 37
imp 38 36533
all 36534
= 19208 8906
imp 36536 119
ind 38
subst 36073 8906 1 20166 3122
subst 2090 19208 1 36539 19214
intro 36540
mp 36537 36538 36541
= 35401 9
inj 25 8
law 36544
+ 127 6
= 36546 1
subst 36547 35121 9 35139 3122
= 1 36546
addS 17 1
law 36550
refl 36531
law 36552
subst 36549 36531 35401 36551 36553
subst 35404 36531 9 36548 36554
mp 36543 36545 36555
mp 36 3122 36556
intro 36557
intro 36558
gen 36559
mp 36535 36542 36560
gen 36561
gen 36562
mp 41 36530 36563
intro 36564
+ 127 18
= 36566 1
+ 1806 5
= 36568 1
+ 18923 1
= 1823 30784
spec 30055 17 30056
spec 36571 1 36572
= 36568 13
refl 19
law 36575
subst 36574 18 18923 18928 36576
subst 36569 36570 31 36573 36577
= 1 36568
+ 1806 1
= 36580 30783
spec 14689 5 14690
spec 36581 1 36582
subst 36579 19 20 36583 36576
subst 36567 19 31 36578 36584
gen 36585
gen 36586
gen 36587
mp 35 36565 36588
intro 36589
+ 17 13
+ 150 17
= 1 36592
spec 14689 1 14690
spec 30054 5 36594
refl 26
law 36596
subst 36593 26 36591 36595 36597
= 36566 128
refl 20
law 36600
subst 36599 8 13 19597 36601
subst 36567 36591 26 36598 36602
subst 36569 20 26 36603 36583
gen 36604
gen 36605
gen 36606
mp 30 36590 36607
intro 36608
+ 18 208
+ 17 35121
= 36610 36611
imp 21 36612
all 36613
+ 8 0
+ 5 8906
= 36615 36616
ind 21
+ 18 0
= 36619 1
= 18 25
= 1 19208
refl 8906
law 36623
subst 36622 8906 1 20166 36624
subst 36621 1 8906 36625 19216
add0 8
law 36627
subst 36620 8 36616 36626 36628
mp 36617 36618 36629
+ 1806 6
= 36631 1
s 19
s 36568
= 36634 1
s 20
s 36566
= 36637 1
+ 17 9
+ 127 35134
= 36640 128
refl 36639
law 36642
subst 36641 9 35121 35142 36643
= 1 36640
addS 17 8
law 36646
subst 36645 36639 36636 36647 36643
subst 36638 36639 36611 36644 36648
= 36634 208
refl 36633
law 36651
subst 36650 19 20 3122 36652
subst 36635 36636 36611 36649 36653
addS 18 1
law 36655
subst 36632 36633 36611 36654 36656
intro 36657
gen 36658
mp 36614 36630 36659
gen 36660
gen 36661
mp 24 36609 36662
intro 36663
= 35121 32536
imp 14 36665
all 36666
= 8906 2
ind 14
= 1 19627
refl 2
law 36671
subst 36670 2 1 6299 36672
subst 36071 1 2 36673 20166
mp 36668 36669 36674
s 13
= 1 32539
spec 11 1 3122
spec 10 5 36678
subst 36677 32536 36676 36679 32605
= 35134 208
refl 9
law 36682
subst 36681 8 13 3122 36683
subst 35135 36676 32536 36680 36684
subst 35369 9 32536 36685 35139
intro 36686
gen 36687
mp 36667 36675 36688
gen 36689
mp 16 36664 36690
intro 36691
+ 6 208
s 35121
= 36693 36694
imp 10 36695
all 36696
+ 208 0
= 36698 32592
ind 10
+ 6 0
= 36701 1
subst 35314 1 8906 36625 3269
add0 208
law 36704
subst 36702 208 32592 36703 36705
mp 36699 36700 36706
+ 183 6
= 36708 1
s 7
s 32542
= 36711 1
s 9
s 35134
= 36714 208
refl 36713
law 36716
subst 36715 9 35121 35142 36717
= 36711 208
refl 36710
law 36720
subst 36719 7 9 3122 36721
subst 36712 36713 36694 36718 36722
addS 6 1
law 36724
subst 36709 36710 36694 36723 36725
intro 36726
gen 36727
mp 36697 36707 36728
gen 36729
mp 12 36692 36730
intro 36731
+ 0 208
= 36733 208
imp 3 36734
all 36735
= 24831 0
ind 3
mp 36737 36738 24833
+ 0 6
= 36740 1
s 2
s 19627
= 36743 208
refl 36742
law 36745
subst 36744 2 1 3122 36746
addS 0 1
law 36748
subst 36741 36742 208 36747 36749
intro 36750
gen 36751
mp 36736 36739 36752
mp 4 36732 36753"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ n0)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = (Nat.succ n0)) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = (Nat.succ n0))))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ n0)) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + ((Nat.succ n0) * n4)) = ((Nat.succ 0) + ((Nat.succ n0) * n5))) → False)) → False) → False)) → False) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ n0))) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = (Nat.succ n0))) → (((n2 = (Nat.succ 0)) → False) → (n2 = (Nat.succ n0)))))) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ n0))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n3 + ((Nat.succ n0) * n4)) = ((Nat.succ 0) + ((Nat.succ n0) * n5))))) → False))))))))))) :=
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
