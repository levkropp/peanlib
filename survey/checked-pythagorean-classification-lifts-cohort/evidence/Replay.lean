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
* 0 0
+ 1 1
= 2 1
v n2
* 4 4
v n1
* 6 6
+ 5 7
v n0
* 9 9
= 8 10
+ 7 5
= 12 10
imp 11 13
all 14
all 15
all 16
v n3
* 18 18
+ 19 5
= 20 7
* 9 18
* 22 22
* 9 4
* 24 24
+ 23 25
* 9 6
* 27 27
= 26 28
imp 21 29
all 30
all 31
all 32
all 33
= 9 0
bot
imp 35 36
imp 29 21
imp 37 38
all 39
all 40
all 41
all 42
= 10 0
imp 44 35
all 45
+ 7 10
= 47 1
= 6 0
imp 49 37
imp 50 36
imp 48 51
all 52
all 53
* 6 9
v n4
= 55 56
imp 57 36
all 58
imp 59 36
= 55 18
imp 61 36
all 62
imp 63 36
s 0
= 9 65
imp 64 66
imp 60 67
all 68
imp 69 37
imp 11 70
all 71
all 72
all 73
s 6
+ 75 9
s 65
= 76 77
imp 78 36
all 79
imp 80 36
imp 37 66
imp 81 82
all 83
= 77 0
= 0 9
imp 85 86
+ 65 9
= 88 77
imp 89 36
all 90
imp 91 36
* 77 9
+ 93 0
= 94 6
imp 95 36
all 96
imp 97 36
imp 98 36
imp 92 99
imp 100 36
imp 92 101
imp 102 36
imp 87 103
imp 104 36
s 77
s 106
* 107 6
+ 5 108
* 107 9
+ 0 110
= 109 111
imp 112 36
all 113
imp 114 36
imp 115 36
all 116
imp 117 36
imp 105 118
all 119
= 65 9
imp 85 121
+ 77 9
= 123 77
imp 124 36
all 125
imp 126 36
+ 93 65
= 128 6
imp 129 36
all 130
imp 131 36
imp 132 36
imp 127 133
imp 134 36
imp 92 135
imp 136 36
imp 122 137
imp 138 36
+ 65 110
= 109 140
imp 141 36
all 142
imp 143 36
imp 144 36
all 145
imp 146 36
imp 139 147
all 148
+ 77 110
= 109 150
imp 151 36
all 152
imp 153 36
imp 154 36
all 155
imp 156 36
imp 157 36
all 158
* 56 56
+ 160 19
= 161 5
v n6
= 55 163
imp 164 36
all 165
imp 166 36
v n5
= 55 168
imp 169 36
all 170
imp 171 36
imp 172 66
imp 167 173
all 174
= 6 56
imp 85 176
s 4
+ 178 9
= 179 77
imp 180 36
all 181
imp 182 36
+ 93 4
= 184 168
imp 185 36
all 186
imp 187 36
imp 188 36
imp 183 189
imp 190 36
imp 92 191
imp 192 36
imp 177 193
imp 194 36
= 9 18
imp 85 196
+ 93 6
= 198 56
imp 199 36
all 200
imp 201 36
imp 202 36
imp 81 203
imp 204 36
imp 92 205
imp 206 36
imp 197 207
imp 208 36
imp 66 36
imp 49 210
imp 211 36
imp 212 36
= 6 65
imp 214 37
imp 215 36
imp 213 216
imp 209 217
imp 195 218
imp 175 219
imp 162 220
all 221
all 222
all 223
all 224
all 225
* 4 9
= 227 6
imp 228 36
all 229
imp 230 36
* 5 9
= 232 7
imp 233 36
all 234
imp 235 36
imp 231 236
all 237
all 238
imp 236 231
all 240
all 241
= 55 4
imp 243 36
all 244
imp 245 36
imp 60 246
imp 172 247
all 248
imp 249 36
imp 64 250
imp 251 36
imp 252 36
imp 60 253
imp 254 36
imp 255 246
imp 21 256
all 257
all 258
all 259
all 260
imp 246 66
imp 64 262
all 263
imp 69 264
imp 11 265
all 266
all 267
all 268
* 168 18
* 56 4
+ 270 271
* 272 6
* 56 18
* 168 4
+ 274 275
* 276 9
+ 273 277
* 18 6
+ 279 227
* 56 280
* 4 6
* 18 9
+ 282 283
* 168 284
+ 281 285
+ 278 286
* 276 6
* 272 9
+ 288 289
* 168 280
* 56 284
+ 291 292
+ 290 293
= 287 294
all 295
all 296
all 297
all 298
all 299
all 300
* 65 6
* 0 9
+ 302 303
+ 304 9
* 0 6
* 65 9
+ 306 307
+ 308 6
= 305 309
all 310
all 311
= 55 0
imp 313 36
all 314
imp 315 36
= 55 6
imp 317 36
all 318
imp 319 36
imp 246 246
imp 316 321
all 322
imp 323 36
imp 320 324
imp 325 36
imp 326 36
imp 316 327
imp 328 36
all 329
imp 330 36
imp 312 331
imp 332 36
imp 333 36
imp 301 334
imp 335 36
imp 336 36
imp 269 337
imp 338 36
imp 339 36
imp 261 340
imp 341 36
imp 342 36
imp 242 343
imp 344 36
imp 345 36
imp 239 346
imp 347 36
imp 348 36
imp 226 349
imp 350 36
imp 351 36
imp 159 352
imp 353 36
imp 354 36
imp 149 355
imp 356 36
imp 357 36
imp 120 358
imp 359 36
imp 360 36
imp 84 361
imp 362 36
imp 363 36
imp 74 364
imp 365 36
imp 366 36
imp 54 367
imp 368 36
imp 369 36
imp 46 370
imp 371 36
imp 372 36
imp 43 373
imp 374 36
imp 375 36
imp 34 376
imp 377 36
imp 378 36
imp 17 379
imp 380 36
imp 381 36
imp 3 382
imp 383 36"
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
* 0 0
+ 246 246
= 247 246
* 17 17
* 5 5
+ 249 250
* 1 1
= 251 252
+ 250 249
= 254 252
imp 253 255
all 256
all 257
all 258
* 127 127
+ 260 249
= 261 250
* 1 127
* 263 263
* 1 17
* 265 265
+ 264 266
* 64 64
= 267 268
imp 262 269
all 270
all 271
all 272
all 273
+ 51 1
= 275 17
imp 276 89
all 277
imp 278 89
= 275 5
imp 280 89
all 281
imp 282 89
= 275 69
imp 284 89
all 285
imp 286 89
imp 283 287
imp 279 288
all 289
all 290
= 252 0
imp 292 89
imp 207 293
all 294
imp 269 262
imp 207 296
all 297
all 298
all 299
all 300
imp 292 206
all 302
+ 250 252
= 304 246
= 5 0
imp 306 207
imp 307 89
imp 305 308
all 309
all 310
= 275 6
imp 312 89
all 313
imp 314 89
all 315
= 1 51
imp 102 317
imp 102 318
all 319
imp 320 89
= 59 142
imp 322 89
all 323
imp 324 89
= 59 127
imp 326 89
all 327
imp 328 89
imp 329 317
imp 325 330
all 331
imp 332 207
imp 253 333
all 334
all 335
all 336
s 51
= 7 338
imp 339 89
all 340
imp 341 89
imp 207 317
imp 342 343
all 344
= 338 0
= 0 1
imp 346 347
= 275 338
imp 349 89
all 350
imp 351 89
* 338 1
+ 353 0
= 354 5
imp 355 89
all 356
imp 357 89
imp 358 89
imp 352 359
imp 360 89
imp 352 361
imp 362 89
imp 348 363
imp 364 89
s 338
s 366
* 367 5
+ 249 368
* 367 1
+ 0 370
= 369 371
imp 372 89
all 373
imp 374 89
imp 375 89
all 376
imp 377 89
imp 365 378
all 379
= 51 1
imp 346 381
+ 338 1
= 383 338
imp 384 89
all 385
imp 386 89
+ 353 51
= 388 5
imp 389 89
all 390
imp 391 89
imp 392 89
imp 387 393
imp 394 89
imp 352 395
imp 396 89
imp 382 397
imp 398 89
+ 51 370
= 369 400
imp 401 89
all 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 399 407
all 408
imp 283 212
all 410
s 127
= 7 412
imp 413 89
all 414
imp 415 89
* 412 1
+ 417 5
= 418 17
imp 419 89
all 420
imp 421 89
imp 422 89
imp 416 423
imp 424 89
imp 425 89
all 426
imp 427 89
all 428
all 429
= 7 127
imp 431 89
all 432
imp 433 89
+ 69 1
= 435 127
imp 436 89
imp 434 437
imp 438 89
imp 439 89
all 440
imp 441 89
imp 442 89
all 443
imp 444 89
imp 283 445
all 446
all 447
= 17 0
= 1 127
imp 449 450
= 275 127
imp 452 89
all 453
imp 454 89
* 127 1
+ 456 5
= 457 142
imp 458 89
all 459
imp 460 89
imp 461 89
imp 434 462
imp 463 89
imp 455 464
imp 465 89
imp 451 466
imp 467 89
imp 439 468
all 469
all 470
all 471
all 472
= 25 69
imp 474 89
all 475
imp 476 89
imp 283 477
all 478
all 479
= 70 5
imp 481 89
all 482
imp 483 89
imp 207 123
imp 484 485
all 486
all 487
imp 231 89
all 489
imp 490 89
imp 491 206
all 492
= 456 17
imp 494 89
all 495
imp 496 89
= 456 18
imp 498 89
all 499
imp 500 89
= 456 5
imp 502 89
all 503
imp 504 89
imp 501 505
imp 497 506
all 507
all 508
all 509
imp 501 497
imp 505 511
all 512
all 513
all 514
+ 17 163
+ 0 456
= 516 517
imp 518 89
all 519
imp 520 89
imp 521 89
all 522
imp 523 89
imp 524 484
all 525
all 526
+ 17 142
v n5
* 529 5
+ 528 530
+ 17 127
* 529 1
+ 532 533
= 531 534
imp 535 89
all 536
imp 537 89
imp 538 89
all 539
imp 540 89
+ 142 530
+ 127 533
= 542 543
imp 544 89
all 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 541 550
all 551
all 552
all 553
all 554
* 142 5
+ 127 556
* 142 1
+ 17 558
= 557 559
imp 560 89
all 561
imp 562 89
imp 563 89
all 564
imp 565 89
+ 17 556
+ 127 558
= 567 568
imp 569 89
all 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 566 575
all 576
all 577
all 578
imp 550 541
all 580
all 581
all 582
all 583
imp 484 524
all 585
all 586
+ 127 17
+ 588 558
= 557 589
imp 590 89
all 591
imp 592 89
imp 593 89
all 594
imp 595 89
imp 596 505
imp 505 596
imp 598 89
imp 597 599
imp 600 89
all 601
all 602
all 603
+ 532 1
= 605 5
imp 606 89
all 607
imp 608 89
imp 201 609
imp 566 610
all 611
all 612
all 613
= 7 17
imp 615 89
all 616
imp 617 89
imp 215 618
all 619
all 620
+ 5 127
= 184 622
imp 623 89
all 624
imp 625 89
imp 626 123
imp 566 627
all 628
all 629
all 630
= 184 127
imp 632 89
all 633
imp 634 89
imp 434 119
imp 635 636
imp 566 637
all 638
all 639
all 640
+ 127 530
+ 17 533
= 642 643
imp 644 89
all 645
imp 646 89
imp 647 89
all 648
imp 649 89
= 542 643
imp 651 89
all 652
imp 653 89
imp 654 89
all 655
imp 656 89
imp 650 657
imp 550 658
all 659
all 660
all 661
all 662
+ 338 370
= 369 664
imp 665 89
all 666
imp 667 89
imp 668 89
all 669
imp 670 89
imp 671 89
all 672
+ 148 530
+ 588 533
= 674 675
imp 676 89
all 677
imp 678 89
imp 679 89
all 680
imp 681 89
imp 550 682
all 683
all 684
all 685
all 686
v n6
* 688 5
+ 529 689
* 688 1
+ 142 691
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
all 697
imp 698 89
+ 127 689
+ 17 691
= 700 701
imp 702 89
all 703
imp 704 89
imp 705 89
all 706
imp 707 89
+ 529 127
+ 709 689
+ 148 691
= 710 711
imp 712 89
all 713
imp 714 89
imp 715 89
all 716
imp 717 89
imp 708 718
imp 699 719
all 720
all 721
all 722
all 723
all 724
* 142 142
+ 726 260
= 727 249
= 59 688
imp 729 89
all 730
imp 731 89
= 59 529
imp 733 89
all 734
imp 735 89
imp 736 317
imp 732 737
all 738
= 5 142
imp 346 740
= 184 338
imp 742 89
all 743
imp 744 89
+ 353 17
= 746 529
imp 747 89
all 748
imp 749 89
imp 750 89
imp 745 751
imp 752 89
imp 352 753
imp 754 89
imp 741 755
imp 756 89
imp 346 450
+ 353 5
= 759 142
imp 760 89
all 761
imp 762 89
imp 763 89
imp 342 764
imp 765 89
imp 352 766
imp 767 89
imp 758 768
imp 769 89
imp 317 89
imp 306 771
imp 772 89
imp 773 89
= 5 51
imp 775 207
imp 776 89
imp 774 777
imp 770 778
imp 757 779
imp 739 780
imp 728 781
all 782
all 783
all 784
all 785
all 786
* 249 1
= 788 250
imp 789 89
all 790
imp 791 89
imp 484 792
all 793
all 794
imp 188 123
all 796
all 797
= 383 5
imp 799 89
all 800
imp 801 89
= 59 17
imp 803 89
all 804
imp 805 89
= 1 5
imp 771 807
imp 806 808
all 809
imp 810 89
imp 802 811
imp 812 89
imp 813 89
imp 807 89
imp 815 89
imp 771 816
imp 817 89
imp 818 89
imp 806 819
imp 820 89
imp 821 89
all 822
imp 823 89
imp 814 824
imp 802 825
all 826
= 48 5
imp 828 89
all 829
imp 830 89
imp 831 206
all 832
imp 306 89
imp 207 834
imp 484 835
all 836
all 837
imp 618 89
imp 802 839
imp 840 89
imp 841 89
imp 806 842
imp 843 89
imp 844 89
all 845
imp 846 89
imp 814 847
imp 802 848
all 849
imp 484 505
imp 497 851
all 852
all 853
all 854
+ 246 1
= 856 0
imp 857 89
all 858
imp 859 89
* 51 51
= 275 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 860 866
imp 867 89
imp 201 89
imp 869 219
all 870
all 871
s 250
+ 873 1
* 6 6
= 874 875
imp 876 89
all 877
imp 878 89
all 879
+ 250 1
= 881 250
imp 882 89
all 883
imp 884 89
imp 879 89
imp 885 886
imp 887 89
all 888
= 881 17
imp 890 89
all 891
imp 892 89
= 184 875
imp 894 89
all 895
imp 896 89
imp 897 89
imp 893 898
imp 899 89
= 881 412
imp 901 89
all 902
imp 903 89
s 412
+ 905 1
= 906 875
imp 907 89
all 908
imp 909 89
imp 910 89
imp 904 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 900 916
all 917
all 918
imp 900 89
all 920
imp 921 89
all 922
imp 775 89
imp 202 814
imp 924 925
imp 484 926
all 927
all 928
= 383 17
imp 930 89
all 931
imp 932 89
imp 201 814
imp 933 934
imp 484 935
all 936
all 937
s 142
+ 939 1
= 940 127
imp 941 89
all 942
imp 943 89
s 161
+ 945 1
= 946 163
imp 947 89
all 948
imp 949 89
imp 123 950
imp 279 951
imp 944 952
all 953
all 954
all 955
all 956
= 7 250
imp 958 89
all 959
imp 960 89
imp 802 961
all 962
imp 900 618
imp 933 964
all 965
all 966
all 964
imp 802 968
all 969
+ 249 1
= 971 127
imp 972 89
all 973
imp 974 89
= 881 127
imp 976 89
all 977
imp 978 89
+ 412 1
= 980 875
imp 981 89
all 982
imp 983 89
imp 984 89
imp 979 985
imp 986 89
imp 987 123
imp 975 988
all 989
all 990
all 991
all 988
imp 806 89
imp 993 994
imp 802 995
all 996
imp 997 89
imp 802 998
imp 999 89
imp 813 1000
imp 1000 813
imp 1002 89
imp 1001 1003
imp 1004 89
all 1005
imp 329 89
imp 219 1007
imp 802 1008
all 1009
= 1 17
imp 771 1011
imp 329 1012
all 1013
imp 1014 89
imp 933 1015
imp 1016 89
imp 1010 1017
imp 897 1018
imp 933 1019
all 1020
all 1021
= 59 338
imp 1023 89
all 1024
imp 1025 89
= 1 338
imp 771 1027
imp 1026 1028
all 1029
imp 1030 89
imp 387 1031
imp 1032 89
imp 813 994
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 771 1038
all 1039
= 456 69
imp 1041 89
all 1042
imp 1043 89
imp 497 1044
all 1045
all 1046
all 1047
imp 806 806
imp 102 1049
all 1050
imp 1051 89
imp 92 1052
imp 1053 89
imp 1054 89
imp 102 1055
imp 1056 89
all 1057
imp 306 1011
+ 70 5
= 1060 127
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
imp 618 1065
imp 1066 89
imp 279 1067
imp 1068 89
imp 1059 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
all 1074
all 1075
imp 329 806
imp 325 1077
all 1078
imp 1079 89
imp 806 1080
imp 1081 89
imp 1082 89
imp 329 1083
imp 1084 89
imp 325 806
imp 329 1086
all 1087
imp 1088 89
imp 329 1089
imp 1090 89
imp 1091 89
imp 806 1092
imp 1093 89
imp 1085 1094
all 1095
all 1096
all 1097
= 558 127
imp 1099 89
all 1100
imp 1101 89
imp 566 650
imp 1102 1103
all 1104
all 1105
all 1106
all 1107
imp 736 806
imp 325 1109
all 1110
imp 1111 89
imp 325 1112
imp 1113 89
imp 1114 89
imp 329 1115
imp 1116 89
imp 329 1109
all 1118
imp 1119 89
imp 325 1120
imp 1121 89
imp 1122 89
imp 806 1123
imp 1124 89
imp 1117 1125
imp 550 1126
all 1127
all 1128
all 1129
all 1130
imp 449 306
= 7 142
imp 1133 89
all 1134
imp 1135 89
* 127 17
+ 1137 1
= 1138 142
imp 1139 89
imp 1136 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 455 1145
imp 1146 89
imp 1132 1147
imp 1148 89
imp 439 1149
all 1150
all 1151
all 1152
all 1153
imp 306 206
imp 279 442
imp 1156 89
imp 1155 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
all 1162
all 1163
s 529
= 940 1165
imp 1166 89
all 1167
imp 1168 89
* 939 5
+ 1170 127
= 1171 529
* 939 1
+ 1173 17
= 1174 529
imp 1175 219
imp 1172 1176
imp 1169 1177
all 1178
all 1179
all 1180
all 1181
all 1182
all 1183
= 980 529
imp 1185 89
all 1186
imp 1187 89
* 142 127
+ 1189 17
= 1190 529
imp 1191 89
imp 1188 1192
imp 1193 89
= 7 529
imp 1195 89
all 1196
imp 1197 89
+ 556 1
= 1199 529
imp 1200 89
imp 1198 1201
imp 1202 89
= 127 5
= 17 1
imp 1205 89
imp 1204 1206
imp 1207 89
imp 1203 1208
imp 1194 1209
all 1210
all 1211
all 1212
all 1213
all 1214
all 1215
imp 468 439
imp 1149 1217
imp 455 1218
all 1219
all 1220
all 1221
all 1222
imp 468 436
imp 1149 1224
all 1225
all 1226
all 1227
all 1228
+ 142 456
= 516 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1071 1237
all 1238
all 1239
all 1240
= 127 0
= 5 17
imp 1242 1243
= 275 142
imp 1245 89
all 1246
imp 1247 89
= 184 142
imp 1249 89
all 1250
imp 1251 89
+ 558 17
= 1253 127
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
imp 1252 1258
imp 1259 89
imp 1248 1260
imp 1261 89
imp 1244 1262
imp 1263 89
imp 736 1086
all 1265
imp 1266 89
imp 329 1267
imp 1268 89
imp 1269 89
imp 325 1270
imp 1271 89
imp 1125 1272
imp 1264 1273
all 1274
all 1275
all 1276
all 1277
= 25 127
imp 1279 89
all 1280
imp 1281 89
imp 1085 89
all 1283
imp 1284 89
imp 1282 1285
all 1286
all 1287
all 1288
all 1285
all 1290
* 1137 1
= 1292 163
imp 1293 89
all 1294
imp 1295 89
imp 484 1296
all 1297
all 1298
all 1299
imp 449 89
imp 1296 484
imp 1301 1302
all 1303
all 1304
all 1305
= 456 529
imp 1307 89
all 1308
imp 1309 89
= 456 142
imp 1311 89
all 1312
imp 1313 89
imp 736 325
imp 732 1315
all 1316
imp 1317 89
imp 1314 1318
imp 1319 89
imp 1320 89
imp 1310 1321
imp 1322 89
* 17 529
= 59 1324
imp 1325 89
all 1326
imp 1327 89
* 17 142
= 59 1329
imp 1330 89
all 1331
imp 1332 89
* 17 127
= 59 1334
imp 1335 89
all 1336
imp 1337 89
imp 1333 1338
imp 1328 1339
imp 1323 1340
all 1341
all 1342
all 1343
all 1344
all 1345
imp 119 484
all 1347
all 1348
imp 806 317
imp 329 1350
all 1351
= 55 17
imp 1353 89
all 1354
imp 1355 89
= 59 51
imp 1357 89
all 1358
imp 1359 89
imp 806 1360
imp 329 1361
all 1362
imp 1363 89
imp 97 1364
imp 1365 89
imp 1366 89
imp 1356 1367
imp 1368 89
imp 1352 1369
all 1370
all 1371
imp 806 330
all 1373
= 59 1137
imp 1375 89
all 1376
imp 1377 89
imp 1378 329
imp 329 1378
imp 1380 89
imp 1379 1381
imp 1382 89
imp 1374 1383
all 1384
all 1385
all 1386
imp 325 317
imp 806 1388
all 1389
imp 1378 806
imp 806 1378
imp 1392 89
imp 1391 1393
imp 1394 89
imp 1390 1395
all 1396
all 1397
all 1398
imp 792 484
all 1400
all 1401
imp 505 501
imp 497 1403
all 1404
all 1405
all 1406
imp 1272 806
imp 262 1408
all 1409
all 1410
all 1411
all 1412
imp 332 1352
imp 253 1414
all 1415
all 1416
all 1417
* 529 127
+ 1419 161
* 1420 5
* 529 17
+ 1189 1422
* 1423 1
+ 1421 1424
+ 163 70
* 142 1426
+ 69 456
* 529 1428
+ 1427 1429
+ 1425 1430
* 1423 5
* 1420 1
+ 1432 1433
* 529 1426
* 142 1428
+ 1435 1436
+ 1434 1437
= 1431 1438
all 1439
all 1440
all 1441
all 1442
all 1443
all 1444
* 51 5
+ 1446 48
+ 1447 1
* 0 5
+ 1449 55
+ 1450 5
= 1448 1451
all 1452
all 1453
imp 1058 89
imp 1454 1455
imp 1456 89
imp 1457 89
imp 1445 1458
imp 1459 89
imp 1460 89
imp 1418 1461
imp 1462 89
imp 1463 89
imp 1413 1464
imp 1465 89
imp 1466 89
imp 1402 1467
imp 1468 89
imp 1469 89
imp 795 1470
imp 1471 89
imp 1472 89
imp 787 1473
imp 1474 89
imp 1475 89
imp 673 1476
imp 1477 89
imp 1478 89
imp 409 1479
imp 1480 89
imp 1481 89
imp 380 1482
imp 1483 89
imp 1484 89
imp 345 1485
imp 1486 89
imp 1487 89
imp 337 1488
imp 1489 89
imp 1490 89
imp 311 1491
imp 1492 89
imp 1493 89
imp 303 1494
imp 1495 89
imp 1496 89
imp 301 1497
imp 1498 89
imp 1499 89
imp 274 1500
imp 1501 89
imp 1502 89
imp 259 1503
imp 1504 89
hyp
mp 248 1506 1506
mp 259 1506 1506
mp 274 1506 1506
mp 301 1506 1506
mp 303 1506 1506
mp 311 1506 1506
mp 337 1506 1506
mp 345 1506 1506
mp 380 1506 1506
mp 409 1506 1506
mp 673 1506 1506
mp 787 1506 1506
mp 795 1506 1506
mp 1402 1506 1506
mp 1413 1506 1506
mp 1418 1506 1506
mp 1445 1506 1506
mp 1454 1506 1506
mp 1058 1524 1506
intro 1525
mp 1457 1523 1526
intro 1527
mp 1460 1522 1528
intro 1529
mp 1463 1521 1530
intro 1531
mp 1466 1520 1532
intro 1533
mp 1469 1519 1534
intro 1535
mp 1472 1518 1536
intro 1537
mp 1475 1517 1538
intro 1539
mp 1478 1516 1540
intro 1541
mp 1481 1515 1542
intro 1543
mp 1484 1514 1544
intro 1545
mp 1487 1513 1546
intro 1547
mp 1490 1512 1548
intro 1549
mp 1493 1511 1550
intro 1551
mp 1496 1510 1552
intro 1553
mp 1499 1509 1554
intro 1555
mp 1502 1508 1556
intro 1557
mp 1505 1507 1558
intro 1559
intro 1560
* 51 17
+ 1562 1449
+ 1563 5
= 1564 1
* 0 17
+ 1566 1446
+ 1567 17
= 1 1568
= 1568 42
= 1567 1
spec 3 1 1506
+ 0 55
+ 0 1446
= 1574 2
spec 56 1 1506
refl 1573
law 1577
subst 1575 55 1 1576 1578
+ 1 1446
= 1567 1580
spec 49 5 1506
refl 1450
law 1583
subst 1581 1449 0 1582 1584
subst 1571 1573 2 1579 1585
subst 1571 2 1 1572 1586
refl 1451
law 1588
subst 1570 1450 1 1587 1589
subst 1569 1451 13 1590 1589
= 25 42
spec 15 5 1506
spec 1592 1 1593
= 1564 13
= 1563 1
+ 5 0
add0 5
law 1598
+ 5 48
+ 17 1449
= 1601 25
spec 49 1 1506
refl 1600
law 1604
subst 1602 48 0 1603 1605
+ 1 1449
= 1563 1607
spec 56 5 1506
refl 1447
law 1610
subst 1608 1446 5 1609 1611
subst 1596 1600 1597 1606 1612
subst 1596 1597 5 1599 1613
refl 1448
law 1615
subst 1595 1447 5 1614 1616
subst 1565 8 13 1594 1617
subst 1565 13 1451 1591 1618
gen 1619
gen 1620
mp 1454 1561 1621
intro 1622
* 688 142
+ 1624 1419
* 1625 17
* 529 142
* 688 127
+ 1627 1628
* 1629 5
+ 1626 1630
+ 161 163
* 529 1632
+ 1137 556
* 688 1634
+ 1633 1635
+ 1631 1636
= 1637 1
* 1 1329
* 1 1324
* 127 142
* 1 1641
* 127 529
* 1 1643
* 5 1329
* 5 1324
* 5 1641
* 5 1643
+ 1647 1648
+ 1646 1649
+ 1645 1650
+ 1644 1651
+ 1642 1652
+ 1640 1653
+ 1639 1654
* 1629 17
* 1625 5
+ 1656 1657
* 688 1632
* 529 1634
+ 1659 1660
+ 1658 1661
= 1 1662
= 1662 1
+ 1646 1647
+ 1644 1665
+ 1639 1666
+ 1645 1648
+ 1642 1668
+ 1640 1669
+ 1667 1670
* 142 688
* 5 1672
* 127 688
* 17 1674
* 142 529
* 17 1676
+ 1675 1677
+ 1673 1678
+ 1648 1679
* 5 1674
* 5 1676
* 17 1643
* 17 1672
+ 1683 1684
+ 1682 1685
+ 1681 1686
+ 1680 1687
= 1688 1
+ 1666 1670
+ 1639 1690
+ 1679 1687
+ 1648 1692
+ 1648 1
= 1693 1694
= 1692 1
+ 1642 1651
+ 1640 1697
+ 1644 1698
+ 1677 1684
+ 1675 1700
+ 1683 1701
+ 1682 1702
+ 1681 1703
+ 1673 1704
= 1705 1
+ 1644 1697
+ 1640 1707
+ 1673 1703
+ 1681 1709
+ 1681 1
= 1710 1711
+ 1682 1
+ 1673 1713
+ 1673 1
+ 1682 1715
= 1714 1716
v n7
* 529 1718
* 17 1719
+ 1720 8
+ 1720 1
+ 5 1722
= 1721 1723
all 1724
spec 34 1644 1506
spec 1725 1642 1726
spec 1717 1651 1727
refl 1708
law 1729
subst 1712 1707 1653 1728 1730
+ 1673 1711
+ 1681 1715
= 1732 1733
spec 1725 1640 1726
spec 1734 1697 1735
subst 1706 1708 1654 1731 1736
+ 1665 1670
+ 1644 1738
+ 1678 1687
+ 1673 1740
= 1741 1715
= 1740 1
+ 1645 1649
+ 1642 1744
+ 1640 1745
+ 1646 1746
+ 1683 1700
+ 1682 1748
+ 1681 1749
+ 1675 1750
= 1751 1
+ 1646 1745
+ 1640 1753
+ 1675 1749
+ 1681 1755
= 1756 1711
= 1755 1
+ 1646 1744
+ 1642 1759
+ 1675 1748
+ 1682 1761
= 1762 1713
+ 1683 1
+ 1675 1764
+ 1675 1
+ 1683 1766
= 1765 1767
* 142 1718
* 127 1769
+ 1770 8
+ 1770 1
+ 5 1772
= 1771 1773
all 1774
spec 34 1646 1506
spec 1775 1645 1776
spec 1768 1649 1777
refl 1760
law 1779
subst 1763 1759 1651 1778 1780
+ 1675 1713
+ 1682 1766
= 1782 1783
spec 1775 1642 1776
spec 1784 1744 1785
subst 1758 1760 1697 1781 1786
refl 1754
law 1788
subst 1757 1753 1697 1787 1789
+ 1675 1711
+ 1681 1766
= 1791 1792
spec 1775 1640 1776
spec 1793 1745 1794
subst 1752 1754 1698 1790 1795
+ 1647 1670
+ 1646 1797
+ 1677 1687
+ 1675 1799
= 1800 1766
= 1799 1
+ 1647 1669
+ 1640 1803
+ 1677 1686
+ 1681 1805
= 1806 1711
= 1805 1
+ 1647 1668
+ 1642 1809
+ 1677 1685
+ 1682 1811
= 1812 1713
+ 1677 1764
+ 1677 1
+ 1683 1815
= 1814 1816
* 529 688
* 127 1818
+ 1819 8
+ 1819 1
+ 5 1821
= 1820 1822
all 1823
spec 34 1647 1506
spec 1824 1645 1825
spec 1817 1648 1826
refl 1810
law 1828
subst 1813 1809 1744 1827 1829
+ 1677 1713
+ 1682 1815
= 1831 1832
spec 1824 1642 1825
spec 1833 1668 1834
subst 1808 1810 1745 1830 1835
refl 1804
law 1837
subst 1807 1803 1745 1836 1838
+ 1677 1711
+ 1681 1815
= 1840 1841
spec 1824 1640 1825
spec 1842 1669 1843
subst 1802 1804 1746 1839 1844
refl 1798
law 1846
subst 1801 1797 1746 1845 1847
+ 1678 1
+ 1675 1815
= 1849 1850
+ 1770 5
+ 1852 1
= 1853 1771
all 1854
spec 23 1646 1506
spec 1855 1647 1856
spec 1851 1670 1857
subst 1743 1798 1747 1848 1858
subst 1743 1747 1698 1796 1859
refl 1739
law 1861
subst 1742 1738 1698 1860 1862
+ 1679 1
+ 1673 1849
= 1864 1865
+ 1720 5
+ 1867 1
= 1868 1721
all 1869
spec 23 1644 1506
spec 1870 1665 1871
spec 1866 1670 1872
subst 1696 1739 1699 1863 1873
subst 1696 1699 1654 1737 1874
refl 1691
law 1876
subst 1695 1690 1654 1875 1877
+ 1680 1
+ 1648 1864
= 1879 1880
+ 1684 5
+ 1882 1
+ 1684 8
= 1883 1884
all 1885
spec 23 1639 1506
spec 1886 1666 1887
spec 1881 1670 1888
subst 1689 1691 1655 1878 1889
+ 1667 1437
+ 1680 1661
= 1892 1879
= 1661 1
+ 1640 1648
+ 1642 1645
+ 1895 1896
+ 1681 1684
+ 1682 1683
+ 1898 1899
= 1900 1
+ 1648 1896
+ 1640 1902
+ 1684 1899
+ 1681 1904
= 1905 1711
= 1904 1
+ 1648 1645
+ 1642 1908
+ 1684 1683
+ 1682 1910
= 1911 1713
+ 1684 1
+ 1 1684
= 1913 1914
spec 15 1648 1506
spec 1915 1645 1916
refl 1909
law 1918
subst 1912 1908 1668 1917 1919
+ 1684 1713
+ 1682 1913
= 1921 1922
* 127 1719
+ 1924 8
+ 1924 1
+ 5 1926
= 1925 1927
all 1928
spec 34 1648 1506
spec 1929 1642 1930
spec 1923 1645 1931
subst 1907 1909 1669 1920 1932
refl 1903
law 1934
subst 1906 1902 1669 1933 1935
+ 1898 1
+ 1681 1913
= 1937 1938
* 17 1769
+ 1940 5
+ 1941 1
+ 1940 8
= 1942 1943
all 1944
spec 23 1640 1506
spec 1945 1648 1946
spec 1939 1896 1947
subst 1901 1903 1670 1936 1948
+ 1895 1436
+ 1898 1660
= 1951 1937
= 1660 1
* 5 17
+ 263 1954
* 142 1955
* 5 142
+ 1957 1334
* 529 1958
= 1959 1
* 142 263
* 142 1954
+ 1961 1962
* 529 1957
* 529 1334
+ 1964 1965
= 1966 1
+ 1642 1962
+ 1682 1965
= 1969 1713
= 1965 1
* 5 161
* 17 1419
= 1973 70
* 1 529
= 533 1975
spec 66 142 1506
spec 1976 17 1977
refl 1972
law 1979
subst 1974 161 1329 1978 1980
* 1957 17
* 1324 1
* 17 533
= 1983 1984
* 163 1
* 127 59
= 1986 1987
all 1988
spec 86 5 1506
spec 1989 142 1990
spec 1985 17 1991
* 556 17
* 1422 127
= 1994 263
spec 1976 5 1977
refl 1993
law 1997
subst 1995 556 1957 1996 1998
= 1 1994
* 1422 1
* 529 70
= 2001 2002
* 689 1
* 688 59
= 2004 2005
all 2006
spec 86 142 1506
spec 2007 5 2008
spec 2003 17 2009
subst 2000 1993 1962 2010 1998
subst 1971 1993 1982 1999 2011
subst 1971 1982 1972 1992 2012
subst 1971 1972 1645 1981 2013
refl 1968
law 2015
subst 1970 1962 1645 2014 2016
+ 1 1965
= 1966 2018
= 1964 1
* 1 1189
* 5 1627
= 2022 59
spec 1976 127 1977
refl 2021
law 2025
subst 2023 1189 1641 2024 2026
* 1 142
* 2028 127
* 5 529
* 2030 1
* 5 533
= 2031 2032
spec 86 1 1506
spec 85 142 2034
spec 2033 127 2035
* 558 127
* 530 142
= 2038 2028
spec 1976 1 1977
refl 2037
law 2041
subst 2039 558 2028 2040 2042
= 1 2038
* 530 1
* 529 59
= 2045 2046
spec 2007 1 2008
spec 2047 127 2048
subst 2044 2037 1961 2049 2042
subst 2020 2037 2029 2043 2050
subst 2020 2029 2021 2036 2051
subst 2020 2021 1642 2027 2052
refl 1963
law 2054
subst 2019 1961 1642 2053 2055
subst 1967 1968 1896 2017 2056
+ 1957 1
* 529 2058
+ 1964 533
= 2059 2060
* 688 8
+ 689 691
= 2062 2063
all 2064
spec 74 142 1506
spec 2065 263 2066
spec 2061 1954 2067
subst 1960 1963 1896 2057 2068
= 1660 533
= 1634 1
+ 1954 263
+ 1334 1
+ 1 1334
= 2073 2074
spec 15 1954 1506
spec 2075 263 2076
+ 1954 456
+ 1334 556
= 2079 2073
= 558 2028
spec 66 127 1506
spec 2081 1 2082
refl 2078
law 2084
subst 2080 456 263 2083 2085
+ 1 556
= 1634 2087
= 456 263
spec 66 17 1506
spec 2089 5 2090
refl 1428
law 2092
subst 2088 69 1954 2091 2093
subst 2071 2078 2072 2086 2094
subst 2071 2072 1955 2077 2095
refl 1436
law 2097
subst 2070 1428 1955 2096 2098
subst 1953 1956 1896 2069 2099
refl 1950
law 2101
subst 1952 1436 1896 2100 2102
+ 1 1660
= 1661 2104
= 1659 1
* 5 127
+ 265 2107
* 529 2108
+ 2107 1329
* 688 2110
= 2111 1
* 529 265
* 529 2107
+ 2113 2114
* 688 2107
* 688 1329
+ 2116 2117
= 2118 1
+ 1640 2114
+ 1681 2117
= 2121 1711
= 2117 1
* 5 1419
* 17 1624
= 2125 70
* 1 688
= 691 2127
spec 66 529 1506
spec 2128 127 2129
refl 2124
law 2131
subst 2126 1419 1643 2130 2132
* 2030 127
* 17 688
* 2135 1
* 17 691
= 2136 2137
spec 1989 529 1990
spec 2138 127 2139
* 530 127
* 688 17
* 2142 142
= 2143 2028
spec 2128 5 2129
refl 2141
law 2146
subst 2144 530 2030 2145 2147
= 1 2143
* 2142 1
* 688 70
= 2150 2151
* 1718 5
* 2153 1
* 1718 59
= 2154 2155
all 2156
spec 86 529 1506
spec 2157 5 2158
spec 2152 127 2159
subst 2149 2141 2114 2160 2147
subst 2123 2141 2134 2148 2161
subst 2123 2134 2124 2140 2162
subst 2123 2124 1648 2133 2163
refl 2120
law 2165
subst 2122 2114 1648 2164 2166
+ 1 2117
= 2118 2168
= 2116 1
* 1 1422
* 5 1628
= 2172 59
spec 2128 17 2129
refl 2171
law 2175
subst 2173 1422 1324 2174 2176
* 1975 17
* 5 688
* 2179 1
* 5 691
= 2180 2181
spec 85 529 2034
spec 2182 17 2183
* 533 17
* 689 127
= 2186 263
spec 2128 1 2129
refl 2185
law 2189
subst 2187 533 1975 2188 2190
= 1 2186
spec 2157 1 2158
spec 2006 17 2193
subst 2192 2185 2113 2194 2190
subst 2170 2185 2178 2191 2195
subst 2170 2178 2171 2184 2196
subst 2170 2171 1640 2177 2197
refl 2115
law 2199
subst 2169 2113 1640 2198 2200
subst 2119 2120 1895 2167 2201
+ 2107 1
* 688 2203
+ 2116 691
= 2204 2205
* 1718 8
* 1718 1
+ 2153 2208
= 2207 2209
all 2210
spec 74 529 1506
spec 2211 265 2212
spec 2206 2107 2213
subst 2112 2115 1895 2202 2214
= 1659 691
= 1632 1
+ 2107 265
+ 1329 1
+ 1 1329
= 2219 2220
spec 15 2107 1506
spec 2221 265 2222
+ 2107 70
+ 1329 163
= 2225 2219
spec 2089 1 2090
refl 2224
law 2228
subst 2226 70 265 2227 2229
+ 1 163
= 1632 2231
spec 2081 5 2082
refl 1426
law 2234
subst 2232 163 2107 2233 2235
subst 2217 2224 2218 2230 2236
subst 2217 2218 2108 2223 2237
refl 1435
law 2239
subst 2216 1426 2108 2238 2240
subst 2106 2109 1895 2215 2241
refl 1437
law 2243
subst 2105 1435 1895 2242 2244
subst 1894 1950 1897 2103 2245
subst 1894 1897 1670 1949 2246
refl 1891
law 2248
subst 1893 1437 1670 2247 2249
+ 1 1661
= 1662 2251
= 1658 1
+ 1639 1644
+ 1665 2254
+ 1648 1673
+ 1678 2256
= 2257 1
+ 1644 1647
+ 1639 2259
+ 1646 2260
+ 1673 1677
+ 1648 2262
+ 1675 2263
= 2264 1
+ 1646 2259
+ 1639 2266
+ 1675 2262
+ 1648 2268
= 2269 1694
+ 1675 1715
+ 1673 1766
= 2271 2272
spec 1775 1644 1776
spec 2273 1647 2274
refl 2267
law 2276
subst 2270 2266 1666 2275 2277
+ 1675 1694
+ 1648 1766
= 2279 2280
spec 1775 1639 1776
spec 2281 2259 2282
subst 2265 2267 1667 2278 2283
+ 1647 2254
+ 1646 2285
+ 1677 2256
+ 1675 2287
= 2288 1766
= 2287 1
+ 1647 1644
+ 1639 2291
+ 1677 1673
+ 1648 2293
= 2294 1694
+ 1 1677
= 1815 2296
spec 15 1647 1506
spec 2297 1644 2298
refl 2292
law 2300
subst 2295 2291 2259 2299 2301
+ 1677 1694
+ 1648 1815
= 2303 2304
spec 1824 1639 1825
spec 2305 1644 2306
subst 2290 2292 2260 2302 2307
refl 2286
law 2309
subst 2289 2285 2260 2308 2310
spec 1851 2254 1857
subst 2258 2286 2261 2311 2312
subst 2258 2261 1667 2284 2313
+ 1665 1433
+ 1678 1657
= 2316 1849
= 1657 1
+ 1329 1643
* 2319 1
+ 1643 1672
* 2321 5
= 2322 1
* 1329 1
* 1643 1
+ 2324 2325
* 1643 5
* 1672 5
+ 2327 2328
= 2329 1
+ 1639 2325
+ 1648 2328
= 2332 1694
= 2328 1
* 127 1975
* 142 2179
= 2336 1
* 263 529
* 1957 1
* 5 558
= 2339 2340
spec 85 127 2034
spec 2341 529 2342
* 456 529
* 556 688
= 2345 2127
refl 2344
law 2347
subst 2346 456 263 2083 2348
= 1 2345
* 556 1
* 142 59
= 2351 2352
all 2047
spec 86 127 1506
spec 2354 1 2355
spec 2353 529 2356
subst 2350 2344 2335 2357 2348
subst 2337 2344 2338 2349 2358
subst 2337 2338 1644 2343 2359
* 127 533
* 142 689
= 2362 558
refl 2361
law 2364
subst 2363 533 1975 2188 2365
* 1672 1
* 142 691
= 2367 2368
spec 2354 529 2355
spec 2369 1 2370
subst 2334 2361 2335 2366 2371
subst 2334 2335 1644 2360 2372
refl 2331
law 2374
subst 2333 2325 1644 2373 2375
+ 1 2328
= 2329 2377
= 2327 1
* 17 2028
* 127 2030
= 2381 1
* 265 142
* 2107 1
* 5 456
= 2384 2385
spec 85 17 2034
spec 2386 142 2387
* 70 142
* 163 529
= 2390 1975
refl 2389
law 2392
subst 2391 70 265 2227 2393
= 1 2390
all 2353
spec 86 17 1506
spec 2396 1 2397
spec 1988 142 2398
subst 2395 2389 2380 2399 2393
subst 2382 2389 2383 2394 2400
subst 2382 2383 1639 2388 2401
* 17 558
* 127 530
= 2404 456
refl 2403
law 2406
subst 2405 558 2028 2040 2407
= 2325 2361
spec 2396 142 2397
spec 2409 1 2410
subst 2379 2403 2380 2408 2411
subst 2379 2380 1639 2402 2412
refl 2326
law 2414
subst 2378 2324 1639 2413 2415
subst 2330 2331 2254 2376 2416
* 2321 1
+ 2325 2367
= 2418 2419
+ 1672 5
* 2421 1
+ 2367 59
= 2422 2423
all 2424
spec 80 1329 1506
spec 2425 1643 2426
spec 2420 1 2427
subst 2323 2326 2254 2417 2428
= 1657 64
= 1625 1
+ 1643 1329
+ 1672 1
+ 1 1672
= 2433 2434
spec 15 1643 1506
spec 2435 1329 2436
+ 1643 161
+ 1672 1419
= 2439 2433
refl 2438
law 2441
subst 2440 161 1329 1978 2442
+ 1 1419
= 1625 2444
refl 1420
law 2446
subst 2445 1419 1643 2130 2447
subst 2431 2438 2432 2443 2448
subst 2431 2432 2319 2437 2449
refl 1433
law 2451
subst 2430 1420 2319 2450 2452
subst 2318 2320 2254 2429 2453
refl 2315
law 2455
subst 2317 1433 2254 2454 2456
+ 1 1657
= 1658 2458
= 1656 1
+ 1324 1641
* 2461 5
+ 1674 1676
* 2463 17
= 2464 1
* 1324 5
* 1641 5
+ 2466 2467
* 1674 17
* 1676 17
+ 2469 2470
= 2471 1
+ 1646 2467
+ 1675 2470
= 2474 1766
= 2470 1
* 127 1957
* 142 1324
= 2478 1
* 2107 142
= 2324 2403
spec 1989 127 1990
spec 2481 142 2482
* 163 142
* 161 529
= 2485 1975
refl 2484
law 2487
subst 2486 163 2107 2233 2488
= 1 2485
* 161 1
* 142 70
= 2491 2492
spec 2354 5 2355
spec 2493 142 2494
subst 2490 2484 2477 2495 2488
subst 2479 2484 2480 2489 2496
subst 2479 2480 1647 2483 2497
* 127 556
* 142 1422
= 2500 558
refl 2499
law 2502
subst 2501 556 1957 1996 2503
* 1676 1
* 142 533
= 2505 2506
spec 2354 142 2355
spec 2507 5 2508
subst 2476 2499 2477 2504 2509
subst 2476 2477 1647 2498 2510
refl 2473
law 2512
subst 2475 2467 1647 2511 2513
+ 1 2470
= 2471 2515
= 2469 1
* 17 2030
* 127 2135
= 2519 1
* 1954 529
* 1334 1
* 17 456
= 2522 2523
spec 1989 17 1990
spec 2524 529 2525
* 69 529
* 1137 688
= 2528 2127
refl 2527
law 2530
subst 2529 69 1954 2091 2531
= 1 2528
* 127 70
= 1292 2534
spec 2396 5 2397
spec 2535 529 2536
subst 2533 2527 2518 2537 2531
subst 2520 2527 2521 2532 2538
subst 2520 2521 1646 2526 2539
* 17 530
* 127 2142
= 2542 456
refl 2541
law 2544
subst 2543 530 2030 2145 2545
* 1674 1
* 127 691
= 2547 2548
spec 2396 529 2397
spec 2549 5 2550
subst 2517 2541 2518 2546 2551
subst 2517 2518 1646 2540 2552
refl 2468
law 2554
subst 2516 2466 1646 2553 2555
subst 2472 2473 1665 2514 2556
* 2463 1
+ 2547 2505
= 2558 2559
+ 1769 5
* 2561 1
* 1769 1
+ 2563 59
= 2562 2564
all 2565
spec 80 1324 1506
spec 2566 1641 2567
spec 2560 5 2568
subst 2465 2468 1665 2557 2569
= 1656 265
= 1629 1
+ 1641 1324
+ 1676 1
+ 1 1676
= 2574 2575
spec 15 1641 1506
spec 2576 1324 2577
+ 1641 1422
+ 1676 1628
= 2580 2574
refl 2579
law 2582
subst 2581 1422 1324 2174 2583
+ 1 1628
= 1629 2585
refl 1423
law 2587
subst 2586 1189 1641 2024 2588
subst 2572 2579 2573 2584 2589
subst 2572 2573 2461 2578 2590
refl 1432
law 2592
subst 2571 1423 2461 2591 2593
subst 2460 2462 1665 2570 2594
refl 1434
law 2596
subst 2459 1432 1665 2595 2597
subst 2253 2315 2255 2457 2598
subst 2253 2255 1667 2314 2599
refl 1438
law 2601
subst 2252 1434 1667 2600 2602
subst 1664 1891 1671 2250 2603
subst 1664 1671 1655 1890 2604
subst 1663 1438 1655 2605 2602
+ 1670 1667
+ 1687 1680
= 2608 1
+ 1639 1653
+ 1640 2610
+ 1681 1694
+ 1648 1711
= 2612 2613
+ 1940 1
+ 5 2615
= 1943 2616
all 2617
spec 34 1640 1506
spec 2618 1639 2619
spec 2614 1653 2620
+ 1669 1667
+ 1640 2622
+ 1686 1680
+ 1681 2624
= 2625 1711
= 2624 1
+ 1639 1652
+ 1642 2628
+ 1682 1694
+ 1648 1713
= 2630 2631
* 17 1818
+ 2633 8
+ 2633 1
+ 5 2635
= 2634 2636
all 2637
spec 34 1642 1506
spec 2638 1639 2639
spec 2632 1652 2640
+ 1668 1667
+ 1642 2642
+ 1685 1680
+ 1682 2644
= 2645 1713
= 2644 1
+ 1644 1650
+ 1639 2648
+ 1645 2649
+ 1673 1701
+ 1648 2651
+ 1683 2652
= 2653 1
+ 1645 2648
+ 1639 2655
+ 1683 2651
+ 1648 2657
= 2658 1694
+ 1683 1715
+ 1673 1764
= 2660 2661
* 127 1672
+ 2663 8
+ 2663 1
+ 5 2665
= 2664 2666
all 2667
spec 34 1645 1506
spec 2668 1644 2669
spec 2662 1650 2670
refl 2656
law 2672
subst 2659 2655 1652 2671 2673
+ 1683 1694
+ 1648 1764
= 2675 2676
spec 2668 1639 2669
spec 2677 2648 2678
subst 2654 2656 2628 2674 2679
+ 1648 1667
+ 1645 2681
+ 1684 1680
+ 1683 2683
= 2684 1764
= 2683 1
+ 1648 1666
+ 1639 2687
+ 1684 1679
+ 1648 2689
= 2690 1694
= 2689 1
+ 1648 1665
+ 1644 2693
+ 1684 1678
+ 1673 2695
= 2696 1715
= 2695 1
+ 1648 1647
+ 1646 2699
+ 1684 1677
+ 1675 2701
= 2702 1766
spec 1915 1647 1916
refl 2700
law 2705
subst 2703 2699 1649 2704 2706
+ 1684 1766
+ 1675 1913
= 2708 2709
spec 1929 1646 1930
spec 2710 1647 2711
subst 2698 2700 1650 2707 2712
refl 2694
law 2714
subst 2697 2693 1650 2713 2715
+ 1684 1715
+ 1673 1913
= 2717 2718
spec 1929 1644 1930
spec 2719 1665 2720
subst 2692 2694 2648 2716 2721
refl 2688
law 2723
subst 2691 2687 2648 2722 2724
+ 1684 1694
+ 1648 1913
= 2726 2727
spec 1929 1639 1930
spec 2728 1666 2729
subst 2686 2688 2649 2725 2730
refl 2682
law 2732
subst 2685 2681 2649 2731 2733
+ 1685 1
+ 1683 1913
= 2735 2736
+ 2663 5
+ 2738 1
= 2739 2664
all 2740
spec 23 1645 1506
spec 2741 1648 2742
spec 2737 1667 2743
subst 2647 2682 2650 2734 2744
subst 2647 2650 2628 2680 2745
refl 2643
law 2747
subst 2646 2642 2628 2746 2748
+ 1686 1
+ 1682 2735
= 2750 2751
+ 2633 5
+ 2753 1
= 2754 2634
all 2755
spec 23 1642 1506
spec 2756 1668 2757
spec 2752 1667 2758
subst 2627 2643 2629 2749 2759
subst 2627 2629 2610 2641 2760
refl 2623
law 2762
subst 2626 2622 2610 2761 2763
+ 1687 1
+ 1681 2750
= 2765 2766
spec 1945 1669 1946
spec 2767 1667 2768
subst 2609 2623 2611 2764 2769
subst 2609 2611 1655 2621 2770
+ 1670 1430
+ 1687 1636
= 2773 2765
= 1636 1
+ 1639 1647
+ 1644 1646
+ 2776 2777
+ 1648 1677
+ 1673 1675
+ 2779 2780
= 2781 1
+ 1647 2777
+ 1639 2783
+ 1677 2780
+ 1648 2785
= 2786 1694
= 2785 1
+ 1647 1646
+ 1644 2789
+ 1677 1675
+ 1673 2791
= 2792 1715
spec 2297 1646 2298
refl 2790
law 2795
subst 2793 2789 1665 2794 2796
+ 1677 1715
+ 1673 1815
= 2798 2799
spec 1824 1644 1825
spec 2800 1646 2801
subst 2788 2790 1666 2797 2802
refl 2784
law 2804
subst 2787 2783 1666 2803 2805
+ 2779 1
= 2807 2304
spec 1886 1647 1887
spec 2808 2777 2809
subst 2782 2784 1667 2806 2810
+ 2776 1429
+ 2779 1635
= 2813 2807
= 1635 1
* 529 1955
* 688 1958
= 2817 1
* 529 263
* 529 1954
+ 2819 2820
* 688 1957
* 688 1334
+ 2822 2823
= 2824 1
+ 1644 2820
+ 1673 2823
= 2827 1715
= 2823 1
* 5 1422
* 17 1628
= 2831 70
refl 2830
law 2833
subst 2832 1422 1324 2174 2834
* 2030 17
spec 2138 17 2139
* 530 17
* 2142 127
= 2839 263
refl 2838
law 2841
subst 2840 530 2030 2145 2842
= 1 2839
spec 2152 17 2159
subst 2844 2838 2820 2845 2842
subst 2829 2838 2836 2843 2846
subst 2829 2836 2830 2837 2847
subst 2829 2830 1646 2835 2848
refl 2826
law 2850
subst 2828 2820 1646 2849 2851
+ 1 2823
= 2824 2853
= 2822 1
* 1 1419
* 5 1624
= 2857 59
refl 2856
law 2859
subst 2858 1419 1643 2130 2860
* 1975 127
spec 2182 127 2183
* 533 127
* 689 142
= 2865 2028
refl 2864
law 2867
subst 2866 533 1975 2188 2868
= 1 2865
spec 2006 127 2193
subst 2870 2864 2819 2871 2868
subst 2855 2864 2862 2869 2872
subst 2855 2862 2856 2863 2873
subst 2855 2856 1644 2861 2874
refl 2821
law 2876
subst 2854 2819 1644 2875 2877
subst 2825 2826 2777 2852 2878
* 688 2058
+ 2822 691
= 2880 2881
spec 2211 263 2212
spec 2882 1954 2883
subst 2818 2821 2777 2879 2884
= 1635 691
refl 1429
law 2887
subst 2886 1428 1955 2096 2888
subst 2815 2816 2777 2885 2889
refl 2812
law 2891
subst 2814 1429 2777 2890 2892
+ 1 1635
= 1636 2894
= 1633 1
* 142 2108
* 529 2110
= 2898 1
* 142 265
* 142 2107
+ 2900 2901
* 529 1329
+ 2114 2903
= 2904 1
+ 1639 2901
+ 1648 2903
= 2907 1694
= 2903 1
* 5 1189
* 17 1627
= 2911 70
refl 2910
law 2913
subst 2912 1189 1641 2024 2914
* 1957 127
spec 1985 127 1991
* 556 127
* 1422 142
= 2919 2028
refl 2918
law 2921
subst 2920 556 1957 1996 2922
= 1 2919
spec 2003 127 2009
subst 2924 2918 2901 2925 2922
subst 2909 2918 2916 2923 2926
subst 2909 2916 2910 2917 2927
subst 2909 2910 1647 2915 2928
refl 2906
law 2930
subst 2908 2901 1647 2929 2931
+ 1 2903
= 2904 2933
= 2114 1
* 1 161
= 2124 59
refl 2936
law 2938
subst 2937 161 1329 1978 2939
* 2028 17
spec 2033 17 2035
* 558 17
= 2141 263
refl 2943
law 2945
subst 2944 558 2028 2040 2946
= 1 2141
spec 2047 17 2048
subst 2948 2943 2900 2949 2946
subst 2935 2943 2941 2947 2950
subst 2935 2941 2936 2942 2951
subst 2935 2936 1639 2940 2952
refl 2902
law 2954
subst 2934 2900 1639 2953 2955
subst 2905 2906 2776 2932 2956
* 529 2203
+ 2114 533
= 2958 2959
spec 2065 265 2066
spec 2960 2107 2961
subst 2899 2902 2776 2957 2962
= 1633 533
refl 1427
law 2965
subst 2964 1426 2108 2238 2966
subst 2896 2897 2776 2963 2967
refl 1430
law 2969
subst 2895 1427 2776 2968 2970
subst 2775 2812 2778 2893 2971
subst 2775 2778 1667 2811 2972
refl 2772
law 2974
subst 2774 1430 1667 2973 2975
+ 1 1636
= 1637 2977
= 1631 1
+ 1640 1642
+ 1668 2980
+ 1681 1682
+ 1685 2982
= 2983 1
+ 1642 1648
+ 1640 2985
+ 1645 2986
+ 1682 1684
+ 1681 2988
+ 1683 2989
= 2990 1
+ 1645 2985
+ 1640 2992
+ 1683 2988
+ 1681 2994
= 2995 1711
+ 1683 1713
+ 1682 1764
= 2997 2998
spec 2668 1642 2669
spec 2999 1648 3000
refl 2993
law 3002
subst 2996 2992 1669 3001 3003
+ 1683 1711
+ 1681 1764
= 3005 3006
spec 2668 1640 2669
spec 3007 2985 3008
subst 2991 2993 1670 3004 3009
+ 1648 2980
+ 1645 3011
+ 1684 2982
+ 1683 3013
= 3014 1764
= 3013 1
+ 1648 1642
+ 1640 3017
+ 1684 1682
+ 1681 3019
= 3020 1711
spec 1915 1642 1916
refl 3018
law 3023
subst 3021 3017 2985 3022 3024
+ 1684 1711
= 3026 1938
spec 1929 1640 1930
spec 3027 1642 3028
subst 3016 3018 2986 3025 3029
refl 3012
law 3031
subst 3015 3011 2986 3030 3032
spec 2737 2980 2743
subst 2984 3012 2987 3033 3034
subst 2984 2987 1670 3010 3035
+ 1668 1424
+ 1685 1630
= 3038 2735
= 1630 1
* 2461 1
* 2463 5
= 3042 1
* 1641 1
+ 1983 3044
* 1674 5
* 1676 5
+ 3046 3047
= 3048 1
+ 1640 3044
+ 1681 3047
= 3051 1711
= 3047 1
* 127 2028
* 142 2030
= 3055 1
* 263 142
spec 2341 142 2342
* 456 142
* 556 529
= 3060 1975
refl 3059
law 3062
subst 3061 456 263 2083 3063
= 1 3060
spec 2353 142 2356
subst 3065 3059 3054 3066 3063
subst 3056 3059 3057 3064 3067
subst 3056 3057 1642 3058 3068
* 127 558
* 142 530
= 3071 558
refl 3070
law 3073
subst 3072 558 2028 2040 3074
spec 2507 1 2508
subst 3053 3070 3054 3075 3076
subst 3053 3054 1642 3069 3077
refl 3050
law 3079
subst 3052 3044 1642 3078 3080
+ 1 3047
= 3048 3082
= 3046 1
* 17 1975
* 127 2179
= 3086 1
* 265 529
spec 2386 529 2387
* 70 529
* 163 688
= 3091 2127
refl 3090
law 3093
subst 3092 70 265 2227 3094
= 1 3091
spec 1988 529 2398
subst 3096 3090 3085 3097 3094
subst 3087 3090 3088 3095 3098
subst 3087 3088 1640 3089 3099
* 127 689
= 3101 456
refl 1984
law 3103
subst 3102 533 1975 2188 3104
spec 2549 1 2550
subst 3084 1984 3085 3105 3106
subst 3084 3085 1640 3100 3107
refl 3045
law 3109
subst 3083 1983 1640 3108 3110
subst 3049 3050 2980 3081 3111
spec 2560 1 2568
subst 3043 3045 2980 3112 3113
= 1630 64
refl 1424
law 3116
subst 3115 1423 2461 2591 3117
subst 3040 3041 2980 3114 3118
refl 3037
law 3120
subst 3039 1424 2980 3119 3121
+ 1 1630
= 1631 3123
= 1626 1
* 2319 5
* 2321 17
= 3127 1
* 1329 5
+ 3129 2327
* 1643 17
* 1672 17
+ 3131 3132
= 3133 1
+ 1645 2327
+ 1683 3132
= 3136 1764
= 3132 1
* 142 2135
= 3139 1
* 2107 529
spec 2481 529 2482
* 161 688
= 3143 2127
refl 2390
law 3145
subst 3144 163 2107 2233 3146
= 1 3143
spec 2493 529 2494
subst 3148 2390 2381 3149 3146
subst 3140 2390 3141 3147 3150
subst 3140 3141 1648 3142 3151
* 142 2142
= 3153 558
refl 2404
law 3155
subst 3154 530 2030 2145 3156
spec 2369 5 2370
subst 3138 2404 2381 3157 3158
subst 3138 2381 1648 3152 3159
refl 3135
law 3161
subst 3137 2327 1648 3160 3162
+ 1 3132
= 3133 3164
= 3131 1
* 17 1957
* 127 1324
= 3168 1
* 1954 142
spec 2524 142 2525
* 69 142
* 1137 529
= 3173 1975
refl 3172
law 3175
subst 3174 69 1954 2091 3176
= 1 3173
spec 2535 142 2536
subst 3178 3172 3167 3179 3176
subst 3169 3172 3170 3177 3180
subst 3169 3170 1645 3171 3181
* 17 556
* 127 1422
= 3184 456
refl 3183
law 3186
subst 3185 556 1957 1996 3187
spec 2409 5 2410
subst 3166 3183 3167 3188 3189
subst 3166 3167 1645 3182 3190
refl 3130
law 3192
subst 3165 3129 1645 3191 3193
subst 3134 3135 1668 3163 3194
spec 2420 5 2427
subst 3128 3130 1668 3195 3196
= 1626 265
refl 1421
law 3199
subst 3198 1420 2319 2450 3200
subst 3125 3126 1668 3197 3201
refl 1425
law 3203
subst 3124 1421 1668 3202 3204
subst 2979 3037 2981 3122 3205
subst 2979 2981 1670 3036 3206
refl 1431
law 3208
subst 2978 1425 1670 3207 3209
subst 1638 2772 2607 2976 3210
subst 1638 2607 1655 2771 3211
subst 1638 1655 1438 2606 3212
gen 3213
gen 3214
gen 3215
gen 3216
gen 3217
gen 3218
mp 1445 1623 3219
intro 3220
imp 736 1388
spec 3222 1 1506
* 250 1
= 3224 726
imp 3225 89
all 3226
imp 3227 89
spec 1401 1 1506
spec 1400 127 3229
= 3224 727
imp 3231 89
all 3232
imp 3233 89
= 3224 260
imp 3235 89
all 3236
imp 3237 89
= 788 5
imp 3239 89
all 3240
imp 3241 89
* 529 529
+ 3243 5
= 788 3244
imp 3245 89
all 3246
imp 3247 89
= 788 3243
imp 3249 89
all 3250
imp 3251 89
imp 3248 3252
imp 3242 3253
* 260 1
= 3255 5
imp 3256 89
all 3257
imp 3258 89
= 3255 18
imp 3260 89
all 3261
imp 3262 89
= 3255 17
imp 3264 89
all 3265
imp 3266 89
imp 3263 3267
imp 3259 3268
all 3269
spec 514 252 1506
spec 3270 260 3271
spec 3254 249 3272
spec 794 1 1506
spec 793 17 3274
mp 329 3275 1506
mp 3238 3273 3276
= 1 727
refl 261
law 3279
subst 3278 261 250 1506 3280
spec 793 5 3274
mp 806 3282 1506
subst 3242 250 261 3281 3283
mp 3234 3277 3284
mp 3228 3230 3285
mp 325 3223 3286
mp 329 3287 1506
intro 3288
intro 3289
gen 3290
intro 3291
intro 3292
gen 3293
gen 3294
gen 3295
mp 1418 3221 3296
intro 3297
= 3224 249
imp 3299 89
all 3300
imp 3301 89
spec 1400 5 3229
imp 3242 3248
imp 3252 3304
imp 3259 3263
imp 3267 3306
all 3307
spec 1406 252 1506
spec 3308 260 3309
spec 3305 249 3310
spec 793 127 3274
mp 325 1506 1506
intro 3313
intro 3314
mp 1271 1506 3315
intro 3316
dne 3317
mp 325 3312 3318
mp 3228 3311 3319
mp 1269 1506 1506
intro 3321
intro 3322
mp 1271 1506 3323
intro 3324
dne 3325
mp 329 1506 1506
intro 3327
intro 3328
mp 1268 3326 3329
intro 3330
dne 3331
mp 329 3275 3332
mp 3238 3320 3333
subst 3242 261 250 1506 3334
mp 3302 3303 3335
intro 3336
intro 3337
gen 3338
gen 3339
gen 3340
gen 3341
mp 1413 3298 3342
intro 3343
= 558 588
imp 3345 89
all 3346
imp 3347 89
= 558 17
imp 3349 89
all 3350
+ 142 127
= 533 3352
imp 3353 89
all 3354
imp 3355 89
* 142 8
= 3357 588
spec 3354 8 1506
* 529 18
= 3360 1
+ 556 558
+ 1422 530
= 3363 1
= 542 143
refl 568
law 3366
subst 3365 558 17 1506 3367
+ 1 530
= 3363 3369
refl 3362
law 3371
subst 3370 556 127 1506 3372
subst 3364 568 588 3368 3373
* 529 25
+ 1422 533
= 3375 3376
spec 2065 5 2066
spec 3377 1 3378
subst 3361 3362 588 3374 3379
mp 3358 3359 3380
intro 3381
mp 3356 1506 3382
intro 3383
gen 3384
mp 3351 1506 3385
intro 3386
dne 3387
mp 3348 1506 3388
intro 3389
gen 3390
mp 496 1506 3391
intro 3392
dne 3393
intro 3394
intro 3395
gen 3396
gen 3397
gen 3398
mp 1407 3344 3399
intro 3400
imp 618 1401
all 3402
all 3403
= 7 6
imp 3405 89
all 3406
imp 3407 89
= 7 183
imp 3409 89
all 3410
imp 3411 89
imp 3412 1401
spec 3403 208 1506
spec 3413 1 3414
spec 107 208 1506
mp 3408 3415 3416
gen 3417
intro 3418
all 3413
imp 3403 3420
all 3421
= 7 0
imp 3423 89
all 3424
imp 3425 89
imp 3426 1401
all 3427
ind 3403
spec 196 1 1506
= 184 0
imp 3431 89
all 3432
imp 3433 89
imp 112 201
imp 3434 3435
= 980 17
imp 3437 89
all 3438
imp 3439 89
= 980 5
imp 3441 89
all 3442
imp 3443 89
imp 123 3444
imp 3440 3445
all 3446
spec 140 208 1506
spec 3447 0 3448
spec 3436 1 3449
mp 3426 3450 1506
spec 112 1 1506
mp 112 3451 3452
mp 195 3430 3453
intro 3454
dne 3455
intro 3456
gen 3457
mp 3428 3429 3458
imp 813 1007
imp 3460 89
imp 3461 89
all 3462
spec 1039 5 1506
mp 924 3464 1506
= 70 127
imp 3466 89
all 3467
imp 3468 89
= 533 142
imp 3470 89
all 3471
imp 3472 89
= 691 5
imp 3474 89
all 3475
imp 3476 89
= 59 161
imp 3478 89
all 3479
imp 3480 89
* 1189 1
= 3482 556
imp 3483 89
all 3484
imp 3485 89
imp 505 3486
= 2001 530
imp 3488 89
all 3489
imp 3490 89
imp 484 3491
all 3492
spec 1299 17 1506
spec 3493 5 3494
spec 3487 1 3495
= 3255 250
imp 3497 89
all 3498
imp 3499 89
imp 3500 505
= 184 529
imp 3502 89
all 3503
imp 3504 89
= 7 688
imp 3506 89
all 3507
imp 3508 89
imp 3509 1401
spec 3510 5 1506
= 7 1189
imp 3512 89
all 3513
imp 3514 89
= 25 17
imp 3516 89
all 3517
imp 3518 89
= 383 127
imp 3520 89
all 3521
imp 3522 89
= 383 142
imp 3524 89
all 3525
imp 3526 89
* 51 127
s 3528
+ 3529 1
= 3530 556
imp 3531 89
all 3532
imp 3533 89
imp 136 3534
imp 455 3535
imp 3527 3536
= 383 529
imp 3538 89
all 3539
imp 3540 89
s 1562
+ 3542 1
= 3543 530
imp 3544 89
all 3545
imp 3546 89
imp 123 3547
imp 279 3548
imp 3541 3549
all 3550
= 3543 163
imp 3552 89
all 3553
imp 3554 89
imp 123 3555
imp 279 3556
imp 3523 3557
all 3558
all 3559
spec 956 51 1506
spec 3560 17 3561
spec 3551 5 3562
spec 3537 5 3563
imp 771 450
imp 325 3565
all 3566
imp 3567 89
imp 3523 3568
mp 3523 1506 1506
intro 3570
intro 3571
mp 3569 1506 3572
intro 3573
dne 3574
mp 3523 3564 3575
= 0 5
imp 3577 89
= 2 17
imp 3579 89
all 3580
imp 3581 89
imp 347 89
imp 3583 283
imp 112 3584
spec 225 0 1506
spec 3585 5 3586
spec 112 5 1506
mp 3582 3587 3588
= 142 0
= 529 1
= 1137 1
* 17 0
mul0 17
law 3594
* 127 0
= 456 3596
refl 5
law 3598
subst 1011 5 0 1506 3599
refl 3593
law 3601
subst 3597 0 5 3600 3602
subst 3592 3593 0 3595 3603
= 1 1137
refl 69
law 3606
subst 3605 69 142 1506 3607
subst 3591 69 0 3604 3608
mp 3590 1506 3609
intro 3610
refl 0
law 3612
subst 206 0 5 1506 3613
mp 306 3611 3614
intro 3615
mp 3578 3589 3616
mp 279 3576 3617
spec 107 5 1506
mp 3519 3618 3619
subst 3515 1446 5 1609 3620
subst 3444 69 142 1506 3621
mp 3505 3511 3622
spec 3501 1 3623
* 260 249
* 3625 1
* 260 250
= 3626 3627
imp 3628 89
all 3629
imp 3630 89
= 249 0
imp 3632 89
= 260 0
imp 3634 89
* 726 260
* 3636 1
* 726 5
= 3637 3638
imp 3639 89
all 3640
imp 3641 89
imp 3642 3259
imp 3635 3643
= 726 0
imp 3645 89
* 3243 17
* 3647 1
* 3243 5
= 3648 3649
imp 3650 89
all 3651
imp 3652 89
imp 3653 484
imp 3646 3654
all 3655
spec 1305 249 1506
spec 3656 250 3657
spec 3644 252 3658
spec 294 17 1506
= 0 17
imp 283 3583
spec 204 0 1506
spec 3662 17 3663
= 275 51
imp 3665 89
all 3666
imp 3667 89
imp 283 283
imp 3668 3669
imp 123 283
imp 279 3671
all 3672
spec 140 51 1506
spec 3673 51 3674
spec 3670 17 3675
+ 51 0
= 3677 51
spec 3666 0 1506
add0 51
law 3680
mp 3678 3679 3681
intro 3682
mp 3668 3676 3683
imp 802 283
imp 352 3685
spec 3673 338 3674
spec 3686 17 3687
spec 117 51 1506
mp 352 3688 3689
mp 3523 3690 3575
mp 455 3684 3691
mp 455 3664 3692
refl 17
law 3694
subst 450 17 0 1506 3695
mp 3661 3693 3696
intro 3697
mp 1301 3660 3698
mp 3633 3659 3699
= 3637 5
imp 3701 89
all 3702
imp 3703 89
* 249 252
= 726 1
* 70 70
* 163 163
= 3708 1
* 1 249
* 1 3710
= 1 3627
= 3627 1
* 1 265
* 17 3714
* 5 2107
* 127 3716
= 3717 1
* 17 265
* 1 3719
* 127 2107
* 5 3721
= 3722 59
= 3721 1
* 265 17
spec 2386 17 2387
* 70 17
* 163 127
= 3728 263
refl 3727
law 3730
subst 3729 70 265 2227 3731
= 1 3728
spec 1988 17 2398
subst 3733 3727 3719 3734 3731
subst 3724 3727 3725 3732 3735
subst 3724 3725 3710 3726 3736
refl 3720
law 3738
subst 3723 3719 3710 3737 3739
spec 2386 265 2387
* 70 265
* 163 2107
* 1 2107
= 3743 3744
refl 3742
law 3746
subst 3745 70 265 2227 3747
= 1 3743
spec 1988 265 2398
subst 3749 3742 3715 3750 3747
subst 3718 3742 266 3748 3751
subst 3718 266 3720 3741 3752
subst 3718 3720 3711 3740 3753
* 17 252
* 17 3755
* 127 250
* 127 3757
= 3758 456
= 3757 1
* 1 70
* 5 163
= 3762 59
refl 3761
law 3764
subst 3763 70 265 2227 3765
* 265 1
spec 2386 1 2387
* 70 1
* 163 5
= 3770 64
refl 3769
law 3772
subst 3771 70 265 2227 3773
= 1 3770
spec 1988 1 2398
subst 3775 3769 3755 3776 3773
subst 3760 3769 3767 3774 3777
subst 3760 3767 3761 3768 3778
subst 3760 3761 3714 3766 3779
refl 3756
law 3781
subst 3759 3755 3714 3780 3782
* 127 456
= 3255 3784
spec 2396 17 2397
spec 3785 252 3786
subst 3713 3756 3715 3783 3787
subst 3713 3715 3711 3754 3788
refl 3705
law 3790
subst 3712 3705 3711 3789 3791
* 2107 2107
= 3793 1
subst 3794 3720 3711 3740 3741
* 265 70
* 2107 163
= 3797 2384
refl 3796
law 3799
subst 3798 70 265 2227 3800
* 1 163
= 3708 3802
refl 3707
law 3804
subst 3803 70 265 2227 3805
subst 3709 3796 266 3801 3806
subst 3709 266 3711 3795 3807
subst 3709 3711 3705 3792 3808
= 252 3708
= 1 142
= 1 163
refl 70
law 3813
subst 3812 70 127 1506 3814
refl 127
law 3816
subst 3811 127 70 3815 3817
subst 3810 70 127 3818 3805
subst 3706 3707 3705 3809 3819
= 59 3243
imp 3821 89
all 3822
imp 3823 89
* 249 250
= 3243 1
* 69 69
* 1137 1137
= 3828 1
* 5 249
* 5 3830
= 1 3625
= 3625 1
* 5 1954
* 17 3834
* 17 1334
* 127 3836
= 3837 1
* 17 1954
* 5 3839
* 127 1334
* 17 3841
= 3842 70
= 3841 1
* 1954 17
spec 2524 17 2525
* 69 17
* 1137 127
= 3848 263
refl 3847
law 3850
subst 3849 69 1954 2091 3851
= 1 3848
spec 2535 17 2536
subst 3853 3847 3839 3854 3851
subst 3844 3847 3845 3852 3855
subst 3844 3845 3830 3846 3856
refl 3840
law 3858
subst 3843 3839 3830 3857 3859
* 1954 1954
spec 2524 1954 2525
* 69 1954
* 1137 1334
* 1 1334
= 3864 3865
refl 3863
law 3867
subst 3866 69 1954 2091 3868
= 1 3864
spec 2535 1954 2536
subst 3870 3863 3835 3871 3868
subst 3838 3863 3861 3869 3872
subst 3838 3861 3840 3862 3873
subst 3838 3840 3831 3860 3874
* 17 250
* 17 3876
* 127 249
* 127 3878
= 3879 456
= 3878 1
* 5 69
* 17 1137
= 3883 70
refl 3882
law 3885
subst 3884 69 1954 2091 3886
* 1954 5
spec 2524 5 2525
* 69 5
* 1137 17
= 3891 265
refl 3890
law 3893
subst 3892 69 1954 2091 3894
= 1 3891
spec 2535 5 2536
subst 3896 3890 3876 3897 3894
subst 3881 3890 3888 3895 3898
subst 3881 3888 3882 3889 3899
subst 3881 3882 3834 3887 3900
refl 3877
law 3902
subst 3880 3876 3834 3901 3903
spec 3785 250 3786
subst 3833 3877 3835 3904 3905
subst 3833 3835 3831 3875 3906
refl 3825
law 3908
subst 3832 3825 3831 3907 3909
* 1334 1334
= 3911 1
subst 3912 3840 3831 3860 3862
* 1954 69
* 1334 1137
= 3915 2522
refl 3914
law 3917
subst 3916 69 1954 2091 3918
* 1 1137
= 3828 3920
refl 3827
law 3922
subst 3921 69 1954 2091 3923
subst 3829 3914 3861 3919 3924
subst 3829 3861 3831 3913 3925
subst 3829 3831 3825 3910 3926
= 252 3828
= 1 529
refl 142
law 3930
subst 3929 142 69 3608 3931
subst 3928 69 142 3932 3923
subst 3826 3827 3825 3927 3933
subst 3824 726 3825 3934 1506
subst 3704 260 3705 3820 3935
mp 3631 3700 3936
mp 792 3624 3937
mp 484 3496 3938
subst 3481 69 142 1506 3939
subst 3477 70 127 1506 3940
mp 3473 1506 3941
intro 3942
gen 3943
mp 3468 1506 3944
intro 3945
dne 3946
intro 3947
= 70 260
imp 3949 89
all 3950
imp 3951 89
imp 3469 89
imp 3952 3469
imp 3469 3952
imp 3955 89
imp 3954 3956
imp 329 1388
all 3958
imp 806 737
all 3960
= 59 726
imp 3962 89
all 3963
imp 3964 89
imp 3965 325
imp 325 3965
imp 3967 89
imp 3966 3968
imp 3969 89
imp 3961 3970
imp 732 317
imp 806 3972
all 3973
= 59 1422
imp 3975 89
all 3976
imp 3977 89
imp 3978 806
imp 806 3978
imp 3980 89
imp 3979 3981
imp 3982 89
imp 3974 3983
all 3984
spec 1398 17 1506
spec 3985 17 3986
spec 3971 5 3987
mp 3567 1506 1506
intro 3989
intro 3990
mp 3569 1506 3991
intro 3992
dne 3993
spec 3566 1 3994
mp 329 3995 1506
mp 771 3996 1506
subst 736 1 17 3997 1506
mp 1314 1506 3998
intro 3999
dne 4000
intro 4001
intro 4002
gen 4003
mp 3959 3988 4004
mp 3954 1506 1506
intro 4006
intro 4007
mp 3957 4005 4008
intro 4009
dne 4010
mp 3952 4011 1506
mp 3469 1506 4012
intro 4013
mp 3469 1506 1506
intro 4015
mp 3953 4014 4016
intro 4017
dne 4018
intro 4019
* 726 1
= 4021 260
imp 4022 89
all 4023
imp 4024 89
= 70 726
imp 4026 89
all 4027
imp 4028 89
= 456 3243
imp 4030 89
all 4031
imp 4032 89
* 3243 1
= 4034 5
imp 4035 89
all 4036
imp 4037 89
imp 4038 505
imp 4033 4039
imp 3351 89
= 558 5
imp 4042 89
all 4043
imp 4044 89
imp 484 4045
imp 4041 4046
all 4047
spec 854 5 1506
spec 4048 260 4049
spec 4040 249 4050
= 70 142
imp 4052 89
all 4053
imp 4054 89
= 456 530
imp 4056 89
all 4057
imp 4058 89
imp 1310 4059
= 558 69
imp 4061 89
all 4062
imp 4063 89
imp 4041 4064
all 4065
spec 1047 5 1506
spec 4066 127 4067
spec 4060 127 4068
mp 4055 4069 1506
mp 4029 4051 4070
mp 4025 4071 1506
mp 3952 4020 4072
mp 3469 3948 4073
mp 1102 1506 4074
intro 4075
gen 4076
mp 328 1506 4077
intro 4078
dne 4079
intro 4080
mp 3460 1506 3329
intro 4082
dne 4083
mp 329 4081 4084
intro 4085
mp 813 1506 1506
intro 4087
intro 4088
mp 3460 1506 4089
intro 4090
dne 4091
mp 813 4086 4092
intro 4093
mp 3461 4094 1506
mp 497 1506 4095
intro 4096
gen 4097
mp 3463 3465 4098
intro 4099
dne 4100
mp 484 1506 4101
intro 4102
subst 1011 5 51 1506 3599
spec 97 1 1506
subst 806 51 5 4104 4105
mp 484 1506 4106
intro 4107
mp 924 4103 4108
intro 4109
dne 4110
mp 484 1506 4111
intro 4112
= 48 250
imp 4114 89
all 4115
imp 4116 89
* 5 0
= 4118 1
spec 482 0 1506
= 3593 1
spec 302 1 1506
mp 292 4122 1506
refl 1
law 4124
subst 807 1 0 4123 4125
mul0 5
law 4127
subst 4121 0 1 4126 4128
mp 4119 4120 4129
intro 4130
intro 4131
spec 832 252 1506
mp 4117 4133 1506
mp 292 4132 4134
intro 4135
= 59 249
imp 4137 89
all 4138
imp 4139 89
= 249 1
mul0 0
law 4142
= 252 246
refl 246
law 4145
subst 4144 0 5 3600 4146
subst 4141 246 0 4143 4147
subst 4140 250 0 4148 1506
mp 4117 4136 4149
mp 484 1506 4150
intro 4151
mp 834 4113 4152
intro 4153
dne 4154
intro 4155
gen 4156
intro 4157
imp 1136 1401
spec 4159 1 1506
imp 136 201
imp 635 4161
spec 3447 5 3448
spec 4162 17 4163
mp 618 4164 1506
= 184 412
imp 4166 89
all 4167
imp 4168 89
= 980 6
imp 4170 89
all 4171
imp 4172 89
imp 4173 136
spec 797 5 1506
spec 4174 17 4175
mp 4169 4176 1506
mp 1282 4165 4177
mp 434 4160 4178
intro 4179
gen 4180
mp 3403 4158 4181
intro 4182
gen 4183
intro 4184
gen 4185
mp 3422 3459 4186
mp 3404 3419 4187
mp 1402 3401 4188
intro 4189
imp 1338 806
imp 806 1338
imp 4192 89
imp 4191 4193
= 59 1641
imp 4195 89
all 4196
imp 4197 89
imp 4198 329
imp 329 4198
imp 4200 89
imp 4199 4201
imp 4202 89
imp 3961 4203
imp 3481 325
imp 325 3481
imp 4206 89
imp 4205 4207
imp 4208 89
imp 1374 4209
all 4210
spec 1386 5 1506
spec 4211 17 4212
spec 4204 1 4213
mp 1390 4214 1506
mp 4191 1506 1506
intro 4216
intro 4217
mp 4194 4215 4218
intro 4219
dne 4220
subst 484 69 1954 2091 1506
mp 1338 4221 4222
intro 4223
mp 1391 1506 4224
subst 3605 69 1954 2091 3607
= 70 163
imp 4227 89
all 4228
imp 4229 89
imp 3469 4230
spec 1047 1 1506
spec 1046 5 4232
spec 4231 17 4233
mp 806 4234 1506
subst 484 1954 69 4226 4235
intro 4236
mp 1392 4225 4237
intro 4238
intro 4239
gen 4240
gen 4241
gen 4242
mp 1399 4190 4243
intro 4244
* 17 51
spec 53 17 1506
= 59 163
imp 4248 89
all 4249
imp 4250 89
imp 329 1360
imp 806 4252
all 4253
imp 4254 89
imp 1356 4255
imp 4256 89
imp 4257 89
imp 97 4258
imp 4259 89
= 55 127
imp 4261 89
all 4262
imp 4263 89
imp 325 1360
imp 329 4265
all 4266
imp 4267 89
imp 4264 4268
imp 4269 89
imp 4270 89
imp 1356 4271
imp 4272 89
= 59 1189
imp 4274 89
all 4275
imp 4276 89
* 142 51
= 59 4278
imp 4279 89
all 4280
imp 4281 89
imp 4277 4282
imp 3481 4283
imp 4273 4284
= 55 142
imp 4286 89
all 4287
imp 4288 89
imp 736 1360
imp 325 4290
all 4291
imp 4292 89
imp 4289 4293
imp 4294 89
imp 4295 89
imp 4264 4296
imp 4297 89
= 59 4246
imp 4299 89
all 4300
imp 4301 89
imp 1333 4302
imp 1338 4303
imp 4298 4304
all 4305
imp 732 325
imp 736 4307
all 4308
imp 4309 89
imp 1310 4310
imp 4311 89
imp 4312 89
imp 1314 4313
imp 4314 89
imp 1328 1338
imp 1333 4316
imp 4315 4317
all 4318
all 4319
spec 1345 1 1506
spec 1344 5 4321
spec 4320 51 4322
spec 4306 17 4323
spec 4285 1 4324
spec 1371 1 1506
spec 1370 5 4326
mp 1374 4327 1506
mp 4260 4325 4328
= 265 70
spec 4249 17 1506
subst 3812 70 265 2227 3814
mp 4330 4331 4332
intro 4333
mp 4251 4329 4334
mp 1378 4335 1506
subst 484 4246 17 4247 4336
intro 4337
mp 1379 1506 4338
= 70 556
imp 4340 89
all 4341
imp 4342 89
imp 4055 4343
spec 1046 17 4232
spec 4344 5 4345
mp 329 4346 1506
intro 4347
mp 1380 4339 4348
intro 4349
intro 4350
gen 4351
gen 4352
gen 4353
mp 1387 4245 4354
intro 4355
spec 97 5 1506
mp 1356 1506 4357
mp 97 1506 4105
spec 1348 1 1506
spec 1347 51 4360
spec 331 1 1506
mp 329 4362 1506
mp 806 4363 1506
mp 317 4361 4364
intro 4365
intro 4366
gen 4367
mp 1363 4359 4368
intro 4369
mp 1366 4358 4370
intro 4371
intro 4372
gen 4373
gen 4374
mp 1372 4356 4375
intro 4376
spec 92 5 1506
subst 505 5 1 1506 4378
intro 4379
gen 4380
gen 4381
mp 1349 4377 4382
intro 4383
= 59 1674
imp 4385 89
all 4386
imp 4387 89
= 59 1643
imp 4389 89
all 4390
imp 4391 89
= 59 1769
imp 4393 89
all 4394
imp 4395 89
= 59 1672
imp 4397 89
all 4398
imp 4399 89
imp 4400 806
imp 4396 4401
all 4402
imp 4403 89
imp 4392 4404
imp 4405 89
imp 4406 89
imp 4388 4407
imp 4408 89
imp 4409 89
all 4410
v n8
* 529 4412
= 59 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 1077
all 4418
imp 4419 89
imp 806 4420
imp 4421 89
imp 4422 89
imp 4396 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
spec 1290 1957 1506
spec 4428 2107 4429
= 70 1641
imp 4431 89
all 4432
imp 4433 89
= 456 1643
imp 4435 89
all 4436
imp 4437 89
= 456 1674
imp 4439 89
all 4440
imp 4441 89
mp 4406 1506 1506
intro 4443
intro 4444
mp 4408 1506 4445
intro 4446
dne 4447
mp 4403 1506 1506
intro 4449
intro 4450
mp 4405 4448 4451
intro 4452
dne 4453
spec 4402 17 4454
= 1324 1324
spec 4440 529 1506
refl 1324
law 4458
mp 4456 4457 4459
intro 4460
mp 4442 4455 4461
= 1329 1329
spec 4436 142 1506
refl 1329
law 4465
mp 4463 4464 4466
intro 4467
mp 4438 4462 4468
= 456 1676
imp 4470 89
all 4471
imp 4472 89
= 70 1676
imp 4474 89
all 4475
imp 4476 89
imp 505 4045
imp 1102 4478
= 533 17
imp 4480 89
all 4481
imp 4482 89
= 533 5
imp 4484 89
all 4485
imp 4486 89
imp 484 4487
imp 4483 4488
all 4489
spec 854 17 1506
spec 4490 5 4491
spec 4479 1641 4492
= 456 1672
imp 4494 89
all 4495
imp 4496 89
= 456 1769
imp 4498 89
all 4499
imp 4500 89
= 59 1719
imp 4502 89
all 4503
imp 4504 89
imp 4505 329
imp 4417 4506
= 70 1672
imp 4508 89
all 4509
imp 4510 89
all 4507
imp 4512 89
imp 4511 4513
= 70 1769
imp 4515 89
all 4516
imp 4517 89
imp 4514 89
imp 4519 89
imp 4518 4520
mp 4519 1506 1506
intro 4522
intro 4523
mp 4521 1506 4524
intro 4525
dne 4526
mp 4512 1506 1506
intro 4528
intro 4529
mp 4514 4527 4530
intro 4531
dne 4532
spec 4507 17 4533
mp 4501 4534 1506
mp 4497 4535 1506
mp 497 4493 4536
= 59 1818
imp 4538 89
all 4539
imp 4540 89
= 2150 689
imp 4542 89
all 4543
imp 4544 89
imp 484 4545
all 4546
spec 1299 127 1506
spec 4547 1 4548
spec 3492 142 4549
= 59 1718
imp 4551 89
all 4552
imp 4553 89
= 59 4412
imp 4555 89
all 4556
imp 4557 89
imp 4554 732
imp 4558 4559
= 533 688
imp 4561 89
all 4562
imp 4563 89
all 4560
imp 4565 89
imp 4564 4566
= 533 1718
imp 4568 89
all 4569
imp 4570 89
imp 4567 89
imp 4572 89
imp 4571 4573
mp 4572 1506 1506
intro 4575
intro 4576
mp 4574 1506 4577
intro 4578
dne 4579
mp 4565 1506 1506
intro 4581
intro 4582
mp 4567 4580 4583
intro 4584
dne 4585
spec 4560 1 4586
= 2351 1769
imp 4588 89
all 4589
imp 4590 89
imp 1242 89
imp 3590 89
imp 3491 484
imp 4593 4594
= 529 0
imp 4596 89
imp 4545 484
imp 4597 4598
all 4599
spec 1305 127 1506
spec 4600 1 4601
spec 4595 688 4602
mp 4592 4603 1506
= 1 556
refl 456
law 4606
subst 4605 456 5 1506 4607
mp 4518 1506 1506
intro 4609
intro 4610
mp 4521 1506 4611
intro 4612
dne 4613
subst 4417 5 456 4608 4614
mp 4591 4604 4615
mp 4554 4587 4616
= 2351 1672
imp 4618 89
all 4619
imp 4620 89
spec 4595 529 4602
mp 4592 4622 1506
mp 4511 1506 1506
intro 4624
intro 4625
mp 4514 4527 4626
intro 4627
dne 4628
subst 4505 5 456 4608 4629
mp 4621 4623 4630
mp 732 4617 4631
mp 736 4550 4632
subst 4541 456 5 1506 4633
mp 4477 4537 4634
mp 4473 1506 4635
intro 4636
gen 4637
mp 504 4469 4638
intro 4639
dne 4640
mp 4434 1506 4641
intro 4642
gen 4643
mp 4411 4430 4644
intro 4645
dne 4646
mp 1338 1506 4647
intro 4648
= 1 1334
= 263 0
spec 49 17 1506
subst 4651 0 5 3600 4652
refl 1954
law 4654
subst 4650 1954 0 4653 4655
spec 102 1 1506
subst 484 0 1954 4656 4657
mp 1338 1506 4658
intro 4659
mp 834 4649 4660
intro 4661
dne 4662
intro 4663
intro 4664
intro 4665
gen 4666
gen 4667
gen 4668
gen 4669
gen 4670
mp 1346 4384 4671
intro 4672
spec 495 1 1506
= 142 208
imp 4675 89
all 4676
spec 213 127 1506
mp 4592 4678 1506
= 163 17
* 163 208
= 4681 235
* 161 208
* 127 208
= 4683 4684
= 161 127
imp 4685 4686
* 1419 208
= 4688 236
= 1419 5
imp 4689 4690
all 4691
spec 244 163 1506
spec 4692 17 4693
spec 4687 1 4694
= 2491 456
= 2485 1
* 1189 5
* 1627 17
= 4699 1
subst 4700 161 1329 1978 1506
= 1 4699
= 4699 265
refl 4698
law 4704
subst 4703 1189 1641 2024 4705
subst 4700 2467 1647 2511 4706
subst 4702 4698 1647 4707 4705
subst 4697 2480 1647 2483 2489
subst 4697 1647 4698 4708 4709
subst 4697 4698 1329 4701 4710
subst 4696 142 208 1506 4711
mp 4682 4695 4712
mp 4680 1506 4713
intro 4714
gen 4715
mp 4677 4679 4716
intro 4717
dne 4718
mp 481 4674 4719
intro 4720
mp 497 1506 4721
intro 4722
gen 4723
mp 1295 1506 4724
intro 4725
dne 4726
intro 4727
intro 4728
gen 4729
gen 4730
gen 4731
mp 1306 4673 4732
intro 4733
= 3482 161
imp 4735 89
all 4736
imp 4737 89
spec 4736 1 1506
= 4698 1
* 142 163
= 4741 558
refl 2534
law 4743
subst 4742 70 5 1506 4744
= 1 4741
= 4741 1
* 127 265
= 2901 1
= 2910 59
spec 2081 17 2082
refl 3920
law 4752
subst 4750 1137 1334 4751 4753
* 263 17
spec 2341 17 2342
* 456 17
= 2918 263
refl 4757
law 4759
subst 4758 456 263 2083 4760
= 1 2918
spec 2353 17 2356
subst 4762 4757 4748 4763 4760
subst 4749 4757 4755 4761 4764
subst 4749 4755 3920 4756 4765
subst 4749 3920 3865 4754 4766
subst 4742 70 265 2227 4744
subst 4747 4748 3865 4767 4768
subst 4746 2534 3865 4769 4744
= 2467 1
* 17 263
= 2477 1
* 265 127
spec 2386 127 2387
* 70 127
= 2484 2028
refl 4776
law 4778
subst 4777 70 265 2227 4779
= 1 2484
spec 1988 127 2398
subst 4781 4776 4772 4782 4779
subst 4773 4776 4774 4780 4783
subst 4773 4774 3865 4775 4784
= 2499 456
refl 2523
law 4787
subst 4786 456 263 2083 4788
= 3044 3070
spec 2396 127 2397
spec 4790 1 4791
subst 4771 2523 4772 4789 4792
subst 4771 4772 3865 4785 4793
= 4698 64
refl 1292
law 4796
subst 4795 1137 1334 4751 4797
subst 4740 2522 3865 4794 4798
subst 4740 3865 2534 4770 4799
subst 4740 2534 163 4745 4800
mp 1293 4739 4801
intro 4802
mp 4738 1506 4803
intro 4804
gen 4805
mp 483 1506 4806
intro 4807
dne 4808
intro 4809
gen 4810
gen 4811
gen 4812
mp 1300 4734 4813
intro 4814
= 128 127
imp 4816 89
all 4817
imp 4818 89
imp 736 1077
all 4820
imp 4821 89
imp 806 4822
imp 4823 89
imp 4824 89
imp 325 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4819 4830
= 25 142
imp 4832 89
all 4833
imp 4834 89
imp 4835 1285
all 4836
spec 1288 5 1506
spec 4837 5 4838
spec 4831 1 4839
mp 3519 4840 3619
gen 4841
gen 4842
mp 1291 4815 4843
intro 4844
= 25 412
imp 4846 89
all 4847
imp 4848 89
imp 4849 1285
all 4850
all 4851
imp 1288 4852
all 4853
= 25 0
imp 4855 89
all 4856
imp 4857 89
imp 4858 1285
all 4859
all 4860
ind 1288
imp 329 1049
all 4863
imp 4864 89
imp 92 4865
imp 4866 89
imp 4867 89
imp 806 4868
imp 4869 89
spec 1283 1 1506
= 70 17
imp 4872 89
all 4873
imp 4874 89
imp 329 329
imp 806 4876
all 4877
imp 4878 89
imp 4875 4879
imp 4880 89
imp 4881 89
imp 484 4882
imp 4883 89
spec 492 5 1506
mp 4858 4885 1506
subst 1011 5 0 4886 3599
spec 1057 1 1506
subst 4884 0 5 4887 4888
mp 4870 4871 4889
intro 4890
intro 4891
gen 4892
gen 4893
mp 4861 4862 4894
imp 449 807
= 457 17
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 434 4901
imp 4902 89
imp 455 4903
imp 4904 89
imp 4896 4905
imp 4906 89
imp 4907 89
all 4908
spec 1075 1 1506
spec 1074 5 4910
imp 1272 89
all 4912
imp 4913 89
imp 1125 89
all 4915
= 8 142
imp 4917 89
all 4918
imp 4919 89
= 25 529
imp 4921 89
all 4922
imp 4923 89
imp 4924 1285
= 25 688
imp 4926 89
all 4927
imp 4928 89
imp 4929 1285
all 4930
spec 4931 1 1506
spec 4925 17 4932
= 7 939
imp 4934 89
all 4935
imp 4936 89
spec 797 1 1506
spec 796 127 4938
= 128 939
imp 4940 89
all 4941
imp 4942 89
= 143 5
imp 4944 89
all 4945
imp 4946 89
imp 4947 201
imp 1252 4948
spec 3447 17 3448
spec 4949 412 4950
mp 4904 1506 1506
intro 4952
intro 4953
mp 4906 1506 4954
intro 4955
dne 4956
imp 3661 89
= 2 127
imp 4959 89
all 4960
imp 4961 89
spec 3585 17 3586
spec 112 17 1506
mp 4962 4963 4964
subst 206 0 17 1506 3613
mp 449 1506 4966
intro 4967
mp 4958 4965 4968
mp 455 4957 4969
mp 434 1506 1506
intro 4971
intro 4972
mp 4902 4970 4973
intro 4974
dne 4975
mp 434 4951 4976
mp 4943 4977 1506
mp 4937 4939 4978
mp 4920 4933 4979
imp 732 1109
all 4981
imp 4982 89
imp 325 4983
imp 4984 89
imp 4985 89
imp 736 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
spec 4989 1 1506
= 17 127
imp 3590 4993
= 275 529
imp 4995 89
all 4996
imp 4997 89
+ 533 127
= 4999 142
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
imp 1188 5004
imp 5005 89
imp 4998 5006
imp 5007 89
imp 4994 5008
imp 5009 89
imp 732 806
imp 325 5011
all 5012
imp 5013 89
imp 736 5014
imp 5015 89
imp 5016 89
imp 329 5017
imp 5018 89
imp 5019 4988
imp 5010 5020
imp 4596 740
= 275 688
imp 5023 89
all 5024
imp 5025 89
= 184 688
imp 5027 89
all 5028
imp 5029 89
+ 691 17
= 5031 529
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 5030 5036
imp 5037 89
imp 5026 5038
imp 5039 89
imp 5022 5040
imp 5041 89
imp 4554 806
imp 329 5043
all 5044
imp 5045 89
imp 732 5046
imp 5047 89
imp 5048 89
imp 806 5049
imp 5050 89
imp 4554 5011
all 5052
imp 5053 89
imp 736 5054
imp 5055 89
imp 5056 89
imp 732 5057
imp 5058 89
imp 5051 5059
imp 5042 5060
all 5061
= 688 0
imp 5063 1243
= 275 1718
imp 5065 89
all 5066
imp 5067 89
= 184 1718
imp 5069 89
all 5070
imp 5071 89
+ 2208 17
= 5073 127
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 5072 5078
imp 5079 89
imp 5068 5080
imp 5081 89
imp 5064 5082
imp 5083 89
imp 4558 806
imp 329 5085
all 5086
imp 5087 89
imp 4554 5088
imp 5089 89
imp 5090 89
imp 806 5091
imp 5092 89
imp 4558 1086
all 5094
imp 5095 89
imp 329 5096
imp 5097 89
imp 5098 89
imp 4554 5099
imp 5100 89
imp 5093 5101
imp 5084 5102
all 5103
all 5104
spec 1277 127 1506
spec 5105 17 5106
spec 5062 5 5107
spec 5021 1 5108
mp 1264 5109 1506
mp 1125 5110 1506
mp 1272 4992 5111
intro 5112
mp 4991 1506 5113
intro 5114
gen 5115
mp 4916 4980 5116
intro 5117
dne 5118
mp 4914 1506 5119
intro 5120
gen 5121
mp 4909 4911 5122
intro 5123
dne 5124
mp 1285 1506 5125
intro 5126
subst 4884 0 5 3600 4888
mp 4870 4871 5128
intro 5129
mp 1285 1506 5130
intro 5131
mp 834 5127 5132
intro 5133
dne 5134
intro 5135
gen 5136
gen 5137
intro 5138
gen 5139
mp 4854 4895 5140
mp 1289 4845 5141
intro 5142
imp 736 5011
all 5144
imp 5145 89
imp 736 5146
imp 5147 89
imp 5148 89
imp 325 5149
imp 5150 89
imp 5151 4988
imp 732 1077
all 5153
imp 5154 89
imp 806 5155
imp 5156 89
imp 5157 89
imp 736 5158
imp 5159 89
imp 329 5011
all 5161
imp 5162 89
imp 736 5163
imp 5164 89
imp 5165 89
imp 806 5166
imp 5167 89
imp 5160 5168
all 5169
spec 1097 17 1506
spec 5170 127 5171
spec 5152 1 5172
+ 142 533
= 642 5174
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
+ 142 689
+ 529 691
= 5182 5183
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5019 5151
imp 5190 5191
+ 529 2153
+ 127 2208
= 5193 5194
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 736 5043
all 5202
imp 5203 89
imp 732 5204
imp 5205 89
imp 5206 89
imp 325 5207
imp 5208 89
imp 5209 5051
imp 5201 5210
all 5211
* 4412 5
+ 142 5213
* 4412 1
+ 127 5215
= 5214 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 325 5085
all 5224
imp 5225 89
imp 4554 5226
imp 5227 89
imp 5228 89
imp 329 5229
imp 5230 89
imp 5231 5093
imp 5223 5232
all 5233
all 5234
spec 1130 127 1506
spec 5235 5 5236
spec 5212 17 5237
spec 5192 1 5238
imp 3590 450
+ 533 5
= 5241 142
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 1198 5246
imp 5247 89
imp 4998 5248
imp 5249 89
imp 5240 5250
imp 5251 89
+ 17 689
= 5253 5183
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5252 5260
imp 306 3811
= 1060 529
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
imp 618 5267
imp 5268 89
imp 279 5269
imp 5270 89
imp 5262 5271
imp 5272 89
+ 688 456
= 516 5274
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5273 5281
all 5282
spec 1240 17 1506
spec 5283 127 5284
spec 5261 5 5285
mp 1264 5286 1506
mp 5181 5239 5287
mp 1125 5288 1506
mp 1117 5173 5289
intro 5290
intro 5291
gen 5292
gen 5293
gen 5294
gen 5295
mp 1278 5143 5296
intro 5297
imp 449 206
+ 163 1
= 5300 142
imp 5301 89
imp 1136 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 455 5307
imp 5308 89
imp 5299 5309
imp 5310 89
imp 5311 89
all 5312
= 435 529
imp 5314 89
imp 434 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 279 5320
imp 5321 89
imp 1155 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
spec 1163 17 1506
spec 5327 5 5328
+ 529 558
= 557 5330
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
spec 5335 1 1506
+ 5 70
+ 127 3593
= 5339 5340
spec 1232 0 1506
= 516 1
+ 163 17
= 5344 1
+ 142 3596
= 1 5346
= 5346 1
+ 127 0
add0 127
law 5350
= 5346 143
refl 5340
law 5353
subst 5352 3593 0 3595 5354
subst 5348 5349 127 5351 5355
subst 5347 5340 127 5356 5354
= 5 127
imp 449 5358
+ 456 17
= 5360 142
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 635 5365
imp 5366 89
imp 455 5367
imp 5368 89
imp 5359 5369
imp 5370 89
imp 1242 306
= 162 529
imp 5373 89
imp 1198 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 1248 5379
imp 5380 89
imp 5372 5381
imp 5382 89
imp 1242 3811
+ 558 5
= 5385 529
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
imp 1136 5390
imp 5391 89
imp 1248 5392
imp 5393 89
imp 5384 5394
imp 5395 89
imp 5396 5301
imp 5383 5397
imp 3590 306
+ 1422 1
= 5400 688
imp 5401 89
imp 3509 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 4998 5407
imp 5408 89
imp 5399 5409
imp 5410 89
imp 3590 3929
= 5241 688
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
imp 1198 5417
imp 5418 89
imp 4998 5419
imp 5420 89
imp 5412 5421
imp 5422 89
imp 5423 1200
imp 5411 5424
all 5425
= 1138 1718
imp 5427 89
imp 1136 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 455 5433
imp 5434 89
imp 1132 5435
imp 5436 89
= 1 688
imp 449 5438
= 457 1718
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
imp 434 5444
imp 5445 89
imp 455 5446
imp 5447 89
imp 5439 5448
imp 5449 89
= 435 688
imp 5450 5451
imp 5437 5452
all 5453
all 5454
spec 1228 127 1506
spec 5455 17 5456
spec 5426 1 5457
spec 5398 5 5458
mp 5311 5459 1506
mp 5371 5460 1506
subst 5345 127 5340 5357 5461
+ 265 5
= 1 5344
= 5344 42
refl 1060
law 5466
subst 5465 70 265 2227 5467
subst 5464 1060 5463 5468 5467
+ 5 265
spec 1592 265 1593
= 516 25
refl 5339
law 5473
subst 5472 70 265 2227 5474
subst 5343 5470 5463 5471 5475
subst 5343 5463 1060 5469 5476
subst 5343 1060 5340 5462 5477
mp 5341 5342 5478
intro 5479
mp 1234 5338 5480
intro 5481
mp 5337 1506 5482
intro 5483
gen 5484
mp 5313 5329 5485
intro 5486
dne 5487
intro 5488
gen 5489
gen 5490
gen 5491
mp 1241 5298 5492
intro 5493
imp 1242 449
+ 1189 1
= 5496 529
imp 5497 89
imp 1198 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 1248 5503
imp 5504 89
imp 5495 5505
imp 5506 89
imp 5396 1142
imp 5507 5508
imp 1248 5509
imp 5423 1203
imp 5411 5511
imp 4998 5512
all 5513
imp 5451 89
imp 434 5515
imp 5516 89
imp 5450 5517
imp 5437 5518
imp 455 5519
all 5520
all 5521
spec 1222 127 1506
spec 5522 17 5523
spec 5514 5 5524
spec 5510 1 5525
mp 455 5526 4969
mp 1149 5527 1506
mp 468 5528 1506
mp 436 1506 1506
intro 5530
intro 5531
mp 438 5529 5532
intro 5533
dne 5534
mp 436 1506 5535
intro 5536
+ 1137 5
= 5538 1
mp 451 1506 1506
intro 5540
intro 5541
mp 467 1506 5542
intro 5543
dne 5544
mp 449 5545 1506
= 5538 13
= 1137 265
subst 5548 17 0 1506 3607
subst 3592 1449 0 1582 5549
refl 435
law 5551
subst 5547 69 0 5550 5552
subst 5539 2 1 1572 5553
subst 5539 1 127 5546 5554
mp 436 1506 5555
intro 5556
mp 1301 5537 5557
intro 5558
dne 5559
intro 5560
intro 5561
gen 5562
gen 5563
gen 5564
gen 5565
mp 1229 5494 5566
intro 5567
mp 1146 1506 1506
intro 5569
intro 5570
mp 1148 1506 5571
intro 5572
dne 5573
mp 455 5574 1506
= 5538 142
imp 5576 89
imp 1252 5577
imp 5578 89
= 1253 529
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
imp 1252 5584
imp 5585 89
imp 1188 5581
imp 5587 89
+ 1627 1
= 5589 688
imp 5590 89
imp 3509 5591
imp 5592 89
= 127 1
imp 1243 89
imp 5594 5595
+ 1189 5
= 5597 529
imp 5598 89
imp 3505 5599
imp 5600 89
= 980 688
imp 5602 89
all 5603
imp 5604 89
+ 1627 17
= 5606 688
imp 5607 89
imp 5605 5608
imp 5609 89
+ 530 1
= 5611 688
imp 5612 89
imp 3509 5613
imp 5614 89
= 142 5
imp 5616 1206
imp 5617 89
imp 5615 5618
imp 5610 5619
= 940 1718
imp 5621 89
all 5622
imp 5623 89
* 688 529
+ 5625 127
= 5626 1718
imp 5627 89
imp 5624 5628
imp 5629 89
= 7 1718
imp 5631 89
all 5632
imp 5633 89
+ 689 1
= 5635 1718
imp 5636 89
imp 5634 5637
imp 5638 89
= 529 5
imp 5594 89
imp 5640 5641
imp 5642 89
imp 5639 5643
imp 5630 5644
all 5645
= 980 4412
imp 5647 89
all 5648
imp 5649 89
* 1718 688
+ 5651 17
= 5652 4412
imp 5653 89
imp 5650 5654
imp 5655 89
= 7 4412
imp 5657 89
all 5658
imp 5659 89
+ 2153 1
= 5661 4412
imp 5662 89
imp 5660 5663
imp 5664 89
= 688 5
imp 5666 1206
imp 5667 89
imp 5665 5668
imp 5656 5669
all 5670
all 5671
v n9
= 980 5673
imp 5674 89
all 5675
imp 5676 89
* 4412 127
+ 5678 17
= 5679 5673
imp 5680 89
imp 5677 5681
imp 5682 89
= 7 5673
imp 5684 89
all 5685
imp 5686 89
+ 5213 1
= 5688 5673
imp 5689 89
imp 5687 5690
imp 5691 89
imp 5692 1208
imp 5683 5693
all 5694
all 5695
all 5696
v n10
= 1190 5698
imp 5699 89
imp 1188 5700
imp 5701 89
= 1199 5698
imp 5703 89
imp 1198 5704
imp 5705 89
imp 5706 1208
imp 5702 5707
all 5708
all 5709
all 5710
all 5711
spec 1215 529 1506
spec 5712 142 5713
spec 5697 127 5714
spec 5672 5 5715
spec 5646 1 5716
spec 5620 17 5717
mp 5601 5718 1506
mp 5588 5719 1506
mp 1243 1506 1506
intro 5721
intro 5722
mp 5596 5720 5723
intro 5724
dne 5725
subst 5593 5 17 5726 1506
intro 5727
mp 1188 1506 1506
mp 5580 5729 1506
intro 5730
mp 5588 5728 5731
mp 1194 1506 5732
intro 5733
gen 5734
mp 5582 1506 5735
intro 5736
dne 5737
intro 5738
mp 5583 1506 1506
intro 5740
intro 5741
mp 5585 1506 5742
intro 5743
dne 5744
mp 5583 5739 5745
intro 5746
mp 1252 1506 1506
intro 5748
intro 5749
mp 5585 1506 5750
intro 5751
dne 5752
mp 1252 5747 5753
intro 5754
imp 1242 740
imp 1248 5586
imp 5757 89
imp 5756 5758
mp 5757 1506 1506
intro 5760
intro 5761
mp 5759 1506 5762
intro 5763
dne 5764
mp 1248 5765 1506
mp 5586 5755 5766
intro 5767
mp 1139 1506 1506
intro 5769
intro 5770
mp 1141 1506 5771
intro 5772
dne 5773
mp 1139 5768 5774
intro 5775
mp 1136 1506 1506
intro 5777
intro 5778
mp 1141 1506 5779
intro 5780
dne 5781
mp 1136 5776 5782
intro 5783
mp 1142 5784 1506
mp 5579 1506 5785
intro 5786
gen 5787
mp 1144 5575 5788
intro 5789
dne 5790
intro 5791
intro 5792
intro 5793
gen 5794
gen 5795
gen 5796
gen 5797
mp 1223 5568 5798
intro 5799
= 529 208
imp 5801 89
all 5802
spec 410 142 1506
= 275 412
imp 5805 89
all 5806
imp 5807 89
= 275 939
imp 5809 89
all 5810
imp 5811 89
= 940 5
imp 5813 89
all 5814
imp 5815 89
imp 5816 283
imp 5812 5817
spec 3673 183 3674
spec 5818 142 5819
imp 112 315
spec 190 0 1506
spec 5821 17 5822
mp 4962 5823 4964
mp 5808 5820 5824
intro 5729
intro 5826
mp 1193 1506 5827
intro 5828
dne 5829
mp 1188 5825 5830
mp 4998 5804 5831
= 142 17
imp 1204 89
imp 5833 5834
imp 5835 89
= 940 6
imp 5837 89
all 5838
imp 5839 89
* 208 142
+ 5841 127
= 5842 688
imp 5843 89
imp 5840 5844
imp 5845 89
* 208 17
+ 5847 5
= 5848 688
imp 5849 89
imp 188 5850
imp 5851 89
= 128 529
imp 5853 89
all 5854
imp 5855 89
+ 529 1
= 5857 127
imp 5858 89
all 5859
imp 5860 89
+ 688 1
= 5862 5
imp 5863 89
all 5864
imp 5865 89
= 8 688
imp 5867 89
all 5868
imp 5869 89
imp 5870 3591
imp 5866 5871
spec 229 142 1506
spec 5872 17 5873
= 980 183
imp 5875 89
all 5876
imp 5877 89
* 6 127
+ 5879 17
= 5880 1718
+ 58 142
= 5882 1718
imp 5883 4920
imp 5881 5884
imp 5878 5885
= 940 412
imp 5887 89
all 5888
imp 5889 89
* 183 5
+ 5891 127
= 5892 4412
* 183 1
+ 5894 529
= 5895 4412
imp 5896 219
imp 5893 5897
imp 5890 5898
all 5899
+ 1165 1
= 5901 939
imp 5902 89
all 5903
imp 5904 89
* 412 5
+ 5906 142
= 5907 5673
+ 417 17
= 5909 5673
imp 5910 219
imp 5908 5911
imp 5905 5912
all 5913
all 5914
= 1171 5698
= 1174 5698
imp 5917 219
imp 5916 5918
imp 1169 5919
all 5920
all 5921
all 5922
v n11
= 1171 5924
= 1174 5924
imp 5926 219
imp 5925 5927
imp 1169 5928
all 5929
all 5930
all 5931
all 5932
spec 1183 688 1506
spec 5933 1 5934
spec 5923 5 5935
spec 5915 127 5936
spec 5900 17 5937
spec 5886 142 5938
mp 188 5939 1506
mp 5849 5940 1506
mp 5843 5941 1506
mp 5861 5874 5942
= 5901 183
imp 5944 89
all 5945
imp 5946 89
* 6 529
+ 5948 142
= 5949 1718
+ 58 17
= 5951 1718
imp 5952 5870
imp 5950 5953
imp 5947 5954
s 688
+ 5956 1
= 5957 412
imp 5958 89
all 5959
imp 5960 89
+ 5891 529
= 5962 4412
+ 5894 127
= 5964 4412
imp 5965 219
imp 5963 5966
imp 5961 5967
all 5968
s 1718
+ 5970 1
= 5971 939
imp 5972 89
all 5973
imp 5974 89
+ 5906 688
= 5976 5673
imp 5977 5911
imp 5975 5978
all 5979
all 5980
spec 5923 127 5935
spec 5981 5 5982
spec 5969 142 5983
spec 5955 17 5984
mp 5840 5985 1506
mp 5843 5986 1506
mp 5849 5987 1506
mp 5856 5943 5988
mp 5833 1506 5989
+ 5841 5
= 5842 5991
+ 1 142
= 5993 42
imp 5994 5833
+ 1 529
= 5996 13
imp 5997 5640
all 5998
spec 46 127 1506
spec 5999 5 6000
spec 5995 5841 6001
= 5949 1
= 1718 1
= 5880 5951
subst 3929 142 17 5989 3931
refl 5848
law 6007
subst 6005 17 142 6006 6008
= 1 5880
subst 6010 5848 688 1506 6008
subst 6004 5848 5991 6009 6011
subst 6003 688 5991 6012 1506
mp 5992 6002 6013
mp 1204 5990 6014
intro 6015
intro 6016
mp 5849 1506 1506
intro 6018
intro 6019
mp 5851 1506 6020
intro 6021
dne 6022
mp 5849 6017 6023
intro 6024
mp 188 1506 1506
intro 6026
intro 6027
mp 5851 1506 6028
intro 6029
dne 6030
mp 188 6025 6031
intro 6032
+ 263 17
= 6034 1718
imp 6035 89
imp 3444 6036
imp 6037 89
subst 6038 529 208 1506 1506
mp 5852 6033 6039
intro 6040
mp 5843 1506 1506
intro 6042
intro 6043
mp 5845 1506 6044
intro 6045
dne 6046
mp 5843 6041 6047
intro 6048
mp 5840 1506 1506
intro 6050
intro 6051
mp 5845 1506 6052
intro 6053
dne 6054
mp 5840 6049 6055
intro 6056
= 5901 5
imp 6058 89
all 6059
imp 6060 89
+ 1975 142
= 6062 1718
imp 6063 89
imp 6061 6064
imp 6065 89
subst 6066 529 208 1506 1506
mp 5846 6057 6067
mp 5836 1506 6068
intro 6069
gen 6070
mp 5803 5832 6071
intro 6072
dne 6073
intro 6074
intro 6075
gen 6076
gen 6077
gen 6078
gen 6079
gen 6080
gen 6081
mp 1216 5800 6082
intro 6083
* 1165 17
+ 6085 142
s 6086
+ 6087 1
= 6088 6086
imp 6089 89
all 6090
imp 6091 89
spec 196 1171 1506
* 1165 5
+ 6094 127
+ 6095 1
= 6096 6086
imp 6097 89
all 6098
imp 6099 89
= 6088 6095
imp 6101 89
all 6102
imp 6103 89
* 5956 127
+ 6105 529
s 6106
+ 6107 1
* 5956 17
+ 6109 142
= 6108 6110
imp 6111 89
all 6112
imp 6113 89
+ 6110 1
= 6115 5
imp 6116 89
all 6117
imp 6118 89
= 6108 5
imp 6120 89
all 6121
imp 6122 89
imp 6119 6123
imp 6114 6124
* 5970 142
+ 6126 688
s 6127
+ 6128 1
= 6129 17
imp 6130 89
all 6131
imp 6132 89
= 6129 5
imp 6134 89
all 6135
imp 6136 89
imp 123 6137
imp 6133 6138
all 6139
s 1171
spec 140 6141 1506
spec 6140 1174 6142
spec 6125 1171 6143
+ 6085 1165
+ 6145 1
= 6146 6095
imp 6147 89
all 6148
imp 6149 89
= 6088 6145
imp 6151 89
all 6152
imp 6153 89
+ 6105 5956
= 6108 6155
imp 6156 89
all 6157
imp 6158 89
+ 6155 1
= 6160 5
imp 6161 89
all 6162
imp 6163 89
imp 6164 6123
imp 6159 6165
+ 1170 939
spec 6140 6167 6142
spec 6166 1174 6168
+ 6085 939
+ 6170 1
= 6171 6145
imp 6172 89
all 6173
imp 6174 89
= 6088 6170
imp 6176 89
all 6177
imp 6178 89
+ 6105 1165
= 6108 6180
imp 6181 89
all 6182
imp 6183 89
+ 6180 1
= 6185 5
imp 6186 89
all 6187
imp 6188 89
imp 6189 6123
imp 6184 6190
+ 1170 412
spec 6140 6192 6142
spec 6191 6167 6193
= 6141 6192
= 6087 1
imp 6196 6123
spec 125 6141 1506
spec 6197 6192 6198
= 1 6170
addS 1170 127
law 6201
refl 6192
law 6203
subst 6200 6192 6141 6202 6204
mp 6195 6199 6205
mp 6179 6194 6206
+ 6085 1
= 6208 6085
imp 6209 89
all 6210
imp 6211 89
+ 6105 1
= 6213 6105
imp 6214 89
all 6215
imp 6216 89
+ 6105 5
= 6185 6218
imp 6219 89
all 6220
imp 6221 89
imp 6061 6222
imp 6217 6223
+ 6126 1
= 6225 6126
imp 6226 89
all 6227
imp 6228 89
+ 6126 17
+ 6230 1
+ 6126 5
= 6231 6232
imp 6233 89
all 6234
imp 6235 89
imp 123 6236
imp 6229 6237
all 6238
s 4412
* 6240 529
+ 6241 1
= 6242 127
imp 6243 89
all 6244
imp 6245 89
+ 6241 17
+ 6247 1
= 6248 150
imp 6249 89
all 6250
imp 6251 89
imp 123 6252
imp 6246 6253
all 6254
all 6255
spec 159 1170 1506
spec 6256 1170 6257
spec 6239 412 6258
spec 6224 939 6259
spec 107 1170 1506
mp 6212 6260 6261
mp 1169 6262 1506
mp 6175 6207 6263
mp 6154 6169 6264
+ 6094 1
= 6266 6095
imp 6267 89
all 6268
imp 6269 89
= 6146 6094
imp 6271 89
all 6272
imp 6273 89
= 6160 6109
imp 6275 89
all 6276
imp 6277 89
+ 6109 1
= 6279 5
imp 6280 89
all 6281
imp 6282 89
imp 6283 6164
imp 6278 6284
+ 6126 5970
+ 6286 1
= 6287 17
imp 6288 89
all 6289
imp 6290 89
= 6287 5
imp 6292 89
all 6293
imp 6294 89
imp 123 6295
imp 6291 6296
all 6297
spec 140 6167 1506
spec 6298 1173 6299
spec 6285 1174 6300
* 1165 183
+ 6302 1
= 6303 6094
imp 6304 89
all 6305
imp 6306 89
= 6146 6302
imp 6308 89
all 6309
imp 6310 89
* 5956 412
= 6160 6312
imp 6313 89
all 6314
imp 6315 89
+ 6312 1
= 6317 5
imp 6318 89
all 6319
imp 6320 89
imp 6321 6164
imp 6316 6322
* 939 6
spec 6298 6324 6299
spec 6323 1173 6325
= 6167 6324
= 6145 1
imp 6328 6164
spec 125 6167 1506
spec 6329 6324 6330
= 1 6302
mulS 939 5
law 6333
refl 6324
law 6335
subst 6332 6324 6167 6334 6336
mp 6327 6331 6337
mp 6311 6326 6338
= 5901 1165
imp 6340 89
all 6341
imp 6342 89
= 5957 5956
imp 6344 89
all 6345
imp 6346 89
* 5956 5
= 6317 6348
imp 6349 89
all 6350
imp 6351 89
imp 3444 6352
imp 6347 6353
= 5971 5970
imp 6355 89
all 6356
imp 6357 89
* 5970 17
+ 6359 1
* 5970 5
= 6360 6361
imp 6362 89
all 6363
imp 6364 89
imp 123 6365
imp 6358 6366
all 6367
+ 6240 1
= 6369 127
imp 6370 89
all 6371
imp 6372 89
* 6240 17
+ 6374 1
= 6375 163
imp 6376 89
all 6377
imp 6378 89
imp 123 6379
imp 6373 6380
all 6381
all 6382
spec 172 939 1506
spec 6383 939 6384
spec 6368 6 6385
spec 6354 1 6386
spec 107 939 1506
mp 6343 6387 6388
mp 201 6389 1506
mp 6307 6339 6390
mp 6274 6301 6391
= 1174 1174
spec 6268 17 1506
refl 1174
law 6395
mp 6393 6394 6396
intro 6397
mp 6270 6392 6398
mp 6150 6265 6399
mp 6104 6144 6400
= 1174 1171
= 6095 1
imp 6403 6119
spec 125 1174 1506
spec 6404 1171 6405
= 1 6086
refl 1171
law 6408
subst 6407 1171 529 1506 6409
subst 6403 529 1171 6410 1506
mp 6402 6406 6411
mp 6100 6401 6412
mp 6092 6093 6413
intro 6414
imp 219 89
spec 620 1 1506
spec 619 5 6417
mp 6416 6418 1506
mp 201 6415 6419
intro 6420
dne 6421
intro 6422
intro 6423
intro 6424
gen 6425
gen 6426
gen 6427
gen 6428
gen 6429
gen 6430
mp 1184 6084 6431
intro 6432
= 435 142
imp 6434 89
imp 434 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 283 6443
spec 447 5 1506
spec 6444 1 6445
spec 3585 1 3586
mp 112 6447 3452
subst 206 0 1 1506 3613
mp 206 1506 6449
intro 6450
mp 3583 6448 6451
mp 283 6446 6452
imp 5313 89
imp 1242 206
imp 1203 89
all 6456
imp 6457 89
imp 1248 6458
imp 6459 89
imp 6455 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
spec 6463 5 1506
imp 1142 5507
imp 1203 5411
all 6468
imp 5517 5437
all 6470
all 6471
spec 1153 127 1506
spec 6472 17 6473
spec 6469 5 6474
spec 6467 1 6475
mp 439 6476 1506
mp 1149 6466 6477
intro 6478
mp 6465 1506 6479
intro 6480
gen 6481
mp 441 1506 6482
intro 6483
dne 6484
mp 6454 1506 6485
intro 6486
gen 6487
mp 444 6453 6488
intro 6489
dne 6490
mp 1162 1506 6491
intro 6492
= 0 0
imp 206 6494
+ 4118 1
= 6496 17
imp 6497 89
imp 618 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
imp 283 6503
imp 6504 89
imp 6495 6505
imp 6506 89
spec 1160 0 1506
intro 3613
mp 6495 1506 6509
spec 3662 1 3663
mp 283 6511 1506
subst 807 1 0 1506 4125
mp 347 6512 6513
intro 6514
dne 6515
intro 6516
mp 6504 6510 6517
intro 6518
mp 6507 6508 6519
intro 6520
mp 1162 1506 6521
intro 6522
mp 207 6493 6523
intro 6524
dne 6525
gen 6526
gen 6527
mp 1164 6433 6528
intro 6529
= 275 183
imp 6531 89
all 6532
imp 6533 89
imp 201 283
imp 6534 6535
spec 3673 208 3674
spec 6536 17 6537
spec 5821 1 5822
mp 112 6539 3452
mp 315 6538 6540
mp 438 1506 4973
intro 6542
dne 6543
mp 434 6541 6544
mp 455 3664 6545
mp 3661 6546 3696
intro 6547
dne 6548
intro 6549
mp 1132 1506 6550
spec 1143 1 1506
mp 439 6552 1506
intro 6553
intro 6554
mp 1146 6551 6555
intro 6556
intro 6557
gen 6558
gen 6559
gen 6560
gen 6561
mp 1154 6530 6562
intro 6563
+ 127 69
+ 0 70
= 6565 6566
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
spec 526 1 1506
spec 525 5 6574
+ 142 69
= 6576 6566
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
+ 142 70
= 6565 6584
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
+ 142 163
+ 529 456
= 6592 6593
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
+ 529 163
+ 17 456
= 6601 6602
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
= 6592 6602
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6609 6616
imp 6600 6617
+ 529 556
= 6619 568
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
= 6619 559
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 566 6633
imp 6626 6634
all 6635
spec 662 1 1506
spec 661 5 6637
spec 6636 17 6638
spec 6618 0 6639
+ 127 70
= 6576 6641
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
= 516 6593
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6609 6655
spec 578 1 1506
spec 577 17 6657
spec 6656 5 6658
= 70 529
imp 6660 89
all 6661
imp 6662 89
= 690 701
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6670 6609
imp 6663 6671
= 456 688
imp 6673 89
all 6674
imp 6675 89
+ 127 2153
+ 17 2208
= 6677 6678
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 6685 566
imp 6676 6686
all 6687
spec 1107 1 1506
spec 1106 127 6689
spec 6688 17 6690
spec 6672 5 6691
mp 1114 1506 1506
intro 6693
intro 6694
mp 1116 1506 6695
intro 6696
dne 6697
mp 1113 6698 3315
intro 6699
dne 6700
mp 325 6692 6701
mp 550 6702 1506
mp 6648 6659 6703
mp 6591 6640 6704
spec 586 1 1506
spec 585 17 6706
mp 1116 1506 3329
intro 6708
dne 6709
mp 329 6707 6710
mp 6583 6705 6711
mp 6573 6575 6712
mp 806 1506 6713
mp 325 1506 6701
imp 732 329
imp 736 6716
all 6717
imp 6718 89
imp 6663 6719
imp 6720 89
imp 6721 89
imp 4055 6722
mp 6721 1506 1506
intro 6724
intro 6725
mp 6723 1506 6726
intro 6727
dne 6728
mp 6718 1506 1506
intro 6730
intro 6731
mp 6720 6729 6732
intro 6733
dne 6734
spec 6717 1 6735
+ 529 69
= 6737 6566
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
spec 525 127 6574
= 6737 6584
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
+ 688 163
= 6753 6593
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
= 6753 6602
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 6609 6767
imp 6760 6768
+ 1718 556
= 6770 568
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
= 6770 559
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 566 6784
imp 6777 6785
all 6786
spec 661 127 6637
spec 6787 17 6788
spec 6769 0 6789
+ 529 70
= 6576 6791
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
spec 6656 127 6658
= 70 688
imp 6800 89
all 6801
imp 6802 89
= 5193 6678
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6810 6609
imp 6803 6811
= 456 1718
imp 6813 89
all 6814
imp 6815 89
+ 127 5213
+ 17 5215
= 6817 6818
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 566
imp 6816 6826
all 6827
spec 1106 142 6689
spec 6828 17 6829
spec 6812 127 6830
mp 736 6831 1506
+ 688 2153
= 6833 6678
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
+ 17 2153
+ 688 2208
= 6841 6842
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 6840 6849
+ 17 5213
= 6851 5216
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6825 6858
all 6859
spec 578 142 1506
spec 6860 127 6861
spec 6850 17 6862
mp 699 6863 1506
mp 5190 6832 6864
mp 6798 6799 6865
mp 6752 6790 6866
mp 329 6707 1506
mp 6583 6867 6868
mp 6744 6745 6869
mp 325 6736 6870
mp 736 6871 1506
intro 6872
intro 6873
gen 6874
mp 1119 6715 6875
intro 6876
mp 1122 6714 6877
intro 6878
intro 6879
intro 6880
gen 6881
gen 6882
gen 6883
gen 6884
mp 1131 6564 6885
intro 6886
+ 127 691
= 5182 6888
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
+ 142 2208
= 5193 6896
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
+ 688 5213
+ 529 5215
= 6904 6905
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
* 1718 1137
+ 529 6913
= 6914 6896
imp 6915 89
all 6916
imp 6917 89
spec 6910 69 1506
* 688 69
+ 142 6920
+ 127 2151
= 6921 6922
spec 6916 70 1506
= 6914 1
* 2142 5
+ 142 6926
* 1718 127
* 6928 17
+ 529 6929
= 6930 1
+ 529 2142
= 6932 1
= 5182 1
+ 127 2150
* 6928 5
+ 142 6936
= 6937 1
* 1 2135
+ 6939 127
* 1718 163
+ 142 6941
= 1 6942
= 6942 1
+ 127 6939
= 143 5993
spec 15 127 1506
spec 6946 6939 6947
= 6942 143
= 6941 1
* 688 265
* 1718 2107
= 6952 1
* 1 2142
* 5 6928
= 6955 59
* 1 1718
= 2208 6957
spec 66 688 1506
spec 6958 17 6959
refl 6954
law 6961
subst 6956 2142 2135 6960 6962
* 2127 17
* 5 1718
* 6965 1
* 5 2208
= 6966 6967
spec 85 688 2034
spec 6968 17 6969
* 691 17
* 2153 127
= 6972 263
spec 6958 1 6959
refl 6971
law 6975
subst 6973 691 2127 6974 6976
= 1 6972
* 5213 1
* 4412 59
= 6979 6980
all 6981
spec 86 688 1506
spec 6982 1 6983
spec 2156 17 6984
subst 6978 6971 6951 6985 6976
subst 6953 6971 6964 6977 6986
subst 6953 6964 6954 6970 6987
subst 6953 6954 6939 6963 6988
= 6941 2208
refl 2151
law 6991
subst 6990 70 265 2227 6992
subst 6950 6951 6939 6989 6993
refl 6922
law 6995
subst 6949 2151 6939 6994 6996
subst 6944 6945 6940 6948 6997
subst 6943 6922 6940 6998 6996
= 6937 143
= 6936 1
* 127 1718
* 7002 5
= 7003 1
* 17 2127
* 127 6965
= 7006 1
* 265 688
spec 2386 688 2387
* 70 688
* 163 1718
= 7011 6957
refl 7010
law 7013
subst 7012 70 265 2227 7014
= 1 7011
spec 1988 688 2398
subst 7016 7010 7005 7017 7014
subst 7007 7010 7008 7015 7018
subst 7007 7008 6939 7009 7019
* 127 2153
= 7021 456
refl 2137
law 7023
subst 7022 691 2127 6974 7024
* 7002 1
* 127 2208
= 7026 7027
spec 2396 688 2397
spec 7028 1 7029
subst 7004 2137 7005 7025 7030
subst 7004 7005 6939 7020 7031
= 6936 64
refl 2150
law 7034
subst 7033 2142 2135 6960 7035
subst 7001 2136 6939 7032 7036
refl 6935
law 7038
subst 7000 2150 6939 7037 7039
subst 6938 6945 6940 6948 7040
subst 6938 6940 6922 6999 7041
+ 142 64
= 5182 7043
= 1 6928
refl 2142
law 7046
subst 7045 2142 529 1506 7047
refl 543
law 7049
subst 7044 529 2142 7048 7050
subst 6934 6935 6922 7042 7051
subst 6933 543 6922 7052 1506
+ 529 265
= 6930 7054
refl 6927
law 7056
subst 7055 2142 529 1506 7057
subst 6931 542 6922 7053 7058
* 5 2135
+ 7060 142
= 1 6930
+ 142 7060
= 5857 5996
spec 15 142 1506
spec 7064 7060 7065
= 6930 5857
= 6929 1
* 2135 5
* 7002 17
= 7070 1
* 17 2179
* 17 1718
* 127 7073
= 7074 1
* 1954 688
spec 2524 688 2525
* 69 688
* 1137 1718
= 7079 6957
refl 7078
law 7081
subst 7080 69 1954 2091 7082
= 1 7079
spec 2535 688 2536
subst 7084 7078 7072 7085 7082
subst 7075 7078 7076 7083 7086
subst 7075 7076 7060 7077 7087
* 17 689
* 1718 17
* 127 7090
= 7091 456
spec 6958 5 6959
refl 7089
law 7094
subst 7092 689 2179 7093 7095
spec 7028 5 7029
subst 7071 7089 7072 7096 7097
subst 7071 7072 7060 7088 7098
= 6929 265
refl 6926
law 7101
subst 7100 2142 2135 6960 7102
subst 7068 7069 7060 7099 7103
subst 7067 6926 7060 7104 7057
subst 6931 7063 7061 7066 7105
subst 7062 6927 7061 7106 7057
= 6914 5857
= 6913 1
* 688 1954
* 1718 1334
= 7111 1
* 5 2142
* 17 6928
= 7114 70
refl 7113
law 7116
subst 7115 2142 2135 6960 7117
* 2179 17
* 7073 1
* 17 2208
= 7120 7121
spec 1989 688 1990
spec 7122 17 7123
* 689 17
* 7090 127
= 7126 263
refl 7125
law 7128
subst 7127 689 2179 7093 7129
= 1 7126
* 7090 1
* 1718 70
= 7132 7133
spec 6982 5 6983
spec 7134 17 7135
subst 7131 7125 7110 7136 7129
subst 7112 7125 7119 7130 7137
subst 7112 7119 7113 7124 7138
subst 7112 7113 7060 7118 7139
= 6913 2208
refl 6920
law 7142
subst 7141 69 1954 2091 7143
subst 7109 7110 7060 7140 7144
refl 6921
law 7146
subst 7108 6920 7060 7145 7147
subst 6925 7063 7061 7066 7148
subst 6925 7061 6927 7107 7149
subst 6925 6927 6922 7059 7150
mp 6923 6924 7151
intro 7152
mp 6918 6919 7153
intro 7154
mp 6912 1506 7155
intro 7156
gen 7157
mp 546 1506 7158
intro 7159
dne 7160
mp 6903 1506 7161
intro 7162
gen 7163
mp 549 1506 7164
intro 7165
dne 7166
mp 6895 1506 7167
intro 7168
gen 7169
mp 1101 1506 7170
intro 7171
dne 7172
intro 7173
intro 7174
gen 7175
gen 7176
gen 7177
gen 7178
mp 1108 6887 7179
intro 7180
mp 1082 1506 1506
intro 7182
intro 7183
mp 1084 1506 7184
intro 7185
dne 7186
mp 806 1506 1506
intro 7188
intro 7189
mp 1081 7187 7190
intro 7191
dne 7192
mp 806 1506 7193
mp 1084 1506 3329
intro 7195
dne 7196
mp 329 1506 7197
imp 325 329
imp 736 7199
all 7200
imp 7201 89
imp 3469 7202
imp 7203 89
imp 7204 89
imp 4055 7205
mp 7204 1506 1506
intro 7207
intro 7208
mp 7206 1506 7209
intro 7210
dne 7211
mp 7201 1506 1506
intro 7213
intro 7214
mp 7203 7212 7215
intro 7216
dne 7217
spec 7200 1 7218
mp 325 7219 1506
mp 329 7220 1506
intro 7221
intro 7222
gen 7223
mp 1088 7198 7224
intro 7225
mp 1091 7194 7226
intro 7227
intro 7228
gen 7229
gen 7230
gen 7231
mp 1098 7181 7232
intro 7233
imp 468 89
all 7235
imp 7236 89
imp 5396 89
all 7238
imp 7239 89
spec 7238 1 1506
imp 1142 5396
imp 1203 5423
all 7243
imp 5517 5450
all 7245
all 7246
spec 472 127 1506
spec 7247 17 7248
spec 7244 5 7249
spec 7242 1 7250
mp 439 7251 1506
mp 468 7241 7252
intro 7253
mp 7240 1506 7254
intro 7255
gen 7256
mp 441 1506 7257
intro 7258
dne 7259
mp 7237 1506 7260
intro 7261
gen 7262
mp 444 6453 7263
intro 7264
dne 7265
mp 1074 1506 7266
intro 7267
= 5 5
imp 206 7269
+ 59 17
= 7271 17
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 201 7276
imp 7277 89
imp 283 7278
imp 7279 89
imp 7270 7280
imp 7281 89
spec 1072 5 1506
intro 3599
mp 7270 1506 7284
mp 7279 7285 6517
intro 7286
mp 7282 7283 7287
intro 7288
mp 1074 1506 7289
intro 7290
mp 207 7268 7291
intro 7292
dne 7293
gen 7294
gen 7295
mp 1076 7234 7296
intro 7297
mp 102 1506 4657
spec 92 1 1506
mp 92 1506 7300
intro 1506
intro 7302
gen 7303
mp 1051 7301 7304
intro 7305
mp 1054 7299 7306
intro 7307
gen 7308
mp 1058 7298 7309
intro 7310
= 558 1137
imp 7312 89
all 7313
imp 7314 89
* 127 64
= 7316 69
spec 7313 64 1506
= 1962 1
* 456 5
= 1993 265
refl 7320
law 7322
subst 7321 456 17 1506 7323
= 1 1993
spec 2353 5 2356
subst 7325 7320 7316 7326 7323
subst 7319 7320 69 7324 7327
mp 7317 7318 7328
intro 7329
mp 7315 1506 7330
intro 7331
gen 7332
mp 496 1506 7333
intro 7334
dne 7335
intro 7336
gen 7337
gen 7338
gen 7339
mp 1048 7311 7340
intro 7341
imp 618 1039
all 7343
all 7344
imp 3412 1039
spec 7344 208 1506
spec 7346 1 7347
mp 3408 7348 3416
gen 7349
intro 7350
all 7346
imp 7344 7352
all 7353
imp 3426 1039
all 7355
ind 7344
mp 7356 7357 3458
spec 849 1 1506
imp 381 89
imp 7360 802
imp 283 7361
spec 225 51 1506
spec 7362 1 7363
mp 283 7364 6452
refl 51
law 7366
subst 317 51 1 1506 7367
mp 317 1506 7368
intro 7369
mp 7360 7365 7370
mp 802 7359 7371
mp 814 7372 1506
imp 3463 89
imp 434 1039
spec 7375 1 1506
mp 618 7376 1506
imp 802 7360
spec 204 51 1506
spec 7378 1 7379
mp 802 7380 1506
subst 807 1 51 1506 4125
mp 381 7381 7382
intro 7383
mp 771 7377 7384
imp 325 89
imp 813 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
spec 7389 1 1506
imp 505 484
imp 3469 7393
spec 854 1 1506
spec 853 5 7395
spec 7394 17 7396
mp 806 7397 1506
mp 3469 7398 1506
mp 329 4087 7399
intro 7400
mp 3461 7392 7401
intro 7402
intro 7403
mp 1034 1506 7190
intro 7405
dne 7406
mp 806 7404 7407
intro 7408
mp 1034 1506 4089
intro 7410
dne 7411
mp 813 7409 7412
intro 7413
mp 1035 7414 1506
mp 7391 1506 7415
intro 7416
gen 7417
mp 1037 7385 7418
intro 7419
dne 7420
intro 7421
mp 618 1506 1506
intro 7423
intro 7424
mp 840 1506 7425
intro 7426
dne 7427
mp 618 7422 7428
intro 7429
mp 802 1506 1506
intro 7431
intro 7432
mp 840 1506 7433
intro 7434
dne 7435
mp 802 7430 7436
intro 7437
mp 841 1506 1506
intro 7439
intro 7440
mp 843 1506 7441
intro 7442
dne 7443
mp 841 7438 7444
intro 7445
mp 843 1506 7190
intro 7447
dne 7448
mp 806 7446 7449
intro 7450
mp 844 7451 1506
mp 7374 1506 7452
intro 7453
gen 7454
mp 846 7373 7455
intro 7456
dne 7457
mp 1038 1506 7458
intro 7459
imp 92 89
imp 813 7461
imp 7462 89
spec 1036 1 1506
mp 92 4087 7300
intro 7465
mp 7463 7464 7466
intro 7467
mp 1038 1506 7468
intro 7469
mp 814 7460 7470
intro 7471
dne 7472
mp 1038 1506 7473
intro 7474
= 353 5
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
imp 1033 7480
imp 7481 89
spec 1036 338 1506
mp 1033 1506 1506
spec 102 338 1506
subst 7479 0 1 6513 7485
mp 7479 7484 7486
intro 7487
mp 7482 7483 7488
intro 7489
mp 1038 1506 7490
intro 7491
mp 207 7475 7492
intro 7493
dne 7494
intro 7495
intro 7496
imp 1136 1039
spec 7498 1 1506
mp 434 7499 4178
intro 7500
gen 7501
mp 7344 7497 7502
intro 7503
gen 7504
intro 7505
gen 7506
mp 7354 7358 7507
mp 7345 7351 7508
mp 1040 7342 7509
intro 7510
= 8 51
imp 7512 89
all 7513
imp 7514 89
imp 1026 89
imp 7515 7516
imp 802 7517
all 7518
+ 366 1
* 338 338
= 7520 7521
imp 7522 89
all 7523
imp 7524 89
= 7520 875
imp 7526 89
all 7527
imp 7528 89
imp 219 7516
imp 802 7530
all 7531
imp 7532 1033
imp 7529 7533
imp 387 7534
spec 1021 338 1506
spec 7535 51 7536
+ 338 0
= 7538 338
spec 385 0 1506
= 7538 1
+ 51 51
= 1 7542
= 7542 1
s 3677
= 7545 208
refl 7545
law 7547
subst 7546 3677 51 3681 7548
addS 51 0
law 7550
subst 7544 7545 338 7549 7551
refl 7542
law 7553
subst 7543 7542 338 7552 7554
refl 338
law 7556
subst 1027 338 7542 7555 7557
+ 7542 0
add0 7542
law 7560
+ 1 0
= 7538 7562
refl 7538
law 7564
subst 7563 338 7542 7555 7565
subst 7541 7559 7542 7561 7566
subst 7541 7542 338 7558 7567
mp 7539 7540 7568
intro 7569
mp 387 7537 7570
+ 366 51
= 7572 7521
spec 7523 51 1506
= 7572 1
+ 51 7542
+ 51 7576
= 1 7521
= 7521 1
* 7542 7542
= 7580 1
+ 7542 7542
+ 7542 1
+ 51 275
= 7583 7584
+ 51 5
+ 7586 1
+ 51 8
= 7587 7588
all 7589
spec 23 51 1506
spec 7590 51 7591
spec 7585 7542 7592
* 51 7542
+ 7594 7594
= 7595 1
+ 7542 7594
= 7597 7583
= 7594 1
+ 861 861
= 7600 1
+ 51 861
= 7602 275
spec 56 51 1506
refl 7602
law 7605
subst 7603 861 51 7604 7606
+ 1 861
= 7600 7608
refl 7600
law 7610
subst 7609 861 51 7604 7611
subst 7601 7602 7542 7607 7612
* 51 275
+ 861 55
= 7614 7615
* 51 8
+ 1446 55
= 7617 7618
all 7619
spec 74 51 1506
spec 7620 51 7621
spec 7616 51 7622
subst 7599 7600 7542 7613 7623
refl 7597
law 7625
subst 7598 7594 7542 7624 7626
+ 1 7594
= 7595 7628
refl 7595
law 7630
subst 7629 7594 7542 7624 7631
subst 7596 7597 7582 7627 7632
* 7542 1
+ 55 55
= 7634 7635
* 7586 1
+ 55 59
= 7637 7638
all 7639
spec 80 51 1506
spec 7640 51 7641
spec 7636 7542 7642
subst 7581 7595 7582 7633 7643
subst 7581 7582 7577 7593 7644
* 7542 338
= 7646 7634
refl 7646
law 7648
subst 7647 338 7542 7555 7649
* 1 338
= 7521 7651
refl 7521
law 7653
subst 7652 338 7542 7555 7654
subst 7579 7646 7580 7650 7655
subst 7579 7580 7577 7645 7656
subst 7578 7521 7577 7657 7654
+ 7576 51
= 7659 1
+ 7542 51
+ 51 7661
= 7662 275
spec 7585 51 7592
refl 7662
law 7665
subst 7663 7661 7576 7664 7666
+ 7576 1
+ 51 7583
= 7668 7669
spec 7590 7542 7591
spec 7670 51 7671
subst 7660 7662 7577 7667 7672
+ 1 51
= 7572 7674
= 366 1
s 7542
= 1 7661
= 7661 1
s 7559
= 7680 208
refl 7680
law 7682
subst 7681 7559 7542 7561 7683
addS 7542 0
law 7685
subst 7679 7680 7677 7684 7686
refl 7661
law 7688
subst 7678 7661 7677 7687 7689
= 366 208
refl 366
law 7692
subst 7691 338 7542 7555 7693
subst 7676 7677 7661 7690 7694
subst 7676 7661 7576 7664 7695
refl 7572
law 7697
subst 7675 366 7576 7696 7698
subst 7575 7659 7577 7673 7699
subst 7575 7577 7521 7658 7700
mp 7573 7574 7701
intro 7702
mp 7525 7571 7703
= 383 51
imp 7705 89
all 7706
imp 7707 89
spec 196 51 1506
imp 123 802
imp 933 7710
all 7711
spec 140 338 1506
spec 7712 1 7713
spec 7711 51 7714
mp 802 7715 1506
mp 7515 7716 1506
mp 7708 7709 7717
intro 7718
intro 7719
intro 7720
gen 7721
mp 7519 7704 7722
mp 1033 7511 7723
intro 7724
= 881 142
imp 7726 89
all 7727
imp 7728 89
= 940 875
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
imp 7729 7734
imp 7735 89
imp 7736 123
all 7737
imp 7738 1007
imp 802 7739
all 7740
imp 7741 89
imp 933 7742
imp 7743 89
imp 1017 7744
imp 7744 1017
imp 7746 89
imp 7745 7747
spec 1005 5 1506
mp 7746 1506 1506
intro 7750
intro 7751
mp 7748 7749 7752
intro 7753
dne 7754
mp 933 1506 1506
= 8 127
imp 7757 89
all 7758
imp 7759 89
imp 7760 7386
imp 802 7761
spec 7762 1 1506
mp 802 7763 1506
imp 3444 89
imp 7765 7760
spec 871 5 1506
spec 7766 1 7767
imp 7736 89
all 7769
spec 922 17 1506
= 940 142
imp 7772 89
all 7773
imp 7774 89
spec 196 127 1506
* 412 412
+ 7777 1
= 7778 142
imp 7779 89
all 7780
imp 7781 89
= 940 7777
imp 7783 89
all 7784
imp 7785 89
* 939 939
= 5901 7787
imp 7788 89
all 7789
imp 7790 89
+ 7787 1
= 7792 5
imp 7793 89
all 7794
imp 7795 89
imp 7796 6061
imp 7791 7797
= 5957 17
imp 7799 89
all 7800
imp 7801 89
= 5957 5
imp 7803 89
all 7804
imp 7805 89
imp 123 7806
imp 7802 7807
all 7808
* 183 183
spec 140 412 1506
spec 7809 7810 7811
spec 7798 127 7812
mp 7786 7813 1506
= 7778 250
imp 7815 89
all 7816
imp 7817 89
= 7792 249
imp 7819 89
all 7820
imp 7821 89
= 971 5
imp 7823 89
all 7824
imp 7825 89
imp 7826 7796
imp 7822 7827
* 1165 1165
+ 7829 1
= 7830 17
imp 7831 89
all 7832
imp 7833 89
= 7830 5
imp 7835 89
all 7836
imp 7837 89
imp 123 7838
imp 7834 7839
all 7840
spec 140 7810 1506
spec 7841 252 7842
spec 7828 127 7843
= 940 17
imp 7845 89
all 7846
imp 7847 89
= 7792 69
imp 7849 89
all 7850
imp 7851 89
imp 5816 7852
imp 7848 7853
= 5901 127
imp 7855 89
all 7856
imp 7857 89
= 6208 163
imp 7859 89
all 7860
imp 7861 89
imp 123 7862
imp 7858 7863
all 7864
= 5957 127
imp 7866 89
all 7867
imp 7868 89
= 6279 163
imp 7870 89
all 7871
imp 7872 89
imp 123 7873
imp 7869 7874
all 7875
all 7876
spec 172 183 1506
spec 7877 1 7878
spec 7865 183 7879
spec 7854 1 7880
imp 136 5816
imp 944 7882
= 5901 17
imp 7884 89
all 7885
imp 7886 89
imp 123 6061
imp 7887 7888
all 7889
spec 140 183 1506
spec 7890 5 7891
spec 7883 1 7892
mp 3440 7893 1506
= 881 529
imp 7895 89
all 7896
imp 7897 89
= 5901 875
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
imp 7898 7903
imp 7904 89
imp 7905 136
spec 7906 1 1506
mp 7736 7907 1506
mp 123 7894 7908
mp 3444 7881 7909
mp 3444 7910 7909
mp 7818 7844 7911
mp 7729 1506 1506
intro 7913
intro 7914
mp 7735 1506 7915
intro 7916
dne 7917
mp 7729 7912 7918
mp 7782 7814 7919
mp 7775 7776 7920
mp 89 1506 7921
intro 7922
gen 7923
mp 7770 7771 7924
intro 7925
dne 7926
intro 7927
mp 869 7768 7928
mp 219 7764 7929
mp 329 7930 1506
intro 7931
intro 7932
intro 7933
gen 7934
mp 7741 7756 7935
intro 7936
mp 7744 7755 7937
intro 7938
intro 7939
intro 7940
gen 7941
gen 7942
mp 1022 7725 7943
intro 7944
mp 812 1506 7433
intro 7946
dne 7947
mp 802 1506 7948
imp 987 89
all 7950
spec 922 5 1506
imp 3569 89
imp 3444 814
imp 3523 7954
imp 505 7955
spec 937 5 1506
spec 7956 17 7957
mp 3469 7958 1506
mp 933 7959 1506
imp 201 3444
imp 5878 7961
imp 123 5816
imp 7848 7963
all 7964
spec 140 6 1506
spec 7965 208 7966
spec 7962 17 7967
imp 136 4173
spec 190 5 1506
spec 7969 1 7970
imp 7736 136
spec 7972 1 1506
mp 987 7973 1506
mp 123 7971 7974
mp 188 7968 7975
imp 7736 1136
spec 969 17 1506
mp 3523 7978 3575
spec 7977 1 7979
mp 987 7980 1506
mp 434 7976 7981
mp 635 7960 7982
mp 7953 7983 1506
mp 89 1506 7984
intro 7985
gen 7986
mp 7951 7952 7987
intro 7988
dne 7989
intro 7990
intro 7991
intro 7992
gen 7993
mp 997 7949 7994
intro 7995
intro 7996
mp 1001 1506 7997
mp 802 7359 1506
mp 814 7999 1506
imp 7905 123
all 8001
imp 8002 7386
imp 802 8003
spec 8004 1 1506
spec 837 1 1506
spec 836 17 8006
= 64 17
spec 327 5 1506
= 1954 1
= 1 69
= 70 265
spec 66 5 1506
spec 8012 1 8013
refl 59
law 8015
subst 8011 59 64 8014 8016
subst 8010 59 17 1506 8017
mp 8008 8009 8018
intro 8019
mp 329 8007 8020
mp 3523 3690 1506
mp 455 3664 8022
mp 3661 8023 3696
intro 8024
mp 1301 8021 8025
mp 206 8026 6449
intro 8027
mp 3583 6448 8028
mp 283 7364 8029
imp 3444 1206
spec 204 5 1506
spec 8031 17 8032
mp 635 8033 1506
spec 53 5 1506
subst 4872 51 1 7382 8035
subst 8011 59 5 8036 8016
subst 1205 59 17 1506 8037
mp 1243 8034 8038
intro 8039
mp 317 8040 7368
intro 8041
mp 7360 8030 8042
mp 802 8005 8043
= 971 142
imp 8045 89
all 8046
imp 8047 89
+ 260 1
= 8049 529
imp 8050 89
all 8051
imp 8052 89
imp 8053 7906
= 971 688
imp 8055 89
all 8056
imp 8057 89
= 881 688
imp 8059 89
all 8060
imp 8061 89
= 5957 875
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
imp 8062 8067
imp 8068 89
imp 8069 123
imp 8058 8070
all 8071
spec 991 127 1506
spec 8072 5 8073
spec 8054 1 8074
all 1140
imp 8076 89
= 971 1137
imp 8078 89
all 8079
imp 8080 89
= 8049 1189
imp 8082 89
all 8083
imp 8084 89
= 5496 5
imp 8086 89
all 8087
imp 8088 89
= 8049 5
imp 8090 89
all 8091
imp 8092 89
imp 8089 8093
imp 8085 8094
+ 726 1
= 8096 17
imp 8097 89
all 8098
imp 8099 89
= 8096 5
imp 8101 89
all 8102
imp 8103 89
imp 123 8104
imp 8100 8105
all 8106
spec 140 250 1506
spec 8107 69 8108
spec 8095 127 8109
= 128 142
imp 8111 89
all 8112
imp 8113 89
= 8049 556
imp 8115 89
all 8116
imp 8117 89
imp 136 8118
imp 8114 8119
= 143 529
imp 8121 89
all 8122
imp 8123 89
= 162 530
imp 8125 89
all 8126
imp 8127 89
imp 123 8128
imp 8124 8129
all 8130
= 5400 163
imp 8132 89
all 8133
imp 8134 89
imp 123 8135
imp 5861 8136
all 8137
all 8138
spec 172 5 1506
spec 8139 17 8140
spec 8131 5 8141
spec 8120 5 8142
imp 132 89
imp 4947 89
imp 8145 4920
spec 221 17 1506
spec 8146 5 8147
mp 8144 8148 1506
mp 1282 8143 8149
mp 3519 8150 3619
mp 8081 8110 8151
= 69 127
imp 3592 8089
spec 125 69 1506
spec 8154 127 8155
mp 8153 8156 1506
mp 8077 8152 8157
mp 8048 8075 8158
mp 7736 8159 1506
intro 8160
gen 8161
mp 7738 8044 8162
mp 329 8163 8020
mp 89 1506 8164
intro 8165
all 7972
spec 8004 5 1506
mp 933 8168 1506
= 8049 142
imp 8170 89
all 8171
imp 8172 89
= 8096 529
imp 8174 89
all 8175
imp 8176 89
imp 7905 4947
imp 8177 8178
spec 8072 17 8073
spec 8179 1 8180
= 8049 1137
imp 8182 89
all 8183
imp 8184 89
= 8096 1189
imp 8186 89
all 8187
imp 8188 89
imp 8089 8104
imp 8189 8190
+ 3243 1
= 8192 17
imp 8193 89
all 8194
imp 8195 89
= 8192 5
imp 8197 89
all 8198
imp 8199 89
imp 123 8200
imp 8196 8201
all 8202
spec 140 249 1506
spec 8203 69 8204
spec 8191 127 8205
= 143 142
imp 8207 89
all 8208
imp 8209 89
= 8096 556
imp 8211 89
all 8212
imp 8213 89
imp 4947 8214
imp 8210 8215
= 5857 529
imp 8217 89
all 8218
imp 8219 89
= 5400 530
imp 8221 89
all 8222
imp 8223 89
imp 123 8224
imp 8220 8225
all 8226
= 5862 127
imp 8228 89
all 8229
imp 8230 89
+ 2142 1
= 8232 163
imp 8233 89
all 8234
imp 8235 89
imp 123 8236
imp 8231 8237
all 8238
all 8239
spec 172 17 1506
spec 8240 17 8241
spec 8227 17 8242
spec 8216 5 8243
spec 107 17 1506
mp 4819 8244 8245
mp 132 8246 1506
mp 8185 8206 8247
mp 8077 8248 8157
mp 8173 8181 8249
mp 7736 8250 1506
intro 8251
gen 8252
mp 8167 8169 8253
mp 3469 8254 1506
mp 89 1506 8255
intro 8256
mp 215 8166 8257
intro 8258
dne 8259
mp 89 1506 8260
intro 8261
gen 8262
mp 805 1506 8263
intro 8264
dne 8265
intro 8266
mp 618 8267 7428
intro 8268
mp 802 8269 7436
intro 8270
mp 841 8271 7444
intro 8272
mp 806 8273 7449
intro 8274
mp 844 8275 1506
mp 89 1506 8276
intro 8277
gen 8278
mp 846 8000 8279
intro 8280
dne 8281
intro 8282
dne 8283
intro 8284
mp 997 1506 1506
intro 8286
intro 8287
mp 999 1506 8288
intro 8289
dne 8290
mp 997 8285 8291
intro 8292
mp 999 1506 7433
intro 8294
dne 8295
mp 802 8293 8296
intro 8297
mp 1000 8298 1506
intro 8299
mp 1002 7998 8300
intro 8301
gen 8302
mp 1006 7945 8303
intro 8304
spec 871 1 1506
spec 870 5 8306
= 980 127
imp 8308 89
all 8309
imp 8310 89
spec 196 17 1506
+ 875 1
= 8313 127
imp 8314 89
all 8315
imp 8316 89
= 940 7810
imp 8318 89
all 8319
imp 8320 89
+ 7810 1
= 8322 5
imp 8323 89
all 8324
imp 8325 89
imp 8326 5816
imp 8321 8327
* 208 208
spec 7890 8329 7891
spec 8328 17 8330
mp 984 1506 1506
intro 8332
intro 8333
mp 986 1506 8334
intro 8335
dne 8336
mp 984 8331 8337
= 8313 249
imp 8339 89
all 8340
imp 8341 89
= 8322 260
imp 8343 89
all 8344
imp 8345 89
imp 8093 8326
imp 8346 8347
= 7778 17
imp 8349 89
all 8350
imp 8351 89
= 7778 5
imp 8353 89
all 8354
imp 8355 89
imp 123 8356
imp 8352 8357
all 8358
spec 140 8329 1506
spec 8359 250 8360
spec 8348 17 8361
= 8322 163
imp 8363 89
all 8364
imp 8365 89
imp 201 8366
imp 635 8367
= 980 142
imp 8369 89
all 8370
imp 8371 89
* 412 17
+ 8373 1
= 8374 556
imp 8375 89
all 8376
imp 8377 89
imp 123 8378
imp 8372 8379
all 8380
* 939 17
+ 8382 1
= 8383 163
imp 8384 89
all 8385
imp 8386 89
imp 123 8387
imp 944 8388
all 8389
all 8390
spec 172 208 1506
spec 8391 5 8392
spec 8381 208 8393
spec 8368 5 8394
mp 618 8395 1506
mp 618 8396 1506
mp 8342 8362 8397
mp 975 8398 1506
mp 8317 8338 8399
mp 8311 8312 8400
intro 8401
mp 839 8307 8402
intro 8403
intro 8404
gen 8405
gen 8406
gen 8407
mp 992 8305 8408
intro 8409
imp 987 434
imp 3523 8411
spec 966 5 1506
spec 8412 1 8413
mp 933 8414 1506
mp 900 8415 1506
intro 8416
gen 8417
intro 8418
gen 8419
mp 970 8410 8420
intro 8421
imp 136 89
imp 8423 434
spec 620 5 1506
spec 8424 1 8425
= 184 17
imp 8427 89
all 8428
imp 8429 89
spec 196 5 1506
= 971 17
imp 8432 89
all 8433
imp 8434 89
= 184 249
imp 8436 89
all 8437
imp 8438 89
= 980 260
imp 8440 89
all 8441
imp 8442 89
imp 8093 3444
imp 8443 8444
spec 7965 250 7966
spec 8445 5 8446
spec 962 5 1506
mp 933 8448 1506
mp 8439 8447 8449
= 971 250
imp 8451 89
all 8452
imp 8453 89
= 8049 249
imp 8455 89
all 8456
imp 8457 89
imp 7826 8093
imp 8458 8459
spec 8107 252 8108
spec 8460 5 8461
= 8049 69
imp 8463 89
all 8464
imp 8465 89
imp 136 8466
imp 132 8467
spec 8139 1 8140
spec 170 5 8469
spec 8468 1 8470
mp 123 8471 1506
mp 123 8472 1506
mp 8454 8462 8473
mp 893 1506 1506
intro 8475
intro 8476
mp 899 1506 8477
intro 8478
dne 8479
mp 893 8474 8480
mp 8435 8450 8481
mp 8430 8431 8482
intro 8483
mp 215 8426 8484
intro 8485
intro 8486
gen 8487
gen 8488
mp 967 8422 8489
intro 8490
s 1446
+ 8492 1
= 8493 250
imp 8494 89
all 8495
imp 8496 89
= 7 8492
imp 8498 89
all 8499
imp 8500 89
= 184 3542
imp 8502 89
all 8503
imp 8504 89
= 3543 5
imp 8506 89
all 8507
imp 8508 89
imp 8509 201
imp 8505 8510
s 55
spec 3447 8512 3448
spec 8511 252 8513
= 208 8512
= 6 1
imp 8516 201
spec 125 208 1506
spec 8517 8512 8518
= 1 8492
= 8492 1
spec 15 1 1506
spec 14 51 8522
+ 5 51
= 1 8524
= 8524 1
s 7562
s 1597
= 8528 208
add0 1
law 8530
refl 8527
law 8532
subst 8529 7562 1 8531 8533
addS 1 0
law 8535
subst 8526 8527 208 8534 8536
refl 7674
law 8538
subst 8525 7674 208 8537 8539
= 8492 208
refl 8512
law 8542
subst 8541 55 1 1576 8543
subst 8521 208 7674 8540 8544
subst 8521 7674 275 8523 8545
subst 8520 8512 275 8546 8543
subst 8516 7674 275 8523 8540
subst 8516 275 8512 8547 8548
mp 8515 8519 8549
mp 8501 8514 8550
= 3543 249
imp 8552 89
all 8553
imp 8554 89
imp 7826 8509
imp 8555 8556
= 3530 17
imp 8558 89
all 8559
imp 8560 89
= 3530 5
imp 8562 89
all 8563
imp 8564 89
imp 123 8565
imp 8561 8566
all 8567
spec 140 8512 1506
spec 8568 252 8569
spec 8557 252 8570
= 3543 69
imp 8572 89
all 8573
imp 8574 89
imp 123 8575
imp 279 8576
imp 933 8577
spec 3560 1 3561
spec 3559 1 8579
spec 8578 1 8580
mp 802 8581 1506
spec 3686 1 3687
mp 352 8583 3689
mp 802 8584 1506
mp 283 8582 8585
spec 107 1 1506
mp 107 8586 8587
mp 8497 8571 8588
= 252 252
= 250 1
imp 8591 7826
spec 125 252 1506
spec 8592 252 8593
refl 252
law 8595
mp 8590 8594 8596
mp 885 8589 8597
mp 8497 8551 8598
intro 8599
gen 8600
mp 963 8491 8601
intro 8602
= 946 8382
imp 8604 89
all 8605
imp 8606 89
s 1419
+ 8608 1
* 1165 127
= 8609 8610
imp 8611 89
all 8612
imp 8613 89
+ 8610 1
= 8615 5
imp 8616 89
all 8617
imp 8618 89
= 8609 5
imp 8620 89
all 8621
imp 8622 89
imp 8619 8623
imp 8614 8624
s 1624
+ 8626 1
= 8627 17
imp 8628 89
all 8629
imp 8630 89
= 8627 5
imp 8632 89
all 8633
imp 8634 89
imp 123 8635
imp 8631 8636
all 8637
s 163
spec 140 8639 1506
spec 8638 5906 8640
spec 8625 70 8641
+ 161 51
+ 8643 1
= 8644 8382
imp 8645 89
all 8646
imp 8647 89
= 946 8643
imp 8649 89
all 8650
imp 8651 89
+ 1419 51
= 8609 8653
imp 8654 89
all 8655
imp 8656 89
+ 8653 1
= 8658 5
imp 8659 89
all 8660
imp 8661 89
imp 8662 8623
imp 8657 8663
+ 163 51
spec 8638 8665 8640
spec 8664 5906 8666
= 8639 8665
= 945 1
imp 8669 8623
spec 125 8639 1506
spec 8670 8665 8671
+ 51 2107
= 1 8643
= 8643 1
+ 2107 51
spec 2221 51 2222
= 8643 7674
refl 8665
law 8679
subst 8678 163 2107 2233 8680
subst 8675 8676 8673 8677 8681
subst 8674 8665 8673 8682 8680
s 2107
+ 1329 51
= 1 8685
= 8685 1
+ 2107 0
s 8688
+ 1329 0
s 8690
= 8691 208
add0 2107
law 8693
refl 8689
law 8695
subst 8692 8688 2107 8694 8696
addS 2107 0
law 8698
subst 8687 8689 8684 8697 8699
refl 8676
law 8701
subst 8686 8676 8684 8700 8702
= 945 208
refl 8639
law 8705
subst 8704 163 2107 2233 8706
subst 8669 8684 8676 8703 8707
subst 8669 8676 8673 8677 8708
subst 8669 8673 8665 8683 8709
mp 8668 8672 8710
mp 8652 8667 8711
+ 161 17
+ 8713 1
= 8714 8382
imp 8715 89
all 8716
imp 8717 89
= 8644 8713
imp 8719 89
all 8720
imp 8721 89
+ 1419 127
= 8658 8723
imp 8724 89
all 8725
imp 8726 89
+ 8723 1
= 8728 5
imp 8729 89
all 8730
imp 8731 89
imp 8732 8662
imp 8727 8733
+ 1624 51
+ 8735 1
= 8736 17
imp 8737 89
all 8738
imp 8739 89
= 8736 5
imp 8741 89
all 8742
imp 8743 89
imp 123 8744
imp 8740 8745
all 8746
+ 163 5
spec 140 8665 1506
spec 8747 8748 8749
spec 8734 5906 8750
= 162 161
imp 8752 89
all 8753
imp 8754 89
+ 1419 1
= 8756 1419
imp 8757 89
all 8758
imp 8759 89
+ 1419 5
= 8658 8761
imp 8762 89
all 8763
imp 8764 89
imp 283 8765
imp 8760 8766
+ 1624 1
= 8768 1624
imp 8769 89
all 8770
imp 8771 89
+ 1624 17
+ 8773 1
+ 1624 5
= 8774 8775
imp 8776 89
all 8777
imp 8778 89
imp 123 8779
imp 8772 8780
all 8781
* 1718 529
+ 8783 1
= 8784 127
imp 8785 89
all 8786
imp 8787 89
+ 8783 17
+ 8789 1
= 8790 150
imp 8791 89
all 8792
imp 8793 89
imp 123 8794
imp 8788 8795
all 8796
all 8797
spec 159 163 1506
spec 8798 163 8799
spec 8782 51 8800
spec 8767 5 8801
spec 107 163 1506
mp 8755 8802 8803
mp 279 8804 1506
mp 8722 8751 8805
= 8748 5906
= 8713 1
imp 8808 8732
spec 125 8748 1506
spec 8809 5906 8810
+ 5 2107
= 1 8382
= 8382 1
+ 51 127
* 8815 5
+ 51 142
* 8817 17
= 8818 1
+ 1446 163
+ 1562 161
= 8821 1
+ 5 163
+ 17 161
= 8824 25
refl 8823
law 8826
subst 8825 163 2107 2233 8827
+ 1 161
= 8821 8829
refl 8820
law 8831
subst 8830 1446 5 1609 8832
subst 8822 8823 8812 8828 8833
* 8817 1
+ 55 558
= 8835 8836
spec 7640 127 7641
spec 8837 5 8838
subst 8819 8820 8812 8834 8839
= 8382 265
= 939 1
+ 127 51
spec 6946 51 6947
+ 142 51
= 1 8845
= 8845 1
s 5349
+ 142 0
s 8849
= 8850 208
refl 8848
law 8852
subst 8851 5349 127 5351 8853
addS 127 0
law 8855
subst 8847 8848 412 8854 8856
refl 8843
law 8858
subst 8846 8843 412 8857 8859
subst 8842 8843 8815 8844 8860
refl 5906
law 8862
subst 8841 412 8815 8861 8863
subst 8814 8816 8812 8840 8864
subst 8813 5906 8812 8865 8863
+ 2107 5
spec 2221 5 2222
= 8713 42
refl 8748
law 8870
subst 8869 163 2107 2233 8871
subst 8808 8867 8812 8868 8872
subst 8808 8812 5906 8866 8873
mp 8807 8811 8874
mp 8718 8806 8875
mp 8648 8712 8876
mp 8607 8642 8877
= 5901 142
imp 8879 89
all 8880
imp 8881 89
= 8615 556
imp 8883 89
all 8884
imp 8885 89
imp 136 8886
imp 8882 8887
= 5957 529
imp 8889 89
all 8890
imp 8891 89
= 6279 530
imp 8893 89
all 8894
imp 8895 89
imp 123 8896
imp 8892 8897
all 8898
= 5971 127
imp 8900 89
all 8901
imp 8902 89
= 6360 163
imp 8904 89
all 8905
imp 8906 89
imp 123 8907
imp 8903 8908
all 8909
all 8910
spec 172 412 1506
spec 8911 17 8912
spec 8899 5 8913
spec 8888 1 8914
mp 944 8915 1506
mp 123 8916 1506
mp 8387 8878 8917
intro 8918
intro 8919
intro 8920
gen 8921
gen 8922
gen 8923
gen 8924
mp 957 8603 8925
intro 8926
= 17 51
imp 8928 89
imp 1206 814
imp 8929 8930
imp 505 8931
spec 928 5 1506
spec 8932 1 8933
mp 484 8934 1506
= 51 5
spec 7378 5 7379
mp 933 8937 1506
mp 8936 8938 4104
intro 8939
mp 924 8935 8940
spec 8031 1 8032
mp 201 8942 1506
mp 202 8941 8943
intro 8944
intro 8945
intro 8946
gen 8947
gen 8948
mp 938 8927 8949
intro 8950
mp 810 1506 1506
intro 8952
intro 8953
mp 812 1506 8954
intro 8955
dne 8956
spec 809 5 8957
mp 484 8958 1506
mp 924 8959 1506
mp 119 1506 8960
intro 8961
intro 8962
intro 8963
intro 8964
gen 8965
gen 8966
mp 929 8951 8967
intro 8968
= 881 183
imp 8970 89
all 8971
imp 8972 89
s 183
+ 8974 1
= 8975 875
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
imp 8973 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
imp 922 8985
all 8986
= 881 0
imp 8988 89
all 8989
imp 8990 89
= 275 875
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
imp 8991 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
ind 922
spec 8999 0 1506
mp 868 9003 1506
intro 9004
mp 9001 9002 9005
= 881 939
imp 9007 89
all 9008
imp 9009 89
s 939
+ 9011 1
= 9012 875
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
imp 9010 9017
imp 9018 89
imp 9019 89
all 9020
imp 9021 89
imp 987 9022
spec 918 5 1506
spec 9023 1 9024
mp 900 9025 1506
mp 916 1506 9026
intro 9027
gen 9028
mp 921 1506 9029
intro 9030
dne 9031
intro 9032
gen 9033
mp 8987 9006 9034
mp 923 8969 9035
intro 9036
= 8313 183
imp 9038 89
all 9039
imp 9040 89
s 6
* 9042 9042
= 8975 9043
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
imp 9041 9048
imp 9049 89
spec 914 208 1506
* 8974 8974
= 7 9052
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
imp 8326 9057
imp 9058 89
= 8 7810
imp 9060 89
all 9061
imp 9062 89
= 875 1
imp 9063 9064
imp 8326 9065
spec 229 8329 1506
spec 9066 6 9067
= 906 5
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
= 8 412
imp 9074 89
all 9075
imp 9076 89
imp 9073 9077
spec 871 6 1506
spec 9078 8329 9079
mp 8980 9080 1506
mp 9041 9068 9081
mp 897 1506 1506
intro 9083
intro 9084
mp 899 1506 9085
intro 9086
dne 9087
mp 897 9082 9088
spec 888 208 1506
subst 9059 8329 6 9089 9090
mp 9050 9051 9091
intro 9092
mp 916 1506 9093
intro 9094
spec 914 1 1506
= 25 183
imp 9097 89
all 9098
imp 9099 89
imp 136 7826
imp 975 9101
= 8049 17
imp 9103 89
all 9104
imp 9105 89
imp 123 8093
imp 9106 9107
all 9108
spec 140 252 1506
spec 9109 5 9110
spec 9102 6 9111
mp 893 9112 8480
spec 117 5 1506
mp 9100 9113 9114
mp 8973 1506 9115
mp 8979 9116 1506
intro 9117
mp 8982 9096 9118
intro 9119
mp 916 1506 9120
intro 9121
mp 8980 9095 9122
intro 9123
dne 9124
intro 9125
gen 9126
gen 9127
mp 919 9037 9128
intro 9129
spec 107 252 1506
mp 885 1506 9131
spec 879 1 1506
mp 879 9132 9133
intro 9134
gen 9135
mp 889 9130 9136
intro 9137
s 252
+ 1 1
+ 9139 9140
= 9141 8329
spec 877 9140 1506
+ 5 5
+ 873 9144
= 9145 1
+ 1 252
+ 1 9147
+ 51 9148
= 1 875
* 275 275
* 7586 7586
= 9152 1
+ 275 9147
spec 7590 1 7591
spec 7589 9147 9155
* 1 275
+ 7614 9157
* 51 7586
* 5 7586
+ 9159 9160
= 9161 1
+ 275 9157
+ 7586 9160
= 9164 7587
= 9160 1
+ 52 252
* 5 51
+ 9168 250
+ 1 250
= 9169 9170
spec 53 1 1506
refl 9167
law 9173
subst 9171 52 1 9172 9174
* 5 275
+ 9168 59
= 9176 9177
spec 74 1 1506
spec 73 51 9179
spec 9178 1 9180
subst 9166 9167 9147 9175 9181
refl 9163
law 9183
subst 9165 9157 9147 9182 9184
+ 1 9160
= 9161 9186
= 9159 1
+ 861 1446
= 9189 1
+ 51 55
+ 51 1446
= 9192 275
refl 9191
law 9194
subst 9193 55 1 1576 9195
= 9189 1580
refl 7615
law 9198
subst 9197 861 51 7604 9199
subst 9190 9191 275 9196 9200
spec 7616 1 7622
subst 9188 7615 275 9201 9202
refl 9158
law 9204
subst 9187 7614 275 9203 9205
subst 9162 9163 9154 9185 9206
spec 7640 1 7641
spec 7639 275 9208
subst 9153 9158 9154 9207 9209
subst 9153 9154 9149 9156 9210
* 275 208
* 7586 6
= 9213 7637
refl 9212
law 9215
subst 9214 208 275 8548 9216
* 1 6
= 875 9218
refl 8329
law 9220
subst 9219 208 275 8548 9221
subst 9064 9212 9151 9217 9222
subst 9064 9151 9149 9211 9223
subst 9150 8329 9149 9224 9221
+ 51 252
+ 9226 9140
+ 51 250
+ 9228 9144
= 9229 1
+ 252 9140
+ 51 9231
+ 250 9144
+ 51 9233
= 9234 275
= 9233 1
+ 252 1
+ 1 9237
+ 250 5
+ 5 9239
= 9240 8
= 881 9170
spec 15 252 1506
spec 9242 1 9243
refl 9238
law 9245
subst 9241 9237 9147 9244 9246
+ 250 8
+ 5 881
= 9248 9249
+ 249 8
+ 5 971
= 9251 9252
all 9253
spec 34 252 1506
spec 9254 1 9255
spec 9250 1 9256
subst 9236 9238 9148 9247 9257
refl 9232
law 9259
subst 9235 9231 9148 9258 9260
+ 9228 1
+ 51 881
= 9262 9263
spec 7590 252 7591
spec 9264 9140 9265
subst 9230 9232 9149 9261 9266
+ 1 9144
= 9145 9268
= 873 1
+ 252 51
spec 9242 51 9243
+ 250 51
= 1 9273
= 9273 1
+ 252 0
s 9276
+ 250 0
s 9278
= 9279 208
add0 252
law 9281
refl 9277
law 9283
subst 9280 9276 252 9282 9284
addS 252 0
law 9286
subst 9275 9277 9139 9285 9287
refl 9271
law 9289
subst 9274 9271 9139 9288 9290
subst 9270 9271 9226 9272 9291
refl 9141
law 9293
subst 9269 9139 9226 9292 9294
subst 9146 9227 9149 9267 9295
subst 9146 9149 8329 9225 9296
mp 9142 9143 9297
intro 9298
gen 9299
mp 880 9138 9300
intro 9301
mp 201 1506 6419
intro 9303
dne 9304
intro 9305
gen 9306
gen 9307
mp 872 9302 9308
intro 9309
+ 246 0
= 9311 0
spec 858 0 1506
= 9311 1
+ 0 0
add0 0
law 9316
= 9311 7562
refl 9311
law 9319
subst 9318 246 0 4143 9320
subst 9314 9315 0 9317 9321
mp 9312 9313 9322
intro 9323
mp 860 1506 9324
= 3677 861
spec 863 0 1506
= 3677 1
= 1 861
refl 861
law 9330
subst 9329 861 51 7604 9331
subst 9328 51 861 9332 3681
mp 9326 9327 9333
intro 9334
mp 865 9325 9335
intro 9336
mp 868 9310 9337
intro 9338
= 533 127
imp 9340 89
all 9341
imp 9342 89
= 2352 17
spec 9341 59 1506
* 529 69
= 9346 1
* 1422 5
= 9348 1
= 9348 64
refl 2351
law 9351
subst 9350 556 127 1506 9352
subst 9349 456 17 1506 9353
= 1 9348
spec 2003 1 2009
subst 9355 2351 2352 9356 9352
subst 9347 2351 17 9354 9357
mp 9344 9345 9358
intro 9359
mp 9343 1506 9360
intro 9361
gen 9362
mp 496 1506 9363
intro 9364
dne 9365
mp 4041 1506 9366
intro 9367
gen 9368
mp 496 1506 9369
intro 9370
dne 9371
intro 9372
intro 9373
gen 9374
gen 9375
gen 9376
mp 855 9339 9377
intro 9378
spec 826 1 1506
mp 802 9380 1506
mp 814 9381 1506
imp 434 89
imp 802 9383
imp 9384 89
imp 9385 89
imp 329 9386
imp 9387 89
imp 9388 89
all 9389
imp 9390 89
spec 9389 1 1506
spec 836 5 8006
mp 806 9393 1506
spec 3662 5 3663
spec 3686 5 3687
mp 352 9396 3689
mp 933 9397 1506
mp 279 9395 9398
mp 3577 9399 3600
intro 9400
mp 834 9394 9401
mp 206 9402 6449
intro 9403
mp 3583 6448 9404
mp 283 7364 9405
mp 7360 9406 7370
mp 802 1506 9407
spec 225 1 1506
spec 224 5 9409
spec 487 1 1506
spec 486 5 9411
mp 806 9412 1506
mp 834 9413 9401
mp 219 9410 9414
mp 815 9415 1506
mp 618 9408 9416
intro 9417
mp 841 7188 9418
intro 9419
mp 844 9392 9420
intro 9421
intro 9422
mp 815 1506 1506
intro 9424
intro 9425
mp 817 1506 9426
intro 9427
dne 9428
mp 815 9423 9429
intro 9430
mp 771 1506 1506
intro 9432
intro 9433
mp 817 1506 9434
intro 9435
dne 9436
mp 771 9431 9437
intro 9438
mp 818 1506 1506
intro 9440
intro 9441
mp 820 1506 9442
intro 9443
dne 9444
mp 818 9439 9445
intro 9446
mp 820 1506 7190
intro 9448
dne 9449
mp 806 9447 9450
intro 9451
mp 821 9452 1506
mp 9391 1506 9453
intro 9454
gen 9455
mp 823 9382 9456
intro 9457
dne 9458
intro 9459
intro 9460
gen 9461
mp 850 9379 9462
intro 9463
spec 832 1 1506
subst 806 5 0 1506 1506
mp 831 9465 9466
mp 206 1506 9467
intro 9468
intro 9469
intro 9470
gen 9471
gen 9472
mp 838 9464 9473
intro 9474
= 1 1449
refl 48
law 9477
subst 9476 48 5 1506 9478
subst 1205 48 0 1603 9479
mp 306 1506 9480
intro 9481
gen 9482
mp 830 1506 9483
intro 9484
dne 9485
intro 9486
gen 9487
mp 833 9475 9488
intro 9489
imp 1011 89
imp 9491 89
imp 771 9492
imp 9493 89
imp 9494 89
imp 329 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
spec 9498 1 1506
mp 815 9432 1506
intro 9502
mp 818 7188 9503
intro 9504
mp 821 9501 9505
intro 9506
mp 9500 1506 9507
intro 9508
dne 9509
intro 9510
intro 9511
gen 9512
mp 810 7431 9513
intro 9514
mp 813 1506 9515
intro 9516
dne 9517
intro 9518
intro 9519
gen 9520
mp 827 9490 9521
intro 9522
+ 17 51
+ 9524 1
= 9525 8524
imp 9526 89
all 9527
imp 9528 89
+ 142 5
+ 9530 1
= 9531 18
imp 9532 89
all 9533
imp 9534 89
= 143 17
imp 9536 89
all 9537
imp 9538 89
imp 9535 9539
all 9540
spec 181 5 1506
spec 9541 1 9542
spec 179 51 9543
= 184 8524
imp 9545 89
all 9546
imp 9547 89
= 9525 183
imp 9549 89
all 9550
imp 9551 89
+ 8843 1
= 9553 412
imp 9554 89
all 9555
imp 9556 89
= 9553 5
imp 9558 89
all 9559
imp 9560 89
imp 3444 9561
imp 9557 9562
+ 8845 1
= 9564 17
imp 9565 89
all 9566
imp 9567 89
= 9564 5
imp 9569 89
all 9570
imp 9571 89
imp 123 9572
imp 9568 9573
all 9574
spec 140 8524 1506
spec 9575 6 9576
spec 9563 7674 9577
= 8524 6
= 9524 1
imp 9580 9561
spec 125 8524 1506
spec 9581 6 9582
= 1 183
= 183 1
spec 1592 51 1593
= 1 9524
+ 17 0
s 9588
= 9589 208
refl 8528
law 9591
subst 9590 1597 5 1599 9592
addS 5 0
law 9594
subst 9580 8528 6 9593 9595
refl 8524
law 9597
subst 9587 8524 6 9596 9598
subst 9585 8524 7586 9586 9599
refl 6
law 9601
subst 9584 6 7586 9600 9602
subst 9580 7586 6 9603 9586
mp 9579 9583 9604
mp 9552 9578 9605
= 7 8524
imp 9607 89
all 9608
imp 9609 89
spec 7962 7674 7967
mp 188 9611 1506
= 208 7674
spec 8517 7674 8518
subst 8525 7674 275 8523 8539
subst 8516 275 7674 9615 8548
mp 9613 9614 9616
mp 9610 9612 9617
mp 9548 9606 9618
mp 9529 9544 9619
intro 9620
gen 9621
gen 9622
mp 798 9523 9623
intro 9624
= 3255 249
imp 9626 89
all 9627
imp 9628 89
= 3705 250
spec 9627 252 1506
= 252 249
subst 3812 70 5 1506 3814
refl 250
law 9634
subst 9632 5 70 9633 9635
= 1 3708
subst 9637 3707 3711 3808 3805
subst 3713 3711 3707 9638 3789
subst 3713 3707 250 9636 9639
mp 9630 9631 9640
intro 9641
mp 9629 1506 9642
intro 9643
gen 9644
mp 483 1506 9645
intro 9646
dne 9647
intro 9648
gen 9649
gen 9650
mp 795 9625 9651
intro 9652
imp 834 775
= 51 142
imp 346 9655
= 388 529
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
imp 387 9661
imp 9662 89
imp 352 9663
imp 9664 89
imp 9656 9665
imp 9666 89
= 51 127
imp 346 9668
= 388 142
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
imp 387 9674
imp 9675 89
imp 352 9676
imp 9677 89
imp 9669 9678
imp 9679 89
+ 726 368
= 9681 664
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
spec 672 17 1506
+ 17 368
= 9690 664
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
* 1718 1718
* 688 688
+ 9698 9699
+ 9700 368
+ 17 370
= 9701 9702
imp 9703 89
all 9704
imp 9705 89
imp 9706 89
all 9707
imp 9708 89
+ 3243 368
= 9710 400
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
+ 9699 368
= 9718 400
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
all 9723
imp 9724 89
+ 9698 368
= 9726 400
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
= 9718 9702
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
+ 51 17
+ 9741 370
= 9701 9742
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
all 9747
imp 9748 89
imp 9740 9749
imp 9733 9750
* 4412 4412
+ 9752 368
= 9753 400
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
+ 127 368
= 9761 9702
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
+ 9752 127
+ 9769 368
= 9770 9742
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
all 9775
imp 9776 89
imp 9768 9777
imp 9760 9778
all 9779
* 5673 5673
+ 9781 368
+ 142 370
= 9782 9783
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
+ 9781 127
+ 9791 368
+ 148 370
= 9792 9793
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
imp 9768 9800
imp 9790 9801
all 9802
all 9803
+ 529 368
= 9805 9783
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
+ 709 368
= 9813 9793
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
imp 9768 9820
imp 9812 9821
all 9822
all 9823
all 9824
spec 724 367 1506
spec 9825 726 9826
spec 9804 51 9827
spec 9780 260 9828
spec 9751 51 9829
spec 408 142 1506
mp 9667 9831 1506
mp 9725 9830 9832
spec 408 127 1506
mp 9680 9834 1506
mp 9717 9833 9835
subst 9709 7542 338 7558 9836
subst 9697 727 249 1506 9837
mp 9688 9689 9838
intro 9839
imp 346 3811
= 759 529
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
imp 342 9846
imp 9847 89
imp 352 9848
imp 9849 89
imp 9841 9850
imp 9851 89
subst 9852 1 51 1506 1506
mp 9680 9840 9853
intro 9854
imp 346 3929
= 759 688
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
imp 342 9861
imp 9862 89
imp 352 9863
imp 9864 89
imp 9856 9865
imp 9866 89
subst 9867 5 51 1506 1506
mp 9667 9855 9868
intro 9869
dne 9870
intro 9871
mp 207 1506 1506
mp 317 9872 9873
mp 778 1506 9874
intro 9875
mp 775 1506 1506
mp 206 9877 1506
intro 9878
intro 9879
mp 778 1506 9880
intro 9881
mp 207 9876 9882
intro 9883
dne 9884
intro 9885
mp 834 1506 1506
mp 775 9886 9887
mp 778 1506 9888
intro 9889
mp 306 1506 1506
mp 317 9891 9873
intro 9892
mp 773 1506 9893
intro 9894
dne 9895
intro 9896
mp 778 1506 9897
intro 9898
= 0 142
imp 346 9900
= 354 529
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
imp 352 9906
imp 9907 89
imp 352 9908
imp 9909 89
imp 9901 9910
imp 9911 89
= 0 127
imp 346 9913
= 354 142
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
imp 352 9919
imp 9920 89
imp 352 9921
imp 9922 89
imp 9914 9923
imp 9924 89
= 51 338
spec 7378 338 7379
mp 387 9927 7570
= 353 142
imp 9929 89
all 9930
imp 9931 89
= 353 529
imp 9933 89
all 9934
imp 9935 89
spec 738 338 1506
= 353 688
imp 9938 89
all 9939
imp 9940 89
imp 352 9903
imp 9942 89
spec 9939 1 1506
* 338 5
= 9945 1
+ 9945 0
= 1 9947
= 9947 1
+ 9140 0
add0 9140
law 9951
= 9947 7562
* 7542 5
= 9954 1
+ 1446 1446
= 9956 1
+ 1 55
+ 5 1446
= 9959 8
refl 9958
law 9961
subst 9960 55 1 1576 9962
= 9956 1580
refl 7635
law 9965
subst 9964 55 1 1576 9966
subst 9957 9958 9140 9963 9967
spec 7636 1 7642
subst 9955 7635 9140 9968 9969
= 9945 64
refl 353
law 9972
subst 9971 338 7542 7555 9973
subst 9946 7634 9140 9970 9974
refl 354
law 9976
subst 9953 353 9140 9975 9977
subst 9949 9950 9140 9952 9978
subst 9948 354 9140 9979 9977
subst 9946 9140 354 9980 9975
subst 9946 354 529 1506 9981
mp 9933 9944 9982
intro 9983
intro 9984
mp 352 1506 1506
mp 9902 9986 1506
intro 9987
mp 9943 9985 9988
mp 9941 1506 9989
intro 9990
gen 9991
mp 9904 1506 9992
intro 9993
dne 9994
intro 9995
mp 9905 1506 1506
intro 9997
intro 9998
mp 9907 1506 9999
intro 10000
dne 10001
mp 9905 9996 10002
intro 10003
intro 9986
intro 10005
mp 9907 1506 10006
intro 10007
dne 10008
mp 352 10004 10009
intro 10010
mp 9909 1506 1506
intro 10012
intro 10013
mp 9911 1506 10014
intro 10015
dne 10016
= 7542 338
spec 350 51 1506
mp 10018 10019 7558
intro 10020
mp 352 10017 10021
mp 9908 10011 10022
mp 9936 9937 10023
imp 352 9916
imp 10025 89
spec 9934 1 1506
subst 9946 354 142 1506 9981
mp 9929 10027 10028
intro 10029
intro 10030
mp 9915 9986 1506
intro 10032
mp 10026 10031 10033
mp 9936 1506 10034
intro 10035
gen 10036
mp 9917 1506 10037
intro 10038
dne 10039
intro 10040
mp 9918 1506 1506
intro 10042
intro 10043
mp 9920 1506 10044
intro 10045
dne 10046
mp 9918 10041 10047
intro 10048
mp 9920 1506 10006
intro 10050
dne 10051
mp 352 10049 10052
intro 10053
mp 9922 1506 1506
intro 10055
intro 10056
mp 9924 1506 10057
intro 10058
dne 10059
mp 352 10060 10021
mp 9921 10054 10061
mp 9932 10024 10062
subst 1027 338 51 10063 7557
mp 9926 9928 10064
intro 10065
subst 9852 1 0 1506 1506
mp 9925 10066 10067
intro 10068
subst 9867 5 0 1506 1506
mp 9912 10069 10070
intro 10071
dne 10072
mp 778 1506 10073
intro 10074
mp 207 9899 10075
intro 10076
dne 10077
mp 778 1506 10078
intro 10079
mp 834 9890 10080
intro 10081
dne 10082
intro 10083
imp 745 761
imp 10085 89
spec 344 5 1506
mp 745 10087 1506
intro 10088
mp 745 1506 1506
mp 760 10090 1506
intro 10091
mp 10086 10089 10092
mp 9654 1506 10093
intro 10094
gen 10095
mp 762 1506 10096
intro 10097
dne 10098
intro 10099
mp 763 1506 1506
intro 10101
intro 10102
mp 765 1506 10103
intro 10104
dne 10105
mp 763 10100 10106
intro 10107
mp 342 1506 1506
intro 10109
intro 10110
mp 765 1506 10111
intro 10112
dne 10113
mp 342 10108 10114
intro 10115
mp 767 1506 1506
intro 10117
intro 10118
mp 769 1506 10119
intro 10120
dne 10121
mp 352 10122 10021
mp 766 10116 10123
mp 343 10084 10124
intro 10125
imp 1301 8928
= 980 338
imp 10128 89
all 10129
imp 10130 89
imp 10131 748
imp 10132 89
spec 344 17 1506
mp 10131 10134 1506
intro 10135
mp 10131 1506 1506
mp 747 10137 1506
intro 10138
mp 10133 10136 10139
mp 10127 1506 10140
intro 10141
gen 10142
mp 749 1506 10143
intro 10144
dne 10145
intro 10146
mp 750 1506 1506
intro 10148
intro 10149
mp 752 1506 10150
intro 10151
dne 10152
mp 750 10147 10153
intro 10154
intro 10090
intro 10156
mp 752 1506 10157
intro 10158
dne 10159
mp 745 10155 10160
intro 10161
mp 754 1506 1506
intro 10163
intro 10164
mp 756 1506 10165
intro 10166
dne 10167
mp 352 10168 10021
mp 753 10162 10169
mp 9654 10126 10170
intro 10171
intro 10172
intro 10173
intro 10174
gen 10175
gen 10176
gen 10177
gen 10178
gen 10179
mp 787 9653 10180
intro 10181
+ 3352 689
= 10183 711
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
+ 3352 691
= 710 10191
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
+ 688 142
+ 10199 2153
+ 529 142
+ 10201 2208
= 10200 10202
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
+ 10201 2153
= 10210 6678
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
all 10215
imp 10216 89
= 10200 6678
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
all 10222
imp 10223 89
imp 10217 10224
imp 10209 10225
+ 1718 529
+ 10227 5213
= 10228 5216
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
= 10228 6818
imp 10236 89
all 10237
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 6825 10242
imp 10235 10243
all 10244
* 5673 5
+ 142 10246
* 5673 1
+ 127 10248
= 10247 10249
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
+ 127 10246
+ 17 10248
= 10257 10258
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
= 10247 10258
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
all 10270
imp 10271 89
imp 10265 10272
imp 10256 10273
all 10274
all 10275
spec 662 142 1506
spec 10276 150 10277
spec 10245 18 10278
spec 10226 25 10279
+ 529 2208
= 6833 10281
imp 10282 89
all 10283
imp 10284 89
imp 10285 89
all 10286
imp 10287 89
+ 688 17
+ 10289 2153
+ 529 17
+ 10291 2208
= 10290 10292
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
imp 10288 10299
+ 1718 5213
= 10301 5216
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
+ 1718 17
+ 10309 5213
+ 588 5215
= 10310 10311
imp 10312 89
all 10313
imp 10314 89
imp 10315 89
all 10316
imp 10317 89
imp 10308 10318
all 10319
+ 148 10246
+ 588 10248
= 10321 10322
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
imp 10256 10329
all 10330
all 10331
spec 686 142 1506
spec 10332 127 10333
spec 10320 17 10334
spec 10300 5 10335
mp 699 10336 1506
mp 10198 10280 10337
+ 142 2153
= 10339 5194
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
+ 528 2153
+ 532 2208
= 10347 10348
imp 10349 89
all 10350
imp 10351 89
imp 10352 89
all 10353
imp 10354 89
imp 10346 10355
+ 529 5213
= 10357 5216
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
all 10362
imp 10363 89
+ 17 529
+ 10365 5213
+ 532 5215
= 10366 10367
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
all 10372
imp 10373 89
imp 10364 10374
all 10375
+ 528 10246
+ 532 10248
= 10377 10378
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 10256 10385
all 10386
all 10387
spec 583 142 1506
spec 10388 5 10389
spec 10376 1 10390
spec 10356 17 10391
mp 708 10392 1506
mp 10190 10338 10393
intro 10394
intro 10395
gen 10396
gen 10397
gen 10398
gen 10399
gen 10400
mp 725 10182 10401
intro 10402
+ 709 2142
= 10404 10191
imp 10405 89
all 10406
imp 10407 89
spec 10207 5 1506
spec 10406 1 1506
= 10404 1
+ 542 17
+ 6932 127
= 10413 1
+ 543 17
+ 5182 127
= 10416 1
+ 1975 532
= 1 10183
= 10183 1
+ 532 1975
+ 127 142
+ 10422 2179
= 10423 1
+ 1975 127
+ 17 10425
+ 2179 1
+ 127 10427
+ 2179 128
= 10428 10429
+ 142 8
+ 5 143
= 10431 10432
all 10433
spec 34 17 1506
spec 10434 1975 10435
spec 10430 127 10436
+ 127 1975
+ 17 10438
+ 142 2179
+ 127 10440
= 10441 128
spec 6946 1975 6947
refl 10439
law 10444
subst 10442 10438 10425 10443 10445
+ 10422 1
+ 127 143
= 10447 10448
= 9531 10431
all 10450
spec 23 17 1506
spec 10451 127 10452
spec 10449 1975 10453
subst 10424 10439 10426 10446 10454
subst 10424 10426 10418 10437 10455
+ 10422 689
= 10457 10447
refl 534
law 10459
subst 10458 533 1975 2188 10460
+ 1 689
= 10183 10462
spec 6946 17 6947
refl 675
law 10465
subst 10463 588 532 10464 10466
subst 10420 534 10421 10461 10467
subst 10420 10421 10418 10456 10468
subst 10419 675 10418 10469 10466
+ 10425 17
+ 2179 142
+ 10472 127
= 10473 1
+ 1975 588
+ 2179 3352
= 10476 10427
refl 10475
law 10478
subst 10477 588 532 10464 10479
+ 10472 1
+ 2179 143
= 10481 10482
+ 7073 5
+ 10484 1
+ 7073 8
= 10485 10486
all 10487
spec 23 1975 1506
spec 10488 127 10489
spec 10483 17 10490
subst 10474 10475 10418 10480 10491
+ 1 127
= 10416 10493
= 5182 143
subst 10495 533 1975 2188 7050
subst 6934 10438 10425 10443 10496
refl 10415
law 10498
subst 10494 543 10425 10497 10499
subst 10417 10471 10418 10492 10500
subst 10417 10418 675 10470 10501
= 10413 10493
refl 10412
law 10504
subst 10503 542 543 1506 10505
subst 10414 10415 675 10502 10506
+ 2030 528
= 1 10413
+ 2030 142
+ 10510 17
+ 2135 529
+ 10512 127
= 10513 1
+ 2030 148
+ 2135 709
+ 2135 1
= 10516 10517
spec 7064 17 7065
refl 10515
law 10520
subst 10518 148 528 10519 10521
+ 10512 1
+ 2135 5857
= 10523 10524
+ 7002 5
+ 10526 1
+ 7002 8
= 10527 10528
all 10529
spec 23 2030 1506
spec 10530 142 10531
spec 10525 17 10532
subst 10514 10515 10508 10522 10533
+ 142 2030
spec 7064 2030 7065
= 6932 5857
refl 542
law 10538
subst 10537 530 2030 2145 10539
subst 6933 10535 10510 10536 10540
subst 10503 542 10510 10541 10505
subst 10414 10511 10508 10534 10542
subst 10509 10412 10508 10543 10505
+ 528 2030
+ 127 529
+ 10546 2135
= 10547 1
+ 17 10510
+ 127 10517
+ 2135 128
= 10550 10551
spec 10434 2030 10435
spec 10552 142 10553
+ 17 10535
+ 529 2135
+ 127 10556
= 10557 128
refl 10555
law 10559
subst 10558 10535 10510 10536 10560
+ 10546 1
+ 127 5857
= 10562 10563
spec 10451 142 10452
spec 10564 2030 10565
subst 10548 10555 10549 10561 10566
subst 10548 10549 10508 10554 10567
+ 10546 2142
= 10569 10562
refl 531
law 10571
subst 10570 530 2030 2145 10572
+ 1 2142
= 10404 10574
refl 674
law 10576
subst 10575 148 528 10519 10577
subst 10411 531 10545 10573 10578
subst 10411 10545 10508 10568 10579
subst 10411 10508 10412 10544 10580
subst 10411 10412 675 10507 10581
mp 676 10410 10582
intro 10583
mp 10408 10409 10584
intro 10585
mp 10209 1506 10586
intro 10587
gen 10588
mp 546 1506 10589
intro 10590
dne 10591
mp 10198 1506 10592
intro 10593
gen 10594
mp 549 1506 10595
intro 10596
dne 10597
intro 10598
gen 10599
gen 10600
gen 10601
gen 10602
mp 687 10403 10603
intro 10604
+ 9945 1
= 10606 17
imp 10607 89
imp 342 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
all 10614
spec 447 1 1506
spec 446 338 10616
mp 352 10617 10021
= 51 17
imp 346 10619
= 388 127
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
imp 387 10625
imp 10626 89
imp 352 10627
imp 10628 89
imp 10620 10629
imp 10630 89
= 7520 367
imp 10632 89
all 10633
imp 10634 89
= 383 367
imp 10636 89
all 10637
imp 10638 89
+ 51 368
= 10640 664
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
= 10640 9702
imp 10648 89
all 10649
imp 10650 89
imp 10651 89
all 10652
imp 10653 89
= 7 367
imp 10655 89
all 10656
imp 10657 89
imp 10658 381
imp 10639 10659
imp 10654 10660
= 184 367
imp 10662 89
all 10663
imp 10664 89
imp 10658 119
imp 10665 10666
imp 9768 10667
all 10668
spec 640 367 1506
spec 10669 51 10670
spec 10661 338 10671
+ 726 370
= 10640 10673
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
+ 3243 370
= 10640 10681
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
= 9710 9702
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
all 10693
imp 10694 89
imp 10695 10654
imp 10688 10696
+ 127 370
= 10640 10698
imp 10699 89
all 10700
imp 10701 89
imp 10702 89
all 10703
imp 10704 89
imp 9768 10654
imp 10705 10706
all 10707
+ 142 368
= 10709 10698
imp 10710 89
all 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
= 10709 9702
imp 10717 89
all 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 9768 10723
imp 10716 10724
all 10725
all 10726
spec 662 367 1506
spec 10727 51 10728
spec 10708 249 10729
spec 10697 338 10730
= 9681 400
imp 10732 89
all 10733
imp 10734 89
imp 10735 89
all 10736
imp 10737 89
= 9690 10681
imp 10739 89
all 10740
imp 10741 89
imp 10742 89
all 10743
imp 10744 89
imp 10695 10745
= 9690 10698
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
all 10751
imp 10752 89
imp 9768 10753
all 10754
spec 578 367 1506
spec 10755 249 10756
spec 10746 51 10757
spec 408 17 1506
mp 10631 10759 1506
mp 10738 10758 10760
mp 10680 10731 10761
mp 9688 10762 1506
mp 10647 10672 10763
+ 338 338
= 10765 367
spec 10637 338 1506
= 10765 1
= 1 367
= 367 1
s 7576
= 1 7659
+ 7576 0
s 10773
= 10774 208
add0 7576
law 10776
refl 10774
law 10778
subst 10775 10773 7576 10777 10779
addS 7576 0
law 10781
subst 7660 10774 10771 10780 10782
refl 7659
law 10784
subst 10772 7659 10771 10783 10785
= 367 208
refl 367
law 10788
subst 10787 366 7576 7696 10789
subst 10770 10771 7659 10786 10790
subst 10770 7659 7577 7673 10791
subst 10769 367 7577 10792 10789
+ 7542 338
= 10794 7583
refl 10794
law 10796
subst 10795 338 7542 7555 10797
+ 1 338
= 10765 10799
refl 10765
law 10801
subst 10800 338 7542 7555 10802
subst 10768 10794 7582 10798 10803
subst 10768 7582 7577 7593 10804
subst 10768 7577 367 10793 10805
mp 10766 10767 10806
intro 10807
mp 10639 10764 10808
= 7572 367
spec 10633 51 1506
subst 7575 7577 367 10793 7700
mp 10810 10811 10812
intro 10813
mp 10635 10809 10814
mp 9926 9928 10815
intro 10816
* 338 17
+ 10818 1
= 10819 127
imp 10820 89
imp 342 10821
imp 10822 89
imp 10823 770
= 10606 142
imp 10825 89
imp 342 10826
imp 10827 89
imp 10828 9852
all 10829
imp 449 3929
= 457 688
imp 10832 89
all 10833
imp 10834 89
imp 10835 89
imp 434 10836
imp 10837 89
imp 455 10838
imp 10839 89
imp 10831 10840
imp 10841 89
imp 5317 10842
all 10843
all 10844
spec 472 17 1506
spec 10845 338 10846
spec 10830 5 10847
spec 10824 1 10848
mp 10610 10849 1506
subst 770 1 51 1506 10850
mp 10631 10817 10851
intro 10852
spec 344 1 1506
mp 342 10854 1506
mp 207 10855 1506
mp 317 10853 10856
mp 89 1506 10857
intro 10858
imp 346 3661
= 354 127
imp 10861 89
all 10862
imp 10863 89
imp 10864 89
imp 352 10865
imp 10866 89
imp 352 10867
imp 10868 89
imp 10860 10869
imp 10870 89
= 0 338
spec 3662 338 3663
mp 352 10873 10021
= 275 367
imp 10875 89
all 10876
imp 10877 89
+ 0 368
= 10879 664
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
all 10884
imp 10885 89
= 10879 9702
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
all 10891
imp 10892 89
imp 10658 347
imp 10878 10894
imp 10893 10895
spec 10669 0 10670
spec 10896 338 10897
= 10879 10673
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
all 10903
imp 10904 89
= 10879 10681
imp 10906 89
all 10907
imp 10908 89
imp 10909 89
all 10910
imp 10911 89
imp 10695 10893
imp 10912 10913
= 10879 10698
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
all 10919
imp 10920 89
imp 9768 10893
imp 10921 10922
all 10923
spec 10727 0 10728
spec 10924 249 10925
spec 10914 338 10926
= 9681 371
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
spec 10746 0 10757
spec 379 17 1506
mp 10871 10936 1506
mp 10934 10935 10937
mp 10905 10927 10938
mp 9688 10939 1506
mp 10886 10898 10940
+ 51 366
= 10942 367
spec 10876 366 1506
= 10942 1
= 10942 275
refl 10942
law 10947
subst 10946 366 7576 7696 10948
subst 10945 7577 367 10793 10949
mp 10943 10944 10950
intro 10951
mp 10878 10941 10952
mp 10635 10953 10814
mp 10872 10874 10954
intro 10955
subst 770 1 0 1506 10850
mp 10871 10956 10957
mp 89 1506 10958
intro 10959
mp 207 10859 10960
intro 10961
dne 10962
intro 10963
mp 10607 1506 1506
intro 10965
intro 10966
mp 10609 1506 10967
intro 10968
dne 10969
mp 10607 10964 10970
intro 10971
mp 10609 1506 10111
intro 10973
dne 10974
mp 342 10972 10975
intro 10976
mp 10610 10977 1506
mp 89 1506 10978
intro 10979
gen 10980
mp 10612 1506 10981
intro 10982
dne 10983
mp 89 1506 10984
intro 10985
gen 10986
mp 10615 10618 10987
intro 10988
dne 10989
intro 10990
gen 10991
mp 673 10605 10992
intro 10993
= 690 6888
imp 10995 89
all 10996
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
= 6833 6896
imp 11002 89
all 11003
imp 11004 89
imp 11005 89
all 11006
imp 11007 89
= 10301 6905
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
all 11013
imp 11014 89
+ 4412 10246
+ 688 10248
= 11016 11017
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
* 4412 148
+ 1718 11025
= 11026 6905
imp 11027 89
all 11028
imp 11029 89
spec 11022 150 1506
* 1718 150
+ 688 11032
* 1718 25
+ 142 11034
= 11033 11035
spec 11028 25 1506
= 11026 1
+ 688 6928
+ 11039 2153
* 4412 142
+ 1718 11041
* 4412 17
+ 11042 11043
= 11044 1
+ 529 7090
+ 11046 2153
+ 688 5678
+ 11048 11043
= 11049 1
+ 5193 7090
+ 688 11043
+ 11052 5678
= 11053 1
+ 6896 7090
+ 10357 5678
= 11056 1
+ 7073 142
+ 6957 11058
* 4412 150
+ 529 11060
= 1 11061
= 11061 1
+ 6957 7073
+ 142 11064
* 5 4412
* 127 4412
+ 11066 11067
+ 529 11068
= 11069 1
+ 142 7073
+ 6957 11071
+ 529 11067
+ 11066 11073
+ 11066 1
= 11074 11075
spec 7064 7073 7065
refl 11072
law 11078
subst 11076 11071 11058 11077 11079
+ 529 11075
+ 11066 5857
= 11081 11082
+ 688 8
+ 5 5862
= 11084 11085
all 11086
spec 34 142 1506
spec 11087 6957 11088
spec 11083 7073 11089
subst 11070 11072 11059 11080 11090
= 11061 5857
= 11060 1
* 1718 42
* 4412 622
= 11095 1
+ 2208 7090
+ 5213 5678
= 11098 1
+ 6957 7090
+ 11066 5678
= 11101 11075
* 1 4412
= 5215 11103
spec 66 1718 1506
spec 11104 17 11105
refl 11100
law 11107
subst 11102 7090 7073 11106 11108
+ 1 5678
= 11098 11110
spec 11104 1 11105
refl 11097
law 11113
subst 11111 2208 6957 11112 11114
subst 11099 11100 11064 11109 11115
* 4412 8
+ 5213 5215
= 11117 11118
* 5673 8
+ 10246 10248
= 11120 11121
all 11122
spec 74 1718 1506
spec 11123 1 11124
spec 11119 17 11125
subst 11096 11097 11064 11116 11126
= 11060 5215
= 128 10493
spec 15 17 1506
spec 11129 1 11130
refl 11034
law 11132
subst 11128 25 42 11131 11133
subst 11093 11094 11064 11127 11134
refl 11035
law 11136
subst 11092 11034 11064 11135 11137
subst 11063 11065 11059 11091 11138
subst 11062 11035 11059 11139 11137
+ 6957 142
+ 11141 7073
+ 11066 529
+ 11143 11067
= 11144 1
+ 11143 1
= 11146 11082
* 17 5673
+ 11148 5
+ 11149 1
+ 11148 8
= 11150 11151
all 11152
spec 23 6957 1506
spec 11153 142 11154
spec 11147 7073 11155
subst 11145 11072 11059 11080 11156
+ 11141 7090
+ 11143 5678
= 11159 11146
refl 11158
law 11161
subst 11160 7090 7073 11106 11162
= 11056 11110
= 10357 1
+ 142 6957
spec 7064 6957 7065
= 10357 5857
refl 6896
law 11169
subst 11168 2208 6957 11112 11170
subst 11165 11166 11141 11167 11171
refl 11055
law 11173
subst 11164 6896 11141 11172 11174
subst 11057 11158 11142 11163 11175
subst 11057 11142 11059 11157 11176
subst 11057 11059 11035 11140 11177
= 11053 11110
refl 11051
law 11180
subst 11179 5193 6896 1506 11181
subst 11054 11055 11035 11178 11182
+ 7073 529
+ 6965 11184
= 1 11053
+ 6965 529
+ 11187 7073
* 17 4412
+ 11189 688
+ 11190 11067
= 11191 1
+ 529 7073
+ 6965 11193
+ 688 11067
+ 11189 11195
+ 11189 1
= 11196 11197
+ 1 688
= 5862 11199
spec 15 529 1506
spec 11200 7073 11201
refl 11194
law 11203
subst 11198 11193 11184 11202 11204
+ 11190 1
+ 11189 5862
= 11206 11207
* 127 5673
+ 11209 5
+ 11210 1
+ 11209 8
= 11211 11212
all 11213
spec 23 6965 1506
spec 11214 529 11215
spec 11208 7073 11216
subst 11192 11194 11185 11205 11217
+ 11187 7090
+ 11190 5678
= 11220 11206
refl 11219
law 11222
subst 11221 7090 7073 11106 11223
= 11052 1
+ 529 6965
spec 11200 6965 11201
= 11052 5862
spec 11104 5 11105
refl 5193
law 11230
subst 11228 2153 6965 11229 11231
subst 11225 11226 11187 11227 11232
subst 11179 5193 11187 11233 11181
subst 11054 11219 11188 11224 11234
subst 11054 11188 11185 11218 11235
subst 11186 11051 11185 11236 11181
+ 11184 6965
+ 11067 688
+ 11239 11189
= 11240 1
+ 7073 11187
+ 11067 11197
+ 11067 1
+ 11189 11244
= 11243 11245
* 142 5673
+ 11247 8
+ 11247 1
+ 5 11249
= 11248 11250
all 11251
spec 34 7073 1506
spec 11252 6965 11253
spec 11246 529 11254
+ 7073 11226
+ 688 11189
+ 11067 11257
= 11258 11244
refl 11256
law 11260
subst 11259 11226 11187 11227 11261
+ 11239 1
+ 11067 5862
= 11263 11264
+ 11247 5
+ 11266 1
= 11267 11248
all 11268
spec 23 7073 1506
spec 11269 529 11270
spec 11265 6965 11271
subst 11241 11256 11242 11262 11272
subst 11241 11242 11185 11255 11273
+ 11184 2153
+ 11239 11043
= 11276 11263
refl 11275
law 11278
subst 11277 2153 6965 11229 11279
+ 1 11043
= 11049 11281
= 11048 1
= 11048 5862
refl 11046
law 11285
subst 11284 7090 7073 11106 11286
subst 11283 11193 11184 11202 11287
refl 11047
law 11289
subst 11282 11046 11184 11288 11290
subst 11050 11275 11238 11280 11291
subst 11050 11238 11185 11274 11292
subst 11050 11185 11051 11237 11293
subst 11050 11051 11035 11183 11294
= 11044 11281
refl 11040
law 11297
subst 11296 11039 11046 1506 11298
subst 11045 11047 11035 11295 11299
+ 7002 688
+ 6965 11301
= 1 11044
+ 11301 6965
* 142 4412
+ 11305 1718
+ 11306 11189
= 11307 1
+ 6965 688
+ 7002 11309
+ 11305 11197
+ 11305 1
+ 11189 11312
= 11311 11313
* 529 5673
+ 11315 8
+ 11315 1
+ 5 11317
= 11316 11318
all 11319
spec 34 7002 1506
spec 11320 6965 11321
spec 11314 688 11322
+ 688 6965
+ 7002 11324
+ 1718 11189
+ 11305 11326
= 11327 11312
+ 1718 1
+ 1 1718
= 11329 11330
spec 15 688 1506
spec 11331 6965 11332
refl 11325
law 11334
subst 11328 11324 11309 11333 11335
+ 11306 1
+ 11305 11329
= 11337 11338
+ 11315 5
+ 11340 1
= 11341 11316
all 11342
spec 23 7002 1506
spec 11343 688 11344
spec 11339 6965 11345
subst 11308 11325 11310 11336 11346
subst 11308 11310 11302 11323 11347
+ 11301 2153
+ 11306 11043
= 11350 11337
refl 11349
law 11352
subst 11351 2153 6965 11229 11353
= 11042 1
+ 688 7002
spec 11331 7002 11332
= 11042 11329
spec 11104 127 11105
refl 11039
law 11360
subst 11358 6928 7002 11359 11361
subst 11355 11356 11301 11357 11362
subst 11296 11039 11301 11363 11298
subst 11045 11349 11304 11354 11364
subst 11045 11304 11302 11348 11365
subst 11303 11040 11302 11366 11298
+ 6965 7002
+ 688 11368
+ 11189 11305
+ 1718 11370
= 11371 1
+ 6965 11356
+ 1718 11305
+ 11189 11374
= 11375 11197
refl 11373
law 11377
subst 11376 11356 11301 11357 11378
+ 1718 11197
+ 11189 11329
= 11380 11381
+ 4412 8
+ 4412 1
+ 5 11384
= 11383 11385
all 11386
spec 34 688 1506
spec 11387 6965 11388
spec 11382 7002 11389
subst 11372 11373 11302 11379 11390
= 11026 11329
= 11025 1
* 1718 622
* 4412 528
= 11395 1
+ 2153 6928
+ 11043 11041
= 11398 1
+ 6965 6928
+ 11189 11041
= 11401 11197
refl 11400
law 11403
subst 11402 6928 7002 11359 11404
+ 1 11041
= 11398 11406
refl 11397
law 11408
subst 11407 2153 6965 11229 11409
subst 11399 11400 11368 11405 11410
* 4412 25
+ 11043 5215
= 11412 11413
spec 11123 5 11124
spec 11414 127 11415
subst 11396 11397 11368 11411 11416
= 11025 5215
spec 6946 5 6947
refl 11032
law 11420
subst 11418 150 622 11419 11421
subst 11393 11394 11368 11417 11422
refl 11033
law 11424
subst 11392 11032 11368 11423 11425
subst 11038 11369 11302 11391 11426
subst 11038 11302 11040 11367 11427
subst 11038 11040 11035 11300 11428
mp 11036 11037 11429
intro 11430
mp 11030 11031 11431
intro 11432
mp 11024 1506 11433
intro 11434
gen 11435
mp 6899 1506 11436
intro 11437
dne 11438
mp 11015 1506 11439
intro 11440
gen 11441
mp 6902 1506 11442
intro 11443
dne 11444
mp 11008 1506 11445
intro 11446
gen 11447
mp 546 1506 11448
intro 11449
dne 11450
mp 11001 1506 11451
intro 11452
gen 11453
mp 549 1506 11454
intro 11455
dne 11456
intro 11457
intro 11458
gen 11459
gen 11460
gen 11461
gen 11462
mp 663 10994 11463
intro 11464
imp 7760 1205
imp 136 11466
spec 229 5 1506
spec 11467 1 11468
+ 5 142
= 980 11470
imp 11471 89
all 11472
imp 11473 89
imp 11474 136
imp 657 11475
+ 5 529
= 184 11477
imp 11478 89
all 11479
imp 11480 89
imp 11481 123
imp 708 11482
all 11483
spec 630 17 1506
spec 11484 5 11485
spec 11476 1 11486
mp 566 11487 1506
= 128 622
imp 11489 89
all 11490
imp 11491 89
imp 4947 3444
imp 8372 11493
spec 7965 17 7966
spec 11494 42 11495
mp 635 11496 1506
spec 11490 1 1506
mp 1592 11498 11131
intro 11499
mp 11492 11497 11500
mp 626 11488 11501
mp 123 11469 11502
= 7 532
imp 11504 89
all 11505
imp 11506 89
= 184 11470
imp 11508 89
all 11509
imp 11510 89
imp 11511 123
imp 650 11512
spec 11484 1 11485
spec 11513 5 11514
+ 17 530
= 11516 5174
imp 11517 89
all 11518
imp 11519 89
imp 11520 89
all 11521
imp 11522 89
imp 657 11523
= 5253 6888
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
all 11529
imp 11530 89
imp 708 11531
all 11532
spec 578 17 1506
spec 11533 5 11534
spec 11524 1 11535
mp 566 11536 1506
mp 575 11515 11537
= 128 532
imp 11539 89
all 11540
imp 11541 89
+ 5 17
spec 4949 11543 4950
mp 434 11544 1506
= 18 11543
spec 11540 5 1506
spec 11129 5 11130
mp 11546 11547 11548
intro 11549
mp 11542 11545 11550
mp 11507 11538 11551
mp 219 11503 11552
intro 11553
intro 11554
intro 11555
gen 11556
gen 11557
gen 11558
mp 641 11465 11559
intro 11560
+ 622 1
= 11562 17
imp 11563 89
all 11564
imp 11565 89
= 980 528
imp 11567 89
all 11568
imp 11569 89
+ 528 1
= 11571 5
imp 11572 89
all 11573
imp 11574 89
imp 11575 3444
imp 11570 11576
spec 7965 42 7966
spec 11577 5 11578
mp 626 11579 1506
imp 201 11575
imp 650 11581
+ 10365 1
= 11583 5
imp 11584 89
all 11585
imp 11586 89
imp 201 11587
imp 708 11588
all 11589
spec 613 17 1506
spec 11590 1 11591
spec 11582 5 11592
mp 575 11593 11537
mp 215 8426 1506
mp 618 11594 11595
mp 11566 11580 11596
mp 8430 8431 11597
intro 11598
dne 11599
intro 11600
intro 11601
gen 11602
gen 11603
gen 11604
mp 631 11561 11605
intro 11606
imp 8423 7760
spec 221 5 1506
spec 11608 1 11609
mp 215 11610 1506
mp 219 9410 11611
imp 1205 136
spec 125 5 1506
spec 11613 1 11614
subst 807 1 5 1506 4125
mp 119 11615 11616
mp 123 1506 11617
intro 11618
mp 815 11612 11619
intro 11620
gen 11621
gen 11622
mp 621 11607 11623
intro 11624
= 128 412
imp 11626 89
all 11627
imp 11628 89
imp 3444 136
imp 11629 11630
imp 123 4947
imp 9539 11632
all 11633
spec 140 5 1506
spec 11634 6 11635
spec 11631 1 11636
mp 9100 11637 9114
mp 201 11638 1506
= 10447 17
imp 11640 89
all 11641
imp 11642 89
= 174 17
imp 11644 89
all 11645
imp 11646 89
= 10447 150
imp 11648 89
all 11649
imp 11650 89
+ 142 529
+ 11652 1
= 11653 148
imp 11654 89
all 11655
imp 11656 89
= 149 5
imp 11658 89
all 11659
imp 11660 89
= 11653 5
imp 11662 89
all 11663
imp 11664 89
imp 11661 11665
imp 11657 11666
+ 529 688
+ 11668 1
= 11669 17
imp 11670 89
all 11671
imp 11672 89
= 11669 5
imp 11674 89
all 11675
imp 11676 89
imp 123 11677
imp 11673 11678
all 11679
spec 140 532 1506
spec 11680 25 11681
spec 11667 5 11682
= 5857 5
imp 11684 89
all 11685
imp 11686 89
= 11653 9530
imp 11688 89
all 11689
imp 11690 89
imp 11687 11691
imp 8210 11692
+ 10291 1
+ 529 5
= 11694 11695
imp 11696 89
all 11697
imp 11698 89
imp 123 11699
imp 8220 11700
all 11701
+ 10289 1
= 11703 150
imp 11704 89
all 11705
imp 11706 89
imp 123 11707
imp 8231 11708
all 11709
all 11710
spec 159 17 1506
spec 11711 17 11712
spec 11702 127 11713
spec 11693 1 11714
mp 4819 11715 8245
imp 207 11687
imp 4487 11717
spec 487 127 1506
spec 11718 1 11719
+ 148 533
= 542 11721
imp 11722 89
all 11723
imp 11724 89
imp 11725 89
all 11726
imp 11727 89
imp 11728 4045
imp 4045 11728
imp 11730 89
imp 11729 11731
+ 10291 691
= 690 11733
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 11740 4487
imp 4487 11740
imp 11742 89
imp 11741 11743
imp 11744 89
+ 588 2208
= 6677 11746
imp 11747 89
all 11748
imp 11749 89
imp 11750 89
all 11751
imp 11752 89
imp 11753 3477
imp 3477 11753
imp 11755 89
imp 11754 11756
imp 11757 89
all 11758
spec 603 127 1506
spec 11759 17 11760
spec 11745 1 11761
mp 11729 1506 1506
intro 11763
intro 11764
mp 11732 11762 11765
intro 11766
dne 11767
= 1 150
refl 25
law 11770
subst 11769 25 5 1506 11771
subst 6670 5 25 11772 1506
mp 11728 11768 11773
mp 4045 11720 11774
mp 207 11775 1506
mp 4947 11716 11776
mp 11651 11683 11777
= 150 1
imp 11779 11661
spec 125 25 1506
spec 11780 5 11781
mp 120 11782 1506
mp 11647 11778 11783
intro 11784
imp 5816 5641
spec 204 17 1506
spec 11786 5 11787
mp 3440 11788 1506
= 5349 1
= 5349 128
refl 9588
law 11792
subst 11791 0 1 6513 11793
subst 11790 25 5 1506 11794
= 1 5349
add0 17
law 11797
subst 11796 9588 17 11798 11793
subst 5594 9588 5 11795 11799
mp 37 11789 11800
intro 11801
mp 207 11785 11802
mp 11643 1506 11803
intro 11804
gen 11805
mp 122 11639 11806
intro 11807
dne 11808
intro 11809
intro 11810
gen 11811
gen 11812
gen 11813
mp 614 11625 11814
intro 11815
+ 0 558
= 567 11817
imp 11818 89
all 11819
imp 11820 89
imp 11821 89
all 11822
imp 11823 89
+ 0 533
= 11516 11825
imp 11826 89
all 11827
imp 11828 89
imp 11829 89
all 11830
imp 11831 89
imp 11832 4045
spec 526 17 1506
spec 11833 1 11834
+ 588 556
+ 5349 558
= 11836 11837
imp 11838 89
all 11839
imp 11840 89
imp 11841 89
all 11842
imp 11843 89
+ 532 530
+ 9588 533
= 11845 11846
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
= 642 11825
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
all 11858
imp 11859 89
imp 11853 11860
+ 528 689
+ 532 691
= 11862 11863
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 11870 6895
all 11871
imp 10355 10346
all 11873
all 11874
spec 554 17 1506
spec 11875 1 11876
spec 11872 0 11877
spec 11861 5 11878
+ 3352 530
= 11880 643
imp 11881 89
all 11882
imp 11883 89
imp 11884 89
all 11885
imp 11886 89
= 1 9588
refl 1597
law 11889
subst 11888 1597 5 1599 11890
refl 8
law 11892
spec 11524 8 11535
mp 596 11894 1506
subst 11523 8 8 11893 11895
subst 11887 5 1597 11891 11896
mp 11844 11879 11897
mp 11824 11835 11898
intro 11899
mp 597 1506 11900
= 11836 568
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
+ 3352 533
= 11516 11909
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
imp 11887 11916
spec 11533 8 11534
spec 11917 5 11918
+ 8849 533
= 11516 11920
imp 11921 89
all 11922
imp 11923 89
imp 11924 89
all 11925
imp 11926 89
imp 11860 11853
imp 6895 11870
all 11929
all 10356
all 11931
spec 583 17 1506
spec 11932 1 11933
spec 11930 0 11934
spec 11928 5 11935
imp 4045 11832
spec 586 17 1506
spec 11937 1 11938
mp 505 11939 1506
mp 11824 11936 11940
subst 11927 8 8 11893 11941
subst 11887 1597 5 1599 11942
mp 11908 11919 11943
intro 11944
mp 598 11901 11945
intro 11946
gen 11947
gen 11948
gen 11949
mp 604 11816 11950
intro 11951
= 557 11817
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
all 11957
imp 11958 89
+ 17 3596
= 11960 517
imp 11961 89
all 11962
imp 11963 89
spec 11957 0 1506
+ 5 3593
= 11966 6566
spec 11962 1 1506
= 11960 1
= 163 1
+ 0 163
= 1 11971
= 11971 1
+ 0 265
spec 3 265 1506
= 11971 2
refl 6566
law 11977
subst 11976 70 265 2227 11978
subst 11973 11974 265 11975 11979
subst 11972 6566 265 11980 11978
subst 11970 265 6566 11981 2227
subst 1205 70 6566 11982 9633
= 11960 25
refl 11966
law 11985
subst 11984 3593 0 3595 11986
subst 11969 1597 5 1599 11987
subst 11969 5 6566 11983 11988
mp 11967 11968 11989
intro 11990
mp 11964 11965 11991
intro 11992
mp 11959 1506 11993
intro 11994
gen 11995
mp 483 1506 11996
intro 11997
dne 11998
intro 11999
gen 12000
gen 12001
mp 587 11952 12002
intro 12003
+ 10546 689
+ 10422 691
= 12005 12006
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
all 12011
imp 12012 89
+ 142 688
+ 12014 2153
+ 11652 2208
= 12015 12016
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
= 10569 12006
imp 12024 89
all 12025
imp 12026 89
spec 12021 5 1506
spec 12025 1 1506
= 10569 1
+ 17 542
+ 127 6932
= 12032 1
+ 17 543
+ 127 5182
= 12035 1
= 1 10457
= 10457 1
subst 12038 10421 10418 10456 10461
subst 12037 534 10418 12039 10460
= 12035 128
refl 12034
law 12042
subst 12041 543 10425 10497 12043
subst 12036 10426 10418 10437 12044
subst 12036 10418 534 12040 12045
= 12032 128
refl 12031
law 12048
subst 12047 542 543 1506 12049
subst 12033 12034 534 12046 12050
= 1 12032
subst 12047 542 10510 10541 12049
subst 12033 10549 10508 10554 12053
subst 12052 12031 10508 12054 12049
subst 12030 10545 10508 10568 10573
subst 12030 10508 12031 12055 12056
subst 12030 12031 534 12051 12057
mp 535 12029 12058
intro 12059
mp 12027 12028 12060
intro 12061
mp 12023 1506 12062
intro 12063
gen 12064
mp 546 1506 12065
intro 12066
dne 12067
mp 12013 1506 12068
intro 12069
gen 12070
mp 549 1506 12071
intro 12072
dne 12073
intro 12074
gen 12075
gen 12076
gen 12077
gen 12078
mp 584 12004 12079
intro 12080
spec 5188 1 1506
= 559 557
spec 5176 5 1506
+ 142 1422
= 1 12085
refl 557
law 12087
subst 12086 557 559 1506 12088
mp 12083 12084 12089
intro 12090
mp 5178 12082 12091
intro 12092
mp 5190 1506 12093
intro 12094
gen 12095
mp 562 1506 12096
intro 12097
dne 12098
mp 5181 1506 12099
intro 12100
gen 12101
mp 565 1506 12102
intro 12103
dne 12104
intro 12105
gen 12106
gen 12107
gen 12108
mp 579 12081 12109
intro 12110
= 6932 692
imp 12112 89
all 12113
imp 12114 89
spec 10286 5 1506
spec 12113 1 1506
= 12031 12034
+ 1 6932
+ 1 5182
= 12119 12120
= 6932 5182
imp 12121 12122
+ 1 11039
= 12124 13
= 11039 5
imp 12125 12126
all 12127
spec 46 542 1506
spec 12128 543 12129
spec 12123 17 12130
= 1 12035
subst 12132 12034 10418 12045 12043
subst 12038 10418 12034 12133 12039
subst 12030 534 12034 12134 1506
= 1 10569
subst 12136 531 10508 12056 10572
subst 12033 10508 531 12137 12054
subst 12033 531 12034 12135 12138
mp 12118 12131 12139
mp 544 12117 12140
intro 12141
mp 12115 12116 12142
intro 12143
mp 10288 1506 12144
intro 12145
gen 12146
mp 537 1506 12147
intro 12148
dne 12149
mp 699 1506 12150
intro 12151
gen 12152
mp 540 1506 12153
intro 12154
dne 12155
intro 12156
gen 12157
gen 12158
gen 12159
gen 12160
mp 555 12111 12161
intro 12162
+ 127 161
= 558 12164
imp 12165 89
all 12166
imp 12167 89
= 558 161
imp 12169 89
all 12170
imp 12171 89
= 533 9530
imp 12173 89
all 12174
imp 12175 89
imp 12176 3473
imp 4487 12177
= 691 18
imp 12179 89
all 12180
imp 12181 89
= 691 17
imp 12183 89
all 12184
imp 12185 89
imp 12182 12186
imp 3477 12187
all 12188
spec 514 127 1506
spec 12189 17 12190
spec 12178 163 12191
= 163 163
spec 12170 5 1506
refl 163
law 12195
mp 12193 12194 12196
intro 12197
mp 12172 12192 12198
= 456 516
spec 12166 1 1506
= 556 1
= 1 12164
refl 516
law 12204
subst 12203 516 517 1506 12205
+ 0 556
= 1 12207
= 12207 1
+ 0 263
spec 3 263 1506
= 12207 2
refl 517
law 12213
subst 12212 456 263 2083 12214
subst 12209 12210 263 12211 12215
subst 12208 517 263 12216 12214
subst 12202 263 517 12217 2083
subst 12202 517 516 12206 12218
mp 12200 12201 12219
intro 12220
mp 12168 12199 12221
mp 1102 1506 12222
intro 12223
gen 12224
mp 520 1506 12225
intro 12226
dne 12227
mp 497 1506 12228
intro 12229
gen 12230
mp 523 1506 12231
intro 12232
dne 12233
intro 12234
gen 12235
gen 12236
mp 527 12163 12237
intro 12238
= 456 11543
imp 12240 89
all 12241
imp 12242 89
= 558 18
imp 12244 89
all 12245
imp 12246 89
imp 12247 4045
imp 4041 12248
= 533 18
imp 12250 89
all 12251
imp 12252 89
imp 12253 4487
imp 4483 12254
all 12255
spec 509 17 1506
spec 12256 1 12257
spec 12249 5 12258
mp 505 12259 1506
subst 4045 8 13 1594 1506
mp 12243 12260 12261
intro 12262
intro 12263
gen 12264
gen 12265
gen 12266
mp 515 12239 12267
intro 12268
+ 3352 1
= 12270 142
imp 12271 89
all 12272
imp 12273 89
spec 102 142 1506
subst 3477 0 17 3696 12275
intro 12276
= 128 0
imp 12278 89
all 12279
imp 12280 89
spec 492 17 1506
+ 0 142
= 10447 12283
imp 12284 89
all 12285
imp 12286 89
+ 0 5
= 9531 12288
imp 12289 89
all 12290
imp 12291 89
= 143 0
imp 12293 89
all 12294
imp 12295 89
imp 12292 12296
+ 11695 1
= 12298 18
imp 12299 89
all 12300
imp 12301 89
= 5857 17
imp 12303 89
all 12304
imp 12305 89
imp 12302 12306
all 12307
spec 181 17 1506
spec 12308 0 12309
spec 12297 127 12310
= 12270 12283
imp 12312 89
all 12313
imp 12314 89
= 10447 3352
imp 12316 89
all 12317
imp 12318 89
= 11653 10201
imp 12320 89
all 12321
imp 12322 89
+ 10201 1
= 12324 5
imp 12325 89
all 12326
imp 12327 89
imp 12328 11665
imp 12323 12329
+ 0 127
spec 11680 588 11681
spec 12330 12331 12332
= 532 588
= 10422 1
imp 12335 11665
spec 125 532 1506
spec 12336 588 12337
= 1 3352
refl 588
law 12340
subst 12339 588 532 10464 12341
mp 12334 12338 12342
mp 12319 12333 12343
= 143 12283
imp 12345 89
all 12346
imp 12347 89
= 12324 529
imp 12349 89
all 12350
imp 12351 89
imp 11687 12328
imp 12352 12353
+ 688 529
+ 12355 1
= 12356 17
imp 12357 89
all 12358
imp 12359 89
= 12356 5
imp 12361 89
all 12362
imp 12363 89
imp 123 12364
imp 12360 12365
all 12366
spec 140 588 1506
spec 12367 127 12368
spec 12354 12331 12369
mp 12274 12370 1506
= 127 12331
= 142 1
imp 12373 11687
spec 125 127 1506
spec 12374 12331 12375
= 1 12283
spec 3 127 1506
refl 12331
law 12379
subst 12377 12331 127 12378 12380
mp 12372 12376 12381
mp 12348 12371 12382
mp 12315 12344 12383
mp 12287 12311 12384
mp 12281 12282 12385
mp 449 12277 12386
intro 12387
= 5611 142
imp 12389 89
all 12390
imp 12391 89
= 12270 530
imp 12393 89
all 12394
imp 12395 89
= 12324 2142
imp 12397 89
all 12398
imp 12399 89
= 8232 5
imp 12401 89
all 12402
imp 12403 89
imp 12404 12328
imp 12400 12405
spec 12367 558 12368
spec 12406 127 12407
= 588 558
= 3352 1
imp 12410 12328
spec 125 588 1506
spec 12411 558 12412
= 1 530
refl 558
law 12415
subst 12414 558 588 1506 12416
mp 12409 12413 12417
mp 12396 12408 12418
= 5400 142
imp 12420 89
all 12421
imp 12422 89
= 5611 1422
imp 12424 89
all 12425
imp 12426 89
= 8232 1628
imp 12428 89
all 12429
imp 12430 89
+ 1628 1
= 12432 5
imp 12433 89
all 12434
imp 12435 89
imp 12436 12404
imp 12431 12437
+ 6928 1
= 12439 17
imp 12440 89
all 12441
imp 12442 89
= 12439 5
imp 12444 89
all 12445
imp 12446 89
imp 123 12447
imp 12443 12448
all 12449
spec 140 558 1506
spec 12450 556 12451
spec 12438 127 12452
= 5862 688
imp 12454 89
all 12455
imp 12456 89
= 8232 689
imp 12458 89
all 12459
imp 12460 89
imp 123 12461
imp 12457 12462
= 11329 1718
imp 12464 89
all 12465
imp 12466 89
+ 7090 1
= 12468 2153
imp 12469 89
all 12470
imp 12471 89
imp 123 12472
imp 12467 12473
all 12474
= 11384 127
imp 12476 89
all 12477
imp 12478 89
+ 11043 1
= 12480 163
imp 12481 89
all 12482
imp 12483 89
imp 123 12484
imp 12479 12485
all 12486
all 12487
spec 172 142 1506
spec 12488 142 12489
spec 12475 1 12490
spec 12463 5 12491
spec 107 142 1506
mp 8220 12492 12493
mp 219 12494 11611
mp 12427 12453 12495
= 556 127
= 1422 1
imp 12498 12436
spec 125 556 1506
spec 12499 127 12500
mp 12497 12501 1506
mp 12423 12496 12502
mp 12392 12419 12503
mp 12274 12388 12504
mp 9343 1506 12505
intro 12506
= 691 142
imp 12508 89
all 12509
imp 12510 89
spec 12509 1 1506
= 5174 3352
= 10462 5993
= 689 142
imp 12514 12515
+ 1 7090
= 12517 13
= 7090 5
imp 12518 12519
all 12520
spec 46 533 1506
spec 12521 127 12522
spec 12516 142 12523
= 690 1
+ 1628 689
= 12526 1
* 688 150
= 12528 1
= 12528 691
refl 3375
law 12531
subst 12530 25 5 1506 12532
subst 12529 530 3352 1506 12533
= 1 12528
* 688 128
+ 1628 691
= 12536 12537
spec 2211 17 2212
spec 12538 1 12539
subst 12535 3375 3376 12540 12532
subst 12527 3375 3352 12534 12541
= 690 10462
= 1 1628
refl 1422
law 12545
subst 12544 1422 142 1506 12546
refl 5174
law 12548
subst 12543 142 1422 12547 12549
subst 12525 3376 3352 12542 12550
mp 12513 12524 12551
mp 9340 12512 12552
intro 12553
mp 12511 1506 12554
intro 12555
gen 12556
mp 122 1506 12557
intro 12558
dne 12559
mp 9343 1506 12560
intro 12561
mp 215 12507 12562
intro 12563
dne 12564
mp 9343 1506 12565
intro 12566
gen 12567
mp 3347 1506 12568
intro 12569
dne 12570
mp 4041 1506 12571
intro 12572
gen 12573
mp 496 1506 12574
intro 12575
dne 12576
intro 12577
intro 12578
gen 12579
gen 12580
gen 12581
mp 510 12269 12582
intro 12583
spec 229 1 1506
spec 228 0 12585
mp 491 12586 1506
mp 112 12587 3452
intro 12588
gen 12589
mp 493 12584 12590
intro 12591
= 5300 17
imp 12593 89
all 12594
imp 12595 89
= 128 163
imp 12597 89
all 12598
imp 12599 89
= 143 161
imp 12601 89
all 12602
imp 12603 89
= 162 5
imp 12605 89
all 12606
imp 12607 89
imp 12608 4947
imp 12604 12609
imp 123 11687
imp 12306 12611
all 12612
spec 140 17 1506
spec 12613 70 12614
spec 12610 5 12615
= 143 556
imp 12617 89
all 12618
imp 12619 89
imp 283 12620
spec 479 17 1506
spec 12621 1 12622
mp 283 12623 6452
mp 12600 12616 12624
imp 11970 12608
spec 125 70 1506
spec 12626 5 12627
mp 481 12628 1506
mp 12596 12625 12629
intro 12630
= 163 456
subst 12632 1 0 1506 3814
subst 11970 3593 0 3595 12633
subst 1205 70 0 12634 9633
mp 306 1506 12635
intro 12636
mp 207 12631 12637
mp 132 1506 12638
intro 12639
gen 12640
mp 483 1506 12641
intro 12642
dne 12643
intro 12644
intro 12645
gen 12646
gen 12647
mp 488 12592 12648
intro 12649
+ 4246 1
= 12651 69
imp 12652 89
all 12653
imp 12654 89
= 25 4246
imp 12656 89
all 12657
imp 12658 89
* 127 51
= 128 12660
imp 12661 89
all 12662
imp 12663 89
+ 12660 1
= 12665 5
imp 12666 89
all 12667
imp 12668 89
imp 12669 136
imp 12664 12670
spec 11634 9168 11635
spec 12671 59 12672
= 5 9168
spec 11613 9168 11614
= 1 4246
refl 9168
law 12677
subst 12676 9168 5 8035 12678
mp 12674 12675 12679
mp 12659 12673 12680
= 12665 163
imp 12682 89
all 12683
imp 12684 89
imp 283 12685
imp 4819 12686
= 162 556
imp 12688 89
all 12689
imp 12690 89
imp 123 12691
imp 8210 12692
all 12693
spec 8139 5 8140
spec 12694 51 12695
spec 12687 1 12696
mp 3519 12697 3619
mp 283 12698 1506
mp 12655 12681 12699
intro 12700
gen 12701
gen 12702
mp 480 12650 12703
intro 12704
mp 451 1506 6550
mp 434 1506 6544
spec 459 5 1506
mp 438 1506 5532
intro 12709
dne 12710
mp 436 12708 12711
intro 12712
mp 461 12707 12713
intro 12714
intro 12715
mp 465 12706 12716
intro 12717
intro 12718
gen 12719
gen 12720
gen 12721
gen 12722
mp 473 12705 12723
intro 12724
spec 410 1 1506
mp 283 12726 1506
imp 5307 89
all 12728
imp 12729 89
imp 5320 89
all 12731
imp 12732 89
subst 1011 5 208 1506 3599
+ 5894 5
= 12735 142
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
imp 3412 12740
imp 12741 89
imp 12742 89
all 12743
spec 429 1 1506
spec 428 17 12745
+ 5906 1
= 12747 529
imp 12748 89
imp 4937 12749
imp 12750 89
imp 12751 89
all 12752
imp 12753 89
imp 12754 89
all 12755
imp 12756 89
= 7 1165
imp 12758 89
all 12759
imp 12760 89
+ 1170 1
= 12762 688
imp 12763 89
imp 12761 12764
imp 12765 89
imp 12766 89
all 12767
imp 12768 89
imp 12769 89
all 12770
imp 12771 89
spec 12770 1 1506
imp 4169 12737
imp 12774 89
spec 12752 5 1506
mp 4169 1506 1506
mp 12736 12777 1506
intro 12778
mp 12775 12776 12779
intro 12780
mp 12754 12773 12781
intro 12782
mp 12772 1506 12783
intro 12784
gen 12785
mp 12738 1506 12786
intro 12787
dne 12788
intro 12789
mp 12739 1506 1506
intro 12791
intro 12792
mp 12741 1506 12793
intro 12794
dne 12795
mp 12739 12790 12796
intro 12797
mp 3412 1506 1506
intro 12799
intro 12800
mp 12741 1506 12801
intro 12802
dne 12803
mp 3412 12798 12804
intro 12805
mp 12742 12806 1506
mp 12757 1506 12807
intro 12808
gen 12809
mp 12744 12746 12810
intro 12811
dne 12812
subst 12733 208 5 12734 12813
mp 12730 1506 12814
intro 12815
gen 12816
mp 211 12727 12817
intro 12818
dne 12819
intro 12820
gen 12821
gen 12822
mp 448 12725 12823
intro 12824
= 418 183
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
imp 416 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
imp 428 12835
all 12836
= 12735 0
imp 12838 89
all 12839
imp 12840 89
imp 12841 89
imp 3412 12842
imp 12843 89
imp 12844 89
all 12845
imp 12846 89
ind 428
+ 58 0
= 12849 0
imp 12850 89
all 12851
imp 12852 89
imp 12853 89
imp 315 12854
imp 12855 89
spec 12845 0 1506
spec 315 1 1506
mp 315 1506 12858
* 208 0
+ 12860 0
= 12861 0
spec 12851 0 1506
* 6 0
+ 12864 0
= 12865 1
mul0 208
law 12867
add0 12860
law 12869
subst 12866 12860 0 12868 12870
mp 12862 12863 12871
intro 12872
mp 12853 12859 12873
intro 12874
mp 12856 12857 12875
intro 12876
mp 12847 12848 12877
+ 1173 5
= 12879 412
imp 12880 89
all 12881
imp 12882 89
imp 12883 89
imp 4937 12884
imp 12885 89
imp 12886 89
all 12887
imp 12888 89
mp 422 1506 1506
intro 12890
intro 12891
mp 424 1506 12892
intro 12893
dne 12894
* 1165 1
+ 12896 5
= 12897 939
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
imp 12761 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
= 6 412
imp 12908 89
= 8975 939
imp 12910 89
all 12911
imp 12912 89
+ 1173 183
= 12914 412
imp 12915 89
all 12916
imp 12917 89
imp 12918 89
imp 12913 12919
imp 12920 89
spec 12905 6 1506
= 184 939
imp 12923 89
all 12924
imp 12925 89
imp 9585 89
imp 12927 9072
imp 3444 12928
spec 225 6 1506
spec 12929 412 12930
mp 12926 12931 1506
mp 12909 12932 1506
mp 12913 1506 12933
+ 417 6
= 12935 183
spec 12916 1 1506
+ 1170 183
= 12938 1
s 418
+ 1170 17
s 12941
= 12942 208
refl 12940
law 12944
subst 12943 418 17 1506 12945
addS 417 5
law 12947
subst 12939 12940 183 12946 12948
mp 12936 12937 12949
intro 12950
mp 12918 12934 12951
intro 12952
mp 12921 12922 12953
intro 12954
mp 12907 1506 12955
intro 12956
+ 1173 0
= 12958 412
imp 12959 89
all 12960
imp 12961 89
imp 12962 89
imp 5812 12963
imp 12964 89
spec 12905 0 1506
spec 315 127 1506
mp 5812 1506 12967
* 412 208
+ 12969 0
= 12970 183
spec 12960 208 1506
+ 6324 0
= 12973 1
+ 417 412
= 6167 1
+ 64 1
+ 64 183
= 12977 12978
= 1 939
subst 9584 6 412 1506 9602
refl 412
law 12982
subst 12980 412 6 12981 12983
+ 58 6
refl 12985
law 12986
subst 12979 6 412 12984 12987
subst 12976 12935 183 12949 12988
mulS 412 1
law 12990
add0 12969
law 12992
subst 12974 12969 12975 12991 12993
subst 12974 12975 183 12989 12994
mp 12971 12972 12995
intro 12996
mp 12962 12968 12997
intro 12998
mp 12965 12966 12999
intro 13000
mp 12907 1506 13001
intro 13002
mp 12909 12957 13003
intro 13004
dne 13005
mp 12907 1506 13006
intro 13007
gen 13008
mp 421 12895 13009
intro 13010
dne 13011
intro 13012
mp 416 1506 1506
intro 13014
intro 13015
mp 424 1506 13016
intro 13017
dne 13018
mp 416 13013 13019
mp 12889 1506 13020
intro 13021
gen 13022
mp 427 1506 13023
intro 13024
dne 13025
intro 13026
gen 13027
mp 12837 12878 13028
gen 13029
mp 430 12825 13030
intro 13031
spec 213 1 1506
mp 207 13033 6515
intro 13034
gen 13035
mp 411 13032 13036
intro 13037
+ 260 368
= 13039 400
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
all 13044
imp 13045 89
imp 387 390
imp 13047 89
* 367 0
+ 249 13049
= 13050 400
imp 13051 89
all 13052
imp 13053 89
spec 13044 0 1506
+ 250 13049
* 367 9237
+ 51 13057
= 13056 13058
spec 13052 9237 1506
= 13050 1
* 388 388
+ 9945 51
* 13063 13063
= 13064 1
+ 252 252
+ 252 13066
+ 252 13067
+ 1 13068
+ 1 13069
+ 1 13070
+ 1 13071
+ 51 13072
* 367 9239
+ 51 13074
= 1 13075
= 13075 275
= 13074 1
* 7577 9147
+ 5 250
* 7577 13080
= 13081 1
+ 1 13067
+ 1 13083
+ 1 13084
+ 9147 13085
+ 250 250
+ 250 13087
+ 5 13088
+ 5 13089
+ 5 13090
+ 13080 13091
= 13092 1
+ 252 13085
+ 1 13094
+ 250 13091
+ 5 13096
= 13097 8
= 13096 1
+ 252 13084
+ 1 13100
+ 250 13090
+ 5 13102
= 13103 8
= 13102 1
+ 252 13083
+ 1 13106
+ 250 13089
+ 5 13108
= 13109 8
spec 9250 13067 9256
refl 13107
law 13112
subst 13110 13106 13069 13111 13113
spec 9250 13083 9256
subst 13105 13107 13070 13114 13115
refl 13101
law 13117
subst 13104 13100 13070 13116 13118
spec 9250 13084 9256
subst 13099 13101 13071 13119 13120
refl 13095
law 13122
subst 13098 13094 13071 13121 13123
+ 13080 1
= 13125 9249
spec 23 1 1506
spec 22 252 13127
spec 13126 13085 13128
subst 13093 13095 13072 13124 13129
* 51 9147
* 7576 9147
+ 13131 13132
* 51 13080
* 7576 13080
+ 13134 13135
= 13136 1
+ 9147 13132
+ 13080 13135
= 13139 13125
= 13135 1
+ 1 13066
+ 1 13142
+ 9147 13143
+ 5 13087
+ 5 13145
+ 13080 13146
= 13147 1
+ 252 13143
+ 1 13149
+ 250 13146
+ 5 13151
= 13152 8
= 13151 1
+ 252 13142
+ 1 13155
+ 250 13145
+ 5 13157
= 13158 8
spec 9250 13066 9256
refl 13156
law 13161
subst 13159 13155 13083 13160 13162
spec 9250 13142 9256
subst 13154 13156 13084 13163 13164
refl 13150
law 13166
subst 13153 13149 13084 13165 13167
spec 13126 13143 13128
subst 13148 13150 13085 13168 13169
* 7542 9147
+ 13131 13171
* 7542 13080
+ 13134 13173
= 13174 1
+ 9147 13171
+ 13080 13173
= 13177 13125
= 13173 1
+ 9147 9147
+ 13080 13080
= 13181 1
+ 252 9147
+ 1 13183
+ 250 13080
+ 5 13185
= 13186 8
spec 9250 252 9256
refl 13184
law 13189
subst 13187 13183 13142 13188 13190
spec 13126 9147 13128
subst 13182 13184 13143 13191 13192
+ 13131 13131
+ 13134 13134
= 13195 1
+ 9147 13131
+ 13080 13134
= 13198 13125
= 13134 1
* 51 252
+ 55 13201
* 51 250
+ 1446 13203
= 13204 1
+ 1 13201
+ 5 13203
= 13207 8
spec 56 252 1506
refl 13206
law 13210
subst 13208 13201 252 13209 13211
+ 1 13203
= 13204 13213
refl 13202
law 13215
subst 13214 55 1 1576 13216
subst 13205 13206 9147 13212 13217
spec 7620 1 7621
spec 7619 252 13219
subst 13200 13202 9147 13218 13220
refl 13197
law 13222
subst 13199 13131 9147 13221 13223
+ 1 13134
= 13195 13225
refl 13194
law 13227
subst 13226 13131 9147 13221 13228
subst 13196 13197 13180 13224 13229
spec 7636 9147 7642
subst 13179 13194 13180 13230 13231
subst 13179 13180 13143 13193 13232
refl 13176
law 13234
subst 13178 13171 13143 13233 13235
+ 1 13173
= 13174 13237
refl 13172
law 13239
subst 13238 13131 9147 13221 13240
subst 13175 13176 13144 13236 13241
* 7576 1
+ 55 7634
= 13243 13244
spec 7640 7542 7641
spec 13245 9147 13246
subst 13141 13172 13144 13242 13247
subst 13141 13144 13085 13170 13248
refl 13138
law 13250
subst 13140 13132 13085 13249 13251
+ 1 13135
= 13136 13253
refl 13133
law 13255
subst 13254 13131 9147 13221 13256
subst 13137 13138 13086 13252 13257
* 7577 1
+ 55 13243
= 13259 13260
spec 7640 7576 7641
spec 13261 9147 13262
subst 13082 13133 13086 13258 13263
subst 13082 13086 13072 13130 13264
* 7577 9237
* 7577 9239
= 13267 13259
refl 13266
law 13269
subst 13268 9237 9147 9244 13270
* 1 9239
= 13074 13272
refl 13057
law 13274
subst 13273 367 7577 10792 13275
subst 13078 13266 13079 13271 13276
subst 13078 13079 13072 13265 13277
refl 13058
law 13279
subst 13077 13057 13072 13278 13280
subst 13076 13058 13073 13281 13280
+ 51 9140
* 13283 13283
+ 51 9144
* 13285 13285
= 13286 1
+ 13283 13070
+ 250 13088
+ 5 13289
+ 5 13290
+ 13285 13291
= 13292 1
+ 9140 13070
+ 51 13294
+ 9144 13291
+ 51 13296
= 13297 275
+ 9144 1
+ 5 8
= 13299 13300
spec 22 1 13127
spec 13301 13070 13302
refl 13295
law 13304
subst 13298 13294 13072 13303 13305
+ 13285 1
+ 51 13299
= 13307 13308
spec 7590 9140 7591
spec 13309 13070 13310
subst 13293 13295 13073 13306 13311
* 51 13283
* 9140 13283
+ 13313 13314
* 51 13285
* 9144 13285
+ 13316 13317
= 13318 1
+ 13283 13314
+ 13285 13317
= 13321 13307
= 13317 1
+ 13142 13142
+ 13145 13145
= 13325 1
+ 13066 13142
+ 1 13327
+ 13087 13145
+ 5 13329
= 13330 8
= 13329 1
+ 252 13155
+ 250 13157
= 13334 881
refl 13333
law 13336
subst 13335 13155 13083 13160 13337
+ 13087 1
+ 250 881
= 13339 13340
+ 249 5
+ 13342 1
= 13343 9251
all 13344
spec 23 252 1506
spec 13345 252 13346
spec 13341 13142 13347
subst 13332 13333 13106 13338 13348
subst 13332 13106 13069 13111 13349
refl 13328
law 13351
subst 13331 13327 13069 13350 13352
+ 13145 1
+ 5 13339
= 13354 13355
spec 22 13066 13127
spec 13356 13142 13357
subst 13326 13328 13070 13353 13358
* 1 13283
+ 13360 13360
* 5 13285
+ 13362 13362
= 13363 1
+ 13142 13360
+ 13145 13362
= 13366 13354
= 13362 1
* 1 9140
+ 52 13369
* 5 9144
+ 9168 13371
= 13372 1
+ 1 13369
+ 5 13371
= 13375 8
* 5 8
+ 250 59
= 13377 13378
spec 73 1 9179
spec 13379 1 13380
refl 13374
law 13382
subst 13376 13369 13066 13381 13383
+ 1 13371
= 13372 13385
refl 13370
law 13387
subst 13386 52 1 9172 13388
subst 13373 13374 13142 13384 13389
spec 9178 9140 9180
subst 13368 13370 13142 13390 13391
refl 13365
law 13393
subst 13367 13360 13142 13392 13394
+ 1 13362
= 13363 13396
refl 13361
law 13398
subst 13397 13360 13142 13392 13399
subst 13364 13365 13324 13395 13400
* 9144 1
+ 59 59
= 13402 13403
spec 80 1 1506
spec 79 1 13405
spec 13404 13283 13406
subst 13323 13361 13324 13401 13407
subst 13323 13324 13070 13359 13408
refl 13320
law 13410
subst 13322 13314 13070 13409 13411
+ 1 13317
= 13318 13413
= 13316 1
* 51 9140
+ 861 13416
* 51 9144
+ 861 13418
= 13419 1
+ 51 13416
+ 51 13418
= 13422 275
= 13418 1
spec 7619 1 13219
subst 13424 7635 9140 9968 13425
refl 13421
law 13427
subst 13423 13416 9140 13426 13428
+ 1 13418
= 13419 13430
refl 13417
law 13432
subst 13431 861 51 7604 13433
subst 13420 13421 13283 13429 13434
spec 7616 9140 7622
subst 13415 13417 13283 13435 13436
refl 13315
law 13438
subst 13414 13313 13283 13437 13439
subst 13319 13320 13288 13412 13440
* 13285 1
+ 55 13402
= 13442 13443
spec 7640 9140 7641
spec 13444 13283 13445
subst 13287 13315 13288 13441 13446
subst 13287 13288 13073 13312 13447
* 13283 388
* 13285 13063
= 13450 13442
= 13063 1
+ 9140 51
+ 9144 51
= 13454 1
+ 1 275
+ 5 275
= 13457 7588
spec 34 1 1506
spec 33 51 13459
spec 13458 1 13460
+ 1 7674
+ 5 8524
= 13463 8
refl 13462
law 13465
subst 13464 7674 275 8523 13466
spec 13301 51 13302
subst 13455 13462 13456 13467 13468
subst 13455 13456 13283 13461 13469
= 13063 7674
refl 388
law 13472
subst 13471 353 9140 9975 13473
subst 13452 13453 13283 13470 13474
refl 13449
law 13476
subst 13451 388 13283 13475 13477
* 1 13063
= 13064 13479
refl 13062
law 13481
subst 13480 388 13283 13475 13482
subst 13065 13449 13284 13478 13483
subst 13065 13284 13073 13448 13484
subst 13065 13073 13058 13282 13485
+ 252 13049
= 13487 13064
= 1 13063
subst 13489 388 5 1506 13473
subst 1011 5 388 13490 3599
+ 13064 13049
= 13492 1
= 1 13064
subst 13494 13062 13073 13485 13482
+ 13073 0
add0 13073
law 13497
+ 13073 13049
+ 5 13291
+ 5 13500
+ 51 13501
+ 13502 13049
+ 13502 1
= 13503 13504
= 13049 1
* 7577 0
mul0 7577
law 13508
* 1 0
= 13049 13510
refl 13049
law 13512
subst 13511 367 7577 10792 13513
subst 13506 13507 0 13509 13514
refl 13499
law 13516
subst 13505 13049 0 13515 13517
+ 1 13049
= 13492 13519
+ 13062 13049
refl 13521
law 13522
subst 13520 13062 13073 13485 13523
subst 13493 13499 13496 13518 13524
subst 13493 13496 13073 13498 13525
subst 13493 13073 13062 13495 13526
subst 13488 388 5 13491 13527
subst 13061 13062 13058 13486 13528
mp 13059 13060 13529
intro 13530
mp 13054 13055 13531
intro 13532
intro 13533
mp 387 1506 1506
mp 389 13535 1506
intro 13536
mp 13048 13534 13537
mp 13046 1506 13538
intro 13539
gen 13540
mp 391 1506 13541
intro 13542
dne 13543
intro 13544
mp 392 1506 1506
intro 13546
intro 13547
mp 394 1506 13548
intro 13549
dne 13550
mp 392 13545 13551
intro 13552
intro 13535
intro 13554
mp 394 1506 13555
intro 13556
dne 13557
mp 387 13553 13558
intro 13559
mp 396 1506 1506
intro 13561
intro 13562
mp 398 1506 13563
intro 13564
dne 13565
mp 352 13566 10021
mp 395 13560 13567
intro 13568
gen 13569
mp 409 13038 13570
intro 13571
= 13039 371
imp 13573 89
all 13574
imp 13575 89
imp 13576 89
all 13577
imp 13578 89
imp 352 356
imp 13580 89
= 13050 371
imp 13582 89
all 13583
imp 13584 89
spec 13577 0 1506
* 367 252
+ 0 13587
= 13056 13588
spec 13583 252 1506
* 354 354
* 9947 9947
= 13592 1
* 367 250
+ 0 13594
= 1 13595
= 13595 1
+ 0 13068
spec 3 13068 1506
= 13595 2
= 13594 1
* 7577 252
* 7577 250
= 13603 1
* 7576 252
+ 13201 13605
* 7576 250
+ 13203 13607
= 13608 1
+ 252 13605
+ 250 13607
= 13611 881
= 13607 1
* 7542 252
+ 13201 13614
* 7542 250
+ 13203 13616
= 13617 1
+ 252 13614
+ 250 13616
= 13620 881
= 13616 1
+ 13201 13201
+ 13203 13203
= 13624 1
+ 252 13201
+ 250 13203
= 13627 881
refl 13626
law 13629
subst 13628 13201 252 13209 13630
= 13624 13213
refl 13623
law 13633
subst 13632 13201 252 13209 13634
subst 13625 13626 13066 13631 13635
spec 7636 252 7642
subst 13622 13623 13066 13636 13637
refl 13619
law 13639
subst 13621 13614 13066 13638 13640
+ 1 13616
= 13617 13642
refl 13615
law 13644
subst 13643 13201 252 13209 13645
subst 13618 13619 13067 13641 13646
spec 13245 252 13246
subst 13613 13615 13067 13647 13648
refl 13610
law 13650
subst 13612 13605 13067 13649 13651
+ 1 13607
= 13608 13653
refl 13606
law 13655
subst 13654 13201 252 13209 13656
subst 13609 13610 13068 13652 13657
spec 13261 252 13262
subst 13604 13606 13068 13658 13659
* 1 250
= 13594 13661
refl 13587
law 13663
subst 13662 367 7577 10792 13664
subst 13601 13602 13068 13660 13665
refl 13588
law 13667
subst 13600 13587 13068 13666 13668
subst 13597 13598 13068 13599 13669
subst 13596 13588 13068 13670 13668
* 9140 9140
* 9144 9144
= 13673 1
+ 13066 13066
spec 13341 13066 13347
+ 13369 13369
+ 13371 13371
= 13678 1
+ 13066 13369
+ 13087 13371
= 13681 13339
refl 13680
law 13683
subst 13682 13369 13066 13381 13684
= 13678 13385
refl 13677
law 13687
subst 13686 13369 13066 13381 13688
subst 13679 13680 13675 13685 13689
spec 13404 9140 13406
subst 13674 13677 13675 13690 13691
subst 13674 13675 13068 13676 13692
* 9140 354
* 9144 9947
= 13695 13402
refl 13694
law 13697
subst 13696 354 9140 9979 13698
* 1 9947
= 13592 13700
refl 13591
law 13702
subst 13701 354 9140 9979 13703
subst 13593 13694 13672 13699 13704
subst 13593 13672 13068 13693 13705
subst 13593 13068 13588 13671 13706
= 13487 13592
subst 9948 354 5 1506 9977
subst 1011 5 354 13709 3599
+ 13592 13049
= 13711 1
= 1 13592
subst 13713 13591 13068 13706 13703
+ 13068 0
add0 13068
law 13716
+ 13068 13049
+ 13289 13049
+ 13289 1
= 13719 13720
refl 13718
law 13722
subst 13721 13049 0 13515 13723
= 13711 13519
+ 13591 13049
refl 13726
law 13727
subst 13725 13591 13068 13706 13728
subst 13712 13718 13715 13724 13729
subst 13712 13715 13068 13717 13730
subst 13712 13068 13591 13714 13731
subst 13708 354 5 13710 13732
subst 13061 13591 13588 13707 13733
mp 13589 13590 13734
intro 13735
mp 13585 13586 13736
intro 13737
intro 13738
mp 355 9986 1506
intro 13740
mp 13581 13739 13741
mp 13579 1506 13742
intro 13743
gen 13744
mp 357 1506 13745
intro 13746
dne 13747
intro 13748
mp 358 1506 1506
intro 13750
intro 13751
mp 360 1506 13752
intro 13753
dne 13754
mp 358 13749 13755
intro 13756
mp 360 1506 10006
intro 13758
dne 13759
mp 352 13757 13760
intro 13761
mp 362 1506 1506
intro 13763
intro 13764
mp 364 1506 13765
intro 13766
dne 13767
mp 352 13768 10021
mp 361 13762 13769
intro 13770
gen 13771
mp 380 13572 13772
intro 13773
imp 802 201
imp 745 13775
spec 3447 338 3448
spec 13776 1 13777
mp 342 13778 1506
mp 802 13779 7371
mp 195 3430 13780
intro 13781
dne 13782
mp 317 1506 13783
intro 13784
mp 317 1506 1506
intro 13786
mp 771 13785 13787
intro 13788
dne 13789
intro 13790
intro 13791
gen 13792
mp 345 13774 13793
intro 13794
= 251 246
imp 449 834
imp 13797 89
imp 806 318
all 13799
mp 449 1506 1506
intro 13801
intro 13802
mp 13797 1506 13803
intro 13804
dne 13805
imp 736 1350
all 13807
intro 9891
intro 13809
mp 13797 1506 13810
intro 13811
dne 13812
subst 13808 5 0 13813 1506
subst 13800 17 0 13806 13814
mp 320 1506 13815
intro 13816
+ 260 252
= 13818 246
imp 1242 207
imp 13820 89
imp 13819 13821
spec 310 17 1506
spec 13822 5 13823
mp 13796 13824 1506
mp 13798 13817 13825
intro 13826
= 261 252
subst 13828 1 0 1506 1506
mp 13796 13827 13829
intro 13830
intro 13831
intro 13832
gen 13833
gen 13834
gen 13835
mp 337 13795 13836
intro 13837
= 0 51
spec 3662 51 3663
spec 315 0 1506
mp 3668 13840 13841
imp 49 89
all 13843
imp 13844 89
spec 319 0 1506
spec 92 0 1506
mp 13845 13846 13847
mp 13845 13848 13847
mp 13839 13842 13849
intro 13850
mp 321 13838 13851
intro 13852
gen 6540
mp 316 13853 13854
intro 13855
= 250 0
spec 302 5 1506
= 2 249
imp 13859 89
all 13860
imp 13861 89
= 971 0
imp 13863 89
all 13864
imp 13865 89
= 8 260
imp 13867 89
all 13868
imp 13869 89
imp 13870 4141
imp 8093 13871
spec 229 250 1506
spec 13872 0 13873
+ 251 1
= 13875 0
imp 13876 89
all 13877
imp 13878 89
= 971 251
imp 13880 89
all 13881
imp 13882 89
= 8049 261
imp 13884 89
all 13885
imp 13886 89
+ 261 1
= 13888 5
imp 13889 89
all 13890
imp 13891 89
imp 13892 8093
imp 13887 13893
spec 8107 304 8108
spec 13894 0 13895
= 304 304
spec 13881 252 1506
refl 304
law 13899
mp 13897 13898 13900
intro 13901
mp 13883 13896 13902
= 304 0
= 251 1
imp 13905 13892
spec 125 304 1506
spec 13906 0 13907
subst 13905 246 0 4143 1506
mp 13904 13908 13909
mp 13879 13903 13910
mp 13866 13874 13911
spec 112 250 1506
mp 13862 13912 13913
mp 13857 13858 13914
mp 306 1506 13915
= 2 250
imp 13917 89
all 13918
imp 13919 89
= 8 249
imp 13921 89
all 13922
imp 13923 89
imp 13924 8591
imp 7826 13925
spec 229 252 1506
spec 13926 0 13927
= 881 251
imp 13929 89
all 13930
imp 13931 89
= 971 261
imp 13933 89
all 13934
imp 13935 89
imp 13892 7826
imp 13936 13937
spec 9109 304 9110
spec 13938 0 13939
+ 252 250
= 13941 304
spec 13930 250 1506
= 1 251
+ 1 249
= 971 13945
spec 15 250 1506
spec 13946 252 13947
subst 13944 304 13941 13948 13900
mp 13942 13943 13949
intro 13950
mp 13932 13940 13951
mp 13879 13952 13910
mp 8991 13928 13953
spec 112 252 1506
mp 13920 13954 13955
mp 292 4122 13956
mp 206 13916 13957
intro 13958
intro 13959
gen 13960
gen 13961
mp 311 13856 13962
intro 13963
spec 294 1 1506
mp 207 13965 1506
mp 292 13966 1506
intro 13967
dne 13968
mp 206 1506 13969
intro 13970
mp 206 1506 1506
intro 13972
mp 207 13971 13973
intro 13974
dne 13975
intro 13976
gen 13977
mp 303 13964 13978
intro 13979
= 250 208
imp 13981 89
all 13982
spec 213 252 1506
mp 293 13984 13966
* 727 208
* 249 208
= 13986 13987
+ 3243 726
* 13989 208
* 260 208
= 13990 13991
= 13989 260
imp 13992 13993
+ 9699 3243
* 13995 208
= 13996 236
= 13995 5
imp 13997 13998
all 13999
spec 244 727 1506
spec 14000 249 14001
spec 13994 1 14002
* 13989 1
= 14004 3255
* 13989 249
= 14006 1
* 1957 1957
+ 14008 3793
* 1324 1324
* 1329 1329
+ 14010 14011
= 14012 1
subst 3912 3831 3825 3910 3913
subst 14013 3861 3825 14014 1506
* 5 260
* 5 14016
* 5 726
* 5 14018
+ 14017 14019
= 1 14012
+ 14019 14017
* 17 3243
* 17 14023
+ 14024 1
+ 1 14024
= 14025 14026
spec 15 14019 1506
spec 14027 14017 14028
+ 14019 3793
+ 14024 14011
= 14031 14025
= 14011 1
* 142 1329
* 17 14034
= 14035 70
= 14034 1
* 2107 127
spec 2481 127 2482
* 161 142
= 14040 2028
refl 3728
law 14042
subst 14041 163 2107 2233 14043
= 1 14040
spec 2493 127 2494
subst 14045 3728 3721 14046 14043
subst 14037 3728 14038 14044 14047
subst 14037 14038 14016 14039 14048
refl 3722
law 14050
subst 14036 3721 14016 14049 14051
spec 2481 2107 2482
subst 14033 3722 14017 14052 14053
refl 14030
law 14055
subst 14032 3793 14017 14054 14056
+ 1 14011
= 14012 14058
= 14010 1
* 142 1957
* 5 14061
* 529 1324
* 17 14063
= 14064 70
= 14063 1
* 1957 142
spec 1985 142 1991
* 556 142
* 1422 529
= 14070 1975
refl 14069
law 14072
subst 14071 556 1957 1996 14073
= 1 14070
spec 2003 142 2009
subst 14075 14069 14061 14076 14073
subst 14066 14069 14067 14074 14077
subst 14066 14067 14018 14068 14078
refl 14062
law 14080
subst 14065 14061 14018 14079 14081
spec 1985 1957 1991
subst 14060 14062 14019 14082 14083
refl 14009
law 14085
subst 14059 14008 14019 14084 14086
subst 14013 14030 14022 14057 14087
subst 14013 14022 14020 14029 14088
subst 14021 14009 14020 14089 14086
+ 260 726
* 14091 250
+ 726 3243
* 14093 249
= 14094 1
* 726 250
+ 3627 14096
* 726 249
* 3243 249
+ 14098 14099
= 14100 1
+ 14017 14096
* 17 726
* 17 14103
+ 14104 14099
+ 14104 1
= 14105 14106
= 14099 1
* 5 1957
* 142 14109
* 17 1324
* 529 14111
= 14112 1
* 556 1957
* 1422 1324
= 14115 1640
refl 14114
law 14117
subst 14116 556 1957 1996 14118
= 1 14115
spec 2003 1957 2009
subst 14120 14114 14110 14121 14118
subst 14113 14114 14008 14119 14122
subst 14113 14008 14062 14083 14123
subst 14113 14062 14019 14082 14124
* 142 250
* 142 14126
* 529 249
* 529 14128
= 14129 533
= 14128 1
* 5 556
* 17 1422
= 14133 70
refl 14132
law 14135
subst 14134 556 1957 1996 14136
* 1957 5
spec 1985 5 1991
* 556 5
* 1422 17
= 14141 265
refl 14140
law 14143
subst 14142 556 1957 1996 14144
= 1 14141
spec 2003 5 2009
subst 14146 14140 14126 14147 14144
subst 14131 14140 14138 14145 14148
subst 14131 14138 14132 14139 14149
subst 14131 14132 14109 14137 14150
refl 14127
law 14152
subst 14130 14126 14109 14151 14153
* 529 533
= 4034 14155
spec 2007 142 2008
spec 14156 250 14157
subst 14108 14127 14110 14154 14158
subst 14108 14110 14019 14125 14159
refl 14102
law 14161
subst 14107 14096 14019 14160 14162
+ 1 14099
= 14100 14164
= 14098 1
* 17 1329
* 142 14167
= 14168 1
* 161 1329
= 14170 1639
refl 3743
law 14172
subst 14171 163 2107 2233 14173
= 1 14170
spec 2493 2107 2494
subst 14175 3743 3717 14176 14173
subst 14169 3743 3793 14174 14177
subst 14169 3793 3722 14053 14178
subst 14169 3722 14017 14052 14179
* 142 249
* 142 14181
= 14182 558
= 14181 1
* 17 161
= 14185 70
refl 3762
law 14187
subst 14186 163 2107 2233 14188
* 2107 5
spec 2481 5 2482
* 161 17
= 14192 265
refl 3770
law 14194
subst 14193 163 2107 2233 14195
= 1 14192
spec 2493 5 2494
subst 14197 3770 3757 14198 14195
subst 14184 3770 14190 14196 14199
subst 14184 14190 3762 14191 14200
subst 14184 3762 3716 14189 14201
refl 3758
law 14203
subst 14183 3757 3716 14202 14204
* 142 558
= 4021 14206
spec 2354 127 2355
spec 14207 250 14208
subst 14166 3758 3717 14205 14209
subst 14166 3717 14017 14180 14210
refl 14097
law 14212
subst 14165 3627 14017 14211 14213
subst 14101 14102 14020 14163 14214
* 14093 1
+ 4021 4034
= 14216 14217
* 3244 1
+ 4034 59
= 14219 14220
all 14221
spec 80 260 1506
spec 14222 726 14223
spec 14218 250 14224
subst 14095 14097 14020 14215 14225
= 14006 3710
+ 1 3243
= 8192 14228
spec 15 726 1506
spec 14229 260 14230
* 727 250
refl 14232
law 14233
subst 14227 727 14091 14231 14234
subst 14007 14092 14020 14226 14235
subst 14007 14020 14009 14090 14236
subst 14007 14009 3825 14015 14237
subst 14005 250 208 1506 14238
mp 13988 14003 14239
mp 728 1506 14240
intro 14241
gen 14242
mp 13983 13985 14243
intro 14244
dne 14245
intro 14246
intro 14247
gen 14248
gen 14249
gen 14250
gen 14251
mp 301 13980 14252
intro 14253
= 0 252
= 275 250
imp 14256 89
all 14257
imp 14258 89
spec 3662 252 3663
spec 290 1 1506
spec 289 1 14261
mp 283 14262 6452
mp 283 14263 6452
mp 14259 14260 14264
= 1 250
subst 14266 252 0 1506 8596
mp 14255 14265 14267
intro 14268
intro 14269
gen 14270
mp 295 14254 14271
intro 14272
+ 861 1
= 14274 69
imp 14275 89
all 14276
imp 14277 89
= 14274 5
imp 14279 89
all 14280
imp 14281 89
imp 14282 283
imp 865 14283
spec 3673 861 3674
spec 14284 59 14285
= 51 861
imp 381 283
spec 125 51 1506
spec 14288 861 14289
mp 14287 14290 9332
mp 865 14286 14291
= 14274 163
imp 14293 89
all 14294
imp 14295 89
imp 283 14296
imp 455 14297
+ 1562 1
= 14299 556
imp 14300 89
all 14301
imp 14302 89
imp 123 14303
imp 1248 14304
all 14305
= 14299 163
imp 14307 89
all 14308
imp 14309 89
imp 123 14310
imp 455 14311
all 14312
all 14313
spec 172 51 1506
spec 14314 5 14315
spec 14306 51 14316
spec 14298 1 14317
mp 279 14318 1506
mp 283 14319 1506
mp 14278 14292 14320
intro 14321
intro 14322
gen 14323
gen 14324
mp 291 14273 14325
intro 14326
= 14009 1
* 252 261
* 250 727
= 14330 1
* 252 250
* 250 249
= 14333 1
* 1 13661
= 1 3861
= 3861 1
* 5 64
* 1 14338
= 3840 59
= 3839 1
* 64 5
* 1954 1
* 5 70
= 14343 14344
spec 85 5 2034
spec 14345 5 14346
* 59 5
= 3847 265
refl 14348
law 14350
subst 14349 59 64 8014 14351
= 1 3847
spec 1989 1 1990
spec 84 5 14354
subst 14353 14348 14338 14355 14351
subst 14341 14348 14342 14352 14356
subst 14341 14342 13661 14347 14357
refl 14339
law 14359
subst 14340 14338 13661 14358 14360
spec 14345 64 14346
subst 14337 14339 14335 14361 14362
refl 268
law 14364
subst 14336 268 14335 14363 14365
* 5 59
= 3224 14367
spec 85 1 2034
spec 14368 250 14369
subst 14334 14335 268 14366 14370
= 3224 14333
refl 14332
law 14373
subst 14372 250 261 3281 14374
subst 14331 14332 268 14371 14375
* 1 260
* 1 14377
+ 3711 14378
= 1 14330
+ 249 260
* 252 14381
* 250 14091
= 14383 1
* 252 249
* 252 260
+ 14385 14386
* 250 260
* 250 726
+ 14388 14389
= 14390 1
+ 3711 14386
+ 14017 14389
+ 14017 1
= 14393 14394
spec 14368 260 14369
refl 14392
law 14397
subst 14395 14386 14378 14396 14398
+ 1 14389
= 14390 14400
spec 14368 249 14369
refl 14387
law 14403
subst 14401 14385 3711 14402 14404
subst 14391 14392 14379 14399 14405
* 250 8049
+ 14388 3224
= 14407 14408
* 249 8
* 249 5
+ 14411 788
= 14410 14412
all 14413
spec 74 252 1506
spec 14414 249 14415
spec 14409 260 14416
subst 14384 14387 14379 14406 14417
= 14330 3224
+ 1 726
= 8096 14420
spec 15 260 1506
spec 14421 249 14422
refl 14329
law 14424
subst 14419 261 14381 14423 14425
subst 14331 14382 14379 14418 14426
subst 14380 14329 14379 14427 14425
+ 14378 3711
+ 14019 1
+ 1 14019
= 14430 14431
spec 15 14378 1506
spec 14432 3711 14433
+ 14378 266
= 14030 14430
refl 14435
law 14437
subst 14436 266 3711 3795 14438
+ 1 3793
= 14009 14440
= 14008 1
* 127 263
* 1 14443
= 14062 59
= 14061 1
* 263 127
spec 2341 127 2342
* 456 127
= 14069 2028
refl 14449
law 14451
subst 14450 456 263 2083 14452
= 1 14069
spec 2353 127 2356
subst 14454 14449 14443 14455 14452
subst 14446 14449 14447 14453 14456
subst 14446 14447 14377 14448 14457
refl 14444
law 14459
subst 14445 14443 14377 14458 14460
spec 2341 263 2342
subst 14442 14444 14378 14461 14462
refl 267
law 14464
subst 14441 264 14378 14463 14465
subst 14328 14435 14429 14439 14466
subst 14328 14429 14379 14434 14467
subst 14328 14379 14329 14428 14468
subst 14328 14329 268 14376 14469
intro 14470
gen 14471
gen 14472
gen 14473
gen 14474
mp 274 14327 14475
intro 14476
= 14381 1
= 1 261
+ 1 260
= 8049 14480
spec 15 249 1506
spec 14481 250 14482
refl 251
law 14484
subst 14479 251 254 14483 14485
subst 14478 251 252 1506 14486
intro 14487
gen 14488
gen 14489
gen 14490
mp 259 14477 14491
intro 14492
= 247 1
= 1 246
subst 14495 246 0 4143 4146
+ 0 246
= 14497 2
refl 14497
law 14499
subst 14498 246 0 4143 14500
+ 1 246
= 247 14502
refl 247
law 14504
subst 14503 246 0 4143 14505
subst 14494 14497 9315 14501 14506
subst 14494 9315 0 9317 14507
subst 14494 0 246 14496 14508
mp 248 14493 14509
intro 14510
= 236 235
= 235 4684
imp 14513 4993
imp 8114 14514
= 4684 236
imp 14516 1204
imp 9539 14517
all 14518
spec 241 5 1506
spec 14519 17 14520
spec 14515 1 14521
mp 1282 14522 8149
* 127 6
= 1 14524
refl 235
law 14526
subst 14525 235 236 1506 14527
mp 14512 14523 14528
subst 1011 5 17 14529 3599
mp 37 1506 14530
intro 14531
= 4684 235
= 127 17
imp 14533 14534
imp 147 14535
* 142 208
= 14537 236
imp 14538 5616
imp 12306 14539
all 14540
spec 241 17 1506
spec 14541 5 14542
spec 14536 1 14543
mp 132 14544 1506
mp 237 14545 1506
mp 37 1506 14546
intro 14547
mp 8144 14532 14548
intro 14549
dne 14550
intro 14551
gen 14552
gen 14553
gen 14554
mp 245 14511 14555
intro 14556
= 9218 0
= 142 143
= 1 8849
refl 5349
law 14561
subst 14560 5349 127 5351 14562
subst 14559 0 1 6513 14563
subst 12373 128 17 1506 14564
intro 14565
= 12977 0
+ 1954 1
= 14568 0
imp 14569 206
spec 233 64 1506
spec 14570 1 14571
+ 1954 5
= 14573 1
* 5 183
= 1 14575
mulS 1 5
law 14577
refl 9218
law 14579
subst 14576 9218 12977 14578 14580
subst 14574 9218 0 1506 14581
mp 14567 14572 14582
mp 206 14566 14583
intro 14584
+ 14524 9218
+ 14524 0
= 14586 14587
+ 1 14575
= 14589 7562
= 14575 0
imp 14590 14591
* 17 412
+ 1 14593
= 14594 13
= 14593 5
imp 14595 14596
all 14597
spec 46 9218 1506
spec 14598 0 14599
spec 14592 14524 14600
* 142 183
+ 14602 14575
= 14603 1
* 128 6
* 9530 183
= 14606 1
* 17 6
* 127 183
= 14609 1
+ 14602 0
= 1 14611
add0 14524
law 14613
refl 14587
law 14615
subst 14612 14587 14524 14614 14616
= 1 14602
refl 14524
law 14619
subst 14618 14524 14608 1506 14620
subst 14610 14524 14587 14617 14621
* 1 183
= 14606 14623
refl 14605
law 14625
subst 14624 128 17 1506 14626
subst 14607 14608 14587 14622 14627
+ 2107 127
+ 64 14629
+ 1 14630
= 1 14606
* 10493 7586
* 11470 9741
= 14634 1
+ 1 64
+ 14636 14629
+ 5 1954
+ 14638 1
+ 5 14568
= 14639 14640
spec 22 64 13127
spec 14641 14629 14642
* 1 7586
* 127 7586
+ 14644 14645
* 5 9741
* 142 9741
+ 14647 14648
= 14649 1
+ 14636 14645
+ 14638 14648
= 14652 14639
= 14648 1
+ 127 2107
spec 6946 2107 6947
+ 12660 163
+ 4278 161
= 14658 1
+ 127 163
+ 142 161
= 14661 143
refl 14660
law 14663
subst 14662 163 2107 2233 14664
= 14658 8829
spec 53 127 1506
refl 14657
law 14668
subst 14666 12660 127 14667 14669
subst 14659 14660 14655 14665 14670
* 142 275
+ 4278 558
= 14672 14673
* 529 8
+ 530 533
= 14675 14676
all 14677
spec 74 127 1506
spec 14678 51 14679
spec 14674 5 14680
subst 14654 14657 14655 14671 14681
subst 14654 14655 14629 14656 14682
refl 14651
law 14684
subst 14653 14645 14629 14683 14685
+ 1 14648
= 14649 14687
= 14647 1
+ 52 64
+ 9168 1954
+ 1 1954
= 14691 14692
refl 14690
law 14694
subst 14693 52 1 9172 14695
spec 9178 5 9180
subst 14689 14690 14636 14696 14697
refl 14646
law 14699
subst 14688 14644 14636 14698 14700
subst 14650 14651 14637 14686 14701
* 11470 1
+ 59 558
= 14703 14704
spec 79 127 13405
spec 14705 7586 14706
subst 14635 14646 14637 14702 14707
subst 14635 14637 14631 14643 14708
* 10493 6
* 11470 183
= 14711 14703
refl 14710
law 14713
subst 14712 6 7586 9600 14714
spec 6946 1 6947
subst 14624 128 10493 14716 14626
subst 14607 14710 14633 14715 14717
subst 14607 14633 14631 14709 14718
subst 14632 14605 14631 14719 14626
+ 14629 14636
+ 1329 142
+ 14722 14638
= 14723 1
+ 64 127
+ 1 14725
+ 2107 14726
+ 1954 142
+ 5 14728
+ 1329 14729
= 14730 1
+ 2107 14725
+ 1 14732
+ 1329 14728
+ 5 14734
= 14735 8
+ 1329 14568
+ 1954 2219
= 14737 14738
+ 1643 8
+ 1643 1
+ 5 14741
= 14740 14742
all 14743
spec 34 2107 1506
spec 14744 64 14745
spec 14739 127 14746
refl 14733
law 14748
subst 14736 14732 14630 14747 14749
+ 1329 8
+ 5 2219
= 14751 14752
spec 14744 1 14745
spec 14753 14725 14754
subst 14731 14733 14631 14750 14755
+ 127 14636
+ 2107 14757
+ 142 14638
+ 1329 14759
= 14760 2219
= 14759 1
+ 127 64
+ 1 14763
+ 142 1954
+ 5 14765
= 14766 8
spec 6946 64 6947
refl 14764
law 14769
subst 14767 14763 14725 14768 14770
+ 529 8
+ 5 5857
= 14772 14773
all 14774
spec 34 127 1506
spec 14775 1 14776
spec 10433 64 14777
subst 14762 14764 14726 14771 14778
refl 14758
law 14780
subst 14761 14757 14726 14779 14781
+ 14722 1
+ 1329 143
= 14783 14784
+ 1643 5
+ 14786 1
= 14787 14740
all 14788
spec 23 2107 1506
spec 14789 127 14790
spec 14785 14636 14791
subst 14724 14758 14727 14782 14792
subst 14724 14727 14631 14756 14793
+ 14629 9218
+ 14722 14575
= 14796 14783
= 14575 1
= 14575 59
subst 14799 6 7586 9600 14580
subst 14798 14644 14636 14698 14800
refl 14795
law 14802
subst 14797 9218 14636 14801 14803
= 14603 14589
= 14602 1
= 14602 558
subst 14807 6 7586 9600 14620
subst 14806 14645 14629 14683 14808
refl 14586
law 14810
subst 14805 14524 14629 14809 14811
subst 14604 14795 14721 14804 14812
subst 14604 14721 14631 14794 14813
subst 14604 14631 14605 14720 14814
subst 14604 14605 14587 14628 14815
mp 14588 14601 14816
mp 14558 14585 14817
mp 14534 1506 14818
intro 14819
gen 14820
mp 131 1506 14821
intro 14822
dne 14823
intro 14824
intro 14825
gen 14826
gen 14827
gen 14828
mp 242 14557 14829
intro 14830
+ 5 208
= 14832 0
= 208 0
imp 14833 14834
imp 232 14835
all 14836
= 7562 0
imp 14838 6494
ind 232
mp 14839 14840 6509
= 9 0
nz 8
law 14843
s 18
= 14845 1
+ 17 6
= 1 14847
addS 5 1
law 14849
refl 14832
law 14851
subst 14848 14832 9 14850 14852
subst 14846 14832 0 1506 14853
mp 14842 14844 14854
intro 14855
dne 14856
intro 14857
intro 14858
gen 14859
mp 14837 14841 14860
gen 14861
mp 234 14831 14862
intro 14863
spec 7965 1 7966
spec 3446 5 14865
imp 1206 3444
imp 136 14867
spec 225 5 1506
spec 14868 1 14869
mp 123 14870 1506
mp 202 14871 1506
mp 201 14866 14872
mp 219 14873 1506
mp 8430 8431 14874
intro 14875
dne 14876
intro 14877
intro 14878
gen 14879
gen 14880
mp 230 14864 14881
intro 14882
mp 207 13033 1506
spec 942 1 1506
+ 939 5
= 14886 1
= 1 148
refl 150
law 14889
subst 14888 150 17 1506 14890
subst 450 17 150 14891 3695
= 14886 143
+ 51 10493
+ 127 208
+ 142 6
= 1 14896
= 14896 1
+ 127 275
+ 142 7586
= 14900 1
+ 51 128
+ 51 9530
= 14903 275
refl 14902
law 14905
subst 14904 128 10493 14716 14906
+ 142 275
+ 51 143
= 14908 14909
spec 14775 51 14776
spec 14910 1 14911
subst 14901 14902 14894 14907 14912
= 14896 143
refl 14895
law 14915
subst 14914 208 275 8548 14916
subst 14898 14899 14894 14913 14917
subst 14897 14895 14894 14918 14916
+ 8815 1
+ 8817 5
= 14921 1
+ 8817 1
= 14923 14909
spec 7590 127 7591
spec 14924 1 14925
subst 14922 14902 14894 14907 14926
= 14886 13
refl 980
law 14929
subst 14928 412 8815 8861 14930
subst 14887 14920 14894 14927 14931
subst 14887 14894 14895 14919 14932
subst 14893 208 5 12734 14933
subst 14887 150 17 14892 14934
mp 3437 14885 14935
intro 14936
mp 944 1506 14937
intro 14938
gen 14939
mp 211 14884 14940
intro 14941
dne 14942
mp 3440 1506 14943
intro 14944
= 127 128
subst 14946 0 1 6513 11799
subst 5594 25 5 1506 14947
mp 37 1506 14948
intro 14949
dne 14950
mp 3440 1506 14951
intro 14952
mp 207 14945 14953
intro 14954
dne 14955
mp 3440 1506 14956
intro 14957
gen 14958
mp 122 1506 14959
intro 14960
dne 14961
intro 14962
intro 14963
gen 14964
gen 14965
mp 226 14883 14966
intro 14967
= 8 183
imp 14969 89
all 14970
imp 14971 89
imp 869 14972
all 14973
imp 221 14974
all 14975
imp 112 89
imp 14977 491
all 14978
ind 221
mp 112 1506 3452
intro 14981
dne 14982
intro 14983
gen 14984
mp 14979 14980 14985
= 8 939
imp 14987 89
all 14988
imp 14989 89
spec 190 1 1506
spec 189 17 14991
spec 8146 1 1506
imp 4947 5840
spec 190 17 1506
spec 14994 1 14995
mp 136 14996 1506
subst 5816 208 5 12734 14997
mp 3440 1506 14998
intro 14999
mp 8423 14993 15000
mp 7760 14992 15001
subst 14990 208 5 12734 15002
mp 4849 1506 15003
intro 15004
gen 15005
mp 211 14884 15006
intro 15007
dne 15008
mp 14972 1506 15009
intro 15010
spec 112 6 1506
subst 9077 0 1 6513 15012
mp 14972 1506 15013
intro 15014
mp 207 15011 15015
intro 15016
dne 15017
intro 15018
gen 15019
intro 15020
gen 15021
mp 14976 14986 15022
mp 222 14968 15023
intro 15024
imp 14834 89
= 6 208
imp 15027 89
all 15028
imp 15029 89
imp 15026 15030
imp 213 15031
all 15032
imp 6494 89
= 0 208
imp 15035 89
all 15036
imp 15037 89
imp 15034 15038
ind 213
mp 6494 1506 3613
intro 15041
dne 15042
intro 15043
mp 15039 15040 15044
= 208 208
spec 15028 1 1506
refl 208
law 15048
mp 15046 15047 15049
intro 15050
intro 15051
intro 15052
gen 15053
mp 15033 15045 15054
mp 214 15025 15055
intro 15056
mp 201 14866 1506
spec 125 1 1506
spec 124 5 15059
subst 1011 5 1 1506 3599
mp 807 15060 15061
mp 219 15058 15062
mp 8430 8431 15063
intro 15064
intro 15065
gen 15066
gen 15067
mp 205 15057 15068
intro 15069
nz 1
law 15071
= 14832 1597
+ 1 6
= 15074 7562
= 6 0
imp 15075 15076
+ 1 183
= 15078 13
= 183 5
imp 15079 15080
all 15081
spec 46 208 1506
spec 15082 0 15083
spec 15077 5 15084
= 14847 1
+ 183 5
= 15087 1
subst 15088 5 1597 11891 1506
+ 51 13
= 1 15087
+ 9741 5
= 15092 1
+ 51 18
= 15094 275
refl 7588
law 15096
subst 15095 8 13 1594 15097
+ 9741 1
+ 51 25
= 15099 15100
spec 7590 5 7591
spec 15101 1 15102
subst 15093 7588 15090 15098 15103
= 15087 13
refl 7
law 15106
subst 15105 6 7586 9600 15107
subst 15088 7587 15090 15104 15108
subst 15091 7 15090 15109 15107
+ 17 7586
= 15111 1
+ 17 275
= 15113 15100
+ 127 8
+ 5 128
= 15115 15116
all 15117
spec 34 5 1506
spec 15118 51 15119
spec 15114 1 15120
subst 15112 7588 15090 15098 15121
= 14847 25
subst 15123 208 275 8548 14852
subst 15086 13457 15090 15122 15124
subst 15086 15090 7 15110 15125
subst 15086 7 1597 15089 15126
mp 15073 15085 15127
mp 14834 15072 15128
mp 89 1506 15129
intro 15130
gen 15131
mp 194 1506 15132
intro 15133
dne 15134
intro 15135
gen 15136
mp 197 15070 15137
intro 15138
spec 5876 1 1506
+ 412 5
= 15141 208
subst 1011 5 25 11772 3599
= 15141 1
+ 51 42
s 25
s 150
= 1 15147
= 15147 1
+ 42 51
+ 622 51
= 15151 1
+ 1 9741
spec 13458 17 13460
+ 1 9524
+ 5 8843
= 15156 8
spec 11129 51 11130
refl 15155
law 15159
subst 15157 9524 9741 15158 15160
= 11562 15116
spec 22 17 13127
spec 15162 51 15163
subst 15152 15155 15153 15161 15164
subst 15152 15153 15145 15154 15165
s 42
= 1 15151
+ 42 0
s 15169
+ 622 0
s 15171
= 15172 208
add0 42
law 15174
refl 15170
law 15176
subst 15173 15169 42 15175 15177
addS 42 0
law 15179
subst 15152 15170 15167 15178 15180
refl 15150
law 15182
subst 15168 15150 15167 15181 15183
= 15147 208
refl 15146
law 15186
subst 15185 25 42 11131 15187
subst 15149 15167 15150 15184 15188
subst 15149 15150 15145 15166 15189
subst 15148 15146 15145 15190 15187
+ 8815 5
= 15192 1
+ 51 150
= 15194 275
refl 15100
law 15196
subst 15195 25 42 11131 15197
= 14920 14902
spec 7590 17 7591
spec 15199 1 15200
subst 15193 15100 15145 15198 15201
= 15141 13
= 412 1
= 1 8843
= 8843 1
= 8848 208
refl 9589
law 15208
subst 15207 9588 17 11798 15209
addS 17 0
law 15211
subst 15206 9589 183 15210 15212
refl 9524
law 15214
subst 15205 9524 183 15213 15215
subst 15204 9524 9741 15158 15216
refl 184
law 15218
subst 15203 183 9741 15217 15219
subst 15144 15099 15145 15202 15220
subst 15144 15145 15146 15191 15221
subst 15142 25 5 15143 15222
mp 185 15140 15223
intro 15224
mp 5878 1506 15225
intro 15226
gen 15227
mp 122 1506 15228
intro 15229
dne 15230
intro 15231
gen 15232
gen 15233
mp 191 15139 15234
intro 15235
spec 145 1 1506
+ 128 5
= 15238 18
= 9531 128
= 9530 127
imp 15240 15241
= 11694 8
= 10291 5
imp 15243 15244
all 15245
spec 40 128 1506
spec 15246 17 15247
spec 15242 5 15248
+ 9530 17
= 15250 1
+ 1 622
+ 148 5
= 1 15253
= 15253 1
+ 528 5
= 15256 1
+ 5 10493
spec 15118 1 15119
spec 32 127 15259
+ 17 9530
= 15261 25
refl 15116
law 15263
subst 15262 128 10493 14716 15264
+ 17 143
= 11571 15266
= 174 15115
all 15268
spec 23 5 1506
spec 15269 127 15270
spec 15267 1 15271
subst 15257 15116 15258 15265 15272
subst 15257 15258 15252 15260 15273
= 15253 13
refl 174
law 15276
subst 15275 150 622 11419 15277
subst 15255 11562 15252 15274 15278
subst 15254 174 15252 15279 15277
+ 10493 5
+ 11470 17
= 15282 1
+ 1 150
+ 5 148
= 15285 8
refl 15284
law 15287
subst 15286 150 622 11419 15288
+ 11470 1
= 15290 10432
spec 22 127 13127
spec 15291 5 15292
subst 15283 15284 15252 15289 15293
= 15250 42
refl 15238
law 15296
subst 15295 128 10493 14716 15297
subst 15251 15281 15252 15294 15298
subst 15251 15252 174 15280 15299
subst 15251 174 18 1506 15300
mp 15239 15249 15301
mp 129 15237 15302
intro 15303
mp 147 1506 15304
intro 15305
gen 15306
mp 177 1506 15307
intro 15308
dne 15309
intro 15310
gen 15311
gen 15312
gen 15313
mp 182 15236 15314
intro 15315
= 8756 161
imp 15317 89
all 15318
imp 15319 89
= 8768 1419
imp 15321 89
all 15322
imp 15323 89
+ 2107 558
+ 1419 15325
= 15326 161
spec 15322 15325 1506
+ 1329 64
+ 1624 15329
= 15330 263
= 1 10289
refl 11695
law 15333
subst 15332 11695 142 1506 15334
subst 3929 142 11695 15335 3931
* 10289 5
+ 1329 15337
+ 1624 15338
* 10289 1
= 15339 15340
= 1 9530
refl 128
law 15343
subst 15342 128 17 1506 15344
subst 450 17 128 15345 3695
= 15339 1
+ 2107 1643
+ 1975 15348
+ 64 15349
* 11695 128
* 10289 9530
= 1 15352
= 15352 1
* 11477 10493
+ 17 688
* 15356 11470
= 15357 1
+ 64 2107
+ 1975 1643
+ 15359 15360
+ 1954 1329
+ 2179 1672
+ 15362 15363
= 15364 1
+ 2107 15360
+ 64 15366
+ 1329 15363
+ 1954 15368
= 15369 14568
+ 1329 10427
+ 2179 2219
= 15371 15372
spec 14744 1975 14745
spec 15373 1643 15374
refl 15367
law 15376
subst 15370 15366 15349 15375 15377
+ 15362 1
= 15379 14738
+ 1334 5
+ 15381 1
+ 1334 8
= 15382 15383
all 15384
spec 23 64 1506
spec 15385 2107 15386
spec 15380 15360 15387
subst 15365 15367 15350 15378 15388
* 5 10493
* 529 10493
+ 15390 15391
* 17 11470
* 688 11470
+ 15393 15394
= 15395 1
+ 15359 15391
+ 15362 15394
= 15398 15379
= 15394 1
+ 533 1419
+ 689 1624
= 15402 1
+ 1975 1419
+ 2179 1624
= 15405 10427
refl 15404
law 15407
subst 15406 1419 1643 2130 15408
+ 1 1624
= 15402 15410
refl 15401
law 15412
subst 15411 533 1975 2188 15413
subst 15403 15404 15360 15409 15414
spec 2211 1 2212
spec 2064 127 15416
subst 15400 15401 15360 15415 15417
refl 15397
law 15419
subst 15399 15391 15360 15418 15420
+ 1 15394
= 15395 15422
= 15393 1
+ 59 2107
+ 69 1329
= 15426 2220
refl 15425
law 15428
subst 15427 59 64 8014 15429
* 127 8
+ 163 456
= 15431 15432
all 15433
spec 74 5 1506
spec 15434 1 15435
spec 72 127 15436
subst 15424 15425 15359 15430 15437
refl 15392
law 15439
subst 15423 15390 15359 15438 15440
subst 15396 15397 15361 15421 15441
* 15356 1
+ 70 691
= 15443 15444
* 150 1
+ 456 59
= 15446 15447
all 15448
spec 80 5 1506
spec 15449 529 15450
spec 15445 10493 15451
subst 15358 15392 15361 15442 15452
subst 15358 15361 15350 15389 15453
* 11477 128
* 15356 9530
= 15456 15443
refl 15455
law 15458
subst 15457 128 10493 14716 15459
* 1 9530
= 15352 15461
spec 11200 5 11201
refl 15351
law 15464
subst 15462 11695 11477 15463 15465
subst 15354 15455 15355 15460 15466
subst 15354 15355 15350 15454 15467
subst 15353 15351 15350 15468 15465
+ 1975 2107
+ 64 15470
+ 1643 15471
+ 2179 1329
+ 1954 15473
+ 1672 15474
= 15475 1
+ 1643 15470
+ 64 15477
+ 1672 15473
+ 1954 15479
= 15480 14568
= 15479 1
+ 1643 2107
+ 1975 15483
+ 1672 1329
+ 2179 15485
= 15486 10427
spec 2435 2107 2436
refl 15484
law 15489
subst 15487 15483 15348 15488 15490
+ 1672 10427
+ 2179 2433
= 15492 15493
+ 1719 8
+ 1719 1
+ 5 15496
= 15495 15497
all 15498
spec 34 1643 1506
spec 15499 1975 15500
spec 15494 2107 15501
subst 15482 15484 15349 15491 15502
refl 15478
law 15504
subst 15481 15477 15349 15503 15505
+ 1672 14568
+ 1954 2433
= 15507 15508
spec 15499 64 15500
spec 15509 15470 15510
subst 15476 15478 15350 15506 15511
* 11695 1
+ 2107 15513
+ 1643 15514
+ 1672 15338
= 15516 2433
= 15338 1
+ 64 1975
+ 2107 15519
+ 1954 2179
+ 1329 15521
= 15522 1
+ 2107 1975
+ 64 15524
+ 1329 2179
+ 1954 15526
= 15527 14568
spec 2221 1975 2222
refl 15525
law 15530
subst 15528 15524 15470 15529 15531
spec 14739 1975 14746
subst 15523 15525 15471 15532 15533
= 15338 2219
= 15337 1
* 11477 1
* 15356 5
= 15538 1
+ 59 533
+ 69 689
= 15541 1
+ 64 533
+ 1954 689
= 15544 14568
refl 15543
law 15546
subst 15545 533 1975 2188 15547
= 15541 10462
refl 15540
law 15550
subst 15549 59 64 8014 15551
subst 15542 15543 15519 15548 15552
spec 15445 1 15451
subst 15539 15540 15519 15553 15554
= 15337 64
refl 15513
law 15557
subst 15556 11695 11477 15463 15558
subst 15536 15537 15519 15555 15559
refl 15514
law 15561
subst 15535 15513 15519 15560 15562
subst 15518 15520 15471 15534 15563
refl 15515
law 15565
subst 15517 15514 15471 15564 15566
+ 1 15338
= 15339 15568
+ 1419 15514
refl 15570
law 15571
subst 15569 1419 1643 2130 15572
subst 15347 15515 15472 15567 15573
subst 15347 15472 15350 15512 15574
subst 15347 15350 15351 15469 15575
subst 15341 128 17 15346 15576
subst 15331 11695 142 15336 15577
mp 15327 15328 15578
intro 15579
mp 15324 1506 15580
intro 15581
gen 15582
mp 131 1506 15583
intro 15584
dne 15585
mp 15320 1506 15586
intro 15587
gen 15588
mp 146 1506 15589
intro 15590
dne 15591
intro 15592
intro 15593
gen 15594
gen 15595
gen 15596
gen 15597
mp 173 15316 15598
intro 15599
+ 709 1
= 15601 148
imp 15602 89
all 15603
imp 15604 89
+ 10199 1
= 15606 709
imp 15607 89
all 15608
imp 15609 89
+ 709 8
= 15611 148
spec 15608 8 1506
+ 10199 18
= 15614 10493
= 15614 11703
= 15614 1
+ 5 10546
+ 1 15618
+ 11695 128
+ 10289 9530
= 1 15621
= 15621 1
+ 11477 10493
+ 15356 11470
= 15625 1
+ 1 10546
+ 5 15627
spec 32 10546 15259
+ 529 10493
+ 5 15630
+ 688 11470
+ 17 15632
= 15633 25
= 15632 1
+ 1 709
+ 5 10199
= 15637 8
spec 11200 127 11201
refl 15636
law 15640
subst 15638 709 10546 15639 15641
+ 1718 8
+ 5 11329
= 15643 15644
all 15645
spec 34 529 1506
spec 15646 1 15647
spec 11086 127 15648
subst 15635 15636 15627 15642 15649
refl 15631
law 15651
subst 15634 15630 15627 15650 15652
+ 15356 1
+ 17 5862
= 15654 15655
spec 15269 529 15270
spec 15656 10493 15657
subst 15626 15631 15628 15653 15658
subst 15626 15628 15619 15629 15659
+ 11477 128
+ 15356 9530
= 15662 15654
refl 15661
law 15664
subst 15663 128 10493 14716 15665
+ 1 9530
= 15621 15667
refl 15620
law 15669
subst 15668 11695 11477 15463 15670
subst 15623 15661 15624 15666 15671
subst 15623 15624 15619 15660 15672
subst 15622 15620 15619 15673 15670
+ 10546 13
+ 12014 11543
= 15676 1
+ 1 11477
+ 127 15678
+ 5 15356
+ 142 15680
= 15681 1
+ 127 11477
+ 1 15683
+ 142 15356
+ 5 15685
= 15686 8
+ 142 25
= 15688 15266
spec 14775 5 14776
spec 15689 529 15690
refl 15684
law 15692
subst 15687 15683 15618 15691 15693
spec 10433 11477 14777
subst 15682 15684 15619 15694 15695
+ 529 13
+ 127 15697
+ 688 11543
+ 142 15699
= 15700 143
= 15699 1
+ 1 11695
+ 5 10289
= 15704 8
refl 15703
law 15706
subst 15705 11695 11477 15463 15707
spec 11086 5 15648
subst 15702 15703 15678 15708 15709
refl 15698
law 15711
subst 15701 15697 15678 15710 15712
+ 12014 1
+ 142 5862
= 15714 15715
= 12298 14772
all 15717
spec 23 127 1506
spec 15718 529 15719
spec 15716 13 15720
subst 15677 15698 15679 15713 15721
subst 15677 15679 15619 15696 15722
+ 10546 8
+ 12014 18
= 15725 15714
refl 15724
law 15727
subst 15726 8 13 1594 15728
+ 1 18
= 15614 15730
refl 15611
law 15732
subst 15731 709 10546 15639 15733
subst 15617 15724 15675 15729 15734
subst 15617 15675 15619 15723 15735
subst 15617 15619 15620 15674 15736
subst 15616 128 17 15346 15737
subst 15615 11695 142 15336 15738
mp 15612 15613 15739
intro 15740
mp 15610 1506 15741
intro 15742
gen 15743
mp 131 1506 15744
intro 15745
dne 15746
mp 15605 1506 15747
intro 15748
gen 15749
mp 146 1506 15750
intro 15751
dne 15752
intro 15753
intro 15754
gen 15755
gen 15756
gen 15757
gen 15758
mp 160 15600 15759
intro 15760
= 10431 17
spec 5859 8 1506
+ 529 18
= 15764 1
= 15764 13
= 1 10291
refl 9530
law 15768
subst 15767 9530 127 1506 15769
subst 3811 127 9530 15770 3817
+ 1 11470
+ 10291 5
= 1 15773
= 15773 1
+ 10365 5
= 15776 1
+ 5 5993
spec 32 142 15259
+ 17 11695
= 15780 25
spec 7064 1 7065
refl 10432
law 15783
subst 15781 143 5993 15782 15784
+ 17 5857
= 11583 15786
spec 15269 142 15270
spec 15787 1 15788
subst 15777 10432 15778 15785 15789
subst 15777 15778 15772 15779 15790
= 15773 13
spec 7064 5 7065
refl 9531
law 15794
subst 15792 9530 11470 15793 15795
subst 15775 15290 15772 15791 15796
subst 15774 9531 15772 15797 15795
+ 142 13
+ 529 11543
= 15800 1
+ 5 10291
= 15802 8
refl 15667
law 15804
subst 15803 9530 11470 15793 15805
spec 11087 1 11088
spec 14774 5 15807
subst 15801 15667 15772 15806 15808
= 15764 5857
refl 10431
law 15811
subst 15810 8 13 1594 15812
subst 15765 15799 15772 15809 15813
subst 15765 15772 9531 15798 15814
subst 15766 9530 127 15771 15815
subst 15765 128 17 15346 15816
mp 15762 15763 15817
intro 15818
mp 5861 1506 15819
intro 15820
gen 15821
mp 131 1506 15822
intro 15823
dne 15824
mp 9539 1506 15825
intro 15826
gen 15827
mp 131 1506 15828
intro 15829
dne 15830
intro 15831
intro 15832
gen 15833
gen 15834
gen 15835
mp 141 15761 15836
intro 15837
= 1597 1
spec 121 0 1506
= 9588 1
subst 15841 5 1 1506 1599
mp 15839 15840 15842
intro 15843
intro 15844
gen 15845
gen 15846
mp 126 15838 15847
intro 15848
= 7674 208
spec 115 51 1506
= 1 6
subst 15852 208 275 8548 15049
subst 8526 275 208 15853 8523
mp 15850 15851 15854
intro 15855
gen 15856
mp 118 15849 15857
intro 15858
spec 110 1 1506
mp 3 15860 1572
intro 15861
gen 15862
mp 113 15859 15863
intro 15864
= 7562 1
spec 105 0 1506
mp 15866 15867 8531
intro 15868
gen 15869
mp 108 15865 15870
intro 15871
= 13510 0
spec 100 0 1506
mul0 1
law 15875
mp 15873 15874 15876
intro 15877
gen 15878
mp 103 15872 15879
intro 15880
spec 95 1 1506
mp 56 15882 1576
intro 15883
gen 15884
mp 98 15881 15885
intro 15886
spec 90 51 1506
mp 53 15888 9172
intro 15889
gen 15890
mp 93 15887 15891
intro 15892
* 69 208
* 17 236
= 15894 15895
imp 84 15896
all 15897
* 59 0
* 5 13510
= 15899 15900
ind 84
* 69 0
= 15903 1
= 3593 70
= 1 4118
refl 13510
law 15907
subst 15906 13510 0 15876 15908
refl 4118
law 15910
subst 15905 0 13510 15909 15911
= 1 3593
subst 15913 4118 0 4128 15911
subst 347 4118 15900 15912 15914
mul0 59
law 15916
subst 15904 0 15900 15915 15917
mp 15901 15902 15918
* 1137 6
= 15920 1
+ 82 69
* 1137 5
+ 15923 1137
= 15924 1
+ 83 69
* 127 69
+ 15927 1137
= 15928 1
+ 59 5
* 17 15930
+ 69 17
* 127 15932
= 15933 456
= 1 14608
mulS 5 1
law 15936
refl 236
law 15938
subst 15935 236 15930 15937 15939
refl 15931
law 15941
subst 15934 15930 236 15940 15942
= 1 15933
* 127 435
+ 15927 456
= 15945 15946
= 3357 3362
all 15948
spec 74 17 1506
spec 15949 59 15950
spec 15947 5 15951
subst 15944 15931 15926 15952 15942
subst 15929 15931 15895 15943 15953
+ 1 1137
= 15924 15955
refl 15922
law 15957
subst 15956 82 83 1506 15958
subst 15925 15926 15895 15954 15959
mulS 69 1
law 15961
subst 15921 15922 15895 15960 15962
intro 15963
gen 15964
mp 15898 15919 15965
gen 15966
gen 15967
mp 87 15893 15968
intro 15969
* 588 5
= 15971 1
* 1 18
* 5 588
= 15974 1
+ 265 64
+ 2107 1954
= 15977 1
+ 70 64
+ 163 1954
= 15980 5300
spec 66 1 1506
spec 65 5 15982
refl 15979
law 15984
subst 15981 64 59 15983 15985
= 15977 14692
spec 65 17 15982
refl 15976
law 15989
subst 15987 265 70 15988 15990
subst 15978 15979 77 15986 15991
* 5 128
+ 2107 59
= 15993 15994
spec 73 17 9179
spec 15995 5 15996
subst 15975 15976 77 15992 15997
* 588 1
* 1 588
= 15999 16000
spec 66 18 1506
spec 16001 1 16002
subst 15972 15973 77 15998 16003
gen 16004
gen 16005
gen 16006
mp 81 15970 16007
intro 16008
* 17 14832
+ 69 235
= 16010 16011
imp 72 16012
all 16013
* 5 7562
+ 59 4118
= 16015 16016
ind 72
* 17 1597
= 16019 1
= 69 1
+ 59 0
+ 69 0
= 16023 435
refl 16022
law 16025
subst 16024 0 4118 15914 16026
= 1 16023
add0 59
law 16029
subst 16028 16022 59 16030 16026
subst 16021 16022 16016 16027 16031
= 16019 70
refl 16015
law 16034
subst 16033 7562 1 8531 16035
subst 16020 59 16016 16032 16036
mp 16017 16018 16037
* 127 14847
= 16039 1
* 17 9
* 127 14845
= 16042 1
+ 68 17
* 127 18
+ 16045 127
= 16046 1
+ 71 17
+ 1137 163
+ 16049 127
= 16050 1
+ 70 17
+ 69 16052
+ 163 127
+ 1137 16054
= 16055 1138
mulS 17 1
law 16057
subst 14525 235 16052 16058 14527
refl 16053
law 16060
subst 16056 16052 235 16059 16061
+ 16049 1
+ 1137 5300
= 16063 16064
+ 5597 1
+ 1189 8
= 16066 16067
all 16068
spec 23 69 1506
spec 16069 70 16070
spec 16065 17 16071
subst 16051 16053 16011 16062 16072
= 16046 10493
refl 16044
law 16075
subst 16074 68 71 1506 16076
subst 16047 16048 16011 16073 16077
mulS 17 8
law 16079
subst 16043 16044 16011 16078 16080
= 16039 456
refl 16010
law 16083
subst 16082 14832 9 14850 16084
subst 16040 16041 16011 16081 16085
intro 16086
gen 16087
mp 16014 16038 16088
gen 16089
gen 16090
mp 75 16009 16091
intro 16092
* 208 5
= 236 16094
imp 65 16095
all 16096
= 13510 48
ind 65
subst 9476 48 0 1603 9478
subst 4119 0 48 16100 15876
mp 16098 16099 16101
= 14608 1
= 15932 1
+ 64 5
* 6 17
= 1 16106
spec 62 1 1506
spec 61 5 16108
refl 16094
law 16110
subst 16107 16094 16105 16109 16111
= 15932 42
refl 15930
law 16114
subst 16113 59 64 1506 16115
subst 16104 16105 16094 16112 16116
subst 16103 15930 16094 16117 15937
intro 16118
gen 16119
mp 16097 16102 16120
gen 16121
mp 67 16093 16122
intro 16123
* 6 208
+ 236 208
= 16125 16126
imp 61 16127
all 16128
+ 13510 0
= 12860 16130
ind 61
= 12864 1
+ 4118 0
= 1 16134
add0 13510
law 16136
refl 16130
law 16138
subst 16135 16130 13510 16137 16139
subst 347 13510 16130 16140 15909
subst 16133 0 16130 16141 12868
mp 16131 16132 16142
* 183 6
= 16144 1
+ 5891 183
= 16146 1
+ 60 6
+ 69 5
+ 16149 183
= 16150 1
+ 60 5
s 16152
+ 16149 17
s 16154
= 16155 1
+ 15930 1
s 16157
+ 15932 5
s 16159
= 16160 1
+ 15930 208
+ 15932 6
= 16163 15074
refl 16162
law 16165
subst 16164 15930 236 15940 16166
= 1 16163
addS 15930 1
law 16169
subst 16168 16162 16158 16170 16166
subst 16161 16162 16126 16167 16171
= 16155 208
+ 16149 1
+ 435 5
= 16174 16175
+ 5538 1
+ 1138 5
= 16177 16178
all 16179
spec 29 59 1506
spec 16180 1 16181
spec 16176 5 16182
refl 16153
law 16184
subst 16173 16152 16157 16183 16185
subst 16156 16158 16126 16172 16186
addS 60 5
law 16188
subst 16151 16153 16126 16187 16189
= 16146 15078
subst 16191 58 60 1506 12987
subst 16147 16148 16126 16190 16192
mulS 6 1
law 16194
subst 16145 12985 16126 16193 16195
intro 16196
gen 16197
mp 16129 16143 16198
gen 16199
mp 63 16124 16200
intro 16201
* 51 208
= 16203 208
imp 56 16204
all 16205
* 51 0
= 16207 0
ind 56
mul0 51
law 16210
mp 16208 16209 16211
* 51 6
= 16213 1
+ 55 51
+ 1446 51
= 16216 1
+ 55 0
s 16218
+ 1446 0
s 16220
= 16221 1
subst 8541 55 1 1506 8543
= 16221 208
add0 55
law 16225
refl 16219
law 16227
subst 16224 16218 55 16226 16228
subst 16222 8512 208 16223 16229
addS 55 0
law 16231
subst 16217 16219 208 16230 16232
mulS 51 1
law 16234
subst 16214 16215 208 16233 16235
intro 16236
gen 16237
mp 16206 16212 16238
mp 57 16202 16239
intro 16240
= 9168 1
+ 13510 1
+ 4118 5
= 16244 1
= 16244 13
refl 16243
law 16247
subst 16246 13510 0 15876 16248
subst 16245 2 1 1572 16249
mulS 1 0
law 16251
subst 16242 16243 1 16250 16252
gen 16253
mp 54 16241 16254
intro 16255
* 0 208
= 16257 0
imp 49 16258
all 16259
= 246 0
ind 49
mp 16261 16262 4143
* 0 6
= 16264 1
+ 48 0
+ 1449 0
= 16267 1
add0 48
law 16269
subst 16268 48 0 1506 16270
mulS 0 1
law 16272
subst 16265 16266 0 16271 16273
intro 16274
gen 16275
mp 16260 16263 16276
mp 50 16256 16277
intro 16278
= 128 25
imp 16280 14534
= 143 8
imp 16282 5616
all 16283
spec 40 17 1506
spec 16284 5 16285
spec 16281 1 16286
= 622 1
spec 14 5 8522
subst 16288 13 8 16289 1506
subst 11779 42 8 16290 11131
mp 36 16287 16291
intro 16292
gen 16293
gen 16294
gen 16295
mp 47 16279 16296
intro 16297
+ 17 208
= 16299 14832
imp 16300 37
imp 38 16301
all 16302
= 1597 7562
imp 16304 119
ind 38
subst 15841 7562 1 8531 1506
subst 1205 1597 1 16307 11891
intro 16308
mp 16305 16306 16309
= 15146 9
inj 25 8
law 16312
+ 127 6
= 16314 1
subst 16315 14832 9 14850 1506
= 1 16314
addS 17 1
law 16318
refl 16299
law 16320
subst 16317 16299 15146 16319 16321
subst 15149 16299 9 16316 16322
mp 16311 16313 16323
mp 36 1506 16324
intro 16325
intro 16326
gen 16327
mp 16303 16310 16328
gen 16329
gen 16330
mp 41 16298 16331
intro 16332
+ 127 18
= 16334 1
+ 588 5
= 16336 1
+ 11543 1
+ 17 128
= 605 16339
spec 15269 17 15270
spec 16340 1 16341
= 16336 13
refl 19
law 16344
subst 16343 18 11543 11548 16345
subst 16337 16338 31 16342 16346
= 1 16336
+ 588 1
+ 127 25
= 16349 16350
spec 10451 5 10452
spec 16351 1 16352
subst 16348 19 20 16353 16345
subst 16335 19 31 16347 16354
gen 16355
gen 16356
gen 16357
mp 35 16333 16358
intro 16359
+ 17 13
+ 150 17
= 1 16362
spec 10451 1 10452
spec 15268 5 16364
refl 26
law 16366
subst 16363 26 16361 16365 16367
= 16334 128
refl 20
law 16370
subst 16369 8 13 1594 16371
subst 16335 16361 26 16368 16372
subst 16337 20 26 16373 16353
gen 16374
gen 16375
gen 16376
mp 30 16360 16377
intro 16378
+ 18 208
+ 17 14832
= 16380 16381
imp 21 16382
all 16383
+ 8 0
+ 5 7562
= 16385 16386
ind 21
+ 18 0
= 16389 1
= 18 25
= 1 1597
refl 7562
law 16393
subst 16392 7562 1 8531 16394
subst 16391 1 7562 16395 11893
add0 8
law 16397
subst 16390 8 16386 16396 16398
mp 16387 16388 16399
+ 588 6
= 16401 1
s 19
s 16336
= 16404 1
s 20
s 16334
= 16407 1
+ 17 9
+ 127 14845
= 16410 128
refl 16409
law 16412
subst 16411 9 14832 14853 16413
= 1 16410
addS 17 8
law 16416
subst 16415 16409 16406 16417 16413
subst 16408 16409 16381 16414 16418
= 16404 208
refl 16403
law 16421
subst 16420 19 20 1506 16422
subst 16405 16406 16381 16419 16423
addS 18 1
law 16425
subst 16402 16403 16381 16424 16426
intro 16427
gen 16428
mp 16384 16400 16429
gen 16430
gen 16431
mp 24 16379 16432
intro 16433
+ 208 5
= 14832 16435
imp 14 16436
all 16437
= 7562 2
ind 14
= 1 12288
refl 2
law 16442
subst 16441 2 1 1572 16443
subst 15839 1 2 16444 8531
mp 16439 16440 16445
s 13
+ 6 17
= 1 16448
spec 11 1 1506
spec 10 5 16450
refl 16435
law 16452
subst 16449 16435 16447 16451 16453
= 14845 208
refl 9
law 16456
subst 16455 8 13 1506 16457
subst 14846 16447 16435 16454 16458
subst 15086 9 16435 16459 14850
intro 16460
gen 16461
mp 16438 16446 16462
gen 16463
mp 16 16434 16464
intro 16465
+ 6 208
s 14832
= 16467 16468
imp 10 16469
all 16470
+ 208 0
= 16472 8527
ind 10
+ 6 0
= 16475 1
subst 15027 1 7562 16395 15049
add0 208
law 16478
subst 16476 208 8527 16477 16479
mp 16473 16474 16480
+ 183 6
= 16482 1
s 7
s 15087
= 16485 1
s 9
s 14845
= 16488 208
refl 16487
law 16490
subst 16489 9 14832 14853 16491
= 16485 208
refl 16484
law 16494
subst 16493 7 9 1506 16495
subst 16486 16487 16468 16492 16496
addS 6 1
law 16498
subst 16483 16484 16468 16497 16499
intro 16500
gen 16501
mp 16471 16481 16502
gen 16503
mp 12 16466 16504
intro 16505
+ 0 208
= 16507 208
imp 3 16508
all 16509
= 9315 0
ind 3
mp 16511 16512 9317
+ 0 6
= 16514 1
s 2
s 12288
= 16517 208
refl 16516
law 16519
subst 16518 2 1 1506 16520
addS 0 1
law 16522
subst 16515 16516 208 16521 16523
intro 16524
gen 16525
mp 16510 16513 16526
mp 4 16506 16527"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((((0 * 0) + (0 * 0)) = (0 * 0)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((n1 * n1) + (n0 * n0)) = (n2 * n2)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((((n3 * n0) * (n3 * n0)) + ((n3 * n1) * (n3 * n1))) = ((n3 * n2) * (n3 * n2)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n3 = 0) → False) → (((((n3 * n0) * (n3 * n0)) + ((n3 * n1) * (n3 * n1))) = ((n3 * n2) * (n3 * n2))) → (((n0 * n0) + (n1 * n1)) = (n2 * n2)))))))) → ((((∀ n0 : Nat, (((n0 * n0) = 0) → (n0 = 0))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 * n0) + (n1 * n1)) = (0 * 0)) → (((n0 = 0) → ((n1 = 0) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → ((n2 = 0) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) → ((((∀ n0 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + 0) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = (0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))) → False)) → False) → False)) → False) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (n5 = (Nat.succ 0))))) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → ((n4 = (Nat.succ 0)) → False)) → False) → False) → (((n3 = (Nat.succ 0)) → ((n4 = 0) → False)) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((n0 * n0) * n2) = (n1 * n1)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 * n0) * n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 * n2) + (n1 * n3)) * n4) + (((n1 * n2) + (n0 * n3)) * n5)) + ((n1 * ((n2 * n4) + (n3 * n5))) + (n0 * ((n3 * n4) + (n2 * n5))))) = (((((n1 * n2) + (n0 * n3)) * n4) + (((n0 * n2) + (n1 * n3)) * n5)) + ((n0 * ((n2 * n4) + (n3 * n5))) + (n1 * ((n3 * n4) + (n2 * n5)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ 0) * n0) + (0 * n1)) + n1) = (((0 * n0) + ((Nat.succ 0) * n1)) + n0)))) → ((∀ n0 : Nat, ((((∀ n1 : Nat, (((n0 * n1) = 0) → False)) → False) → (((((∀ n1 : Nat, (((n0 * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = 0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False)))) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((((0 * 0) + (0 * 0)) = (0 * 0)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((n1 * n1) + (n0 * n0)) = (n2 * n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((((n3 * n0) * (n3 * n0)) + ((n3 * n1) * (n3 * n1))) = ((n3 * n2) * (n3 * n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n3 = 0) → False) → (((((n3 * n0) * (n3 * n0)) + ((n3 * n1) * (n3 * n1))) = ((n3 * n2) * (n3 * n2))) → (((n0 * n0) + (n1 * n1)) = (n2 * n2)))))))) ∧ ((∀ n0 : Nat, (((n0 * n0) = 0) → (n0 = 0))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 * n0) + (n1 * n1)) = (0 * 0)) → ((n0 = 0) ∧ (n1 = 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → ((n2 = 0) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0)))) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) ∧ ((∀ n0 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) → ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) + 0) = n0))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = (0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))))))) ∧ ((∀ n0 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) = n0))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, (((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))))) → False)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (n5 = (Nat.succ 0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1))))) → ((((n3 = 0) ∧ (n4 = (Nat.succ 0))) → False) → ((n3 = (Nat.succ 0)) ∧ (n4 = 0)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = n1)) → (∃ n2 : Nat, (((n0 * n0) * n2) = (n1 * n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((n0 * n0) * n2) = (n1 * n1))) → (∃ n2 : Nat, ((n0 * n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((∃ n4 : Nat, ((n3 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (∃ n5 : Nat, ((n4 * n5) = n3))))))) → (∃ n4 : Nat, ((n3 * n4) = n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 * n2) + (n1 * n3)) * n4) + (((n1 * n2) + (n0 * n3)) * n5)) + ((n1 * ((n2 * n4) + (n3 * n5))) + (n0 * ((n3 * n4) + (n2 * n5))))) = (((((n1 * n2) + (n0 * n3)) * n4) + (((n0 * n2) + (n1 * n3)) * n5)) + ((n0 * ((n2 * n4) + (n3 * n5))) + (n1 * ((n3 * n4) + (n2 * n5)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ 0) * n0) + (0 * n1)) + n1) = (((0 * n0) + ((Nat.succ 0) * n1)) + n0)))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = 0)) ∧ ((∃ n1 : Nat, ((n0 * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = 0)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (∃ n2 : Nat, ((n1 * n2) = n0)))))))))))))))))))))))))) :=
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
