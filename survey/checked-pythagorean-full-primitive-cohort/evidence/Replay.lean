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
= 282 10
= 56 7
= 18 10
imp 333 36
imp 332 334
imp 335 36
imp 336 36
all 337
imp 338 36
imp 339 36
all 340
imp 341 36
imp 331 342
imp 69 343
all 344
all 345
all 346
= 9 6
imp 85 348
= 198 4
imp 350 36
all 351
imp 352 36
imp 353 36
imp 81 354
imp 355 36
imp 92 356
imp 357 36
imp 349 358
imp 359 36
* 77 6
+ 19 361
+ 4 93
= 362 363
imp 364 36
all 365
imp 366 36
imp 367 36
all 368
imp 369 36
imp 360 370
all 371
all 372
= 0 18
imp 85 374
= 94 56
imp 376 36
all 377
imp 378 36
imp 379 36
imp 92 380
imp 381 36
imp 92 382
imp 383 36
imp 375 384
imp 385 36
= 65 4
imp 85 387
= 128 18
imp 389 36
all 390
imp 391 36
imp 392 36
imp 127 393
imp 394 36
imp 92 395
imp 396 36
imp 388 397
imp 398 36
imp 360 66
imp 399 400
imp 386 401
imp 21 402
all 403
all 404
all 405
all 406
= 0 4
imp 85 408
= 94 18
imp 410 36
all 411
imp 412 36
imp 413 36
imp 92 414
imp 415 36
imp 92 416
imp 417 36
imp 409 418
imp 419 36
= 65 6
imp 85 421
= 128 4
imp 423 36
all 424
imp 425 36
imp 426 36
imp 127 427
imp 428 36
imp 92 429
imp 430 36
imp 422 431
imp 432 36
* 77 55
= 56 434
+ 18 10
= 436 7
= 4 47
imp 264 36
imp 438 439
imp 440 36
imp 441 36
imp 437 442
imp 443 36
imp 444 36
imp 435 445
imp 446 36
imp 447 36
all 448
imp 449 36
imp 450 36
all 451
imp 452 36
imp 433 453
imp 420 454
imp 69 455
imp 11 456
all 457
all 458
all 459
+ 4 19
= 461 160
imp 399 219
imp 462 463
all 464
all 465
all 466
all 467
all 468
= 283 168
imp 470 36
all 471
imp 472 36
= 283 56
imp 474 36
all 475
imp 476 36
imp 172 60
imp 167 478
all 479
imp 480 36
imp 477 481
imp 482 36
imp 483 36
imp 473 484
imp 485 36
= 4 0
imp 487 36
= 282 56
= 227 18
imp 490 264
imp 489 491
imp 488 492
imp 486 493
all 494
all 495
all 496
all 497
all 498
imp 499 36
imp 469 500
imp 501 36
imp 502 36
imp 460 503
imp 504 36
imp 505 36
imp 407 506
imp 507 36
imp 508 36
imp 373 509
imp 510 36
imp 511 36
imp 347 512
imp 513 36
imp 514 36
imp 330 515
imp 516 36
imp 517 36
imp 312 518
imp 519 36
imp 520 36
imp 301 521
imp 522 36
imp 523 36
imp 269 524
imp 525 36
imp 526 36
imp 261 527
imp 528 36
imp 529 36
imp 242 530
imp 531 36
imp 532 36
imp 239 533
imp 534 36
imp 535 36
imp 226 536
imp 537 36
imp 538 36
imp 159 539
imp 540 36
imp 541 36
imp 149 542
imp 543 36
imp 544 36
imp 120 545
imp 546 36
imp 547 36
imp 84 548
imp 549 36
imp 550 36
imp 74 551
imp 552 36
imp 553 36
imp 54 554
imp 555 36
imp 556 36
imp 46 557
imp 558 36
imp 559 36
imp 43 560
imp 561 36
imp 562 36
imp 34 563
imp 564 36
imp 565 36
imp 17 566
imp 567 36
imp 568 36
imp 3 569
imp 570 36"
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
imp 325 1350
all 1455
imp 1352 1456
imp 497 1457
all 1458
all 1459
all 1460
= 69 252
= 142 250
= 127 252
imp 1464 89
imp 1463 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1462 1473
imp 332 1474
all 1475
all 1476
all 1477
+ 161 530
+ 1137 533
= 1479 1480
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 550 1487
all 1488
all 1489
all 1490
all 1491
+ 1329 530
+ 1334 533
= 1493 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 550 1501
all 1502
all 1503
all 1504
all 1505
+ 1419 689
+ 161 691
= 1507 1508
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 708 1515
imp 699 1516
all 1517
all 1518
all 1519
all 1520
all 1521
imp 346 807
= 759 17
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
imp 342 1528
imp 1529 89
imp 352 1530
imp 1531 89
imp 1523 1532
imp 1533 89
* 338 5
+ 260 1535
+ 17 353
= 1536 1537
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 1534 1544
all 1545
all 1546
= 0 127
imp 346 1548
= 354 142
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
imp 352 1554
imp 1555 89
imp 352 1556
imp 1557 89
imp 1549 1558
imp 1559 89
= 51 17
imp 346 1561
= 388 127
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 387 1567
imp 1568 89
imp 352 1569
imp 1570 89
imp 1562 1571
imp 1572 89
imp 1534 317
imp 1573 1574
imp 1560 1575
imp 262 1576
all 1577
all 1578
all 1579
all 1580
s 148
+ 1582 1
= 1583 150
imp 1584 89
all 1585
imp 1586 89
imp 123 1587
imp 944 1588
all 1589
all 1590
all 1591
all 1592
* 183 183
= 980 1594
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
imp 975 1599
imp 1600 89
imp 987 119
imp 1601 1602
all 1603
all 1604
all 1605
= 0 17
imp 346 1607
= 354 127
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 352 1613
imp 1614 89
imp 352 1615
imp 1616 89
imp 1608 1617
imp 1618 89
= 51 5
imp 346 1620
= 388 17
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 387 1626
imp 1627 89
imp 352 1628
imp 1629 89
imp 1621 1630
imp 1631 89
* 338 59
= 142 1633
+ 127 252
= 1635 250
= 17 304
imp 1352 89
imp 1637 1638
imp 1639 89
imp 1640 89
imp 1636 1641
imp 1642 89
imp 1643 89
imp 1634 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1632 1652
imp 1619 1653
imp 332 1654
imp 253 1655
all 1656
all 1657
all 1658
imp 682 550
all 1660
all 1661
all 1662
all 1663
+ 17 260
= 1665 726
imp 1573 780
imp 1666 1667
all 1668
all 1669
all 1670
all 1671
all 1672
imp 806 119
imp 484 1674
all 1675
all 1676
imp 1360 317
all 1678
= 69 142
= 70 127
imp 1681 1352
imp 1680 1682
imp 1301 1683
imp 1323 1684
all 1685
all 1686
all 1687
all 1688
all 1689
imp 1690 89
imp 1673 1691
imp 1692 89
imp 1693 89
imp 1659 1694
imp 1695 89
imp 1696 89
imp 1581 1697
imp 1698 89
imp 1699 89
imp 1547 1700
imp 1701 89
imp 1702 89
imp 1478 1703
imp 1704 89
imp 1705 89
imp 1058 1706
imp 1707 89
imp 1708 89
imp 1454 1709
imp 1710 89
imp 1711 89
imp 1445 1712
imp 1713 89
imp 1714 89
imp 1418 1715
imp 1716 89
imp 1717 89
imp 1413 1718
imp 1719 89
imp 1720 89
imp 1402 1721
imp 1722 89
imp 1723 89
imp 795 1724
imp 1725 89
imp 1726 89
imp 787 1727
imp 1728 89
imp 1729 89
imp 673 1730
imp 1731 89
imp 1732 89
imp 409 1733
imp 1734 89
imp 1735 89
imp 380 1736
imp 1737 89
imp 1738 89
imp 345 1739
imp 1740 89
imp 1741 89
imp 337 1742
imp 1743 89
imp 1744 89
imp 311 1745
imp 1746 89
imp 1747 89
imp 303 1748
imp 1749 89
imp 1750 89
imp 301 1751
imp 1752 89
imp 1753 89
imp 274 1754
imp 1755 89
imp 1756 89
imp 259 1757
imp 1758 89
hyp
mp 248 1760 1760
mp 259 1760 1760
mp 274 1760 1760
mp 301 1760 1760
mp 303 1760 1760
mp 311 1760 1760
mp 337 1760 1760
mp 345 1760 1760
mp 380 1760 1760
mp 409 1760 1760
mp 673 1760 1760
mp 787 1760 1760
mp 795 1760 1760
mp 1402 1760 1760
mp 1413 1760 1760
mp 1418 1760 1760
mp 1445 1760 1760
mp 1454 1760 1760
mp 1058 1760 1760
mp 1478 1760 1760
mp 1547 1760 1760
mp 1581 1760 1760
mp 1659 1760 1760
mp 1673 1760 1760
mp 1690 1784 1760
intro 1785
mp 1693 1783 1786
intro 1787
mp 1696 1782 1788
intro 1789
mp 1699 1781 1790
intro 1791
mp 1702 1780 1792
intro 1793
mp 1705 1779 1794
intro 1795
mp 1708 1778 1796
intro 1797
mp 1711 1777 1798
intro 1799
mp 1714 1776 1800
intro 1801
mp 1717 1775 1802
intro 1803
mp 1720 1774 1804
intro 1805
mp 1723 1773 1806
intro 1807
mp 1726 1772 1808
intro 1809
mp 1729 1771 1810
intro 1811
mp 1732 1770 1812
intro 1813
mp 1735 1769 1814
intro 1815
mp 1738 1768 1816
intro 1817
mp 1741 1767 1818
intro 1819
mp 1744 1766 1820
intro 1821
mp 1747 1765 1822
intro 1823
mp 1750 1764 1824
intro 1825
mp 1753 1763 1826
intro 1827
mp 1756 1762 1828
intro 1829
mp 1759 1761 1830
intro 1831
intro 1832
spec 1678 1 1760
* 556 1
* 142 51
= 1835 1836
imp 1837 89
all 1838
imp 1839 89
imp 1242 89
= 142 0
imp 1842 89
* 1422 1
= 1844 530
imp 1845 89
all 1846
imp 1847 89
imp 1848 484
imp 1843 1849
= 529 0
imp 1851 89
* 688 17
* 1853 1
= 1854 689
imp 1855 89
all 1856
imp 1857 89
imp 1858 484
imp 1852 1859
all 1860
spec 1305 127 1760
spec 1861 1 1862
spec 1850 51 1863
mp 1841 1864 1760
= 1844 5
imp 1866 89
all 1867
imp 1868 89
* 127 51
= 1 1836
spec 53 127 1760
refl 1870
law 1873
subst 1871 1870 127 1872 1874
= 1835 529
imp 1876 89
all 1877
imp 1878 89
= 1835 688
imp 1880 89
all 1881
imp 1882 89
v n7
= 59 1884
imp 1885 89
all 1886
imp 1887 89
imp 732 736
imp 1888 1889
= 558 529
imp 1891 89
all 1892
imp 1893 89
all 1890
imp 1895 89
imp 1894 1896
= 558 688
imp 1898 89
all 1899
imp 1900 89
imp 1897 89
imp 1902 89
imp 1901 1903
mp 1902 1760 1760
intro 1905
intro 1906
mp 1904 1760 1907
intro 1908
dne 1909
mp 1895 1760 1760
intro 1911
intro 1912
mp 1897 1910 1913
intro 1914
dne 1915
spec 1890 456 1916
imp 484 1848
imp 484 1858
all 1919
spec 1299 127 1760
spec 1920 1 1921
spec 1918 17 1922
mp 329 1923 1760
subst 1869 1137 529 1760 1924
mp 1883 1917 1925
spec 1918 5 1922
mp 806 1927 1760
subst 1869 163 142 1760 1928
mp 1879 1926 1929
subst 1869 127 1870 1875 1930
mp 1840 1865 1931
mp 1360 1834 1932
intro 1933
intro 1934
gen 1935
intro 1936
intro 1937
intro 1938
intro 1939
gen 1940
gen 1941
gen 1942
gen 1943
gen 1944
mp 1690 1833 1945
intro 1946
spec 1676 1 1760
spec 1675 51 1948
mp 1360 1949 1760
spec 97 1 1760
mp 97 1950 1951
intro 1952
gen 1953
mp 1679 1947 1954
intro 1955
= 8 127
imp 1957 89
all 1958
imp 1959 89
imp 1960 1205
imp 136 1961
spec 229 5 1760
spec 1962 1 1963
imp 207 136
imp 505 1965
spec 487 5 1760
spec 1966 1 1967
mp 484 1968 1760
mp 207 1969 1760
mp 123 1964 1970
spec 487 1 1760
spec 486 5 1972
mp 806 1973 1760
mp 834 1974 1760
mp 219 1971 1975
mp 119 1760 1976
intro 1977
refl 5
law 1979
subst 1011 5 0 1760 1980
subst 119 0 5 1981 1760
intro 1982
= 48 17
imp 1984 89
all 1985
imp 1986 89
spec 832 5 1760
subst 329 1 0 1760 1760
mp 1987 1988 1989
mp 306 1983 1990
refl 1
law 1992
subst 807 1 5 1991 1993
mp 119 1760 1994
intro 1995
mp 207 1978 1996
intro 1997
dne 1998
mp 119 1760 1999
intro 2000
subst 807 1 0 1760 1993
subst 1205 0 1 2002 1760
intro 2003
spec 832 1 1760
subst 806 5 0 1760 1760
mp 831 2005 2006
mp 206 2004 2007
mp 119 1760 2008
intro 2009
mp 834 2001 2010
intro 2011
dne 2012
intro 2013
intro 2014
gen 2015
gen 2016
mp 1677 1956 2017
intro 2018
imp 834 775
= 0 51
= 275 51
imp 2022 89
all 2023
imp 2024 89
imp 347 89
imp 283 2026
spec 204 0 1760
spec 2027 51 2028
+ 51 0
= 2030 51
spec 2023 0 1760
add0 51
law 2033
mp 2031 2032 2034
intro 2035
mp 2025 2029 2036
+ 0 1535
+ 51 353
= 2038 2039
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
= 2038 1537
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 342 347
imp 352 2054
imp 2053 2055
+ 127 1535
= 2057 1537
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 342 119
imp 745 2065
imp 2064 2066
all 2067
spec 640 338 1760
spec 2068 0 2069
spec 2056 51 2070
+ 142 1535
= 2072 2039
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
+ 142 353
= 2038 2080
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
+ 529 353
= 2038 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
+ 529 1535
= 2096 1537
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 2053
imp 2095 2104
+ 127 353
= 2038 2106
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2064 2053
imp 2113 2114
all 2115
= 2072 2106
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
= 2072 1537
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2064 2130
imp 2123 2131
all 2132
all 2133
spec 662 338 1760
spec 2134 0 2135
spec 2116 17 2136
spec 2105 51 2137
+ 0 353
= 2072 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
+ 17 1535
= 2147 2088
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2103 2154
= 2147 2106
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2064 2162
all 2163
spec 578 338 1760
spec 2164 17 2165
spec 2155 0 2166
* 529 529
+ 142 2168
+ 2169 1535
+ 0 2168
+ 2171 353
= 2170 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
+ 529 17
+ 2180 1535
+ 0 17
+ 2182 353
= 2181 2183
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
= 2096 2139
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2190 2197
+ 688 17
+ 2199 1535
+ 588 353
= 2200 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
+ 688 1535
= 2209 2106
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2208 2216
all 2217
+ 148 1535
= 2219 2201
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 2123
all 2227
all 2228
spec 1663 338 1760
spec 2229 17 2230
spec 2218 0 2231
spec 2198 260 2232
* 688 688
+ 529 2234
+ 2235 1535
= 2236 1537
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
+ 0 260
+ 0 726
= 1 2245
spec 3 260 1760
refl 2244
law 2248
subst 2246 2244 260 2247 2249
+ 2234 353
= 2147 2251
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
+ 127 726
= 1 2259
refl 1665
law 2261
subst 2260 1665 726 1760 2262
+ 51 1535
+ 2168 353
= 2264 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
+ 2234 1535
= 2273 2039
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
* 1884 1884
+ 2281 1535
= 2282 2039
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
= 2264 1537
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
= 2282 1537
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2296 2303
imp 2289 2304
v n8
* 2306 2306
+ 2307 1535
= 2308 2106
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
= 2308 1537
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2064 2322
imp 2315 2323
all 2324
spec 2134 726 2135
spec 2325 51 2326
spec 2305 260 2327
= 51 142
imp 346 2329
= 388 529
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
imp 387 2335
imp 2336 89
imp 352 2337
imp 2338 89
imp 2330 2339
imp 2340 89
= 1 529
imp 346 2342
= 759 688
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 342 2348
imp 2349 89
imp 352 2350
imp 2351 89
imp 2343 2352
imp 2353 89
imp 2354 2303
spec 1546 142 1760
spec 2355 51 2356
subst 2354 5 51 1760 1760
mp 2341 2357 2358
mp 2280 2328 2359
+ 2168 1535
= 2361 2039
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
= 2273 1537
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 2258
spec 2164 260 2165
spec 2376 51 2377
= 51 127
imp 346 2379
= 388 142
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 387 2385
imp 2386 89
imp 352 2387
imp 2388 89
imp 2380 2389
imp 2390 89
= 1 142
imp 346 2392
= 759 529
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
imp 342 2398
imp 2399 89
imp 352 2400
imp 2401 89
imp 2393 2402
imp 2403 89
imp 2404 2375
spec 1546 127 1760
spec 2405 51 2406
subst 2404 1 51 1760 1760
mp 2391 2407 2408
mp 2368 2378 2409
mp 2272 2360 2410
subst 2258 726 1665 2263 2411
subst 2243 260 2244 2250 2412
mp 2179 2233 2413
mp 2146 2167 2414
mp 2087 2138 2415
= 2264 2080
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
= 2147 2039
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2296 2430
spec 2164 51 2165
spec 2431 17 2432
imp 770 2154
imp 306 2392
= 1060 529
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 618 2440
imp 2441 89
imp 279 2442
imp 2443 89
imp 2435 2444
imp 2445 89
+ 688 456
= 516 2447
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2446 2454
all 2455
spec 1240 17 1760
spec 2456 338 2457
spec 2434 51 2458
mp 1573 2459 1760
mp 2423 2433 2460
mp 2079 2416 2461
mp 2046 2071 2462
+ 51 51
= 2464 338
spec 350 51 1760
= 1 2464
= 2464 1
s 2030
= 2469 208
refl 2469
law 2471
subst 2470 2030 51 2034 2472
addS 51 0
law 2474
subst 2468 2469 338 2473 2475
refl 2464
law 2477
subst 2467 2464 338 2476 2478
refl 338
law 2480
subst 1027 338 2464 2479 2481
mp 2465 2466 2482
intro 2483
mp 352 2463 2484
+ 338 0
= 2486 338
spec 385 0 1760
= 2486 1
+ 2464 0
add0 2464
law 2491
+ 1 0
= 2486 2493
refl 2486
law 2495
subst 2494 338 2464 2479 2496
subst 2489 2490 2464 2492 2497
subst 2489 2464 338 2482 2498
mp 2487 2488 2499
intro 2500
mp 387 2485 2501
mp 2021 2037 2502
intro 2503
dne 2504
intro 2505
mp 207 1760 1760
mp 317 2506 2507
mp 778 1760 2508
intro 2509
mp 775 1760 1760
mp 206 2511 1760
intro 2512
intro 2513
mp 778 1760 2514
intro 2515
mp 207 2510 2516
intro 2517
dne 2518
intro 2519
mp 834 1760 1760
mp 775 2520 2521
mp 778 1760 2522
intro 2523
mp 306 1760 1760
mp 317 2525 2507
intro 2526
mp 773 1760 2527
intro 2528
dne 2529
intro 2530
mp 778 1760 2531
intro 2532
= 2038 2265
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
= 2273 2139
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
= 2282 2139
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2053 2303
imp 2554 2555
spec 2325 0 2326
spec 2556 260 2557
= 0 142
imp 346 2559
= 354 529
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 352 2565
imp 2566 89
imp 352 2567
imp 2568 89
imp 2560 2569
imp 2570 89
spec 2355 0 2356
subst 2354 5 0 1760 1760
mp 2571 2572 2573
mp 2547 2558 2574
= 2361 2139
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
spec 2376 0 2377
spec 2405 0 2406
subst 2404 1 0 1760 1760
mp 1560 2584 2585
mp 2582 2583 2586
mp 2540 2575 2587
subst 2258 726 1665 2263 2588
subst 2243 260 2244 2250 2589
mp 2179 2233 2590
mp 2146 2167 2591
mp 2087 2138 2592
mp 2079 2593 2461
mp 2046 2071 2594
mp 352 2595 2484
mp 387 2596 2501
mp 2021 2037 2597
intro 2598
dne 2599
mp 778 1760 2600
intro 2601
mp 207 2533 2602
intro 2603
dne 2604
mp 778 1760 2605
intro 2606
mp 834 2524 2607
intro 2608
dne 2609
intro 2610
imp 745 761
imp 2612 89
spec 344 5 1760
mp 745 2614 1760
intro 2615
mp 745 1760 1760
mp 760 2617 1760
intro 2618
mp 2613 2616 2619
mp 2020 1760 2620
intro 2621
gen 2622
mp 762 1760 2623
intro 2624
dne 2625
intro 2626
mp 763 1760 1760
intro 2628
intro 2629
mp 765 1760 2630
intro 2631
dne 2632
mp 763 2627 2633
intro 2634
mp 342 1760 1760
intro 2636
intro 2637
mp 765 1760 2638
intro 2639
dne 2640
mp 342 2635 2641
intro 2642
mp 767 1760 1760
intro 2644
intro 2645
mp 769 1760 2646
intro 2647
dne 2648
mp 352 2649 2484
mp 766 2643 2650
mp 343 2611 2651
intro 2652
= 17 51
imp 1301 2654
= 980 338
imp 2656 89
all 2657
imp 2658 89
imp 2659 748
imp 2660 89
spec 344 17 1760
mp 2659 2662 1760
intro 2663
mp 2659 1760 1760
mp 747 2665 1760
intro 2666
mp 2661 2664 2667
mp 2655 1760 2668
intro 2669
gen 2670
mp 749 1760 2671
intro 2672
dne 2673
intro 2674
mp 750 1760 1760
intro 2676
intro 2677
mp 752 1760 2678
intro 2679
dne 2680
mp 750 2675 2681
intro 2682
intro 2617
intro 2684
mp 752 1760 2685
intro 2686
dne 2687
mp 745 2683 2688
intro 2689
mp 754 1760 1760
intro 2691
intro 2692
mp 756 1760 2693
intro 2694
dne 2695
mp 352 2696 2484
mp 753 2690 2697
mp 2020 2653 2698
intro 2699
intro 2700
intro 2701
intro 2702
gen 2703
gen 2704
gen 2705
gen 2706
gen 2707
mp 1673 2019 2708
intro 2709
* 1884 5
+ 688 2711
* 1884 1
+ 529 2713
= 2712 2714
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
+ 529 1853
= 2722 692
imp 2723 89
all 2724
imp 2725 89
spec 2719 5 1760
spec 2724 1 1760
+ 17 542
+ 17 543
= 2729 2730
+ 1 2722
+ 142 689
+ 1 2733
= 2732 2734
= 2722 2733
imp 2735 2736
* 1884 127
+ 688 2738
+ 1 2739
= 2740 13
= 2739 5
imp 2741 2742
all 2743
spec 46 542 1760
spec 2744 543 2745
spec 2737 17 2746
+ 127 2722
= 2748 1
+ 709 1853
= 2750 1
+ 142 127
+ 2752 689
= 2753 1
* 1 529
+ 2755 532
+ 127 2733
= 1 2757
= 2757 1
+ 2755 127
+ 17 2760
* 5 688
+ 2762 1
+ 127 2763
+ 2762 128
= 2764 2765
+ 142 8
+ 5 143
= 2767 2768
all 2769
spec 34 17 1760
spec 2770 2755 2771
spec 2766 127 2772
= 2757 128
= 2733 1
+ 127 2755
+ 1 142
= 143 2777
spec 15 127 1760
spec 2778 2755 2779
= 2733 143
* 1 688
= 691 2782
spec 66 529 1760
spec 2783 1 2784
refl 543
law 2786
subst 2781 533 2755 2785 2787
subst 2775 2776 2760 2780 2788
refl 2730
law 2790
subst 2774 543 2760 2789 2791
subst 2759 2761 2756 2773 2792
subst 2758 2730 2756 2793 2791
+ 532 2755
+ 127 142
+ 2796 2762
= 2797 1
+ 17 2776
+ 142 2762
+ 127 2800
= 2801 128
refl 2799
law 2803
subst 2802 2776 2760 2780 2804
+ 2796 1
+ 127 143
= 2806 2807
+ 142 5
+ 2809 1
= 2810 2767
all 2811
spec 23 17 1760
spec 2812 127 2813
spec 2808 2755 2814
subst 2798 2799 2761 2805 2815
subst 2798 2761 2756 2773 2816
+ 2796 689
= 2818 2806
refl 534
law 2820
subst 2819 533 2755 2785 2821
+ 1 689
= 2753 2823
spec 2778 17 2779
refl 675
law 2826
subst 2824 588 532 2825 2827
subst 2754 534 2795 2822 2828
subst 2754 2795 2756 2817 2829
subst 2754 2756 2730 2794 2830
subst 2751 675 2730 2831 1760
* 5 529
+ 2833 528
= 1 2750
+ 528 2833
+ 127 529
* 17 688
+ 2837 2838
= 2839 1
+ 2833 142
+ 17 2841
+ 2838 1
+ 127 2843
+ 2838 128
= 2844 2845
spec 2770 2833 2771
spec 2846 142 2847
+ 142 2833
+ 17 2849
+ 529 2838
+ 127 2851
= 2852 128
+ 529 1
+ 1 529
= 2854 2855
spec 15 142 1760
spec 2856 2833 2857
refl 2850
law 2859
subst 2853 2849 2841 2858 2860
+ 2837 1
+ 127 2854
= 2862 2863
spec 2812 142 2813
spec 2864 2833 2865
subst 2840 2850 2842 2861 2866
subst 2840 2842 2834 2848 2867
+ 2837 1853
= 2869 2862
spec 2783 5 2784
refl 531
law 2872
subst 2870 530 2833 2871 2873
+ 1 1853
= 2750 2875
spec 2856 17 2857
refl 674
law 2878
subst 2876 148 528 2877 2879
subst 2751 531 2836 2874 2880
subst 2751 2836 2834 2868 2881
subst 2835 674 2834 2882 2879
= 2748 128
= 2722 1
= 2722 2854
refl 542
law 2887
subst 2886 530 2833 2871 2888
subst 2885 2849 2841 2858 2889
refl 2729
law 2891
subst 2884 542 2841 2890 2892
subst 2749 2842 2834 2848 2893
subst 2749 2834 674 2883 2894
subst 2749 674 2730 2832 2895
mp 2731 2747 2896
mp 544 2728 2897
intro 2898
mp 2726 2727 2899
intro 2900
mp 2721 1760 2901
intro 2902
gen 2903
mp 678 1760 2904
intro 2905
dne 2906
mp 699 1760 2907
intro 2908
gen 2909
mp 681 1760 2910
intro 2911
dne 2912
intro 2913
gen 2914
gen 2915
gen 2916
gen 2917
mp 1664 2710 2918
intro 2919
= 529 1633
+ 142 252
= 2922 250
= 127 304
imp 2924 1638
imp 2925 89
imp 2926 89
imp 2923 2927
imp 2928 89
imp 2929 89
imp 2921 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 352 1610
imp 2939 89
= 688 1633
+ 529 252
= 2942 250
= 142 304
imp 2944 1638
imp 2945 89
imp 2946 89
imp 2943 2947
imp 2948 89
imp 2949 89
imp 2941 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 387 1564
imp 2959 89
= 1884 1633
+ 688 252
= 2962 250
= 529 304
imp 2964 1638
imp 2965 89
imp 2966 89
imp 2963 2967
imp 2968 89
imp 2969 89
imp 2961 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
= 940 142
imp 2979 89
all 2980
imp 2981 89
spec 196 127 1760
= 2854 142
imp 2984 89
all 2985
imp 2986 89
= 940 529
imp 2988 89
all 2989
imp 2990 89
+ 1165 1
= 2992 688
imp 2993 89
all 2994
imp 2995 89
+ 688 1
= 2997 5
imp 2998 89
all 2999
imp 3000 89
= 2992 5
imp 3002 89
all 3003
imp 3004 89
imp 3001 3005
imp 2996 3006
s 688
+ 3008 1
= 3009 17
imp 3010 89
all 3011
imp 3012 89
= 3009 5
imp 3014 89
all 3015
imp 3016 89
imp 123 3017
imp 3013 3018
all 3019
spec 140 412 1760
spec 3020 142 3021
spec 3007 127 3022
= 7 688
imp 3024 89
all 3025
imp 3026 89
* 338 17
+ 3028 51
s 3029
+ 3030 1
= 3031 5
imp 3032 89
all 3033
imp 3034 89
+ 1535 51
s 1535
+ 3037 1
= 3038 3028
imp 3039 89
all 3040
imp 3041 89
s 3028
+ 3043 1
* 338 127
= 3044 3045
imp 3046 89
all 3047
imp 3048 89
+ 3045 5
= 3031 3050
imp 3051 89
all 3052
imp 3053 89
imp 283 3054
imp 3049 3055
s 3045
+ 3057 1
* 338 142
= 3058 3059
imp 3060 89
all 3061
imp 3062 89
+ 3045 17
s 3064
+ 3065 1
+ 3059 5
= 3066 3067
imp 3068 89
all 3069
imp 3070 89
imp 123 3071
imp 3063 3072
all 3073
s 3059
+ 3075 1
= 3076 127
imp 3077 89
all 3078
imp 3079 89
+ 3059 17
s 3081
+ 3082 1
= 3083 150
imp 3084 89
all 3085
imp 3086 89
imp 123 3087
imp 3080 3088
all 3089
all 3090
spec 1592 353 1760
spec 3091 1535 3092
spec 3074 51 3093
spec 3056 51 3094
= 7 3045
imp 3096 89
all 3097
imp 3098 89
* 1 338
* 5 338
= 3101 1
+ 1 1
= 1 1535
= 1535 1
* 2464 1
* 2464 5
= 3107 1
+ 55 55
+ 1446 1446
= 3110 1
+ 1 55
+ 5 1446
= 3113 8
spec 56 1 1760
refl 3112
law 3116
subst 3114 55 1 3115 3117
+ 1 1446
= 3110 3119
refl 3109
law 3121
subst 3120 55 1 3115 3122
subst 3111 3112 3103 3118 3123
= 3106 3109
+ 51 5
* 3126 1
+ 55 59
= 3127 3128
all 3129
spec 80 51 1760
spec 3130 51 3131
spec 3125 1 3132
subst 3108 3109 3103 3124 3133
= 1535 64
refl 353
law 3136
subst 3135 338 2464 2479 3137
subst 3105 3106 3103 3134 3138
subst 3104 353 3103 3139 3137
* 1 2464
* 5 2464
= 3142 1
+ 52 52
* 5 51
+ 3145 3145
= 3146 1
+ 1 52
+ 5 3145
= 3149 8
spec 53 1 1760
refl 3148
law 3152
subst 3150 52 1 3151 3153
+ 1 3145
= 3146 3155
refl 3144
law 3157
subst 3156 52 1 3151 3158
subst 3147 3148 3103 3154 3159
* 5 275
+ 3145 59
= 3161 3162
spec 74 1 1760
spec 73 51 3164
spec 3163 51 3165
subst 3143 3144 3103 3160 3166
= 3101 59
refl 3100
law 3169
subst 3168 338 2464 2479 3170
subst 3102 3141 3103 3167 3171
subst 3102 3103 353 3140 3172
* 17 338
s 3174
+ 3175 1
= 3176 5
imp 3177 89
all 3178
imp 3179 89
= 3174 1
+ 5 5
= 1 3028
= 3028 1
* 2464 17
= 3185 1
* 51 17
+ 3187 3187
= 3188 1
+ 17 3187
= 3190 25
spec 56 5 1760
refl 3113
law 3193
subst 3191 1446 5 3192 3194
+ 1 3187
= 3188 3196
refl 3110
law 3198
subst 3197 1446 5 3192 3199
subst 3189 3113 3182 3195 3200
spec 3125 5 3132
subst 3186 3110 3182 3201 3202
= 3028 265
refl 1535
law 3205
subst 3204 338 2464 2479 3206
subst 3184 3107 3182 3203 3207
subst 3183 1535 3182 3208 3206
* 17 2464
= 3210 1
* 17 51
+ 3212 3212
= 3213 1
+ 17 3212
= 3215 25
spec 53 5 1760
refl 3149
law 3218
subst 3216 3145 5 3217 3219
+ 1 3212
= 3213 3221
refl 3146
law 3223
subst 3222 3145 5 3217 3224
subst 3214 3149 3182 3220 3225
* 17 275
+ 3212 70
= 3227 3228
* 127 8
+ 163 456
= 3230 3231
all 3232
spec 74 5 1760
spec 3233 51 3234
spec 3229 51 3235
subst 3211 3146 3182 3226 3236
= 3174 70
refl 3101
law 3239
subst 3238 338 2464 2479 3240
subst 3181 3142 3182 3237 3241
subst 3181 3182 1535 3209 3242
= 3176 163
imp 3244 89
all 3245
imp 3246 89
imp 802 3247
imp 352 3248
imp 635 3249
= 980 142
imp 3251 89
all 3252
imp 3253 89
s 1137
+ 3255 1
= 3256 556
imp 3257 89
all 3258
imp 3259 89
imp 123 3260
imp 279 3261
imp 3254 3262
all 3263
spec 956 1 1760
spec 955 5 3265
spec 3264 338 3266
spec 3250 338 3267
imp 136 89
imp 3269 434
spec 620 5 1760
spec 3270 1 3271
mp 215 3272 1760
mp 618 3268 3273
mp 352 3274 2484
spec 107 338 1760
mp 387 3275 3276
subst 3180 3101 1535 3243 3277
subst 3099 3100 353 3173 3278
mp 3042 3095 3279
spec 107 51 1760
mp 2025 3280 3281
subst 3035 3036 142 1760 3282
subst 3027 388 127 1760 3283
mp 2991 3023 3284
+ 726 1
= 3286 726
imp 3287 89
all 3288
imp 3289 89
s 726
+ 3291 1
* 939 939
= 3292 3293
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
imp 3290 3298
imp 3299 89
+ 2168 1
= 3301 726
imp 3302 89
all 3303
imp 3304 89
+ 2234 1
= 3306 2168
imp 3307 89
all 3308
imp 3309 89
= 881 2168
imp 3311 89
all 3312
imp 3313 89
s 2168
+ 3315 1
= 3316 875
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
imp 3314 3321
imp 3322 89
imp 3323 3001
imp 3310 3324
= 971 2234
imp 3326 89
all 3327
imp 3328 89
= 881 2234
imp 3330 89
all 3331
imp 3332 89
s 2234
+ 3334 1
= 3335 875
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3333 3340
imp 3341 89
imp 3342 123
imp 3329 3343
all 3344
spec 991 260 1760
spec 3345 142 3346
spec 3325 127 3347
+ 2234 2168
+ 3349 1
= 3350 726
imp 3351 89
all 3352
imp 3353 89
= 3301 3349
imp 3355 89
all 3356
imp 3357 89
+ 2281 2234
= 3306 3359
imp 3360 89
all 3361
imp 3362 89
+ 3359 1
= 3364 5
imp 3365 89
all 3366
imp 3367 89
= 3306 5
imp 3369 89
all 3370
imp 3371 89
imp 3368 3372
imp 3363 3373
+ 2281 1
= 3375 17
imp 3376 89
all 3377
imp 3378 89
= 3375 5
imp 3380 89
all 3381
imp 3382 89
imp 123 3383
imp 3379 3384
all 3385
+ 2168 726
spec 140 726 1760
spec 3386 3387 3388
spec 3374 260 3389
+ 726 2168
= 3391 3387
spec 3356 2168 1760
= 1 3349
+ 1 2234
= 3306 3395
spec 15 2168 1760
spec 3396 726 3397
refl 3387
law 3399
subst 3394 3387 3391 3398 3400
mp 3392 3393 3401
intro 3402
mp 3358 3390 3403
= 3387 260
= 3349 1
imp 3406 3368
spec 125 3387 1760
spec 3407 260 3408
mp 3405 3409 1760
mp 3354 3404 3410
mp 3305 3348 3411
spec 888 127 1760
mp 3300 3412 3413
mp 2987 3285 3414
mp 2982 2983 3415
intro 3416
dne 3417
= 2306 1633
+ 1884 252
= 3420 250
= 688 304
imp 3422 1638
imp 3423 89
imp 3424 89
imp 3421 3425
imp 3426 89
imp 3427 89
imp 3419 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
+ 2752 51
= 59 3437
imp 3438 89
all 3439
imp 3440 89
imp 3441 1350
all 3442
= 3437 250
= 17 252
imp 3445 89
imp 3444 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
+ 18 51
* 3454 1
= 3455 260
+ 529 142
+ 3457 51
= 59 3458
imp 3459 89
all 3460
imp 3461 89
imp 3462 330
all 3463
+ 588 51
* 3465 5
= 3466 252
= 3458 250
imp 3468 1465
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3467 3476
imp 3464 3477
+ 688 529
+ 3479 51
= 59 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 330
all 3485
* 3437 5
= 3487 252
= 3480 250
imp 3489 1465
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3488 3497
imp 3486 3498
all 3499
spec 1477 3454 1760
spec 3500 1 3501
spec 3478 127 3502
mp 3443 3503 1760
= 1 726
= 367 208
imp 3506 89
all 3507
= 367 0
imp 3509 89
spec 213 367 1760
= 0 367
= 275 367
imp 3513 89
all 3514
imp 3515 89
spec 2027 367 2028
+ 51 366
= 3518 367
spec 3514 366 1760
= 3518 1
+ 51 2464
+ 51 3522
= 1 367
= 367 1
+ 3522 51
= 3526 1
+ 2464 51
+ 51 3528
= 3529 275
+ 2464 1
+ 51 275
= 3531 3532
+ 3126 1
+ 51 8
= 3534 3535
all 3536
spec 23 51 1760
spec 3537 51 3538
spec 3533 51 3539
refl 3529
law 3541
subst 3530 3528 3522 3540 3542
+ 3522 1
+ 51 3531
= 3544 3545
spec 3537 2464 3538
spec 3546 51 3547
subst 3527 3529 3523 3543 3548
s 3522
= 1 3526
+ 3522 0
s 3552
= 3553 208
add0 3522
law 3555
refl 3553
law 3557
subst 3554 3552 3522 3556 3558
addS 3522 0
law 3560
subst 3527 3553 3550 3559 3561
refl 3526
law 3563
subst 3551 3526 3550 3562 3564
= 366 1
s 2464
= 1 3528
= 3528 1
s 2490
= 3570 208
refl 3570
law 3572
subst 3571 2490 2464 2492 3573
addS 2464 0
law 3575
subst 3569 3570 3567 3574 3576
refl 3528
law 3578
subst 3568 3528 3567 3577 3579
= 366 208
refl 366
law 3582
subst 3581 338 2464 2479 3583
subst 3566 3567 3528 3580 3584
subst 3566 3528 3522 3540 3585
refl 367
law 3587
subst 3506 366 3522 3586 3588
subst 3525 3550 3526 3565 3589
subst 3525 3526 3523 3549 3590
subst 3524 367 3523 3591 3588
= 3518 275
refl 3518
law 3594
subst 3593 366 3522 3586 3595
subst 3521 3523 367 3592 3596
mp 3519 3520 3597
intro 3598
mp 3516 3517 3599
subst 3524 367 0 1760 3588
mp 3512 3600 3601
intro 3602
mp 3510 3511 3603
= 726 3466
* 726 208
* 3466 208
= 3606 3607
* 2168 208
* 3437 17
* 3610 208
= 3609 3611
= 2168 3610
imp 3612 3613
* 2234 208
= 3615 236
= 2234 5
imp 3616 3617
all 3618
spec 244 726 1760
spec 3619 3466 3620
spec 3614 1 3621
* 2168 1
* 3610 1
= 3623 3624
* 2168 367
= 3626 1
* 367 726
* 3466 367
* 367 2168
= 3630 1
* 367 3466
* 367 3610
= 3633 1
* 5 17
* 5 127
+ 3636 3636
+ 3636 3637
+ 3636 3638
+ 3635 3639
+ 3635 3640
+ 3635 3641
+ 3635 3642
+ 5 3643
+ 5 3644
+ 5 3645
+ 5 3646
* 3610 367
= 1 3648
= 3648 1
+ 3635 3636
+ 5 3651
* 3652 3523
+ 1334 1329
+ 17 3654
* 3655 3523
= 3656 1
+ 5 3182
+ 5 3658
+ 3659 3643
+ 17 17
+ 17 3661
+ 17 3662
+ 1329 1329
+ 1329 3664
+ 1329 3665
+ 1334 3666
+ 1334 3667
+ 1334 3668
+ 1334 3669
+ 3663 3670
= 3671 1
+ 3658 3643
+ 5 3673
+ 3662 3670
+ 17 3675
= 3676 25
= 3675 1
+ 3182 3643
+ 5 3679
+ 3661 3670
+ 17 3681
= 3682 25
+ 3661 1
+ 17 25
= 3684 3685
+ 127 8
= 174 3687
all 3688
spec 23 5 1760
spec 3689 5 3690
spec 3686 3643 3691
refl 3680
law 3693
subst 3683 3679 3645 3692 3694
+ 3662 1
+ 17 3684
= 3696 3697
spec 3689 3182 3690
spec 3698 3643 3699
subst 3678 3680 3646 3695 3700
refl 3674
law 3702
subst 3677 3673 3646 3701 3703
+ 3663 1
+ 17 3696
= 3705 3706
spec 3689 3658 3690
spec 3707 3643 3708
subst 3672 3674 3647 3704 3709
* 5 3523
* 3651 3523
+ 3711 3712
* 17 3523
* 3654 3523
+ 3714 3715
= 3716 1
+ 3659 3712
+ 3663 3715
= 3719 3705
= 3715 1
+ 3635 3635
+ 3635 3722
+ 3635 3723
+ 3724 3639
+ 1334 1334
+ 1334 3726
+ 1334 3727
+ 3728 3666
= 3729 1
+ 3723 3639
+ 3635 3731
+ 3727 3666
+ 1334 3733
+ 1334 1
= 3734 3735
= 3733 1
+ 3722 3639
+ 3635 3738
+ 3726 3666
+ 1334 3740
= 3741 3735
+ 3726 1
+ 1334 3735
= 3743 3744
* 127 142
+ 3746 5
+ 3747 1
+ 3746 8
= 3748 3749
all 3750
spec 23 3635 1760
spec 3751 3635 3752
spec 3745 3639 3753
refl 3739
law 3755
subst 3742 3738 3641 3754 3756
+ 3727 1
+ 1334 3743
= 3758 3759
spec 3751 3722 3752
spec 3760 3639 3761
subst 3737 3739 3642 3757 3762
refl 3732
law 3764
subst 3736 3731 3642 3763 3765
+ 3728 1
+ 1334 3758
= 3767 3768
spec 3751 3723 3752
spec 3769 3639 3770
subst 3730 3732 3643 3766 3771
* 3635 3523
* 3636 3523
+ 3773 3774
* 1334 3523
* 1329 3523
+ 3776 3777
= 3778 1
+ 3724 3774
+ 3728 3777
= 3781 3767
= 3777 1
* 3636 51
* 3636 3522
+ 3784 3785
* 1329 51
* 1329 3522
+ 3787 3788
= 3789 1
+ 3636 3785
+ 1329 3788
+ 1329 1
= 3792 3793
= 3788 1
* 3636 2464
+ 3784 3796
* 1329 2464
+ 3787 3798
= 3799 1
+ 3636 3796
+ 1329 3798
= 3802 3793
= 3798 1
+ 3784 3784
+ 3787 3787
= 3806 1
+ 3636 3784
+ 1329 3787
= 3809 3793
spec 53 3636 1760
refl 3808
law 3812
subst 3810 3784 3636 3811 3813
+ 1 3787
= 3806 3815
refl 3805
law 3817
subst 3816 3784 3636 3811 3818
subst 3807 3808 3637 3814 3819
* 1329 275
* 1329 1
+ 3787 3822
= 3821 3823
* 127 529
* 3825 8
* 3825 5
* 3825 1
+ 3827 3828
= 3826 3829
all 3830
spec 74 3636 1760
spec 3831 51 3832
spec 3824 51 3833
subst 3804 3805 3637 3820 3834
refl 3801
law 3836
subst 3803 3796 3637 3835 3837
+ 1 3798
= 3799 3839
refl 3797
law 3841
subst 3840 3784 3636 3811 3842
subst 3800 3801 3638 3838 3843
spec 3824 2464 3833
subst 3795 3797 3638 3844 3845
refl 3791
law 3847
subst 3794 3785 3638 3846 3848
+ 1 3788
= 3789 3850
refl 3786
law 3852
subst 3851 3784 3636 3811 3853
subst 3790 3791 3639 3849 3854
spec 3824 3522 3833
subst 3783 3786 3639 3855 3856
refl 3780
law 3858
subst 3782 3774 3639 3857 3859
+ 1 3777
= 3778 3861
= 3776 1
* 3635 51
* 3635 3522
+ 3864 3865
* 1334 51
* 1334 3522
+ 3867 3868
= 3869 1
+ 3635 3865
+ 1334 3868
= 3872 3735
= 3868 1
* 3635 2464
+ 3864 3875
* 1334 2464
+ 3867 3877
= 3878 1
+ 3635 3875
+ 1334 3877
= 3881 3735
= 3877 1
+ 3864 3864
+ 3867 3867
= 3885 1
+ 3635 3864
+ 1334 3867
= 3888 3735
spec 53 3635 1760
refl 3887
law 3891
subst 3889 3864 3635 3890 3892
+ 1 3867
= 3885 3894
refl 3884
law 3896
subst 3895 3864 3635 3890 3897
subst 3886 3887 3722 3893 3898
* 1334 275
* 1334 1
+ 3867 3901
= 3900 3902
* 3746 8
* 3746 5
* 3746 1
+ 3905 3906
= 3904 3907
all 3908
spec 74 3635 1760
spec 3909 51 3910
spec 3903 51 3911
subst 3883 3884 3722 3899 3912
refl 3880
law 3914
subst 3882 3875 3722 3913 3915
+ 1 3877
= 3878 3917
refl 3876
law 3919
subst 3918 3864 3635 3890 3920
subst 3879 3880 3723 3916 3921
spec 3903 2464 3911
subst 3874 3876 3723 3922 3923
refl 3871
law 3925
subst 3873 3865 3723 3924 3926
+ 1 3868
= 3869 3928
refl 3866
law 3930
subst 3929 3864 3635 3890 3931
subst 3870 3871 3724 3927 3932
spec 3903 3522 3911
subst 3863 3866 3724 3933 3934
refl 3775
law 3936
subst 3862 3773 3724 3935 3937
subst 3779 3780 3725 3860 3938
* 3654 1
+ 3901 3822
= 3940 3941
* 3747 1
+ 3906 59
= 3943 3944
all 3945
spec 80 3635 1760
spec 3946 3636 3947
spec 3942 3523 3948
subst 3721 3775 3725 3939 3949
subst 3721 3725 3643 3772 3950
refl 3718
law 3952
subst 3720 3712 3643 3951 3953
+ 1 3715
= 3716 3955
= 3714 1
* 5 3522
+ 3145 3958
* 17 3522
+ 3212 3960
= 3961 1
+ 5 3958
+ 17 3960
= 3964 25
= 3960 1
+ 3145 3142
+ 3212 3210
= 3968 1
+ 5 3142
+ 17 3210
= 3971 25
refl 3970
law 3973
subst 3972 3142 3182 3237 3974
+ 1 3210
= 3968 3976
refl 3967
law 3978
subst 3977 3145 5 3217 3979
subst 3969 3970 3658 3975 3980
spec 3229 2464 3235
subst 3966 3967 3658 3981 3982
refl 3963
law 3984
subst 3965 3958 3658 3983 3985
+ 1 3960
= 3961 3987
refl 3959
law 3989
subst 3988 3145 5 3217 3990
subst 3962 3963 3659 3986 3991
spec 3229 3522 3235
subst 3957 3959 3659 3992 3993
refl 3713
law 3995
subst 3956 3711 3659 3994 3996
subst 3717 3718 3660 3954 3997
* 3655 1
+ 70 3940
= 3999 4000
* 150 1
+ 456 59
= 4002 4003
all 4004
spec 80 5 1760
spec 4005 3651 4006
spec 4001 3523 4007
subst 3657 3713 3660 3998 4008
subst 3657 3660 3647 3710 4009
* 3652 367
* 3655 367
= 4012 3999
refl 4011
law 4014
subst 4013 367 3523 3591 4015
* 1 367
= 3648 4017
= 3610 1
+ 51 532
* 4020 5
+ 51 2796
* 4022 17
= 4023 1
* 532 5
+ 1446 4025
* 2796 17
+ 3187 4027
= 4028 1
+ 5 4025
+ 17 4027
= 4031 25
= 4027 1
+ 69 163
+ 1137 161
= 4035 1
+ 3635 163
+ 1334 161
= 4038 3735
* 1 142
= 558 4040
spec 66 127 1760
spec 4041 5 4042
refl 4037
law 4044
subst 4039 163 3636 4043 4045
+ 1 161
= 4035 4047
= 456 263
spec 66 17 1760
spec 4049 5 4050
refl 4034
law 4052
subst 4048 69 3635 4051 4053
subst 4036 4037 3651 4046 4054
* 2796 1
+ 456 558
= 4056 4057
* 2809 1
+ 558 59
= 4059 4060
all 4061
spec 80 17 1760
spec 4062 127 4063
spec 4058 5 4064
subst 4033 4034 3651 4055 4065
refl 4030
law 4067
subst 4032 4025 3651 4066 4068
+ 1 4027
= 4028 4070
refl 4026
law 4072
subst 4071 1446 5 3192 4073
subst 4029 4030 3652 4069 4074
* 4022 1
+ 55 4056
= 4076 4077
spec 3130 532 3131
spec 4078 5 4079
subst 4024 4026 3652 4075 4080
= 3610 265
= 3437 1
+ 532 51
+ 2796 51
= 4085 1
+ 51 127
+ 17 4087
+ 127 275
+ 51 128
= 4089 4090
spec 2770 51 2771
spec 4091 127 4092
+ 127 51
+ 17 4094
+ 142 51
+ 127 4096
= 4097 128
spec 2778 51 2779
refl 4095
law 4100
subst 4098 4094 4087 4099 4101
spec 2808 51 2814
subst 4086 4095 4088 4102 4103
subst 4086 4088 4020 4093 4104
+ 1 51
= 3437 4106
refl 3465
law 4108
subst 4107 588 532 2825 4109
subst 4083 4084 4020 4105 4110
refl 3466
law 4112
subst 4082 3465 4020 4111 4113
subst 4019 4021 3652 4081 4114
refl 3629
law 4116
subst 4018 3466 3652 4115 4117
subst 3650 4011 3653 4016 4118
subst 3650 3653 3647 4010 4119
subst 3649 3629 3647 4120 4117
* 3523 3652
* 3523 3655
= 4123 1
+ 3635 3638
+ 3635 4125
+ 3635 4126
+ 5 4127
+ 5 4128
+ 5 4129
+ 3652 4130
+ 1334 3665
+ 1334 4132
+ 1334 4133
+ 17 4134
+ 17 4135
+ 17 4136
+ 3655 4137
= 4138 1
+ 3651 4130
+ 5 4140
+ 3654 4137
+ 17 4142
= 4143 25
= 4142 1
+ 5 3642
+ 5 4146
+ 5 4147
+ 3635 4148
+ 17 3669
+ 17 4150
+ 17 4151
+ 1334 4152
= 4153 1
+ 3635 4147
+ 5 4155
+ 1334 4151
+ 17 4157
= 4158 25
= 4157 1
+ 3635 4146
+ 5 4161
+ 1334 4150
+ 17 4163
= 4164 25
+ 1334 25
+ 17 3735
= 4166 4167
+ 3746 1
+ 5 4169
= 3749 4170
all 4171
spec 34 3635 1760
spec 4172 5 4173
spec 4168 3642 4174
refl 4162
law 4176
subst 4165 4161 3644 4175 4177
spec 4168 4146 4174
subst 4160 4162 3645 4178 4179
refl 4156
law 4181
subst 4159 4155 3645 4180 4182
spec 4168 4147 4174
subst 4154 4156 3646 4183 4184
+ 3636 4130
+ 3635 4186
+ 1329 4137
+ 1334 4188
= 4189 3735
= 4188 1
+ 3636 4129
+ 5 4192
+ 1329 4136
+ 17 4194
= 4195 25
= 4194 1
+ 3636 4128
+ 5 4198
+ 1329 4135
+ 17 4200
= 4201 25
= 4200 1
+ 3636 4127
+ 5 4204
+ 1329 4134
+ 17 4206
= 4207 25
= 4206 1
+ 3636 4126
+ 3635 4210
+ 1329 4133
+ 1334 4212
= 4213 3735
= 4212 1
+ 3636 4125
+ 3635 4216
+ 1329 4132
+ 1334 4218
= 4219 3735
+ 1329 3735
+ 1334 3793
= 4221 4222
+ 3825 8
+ 3825 1
+ 5 4225
= 4224 4226
all 4227
spec 34 3636 1760
spec 4228 3635 4229
spec 4223 3638 4230
refl 4217
law 4232
subst 4220 4216 3640 4231 4233
spec 4223 4125 4230
subst 4215 4217 3641 4234 4235
refl 4211
law 4237
subst 4214 4210 3641 4236 4238
spec 4223 4126 4230
subst 4209 4211 3642 4239 4240
refl 4205
law 4242
subst 4208 4204 3642 4241 4243
+ 1329 25
+ 17 3793
= 4245 4246
spec 4228 5 4229
spec 4247 4127 4248
subst 4203 4205 4146 4244 4249
refl 4199
law 4251
subst 4202 4198 4146 4250 4252
spec 4247 4128 4248
subst 4197 4199 4147 4253 4254
refl 4193
law 4256
subst 4196 4192 4147 4255 4257
spec 4247 4129 4248
subst 4191 4193 4148 4258 4259
refl 4187
law 4261
subst 4190 4186 4148 4260 4262
+ 3654 1
= 4264 4222
spec 3751 3636 3752
spec 4265 4130 4266
subst 4145 4187 4149 4263 4267
subst 4145 4149 3646 4185 4268
refl 4141
law 4270
subst 4144 4140 3646 4269 4271
+ 3655 1
+ 17 4264
= 4273 4274
spec 3689 3651 3690
spec 4275 4130 4276
subst 4139 4141 3647 4272 4277
* 51 3652
* 3522 3652
+ 4279 4280
* 51 3655
* 3522 3655
+ 4282 4283
= 4284 1
+ 3652 4280
+ 3655 4283
= 4287 4273
= 4283 1
+ 3635 3637
+ 3635 4290
+ 5 4291
+ 5 4292
+ 3652 4293
+ 1334 3664
+ 1334 4295
+ 17 4296
+ 17 4297
+ 3655 4298
= 4299 1
+ 3651 4293
+ 5 4301
+ 3654 4298
+ 17 4303
= 4304 25
= 4303 1
+ 5 4126
+ 5 4307
+ 3635 4308
+ 17 4133
+ 17 4310
+ 1334 4311
= 4312 1
+ 3635 4307
+ 5 4314
+ 1334 4310
+ 17 4316
= 4317 25
spec 4168 4126 4174
refl 4315
law 4320
subst 4318 4314 4128 4319 4321
spec 4168 4307 4174
subst 4313 4315 4129 4322 4323
+ 3636 4293
+ 3635 4325
+ 1329 4298
+ 1334 4327
= 4328 3735
= 4327 1
+ 3636 4292
+ 5 4331
+ 1329 4297
+ 17 4333
= 4334 25
= 4333 1
+ 3636 4291
+ 5 4337
+ 1329 4296
+ 17 4339
= 4340 25
= 4339 1
+ 3636 4290
+ 3635 4343
+ 1329 4295
+ 1334 4345
= 4346 3735
spec 4223 3637 4230
refl 4344
law 4349
subst 4347 4343 4125 4348 4350
spec 4223 4290 4230
subst 4342 4344 4126 4351 4352
refl 4338
law 4354
subst 4341 4337 4126 4353 4355
spec 4247 4291 4248
subst 4336 4338 4307 4356 4357
refl 4332
law 4359
subst 4335 4331 4307 4358 4360
spec 4247 4292 4248
subst 4330 4332 4308 4361 4362
refl 4326
law 4364
subst 4329 4325 4308 4363 4365
spec 4265 4293 4266
subst 4306 4326 4309 4366 4367
subst 4306 4309 4129 4324 4368
refl 4302
law 4370
subst 4305 4301 4129 4369 4371
spec 4275 4293 4276
subst 4300 4302 4130 4372 4373
* 2464 3652
+ 4279 4375
* 2464 3655
+ 4282 4377
= 4378 1
+ 3652 4375
+ 3655 4377
= 4381 4273
= 4377 1
+ 3652 3652
+ 3655 3655
= 4385 1
+ 3651 3652
+ 5 4387
+ 3654 3655
+ 17 4389
= 4390 25
= 4389 1
+ 5 4290
+ 3635 4393
spec 4168 4290 4174
+ 3636 3652
+ 3635 4396
+ 1329 3655
+ 1334 4398
= 4399 3735
= 4398 1
+ 3636 3651
+ 5 4402
+ 1329 3654
+ 17 4404
= 4405 25
spec 4223 3636 4230
refl 4403
law 4408
subst 4406 4402 4290 4407 4409
spec 4247 3651 4248
subst 4401 4403 4393 4410 4411
refl 4397
law 4413
subst 4400 4396 4393 4412 4414
spec 4265 3652 4266
subst 4392 4397 4394 4415 4416
subst 4392 4394 4292 4395 4417
refl 4388
law 4419
subst 4391 4387 4292 4418 4420
spec 4275 3652 4276
subst 4386 4388 4293 4421 4422
+ 4279 4279
+ 4282 4282
= 4425 1
+ 3652 4279
+ 3655 4282
= 4428 4273
= 4282 1
* 51 3651
+ 1446 4431
* 51 3654
+ 3187 4433
= 4434 1
+ 5 4431
+ 17 4433
= 4437 25
= 4433 1
* 51 3635
* 51 3636
+ 4440 4441
* 51 1334
* 51 1329
+ 4443 4444
= 4445 1
+ 3635 4441
+ 1334 4444
= 4448 3735
spec 56 3636 1760
refl 4447
law 4451
subst 4449 4441 3636 4450 4452
+ 1 4444
= 4445 4454
spec 56 3635 1760
refl 4442
law 4457
subst 4455 4440 3635 4456 4458
subst 4446 4447 3651 4453 4459
* 51 3735
+ 4443 55
= 4461 4462
* 51 8
+ 1446 55
= 4464 4465
all 4466
spec 74 51 1760
spec 4467 3635 4468
spec 4463 3636 4469
subst 4439 4442 3651 4460 4470
refl 4436
law 4472
subst 4438 4431 3651 4471 4473
+ 1 4433
= 4434 4475
refl 4432
law 4477
subst 4476 1446 5 3192 4478
subst 4435 4436 3652 4474 4479
* 51 25
+ 3187 55
= 4481 4482
spec 4467 5 4468
spec 4483 3651 4484
subst 4430 4432 3652 4480 4485
refl 4427
law 4487
subst 4429 4279 3652 4486 4488
+ 1 4282
= 4425 4490
refl 4424
law 4492
subst 4491 4279 3652 4486 4493
subst 4426 4427 4384 4489 4494
spec 3125 3652 3132
subst 4383 4424 4384 4495 4496
subst 4383 4384 4293 4423 4497
refl 4380
law 4499
subst 4382 4375 4293 4498 4500
+ 1 4377
= 4378 4502
refl 4376
law 4504
subst 4503 4279 3652 4486 4505
subst 4379 4380 4294 4501 4506
* 3522 1
+ 55 3106
= 4508 4509
spec 3130 2464 3131
spec 4510 3652 4511
subst 4289 4376 4294 4507 4512
subst 4289 4294 4130 4374 4513
refl 4286
law 4515
subst 4288 4280 4130 4514 4516
+ 1 4283
= 4284 4518
refl 4281
law 4520
subst 4519 4279 3652 4486 4521
subst 4285 4286 4131 4517 4522
* 3523 1
+ 55 4508
= 4524 4525
spec 3130 3522 3131
spec 4526 3652 4527
subst 4124 4281 4131 4523 4528
subst 4124 4131 3647 4278 4529
* 3523 3466
* 3523 3610
= 4532 4524
refl 4531
law 4534
subst 4533 3466 3652 4115 4535
* 1 3610
= 3633 4537
refl 3632
law 4539
subst 4538 367 3523 3591 4540
subst 3634 4531 4122 4536 4541
subst 3634 4122 3647 4530 4542
subst 3634 3647 3629 4121 4543
+ 2234 3628
+ 2234 3632
= 4545 4546
+ 1 3630
+ 1 3633
= 4548 4549
= 3630 3633
imp 4550 4551
* 367 2234
+ 1 4553
= 4554 13
= 4553 5
imp 4555 4556
all 4557
spec 46 3628 1760
spec 4558 3632 4559
spec 4552 2234 4560
+ 2281 3630
= 4562 1
+ 2234 2281
+ 2281 2307
= 4565 1
+ 2307 2281
= 4567 1
= 2234 1
* 3029 3029
+ 3045 51
* 4571 4571
= 4572 1
* 338 150
+ 4574 51
* 4575 4575
* 338 148
+ 4577 51
* 4578 4578
= 4579 1
+ 127 150
+ 4581 51
* 4582 5
* 367 4583
+ 4572 4584
+ 142 148
+ 4586 51
* 4587 17
* 367 4588
+ 252 4589
+ 2281 3633
= 4590 4591
+ 3059 51
= 1 4593
refl 4571
law 4595
subst 4594 4571 688 1760 4596
+ 143 51
* 4598 17
* 367 4599
+ 2281 4600
= 4601 4591
= 1 148
refl 150
law 4604
subst 4603 150 17 1760 4605
refl 4546
law 4607
subst 4602 17 150 4606 4608
subst 4592 688 4571 4597 4609
+ 260 260
+ 260 4611
+ 260 4612
+ 127 4613
+ 127 4614
+ 127 4615
+ 127 4616
+ 3636 4617
+ 3636 4618
+ 3636 4619
+ 3636 4620
+ 3636 4621
+ 3636 4622
+ 3636 4623
+ 3636 4624
+ 250 4625
+ 250 4626
+ 250 4627
+ 250 4628
+ 5 4629
+ 5 4630
+ 5 4631
+ 5 4632
+ 51 4633
* 4593 4593
+ 4635 4589
= 1 4636
= 4636 1
+ 51 4617
+ 3636 3639
+ 3636 4640
+ 3636 4641
+ 3636 4642
+ 250 4643
+ 250 4644
+ 250 4645
+ 250 4646
+ 5 4647
+ 5 4648
+ 5 4649
+ 5 4650
+ 4639 4651
+ 726 726
+ 726 4653
+ 726 4654
+ 142 4655
+ 142 4656
+ 142 4657
+ 142 4658
+ 51 4659
+ 1329 3666
+ 1329 4661
+ 1329 4662
+ 1329 4663
+ 249 4664
+ 249 4665
+ 249 4666
+ 249 4667
+ 17 4668
+ 17 4669
+ 17 4670
+ 17 4671
+ 4660 4672
= 4673 1
+ 4617 4651
+ 51 4675
+ 4659 4672
+ 51 4677
= 4678 275
= 4677 1
+ 3636 4616
+ 3636 4681
+ 3636 4682
+ 3636 4683
+ 3636 4684
+ 3636 4685
+ 3636 4686
+ 3636 4687
+ 250 4688
+ 250 4689
+ 250 4690
+ 250 4691
+ 5 4692
+ 5 4693
+ 5 4694
+ 5 4695
+ 127 4696
+ 1329 4658
+ 1329 4698
+ 1329 4699
+ 1329 4700
+ 1329 4701
+ 1329 4702
+ 1329 4703
+ 1329 4704
+ 249 4705
+ 249 4706
+ 249 4707
+ 249 4708
+ 17 4709
+ 17 4710
+ 17 4711
+ 17 4712
+ 142 4713
= 4714 1
+ 127 4695
+ 5 4716
+ 142 4712
+ 17 4718
= 4719 25
= 4718 1
+ 127 4694
+ 5 4722
+ 142 4711
+ 17 4724
= 4725 25
= 4724 1
+ 127 4693
+ 5 4728
+ 142 4710
+ 17 4730
= 4731 25
= 4730 1
+ 127 4692
+ 5 4734
+ 142 4709
+ 17 4736
= 4737 25
= 4736 1
+ 127 4691
+ 250 4740
+ 142 4708
+ 249 4742
= 4743 971
= 4742 1
+ 127 4690
+ 250 4746
+ 142 4707
+ 249 4748
= 4749 971
= 4748 1
+ 127 4689
+ 250 4752
+ 142 4706
+ 249 4754
= 4755 971
= 4754 1
+ 127 4688
+ 250 4758
+ 142 4705
+ 249 4760
= 4761 971
= 4760 1
+ 127 4687
+ 3636 4764
+ 142 4704
+ 1329 4766
= 4767 3793
= 4766 1
+ 127 4686
+ 3636 4770
+ 142 4703
+ 1329 4772
= 4773 3793
= 4772 1
+ 127 4685
+ 3636 4776
+ 142 4702
+ 1329 4778
= 4779 3793
= 4778 1
+ 127 4684
+ 3636 4782
+ 142 4701
+ 1329 4784
= 4785 3793
= 4784 1
+ 127 4683
+ 3636 4788
+ 142 4700
+ 1329 4790
= 4791 3793
= 4790 1
+ 127 4682
+ 3636 4794
+ 142 4699
+ 1329 4796
= 4797 3793
= 4796 1
+ 127 4681
+ 3636 4800
+ 142 4698
+ 1329 4802
= 4803 3793
+ 142 3793
+ 1329 143
= 4805 4806
+ 529 8
+ 5 2854
= 4808 4809
all 4810
spec 34 127 1760
spec 4811 3636 4812
spec 4807 4616 4813
refl 4801
law 4815
subst 4804 4800 4618 4814 4816
spec 4807 4681 4813
subst 4799 4801 4619 4817 4818
refl 4795
law 4820
subst 4798 4794 4619 4819 4821
spec 4807 4682 4813
subst 4793 4795 4620 4822 4823
refl 4789
law 4825
subst 4792 4788 4620 4824 4826
spec 4807 4683 4813
subst 4787 4789 4621 4827 4828
refl 4783
law 4830
subst 4786 4782 4621 4829 4831
spec 4807 4684 4813
subst 4781 4783 4622 4832 4833
refl 4777
law 4835
subst 4780 4776 4622 4834 4836
spec 4807 4685 4813
subst 4775 4777 4623 4837 4838
refl 4771
law 4840
subst 4774 4770 4623 4839 4841
spec 4807 4686 4813
subst 4769 4771 4624 4842 4843
refl 4765
law 4845
subst 4768 4764 4624 4844 4846
spec 4807 4687 4813
subst 4763 4765 4625 4847 4848
refl 4759
law 4850
subst 4762 4758 4625 4849 4851
+ 142 971
+ 249 143
= 4853 4854
spec 4811 250 4812
spec 4855 4688 4856
subst 4757 4759 4626 4852 4857
refl 4753
law 4859
subst 4756 4752 4626 4858 4860
spec 4855 4689 4856
subst 4751 4753 4627 4861 4862
refl 4747
law 4864
subst 4750 4746 4627 4863 4865
spec 4855 4690 4856
subst 4745 4747 4628 4866 4867
refl 4741
law 4869
subst 4744 4740 4628 4868 4870
spec 4855 4691 4856
subst 4739 4741 4629 4871 4872
refl 4735
law 4874
subst 4738 4734 4629 4873 4875
+ 142 25
+ 17 143
= 4877 4878
spec 4811 5 4812
spec 4879 4692 4880
subst 4733 4735 4630 4876 4881
refl 4729
law 4883
subst 4732 4728 4630 4882 4884
spec 4879 4693 4880
subst 4727 4729 4631 4885 4886
refl 4723
law 4888
subst 4726 4722 4631 4887 4889
spec 4879 4694 4880
subst 4721 4723 4632 4890 4891
refl 4717
law 4893
subst 4720 4716 4632 4892 4894
spec 4879 4695 4880
subst 4715 4717 4633 4895 4896
+ 4616 4651
+ 127 4898
+ 4658 4672
+ 142 4900
= 4901 143
= 4900 1
+ 3636 4615
+ 3636 4904
+ 3636 4905
+ 3636 4906
+ 3636 4907
+ 3636 4908
+ 3636 4909
+ 3636 4910
+ 250 4911
+ 250 4912
+ 250 4913
+ 250 4914
+ 5 4915
+ 5 4916
+ 5 4917
+ 5 4918
+ 127 4919
+ 1329 4657
+ 1329 4921
+ 1329 4922
+ 1329 4923
+ 1329 4924
+ 1329 4925
+ 1329 4926
+ 1329 4927
+ 249 4928
+ 249 4929
+ 249 4930
+ 249 4931
+ 17 4932
+ 17 4933
+ 17 4934
+ 17 4935
+ 142 4936
= 4937 1
+ 127 4918
+ 5 4939
+ 142 4935
+ 17 4941
= 4942 25
= 4941 1
+ 127 4917
+ 5 4945
+ 142 4934
+ 17 4947
= 4948 25
= 4947 1
+ 127 4916
+ 5 4951
+ 142 4933
+ 17 4953
= 4954 25
= 4953 1
+ 127 4915
+ 5 4957
+ 142 4932
+ 17 4959
= 4960 25
= 4959 1
+ 127 4914
+ 250 4963
+ 142 4931
+ 249 4965
= 4966 971
= 4965 1
+ 127 4913
+ 250 4969
+ 142 4930
+ 249 4971
= 4972 971
= 4971 1
+ 127 4912
+ 250 4975
+ 142 4929
+ 249 4977
= 4978 971
= 4977 1
+ 127 4911
+ 250 4981
+ 142 4928
+ 249 4983
= 4984 971
= 4983 1
+ 127 4910
+ 3636 4987
+ 142 4927
+ 1329 4989
= 4990 3793
= 4989 1
+ 127 4909
+ 3636 4993
+ 142 4926
+ 1329 4995
= 4996 3793
= 4995 1
+ 127 4908
+ 3636 4999
+ 142 4925
+ 1329 5001
= 5002 3793
= 5001 1
+ 127 4907
+ 3636 5005
+ 142 4924
+ 1329 5007
= 5008 3793
= 5007 1
+ 127 4906
+ 3636 5011
+ 142 4923
+ 1329 5013
= 5014 3793
= 5013 1
+ 127 4905
+ 3636 5017
+ 142 4922
+ 1329 5019
= 5020 3793
= 5019 1
+ 127 4904
+ 3636 5023
+ 142 4921
+ 1329 5025
= 5026 3793
spec 4807 4615 4813
refl 5024
law 5029
subst 5027 5023 4681 5028 5030
spec 4807 4904 4813
subst 5022 5024 4682 5031 5032
refl 5018
law 5034
subst 5021 5017 4682 5033 5035
spec 4807 4905 4813
subst 5016 5018 4683 5036 5037
refl 5012
law 5039
subst 5015 5011 4683 5038 5040
spec 4807 4906 4813
subst 5010 5012 4684 5041 5042
refl 5006
law 5044
subst 5009 5005 4684 5043 5045
spec 4807 4907 4813
subst 5004 5006 4685 5046 5047
refl 5000
law 5049
subst 5003 4999 4685 5048 5050
spec 4807 4908 4813
subst 4998 5000 4686 5051 5052
refl 4994
law 5054
subst 4997 4993 4686 5053 5055
spec 4807 4909 4813
subst 4992 4994 4687 5056 5057
refl 4988
law 5059
subst 4991 4987 4687 5058 5060
spec 4807 4910 4813
subst 4986 4988 4688 5061 5062
refl 4982
law 5064
subst 4985 4981 4688 5063 5065
spec 4855 4911 4856
subst 4980 4982 4689 5066 5067
refl 4976
law 5069
subst 4979 4975 4689 5068 5070
spec 4855 4912 4856
subst 4974 4976 4690 5071 5072
refl 4970
law 5074
subst 4973 4969 4690 5073 5075
spec 4855 4913 4856
subst 4968 4970 4691 5076 5077
refl 4964
law 5079
subst 4967 4963 4691 5078 5080
spec 4855 4914 4856
subst 4962 4964 4692 5081 5082
refl 4958
law 5084
subst 4961 4957 4692 5083 5085
spec 4879 4915 4880
subst 4956 4958 4693 5086 5087
refl 4952
law 5089
subst 4955 4951 4693 5088 5090
spec 4879 4916 4880
subst 4950 4952 4694 5091 5092
refl 4946
law 5094
subst 4949 4945 4694 5093 5095
spec 4879 4917 4880
subst 4944 4946 4695 5096 5097
refl 4940
law 5099
subst 4943 4939 4695 5098 5100
spec 4879 4918 4880
subst 4938 4940 4696 5101 5102
+ 4615 4651
+ 127 5104
+ 4657 4672
+ 142 5106
= 5107 143
= 5106 1
+ 3636 4614
+ 3636 5110
+ 3636 5111
+ 3636 5112
+ 3636 5113
+ 3636 5114
+ 3636 5115
+ 3636 5116
+ 250 5117
+ 250 5118
+ 250 5119
+ 250 5120
+ 5 5121
+ 5 5122
+ 5 5123
+ 5 5124
+ 127 5125
+ 1329 4656
+ 1329 5127
+ 1329 5128
+ 1329 5129
+ 1329 5130
+ 1329 5131
+ 1329 5132
+ 1329 5133
+ 249 5134
+ 249 5135
+ 249 5136
+ 249 5137
+ 17 5138
+ 17 5139
+ 17 5140
+ 17 5141
+ 142 5142
= 5143 1
+ 127 5124
+ 5 5145
+ 142 5141
+ 17 5147
= 5148 25
= 5147 1
+ 127 5123
+ 5 5151
+ 142 5140
+ 17 5153
= 5154 25
= 5153 1
+ 127 5122
+ 5 5157
+ 142 5139
+ 17 5159
= 5160 25
= 5159 1
+ 127 5121
+ 5 5163
+ 142 5138
+ 17 5165
= 5166 25
= 5165 1
+ 127 5120
+ 250 5169
+ 142 5137
+ 249 5171
= 5172 971
= 5171 1
+ 127 5119
+ 250 5175
+ 142 5136
+ 249 5177
= 5178 971
= 5177 1
+ 127 5118
+ 250 5181
+ 142 5135
+ 249 5183
= 5184 971
= 5183 1
+ 127 5117
+ 250 5187
+ 142 5134
+ 249 5189
= 5190 971
= 5189 1
+ 127 5116
+ 3636 5193
+ 142 5133
+ 1329 5195
= 5196 3793
= 5195 1
+ 127 5115
+ 3636 5199
+ 142 5132
+ 1329 5201
= 5202 3793
= 5201 1
+ 127 5114
+ 3636 5205
+ 142 5131
+ 1329 5207
= 5208 3793
= 5207 1
+ 127 5113
+ 3636 5211
+ 142 5130
+ 1329 5213
= 5214 3793
= 5213 1
+ 127 5112
+ 3636 5217
+ 142 5129
+ 1329 5219
= 5220 3793
= 5219 1
+ 127 5111
+ 3636 5223
+ 142 5128
+ 1329 5225
= 5226 3793
= 5225 1
+ 127 5110
+ 3636 5229
+ 142 5127
+ 1329 5231
= 5232 3793
spec 4807 4614 4813
refl 5230
law 5235
subst 5233 5229 4904 5234 5236
spec 4807 5110 4813
subst 5228 5230 4905 5237 5238
refl 5224
law 5240
subst 5227 5223 4905 5239 5241
spec 4807 5111 4813
subst 5222 5224 4906 5242 5243
refl 5218
law 5245
subst 5221 5217 4906 5244 5246
spec 4807 5112 4813
subst 5216 5218 4907 5247 5248
refl 5212
law 5250
subst 5215 5211 4907 5249 5251
spec 4807 5113 4813
subst 5210 5212 4908 5252 5253
refl 5206
law 5255
subst 5209 5205 4908 5254 5256
spec 4807 5114 4813
subst 5204 5206 4909 5257 5258
refl 5200
law 5260
subst 5203 5199 4909 5259 5261
spec 4807 5115 4813
subst 5198 5200 4910 5262 5263
refl 5194
law 5265
subst 5197 5193 4910 5264 5266
spec 4807 5116 4813
subst 5192 5194 4911 5267 5268
refl 5188
law 5270
subst 5191 5187 4911 5269 5271
spec 4855 5117 4856
subst 5186 5188 4912 5272 5273
refl 5182
law 5275
subst 5185 5181 4912 5274 5276
spec 4855 5118 4856
subst 5180 5182 4913 5277 5278
refl 5176
law 5280
subst 5179 5175 4913 5279 5281
spec 4855 5119 4856
subst 5174 5176 4914 5282 5283
refl 5170
law 5285
subst 5173 5169 4914 5284 5286
spec 4855 5120 4856
subst 5168 5170 4915 5287 5288
refl 5164
law 5290
subst 5167 5163 4915 5289 5291
spec 4879 5121 4880
subst 5162 5164 4916 5292 5293
refl 5158
law 5295
subst 5161 5157 4916 5294 5296
spec 4879 5122 4880
subst 5156 5158 4917 5297 5298
refl 5152
law 5300
subst 5155 5151 4917 5299 5301
spec 4879 5123 4880
subst 5150 5152 4918 5302 5303
refl 5146
law 5305
subst 5149 5145 4918 5304 5306
spec 4879 5124 4880
subst 5144 5146 4919 5307 5308
+ 4614 4651
+ 127 5310
+ 4656 4672
+ 142 5312
= 5313 143
= 5312 1
+ 3636 4613
+ 3636 5316
+ 3636 5317
+ 3636 5318
+ 3636 5319
+ 3636 5320
+ 3636 5321
+ 3636 5322
+ 250 5323
+ 250 5324
+ 250 5325
+ 250 5326
+ 5 5327
+ 5 5328
+ 5 5329
+ 5 5330
+ 127 5331
+ 1329 4655
+ 1329 5333
+ 1329 5334
+ 1329 5335
+ 1329 5336
+ 1329 5337
+ 1329 5338
+ 1329 5339
+ 249 5340
+ 249 5341
+ 249 5342
+ 249 5343
+ 17 5344
+ 17 5345
+ 17 5346
+ 17 5347
+ 142 5348
= 5349 1
+ 127 5330
+ 5 5351
+ 142 5347
+ 17 5353
= 5354 25
= 5353 1
+ 127 5329
+ 5 5357
+ 142 5346
+ 17 5359
= 5360 25
= 5359 1
+ 127 5328
+ 5 5363
+ 142 5345
+ 17 5365
= 5366 25
= 5365 1
+ 127 5327
+ 5 5369
+ 142 5344
+ 17 5371
= 5372 25
= 5371 1
+ 127 5326
+ 250 5375
+ 142 5343
+ 249 5377
= 5378 971
= 5377 1
+ 127 5325
+ 250 5381
+ 142 5342
+ 249 5383
= 5384 971
= 5383 1
+ 127 5324
+ 250 5387
+ 142 5341
+ 249 5389
= 5390 971
= 5389 1
+ 127 5323
+ 250 5393
+ 142 5340
+ 249 5395
= 5396 971
= 5395 1
+ 127 5322
+ 3636 5399
+ 142 5339
+ 1329 5401
= 5402 3793
= 5401 1
+ 127 5321
+ 3636 5405
+ 142 5338
+ 1329 5407
= 5408 3793
= 5407 1
+ 127 5320
+ 3636 5411
+ 142 5337
+ 1329 5413
= 5414 3793
= 5413 1
+ 127 5319
+ 3636 5417
+ 142 5336
+ 1329 5419
= 5420 3793
= 5419 1
+ 127 5318
+ 3636 5423
+ 142 5335
+ 1329 5425
= 5426 3793
= 5425 1
+ 127 5317
+ 3636 5429
+ 142 5334
+ 1329 5431
= 5432 3793
= 5431 1
+ 127 5316
+ 3636 5435
+ 142 5333
+ 1329 5437
= 5438 3793
spec 4807 4613 4813
refl 5436
law 5441
subst 5439 5435 5110 5440 5442
spec 4807 5316 4813
subst 5434 5436 5111 5443 5444
refl 5430
law 5446
subst 5433 5429 5111 5445 5447
spec 4807 5317 4813
subst 5428 5430 5112 5448 5449
refl 5424
law 5451
subst 5427 5423 5112 5450 5452
spec 4807 5318 4813
subst 5422 5424 5113 5453 5454
refl 5418
law 5456
subst 5421 5417 5113 5455 5457
spec 4807 5319 4813
subst 5416 5418 5114 5458 5459
refl 5412
law 5461
subst 5415 5411 5114 5460 5462
spec 4807 5320 4813
subst 5410 5412 5115 5463 5464
refl 5406
law 5466
subst 5409 5405 5115 5465 5467
spec 4807 5321 4813
subst 5404 5406 5116 5468 5469
refl 5400
law 5471
subst 5403 5399 5116 5470 5472
spec 4807 5322 4813
subst 5398 5400 5117 5473 5474
refl 5394
law 5476
subst 5397 5393 5117 5475 5477
spec 4855 5323 4856
subst 5392 5394 5118 5478 5479
refl 5388
law 5481
subst 5391 5387 5118 5480 5482
spec 4855 5324 4856
subst 5386 5388 5119 5483 5484
refl 5382
law 5486
subst 5385 5381 5119 5485 5487
spec 4855 5325 4856
subst 5380 5382 5120 5488 5489
refl 5376
law 5491
subst 5379 5375 5120 5490 5492
spec 4855 5326 4856
subst 5374 5376 5121 5493 5494
refl 5370
law 5496
subst 5373 5369 5121 5495 5497
spec 4879 5327 4880
subst 5368 5370 5122 5498 5499
refl 5364
law 5501
subst 5367 5363 5122 5500 5502
spec 4879 5328 4880
subst 5362 5364 5123 5503 5504
refl 5358
law 5506
subst 5361 5357 5123 5505 5507
spec 4879 5329 4880
subst 5356 5358 5124 5508 5509
refl 5352
law 5511
subst 5355 5351 5124 5510 5512
spec 4879 5330 4880
subst 5350 5352 5125 5513 5514
+ 4613 4651
+ 127 5516
+ 4655 4672
+ 142 5518
= 5519 143
= 5518 1
+ 3636 4612
+ 3636 5522
+ 3636 5523
+ 3636 5524
+ 3636 5525
+ 3636 5526
+ 3636 5527
+ 3636 5528
+ 250 5529
+ 250 5530
+ 250 5531
+ 250 5532
+ 5 5533
+ 5 5534
+ 5 5535
+ 5 5536
+ 260 5537
+ 1329 4654
+ 1329 5539
+ 1329 5540
+ 1329 5541
+ 1329 5542
+ 1329 5543
+ 1329 5544
+ 1329 5545
+ 249 5546
+ 249 5547
+ 249 5548
+ 249 5549
+ 17 5550
+ 17 5551
+ 17 5552
+ 17 5553
+ 726 5554
= 5555 1
+ 260 5536
+ 5 5557
+ 726 5553
+ 17 5559
= 5560 25
= 5559 1
+ 260 5535
+ 5 5563
+ 726 5552
+ 17 5565
= 5566 25
= 5565 1
+ 260 5534
+ 5 5569
+ 726 5551
+ 17 5571
= 5572 25
= 5571 1
+ 260 5533
+ 5 5575
+ 726 5550
+ 17 5577
= 5578 25
= 5577 1
+ 260 5532
+ 250 5581
+ 726 5549
+ 249 5583
= 5584 971
= 5583 1
+ 260 5531
+ 250 5587
+ 726 5548
+ 249 5589
= 5590 971
= 5589 1
+ 260 5530
+ 250 5593
+ 726 5547
+ 249 5595
= 5596 971
= 5595 1
+ 260 5529
+ 250 5599
+ 726 5546
+ 249 5601
= 5602 971
= 5601 1
+ 260 5528
+ 3636 5605
+ 726 5545
+ 1329 5607
= 5608 3793
= 5607 1
+ 260 5527
+ 3636 5611
+ 726 5544
+ 1329 5613
= 5614 3793
= 5613 1
+ 260 5526
+ 3636 5617
+ 726 5543
+ 1329 5619
= 5620 3793
= 5619 1
+ 260 5525
+ 3636 5623
+ 726 5542
+ 1329 5625
= 5626 3793
= 5625 1
+ 260 5524
+ 3636 5629
+ 726 5541
+ 1329 5631
= 5632 3793
= 5631 1
+ 260 5523
+ 3636 5635
+ 726 5540
+ 1329 5637
= 5638 3793
= 5637 1
+ 260 5522
+ 3636 5641
+ 726 5539
+ 1329 5643
= 5644 3793
+ 726 3793
+ 1329 3286
= 5646 5647
+ 2168 8
+ 5 3301
= 5649 5650
all 5651
spec 34 260 1760
spec 5652 3636 5653
spec 5648 4612 5654
refl 5642
law 5656
subst 5645 5641 5316 5655 5657
spec 5648 5522 5654
subst 5640 5642 5317 5658 5659
refl 5636
law 5661
subst 5639 5635 5317 5660 5662
spec 5648 5523 5654
subst 5634 5636 5318 5663 5664
refl 5630
law 5666
subst 5633 5629 5318 5665 5667
spec 5648 5524 5654
subst 5628 5630 5319 5668 5669
refl 5624
law 5671
subst 5627 5623 5319 5670 5672
spec 5648 5525 5654
subst 5622 5624 5320 5673 5674
refl 5618
law 5676
subst 5621 5617 5320 5675 5677
spec 5648 5526 5654
subst 5616 5618 5321 5678 5679
refl 5612
law 5681
subst 5615 5611 5321 5680 5682
spec 5648 5527 5654
subst 5610 5612 5322 5683 5684
refl 5606
law 5686
subst 5609 5605 5322 5685 5687
spec 5648 5528 5654
subst 5604 5606 5323 5688 5689
refl 5600
law 5691
subst 5603 5599 5323 5690 5692
+ 726 971
+ 249 3286
= 5694 5695
spec 5652 250 5653
spec 5696 5529 5697
subst 5598 5600 5324 5693 5698
refl 5594
law 5700
subst 5597 5593 5324 5699 5701
spec 5696 5530 5697
subst 5592 5594 5325 5702 5703
refl 5588
law 5705
subst 5591 5587 5325 5704 5706
spec 5696 5531 5697
subst 5586 5588 5326 5707 5708
refl 5582
law 5710
subst 5585 5581 5326 5709 5711
spec 5696 5532 5697
subst 5580 5582 5327 5712 5713
refl 5576
law 5715
subst 5579 5575 5327 5714 5716
+ 726 25
+ 17 3286
= 5718 5719
spec 5652 5 5653
spec 5720 5533 5721
subst 5574 5576 5328 5717 5722
refl 5570
law 5724
subst 5573 5569 5328 5723 5725
spec 5720 5534 5721
subst 5568 5570 5329 5726 5727
refl 5564
law 5729
subst 5567 5563 5329 5728 5730
spec 5720 5535 5721
subst 5562 5564 5330 5731 5732
refl 5558
law 5734
subst 5561 5557 5330 5733 5735
spec 5720 5536 5721
subst 5556 5558 5331 5736 5737
+ 4612 4651
+ 260 5739
+ 4654 4672
+ 726 5741
= 5742 3286
= 5741 1
+ 3636 4611
+ 3636 5745
+ 3636 5746
+ 3636 5747
+ 3636 5748
+ 3636 5749
+ 3636 5750
+ 3636 5751
+ 250 5752
+ 250 5753
+ 250 5754
+ 250 5755
+ 5 5756
+ 5 5757
+ 5 5758
+ 5 5759
+ 260 5760
+ 1329 4653
+ 1329 5762
+ 1329 5763
+ 1329 5764
+ 1329 5765
+ 1329 5766
+ 1329 5767
+ 1329 5768
+ 249 5769
+ 249 5770
+ 249 5771
+ 249 5772
+ 17 5773
+ 17 5774
+ 17 5775
+ 17 5776
+ 726 5777
= 5778 1
+ 260 5759
+ 5 5780
+ 726 5776
+ 17 5782
= 5783 25
= 5782 1
+ 260 5758
+ 5 5786
+ 726 5775
+ 17 5788
= 5789 25
= 5788 1
+ 260 5757
+ 5 5792
+ 726 5774
+ 17 5794
= 5795 25
= 5794 1
+ 260 5756
+ 5 5798
+ 726 5773
+ 17 5800
= 5801 25
= 5800 1
+ 260 5755
+ 250 5804
+ 726 5772
+ 249 5806
= 5807 971
= 5806 1
+ 260 5754
+ 250 5810
+ 726 5771
+ 249 5812
= 5813 971
= 5812 1
+ 260 5753
+ 250 5816
+ 726 5770
+ 249 5818
= 5819 971
= 5818 1
+ 260 5752
+ 250 5822
+ 726 5769
+ 249 5824
= 5825 971
= 5824 1
+ 260 5751
+ 3636 5828
+ 726 5768
+ 1329 5830
= 5831 3793
= 5830 1
+ 260 5750
+ 3636 5834
+ 726 5767
+ 1329 5836
= 5837 3793
= 5836 1
+ 260 5749
+ 3636 5840
+ 726 5766
+ 1329 5842
= 5843 3793
= 5842 1
+ 260 5748
+ 3636 5846
+ 726 5765
+ 1329 5848
= 5849 3793
= 5848 1
+ 260 5747
+ 3636 5852
+ 726 5764
+ 1329 5854
= 5855 3793
= 5854 1
+ 260 5746
+ 3636 5858
+ 726 5763
+ 1329 5860
= 5861 3793
= 5860 1
+ 260 5745
+ 3636 5864
+ 726 5762
+ 1329 5866
= 5867 3793
spec 5648 4611 5654
refl 5865
law 5870
subst 5868 5864 5522 5869 5871
spec 5648 5745 5654
subst 5863 5865 5523 5872 5873
refl 5859
law 5875
subst 5862 5858 5523 5874 5876
spec 5648 5746 5654
subst 5857 5859 5524 5877 5878
refl 5853
law 5880
subst 5856 5852 5524 5879 5881
spec 5648 5747 5654
subst 5851 5853 5525 5882 5883
refl 5847
law 5885
subst 5850 5846 5525 5884 5886
spec 5648 5748 5654
subst 5845 5847 5526 5887 5888
refl 5841
law 5890
subst 5844 5840 5526 5889 5891
spec 5648 5749 5654
subst 5839 5841 5527 5892 5893
refl 5835
law 5895
subst 5838 5834 5527 5894 5896
spec 5648 5750 5654
subst 5833 5835 5528 5897 5898
refl 5829
law 5900
subst 5832 5828 5528 5899 5901
spec 5648 5751 5654
subst 5827 5829 5529 5902 5903
refl 5823
law 5905
subst 5826 5822 5529 5904 5906
spec 5696 5752 5697
subst 5821 5823 5530 5907 5908
refl 5817
law 5910
subst 5820 5816 5530 5909 5911
spec 5696 5753 5697
subst 5815 5817 5531 5912 5913
refl 5811
law 5915
subst 5814 5810 5531 5914 5916
spec 5696 5754 5697
subst 5809 5811 5532 5917 5918
refl 5805
law 5920
subst 5808 5804 5532 5919 5921
spec 5696 5755 5697
subst 5803 5805 5533 5922 5923
refl 5799
law 5925
subst 5802 5798 5533 5924 5926
spec 5720 5756 5721
subst 5797 5799 5534 5927 5928
refl 5793
law 5930
subst 5796 5792 5534 5929 5931
spec 5720 5757 5721
subst 5791 5793 5535 5932 5933
refl 5787
law 5935
subst 5790 5786 5535 5934 5936
spec 5720 5758 5721
subst 5785 5787 5536 5937 5938
refl 5781
law 5940
subst 5784 5780 5536 5939 5941
spec 5720 5759 5721
subst 5779 5781 5537 5942 5943
+ 4611 4651
+ 260 5945
+ 4653 4672
+ 726 5947
= 5948 3286
= 5947 1
+ 3636 260
+ 3636 5951
+ 3636 5952
+ 3636 5953
+ 3636 5954
+ 3636 5955
+ 3636 5956
+ 3636 5957
+ 250 5958
+ 250 5959
+ 250 5960
+ 250 5961
+ 5 5962
+ 5 5963
+ 5 5964
+ 5 5965
+ 260 5966
+ 1329 726
+ 1329 5968
+ 1329 5969
+ 1329 5970
+ 1329 5971
+ 1329 5972
+ 1329 5973
+ 1329 5974
+ 249 5975
+ 249 5976
+ 249 5977
+ 249 5978
+ 17 5979
+ 17 5980
+ 17 5981
+ 17 5982
+ 726 5983
= 5984 1
+ 260 5965
+ 5 5986
+ 726 5982
+ 17 5988
= 5989 25
= 5988 1
+ 260 5964
+ 5 5992
+ 726 5981
+ 17 5994
= 5995 25
= 5994 1
+ 260 5963
+ 5 5998
+ 726 5980
+ 17 6000
= 6001 25
= 6000 1
+ 260 5962
+ 5 6004
+ 726 5979
+ 17 6006
= 6007 25
= 6006 1
+ 260 5961
+ 250 6010
+ 726 5978
+ 249 6012
= 6013 971
= 6012 1
+ 260 5960
+ 250 6016
+ 726 5977
+ 249 6018
= 6019 971
= 6018 1
+ 260 5959
+ 250 6022
+ 726 5976
+ 249 6024
= 6025 971
= 6024 1
+ 260 5958
+ 250 6028
+ 726 5975
+ 249 6030
= 6031 971
= 6030 1
+ 260 5957
+ 3636 6034
+ 726 5974
+ 1329 6036
= 6037 3793
= 6036 1
+ 260 5956
+ 3636 6040
+ 726 5973
+ 1329 6042
= 6043 3793
= 6042 1
+ 260 5955
+ 3636 6046
+ 726 5972
+ 1329 6048
= 6049 3793
= 6048 1
+ 260 5954
+ 3636 6052
+ 726 5971
+ 1329 6054
= 6055 3793
= 6054 1
+ 260 5953
+ 3636 6058
+ 726 5970
+ 1329 6060
= 6061 3793
= 6060 1
+ 260 5952
+ 3636 6064
+ 726 5969
+ 1329 6066
= 6067 3793
= 6066 1
+ 260 5951
+ 3636 6070
+ 726 5968
+ 1329 6072
= 6073 3793
spec 5648 260 5654
refl 6071
law 6076
subst 6074 6070 5745 6075 6077
spec 5648 5951 5654
subst 6069 6071 5746 6078 6079
refl 6065
law 6081
subst 6068 6064 5746 6080 6082
spec 5648 5952 5654
subst 6063 6065 5747 6083 6084
refl 6059
law 6086
subst 6062 6058 5747 6085 6087
spec 5648 5953 5654
subst 6057 6059 5748 6088 6089
refl 6053
law 6091
subst 6056 6052 5748 6090 6092
spec 5648 5954 5654
subst 6051 6053 5749 6093 6094
refl 6047
law 6096
subst 6050 6046 5749 6095 6097
spec 5648 5955 5654
subst 6045 6047 5750 6098 6099
refl 6041
law 6101
subst 6044 6040 5750 6100 6102
spec 5648 5956 5654
subst 6039 6041 5751 6103 6104
refl 6035
law 6106
subst 6038 6034 5751 6105 6107
spec 5648 5957 5654
subst 6033 6035 5752 6108 6109
refl 6029
law 6111
subst 6032 6028 5752 6110 6112
spec 5696 5958 5697
subst 6027 6029 5753 6113 6114
refl 6023
law 6116
subst 6026 6022 5753 6115 6117
spec 5696 5959 5697
subst 6021 6023 5754 6118 6119
refl 6017
law 6121
subst 6020 6016 5754 6120 6122
spec 5696 5960 5697
subst 6015 6017 5755 6123 6124
refl 6011
law 6126
subst 6014 6010 5755 6125 6127
spec 5696 5961 5697
subst 6009 6011 5756 6128 6129
refl 6005
law 6131
subst 6008 6004 5756 6130 6132
spec 5720 5962 5721
subst 6003 6005 5757 6133 6134
refl 5999
law 6136
subst 6002 5998 5757 6135 6137
spec 5720 5963 5721
subst 5997 5999 5758 6138 6139
refl 5993
law 6141
subst 5996 5992 5758 6140 6142
spec 5720 5964 5721
subst 5991 5993 5759 6143 6144
refl 5987
law 6146
subst 5990 5986 5759 6145 6147
spec 5720 5965 5721
subst 5985 5987 5760 6148 6149
+ 260 4651
+ 260 6151
+ 726 4672
+ 726 6153
= 6154 3286
= 6153 1
+ 260 4650
+ 5 6157
+ 726 4671
+ 17 6159
= 6160 25
= 6159 1
+ 260 4649
+ 5 6163
+ 726 4670
+ 17 6165
= 6166 25
= 6165 1
+ 260 4648
+ 5 6169
+ 726 4669
+ 17 6171
= 6172 25
= 6171 1
+ 260 4647
+ 5 6175
+ 726 4668
+ 17 6177
= 6178 25
= 6177 1
+ 260 4646
+ 250 6181
+ 726 4667
+ 249 6183
= 6184 971
= 6183 1
+ 260 4645
+ 250 6187
+ 726 4666
+ 249 6189
= 6190 971
= 6189 1
+ 260 4644
+ 250 6193
+ 726 4665
+ 249 6195
= 6196 971
= 6195 1
+ 260 4643
+ 250 6199
+ 726 4664
+ 249 6201
= 6202 971
= 6201 1
+ 260 4642
+ 3636 6205
+ 726 4663
+ 1329 6207
= 6208 3793
= 6207 1
+ 260 4641
+ 3636 6211
+ 726 4662
+ 1329 6213
= 6214 3793
= 6213 1
+ 260 4640
+ 3636 6217
+ 726 4661
+ 1329 6219
= 6220 3793
= 6219 1
+ 260 3639
+ 3636 6223
+ 726 3666
+ 1329 6225
= 6226 3793
= 6225 1
+ 260 3638
+ 3636 6229
+ 726 3665
+ 1329 6231
= 6232 3793
= 6231 1
+ 260 3637
+ 3636 6235
+ 726 3664
+ 1329 6237
= 6238 3793
= 6237 1
+ 260 3636
+ 3636 6241
+ 726 1329
+ 1329 6243
= 6244 3793
+ 1 726
= 3286 6246
spec 15 260 1760
spec 6247 3636 6248
refl 6242
law 6250
subst 6245 6241 5951 6249 6251
spec 5648 3636 5654
subst 6240 6242 5952 6252 6253
refl 6236
law 6255
subst 6239 6235 5952 6254 6256
spec 5648 3637 5654
subst 6234 6236 5953 6257 6258
refl 6230
law 6260
subst 6233 6229 5953 6259 6261
spec 5648 3638 5654
subst 6228 6230 5954 6262 6263
refl 6224
law 6265
subst 6227 6223 5954 6264 6266
spec 5648 3639 5654
subst 6222 6224 5955 6267 6268
refl 6218
law 6270
subst 6221 6217 5955 6269 6271
spec 5648 4640 5654
subst 6216 6218 5956 6272 6273
refl 6212
law 6275
subst 6215 6211 5956 6274 6276
spec 5648 4641 5654
subst 6210 6212 5957 6277 6278
refl 6206
law 6280
subst 6209 6205 5957 6279 6281
spec 5648 4642 5654
subst 6204 6206 5958 6282 6283
refl 6200
law 6285
subst 6203 6199 5958 6284 6286
spec 5696 4643 5697
subst 6198 6200 5959 6287 6288
refl 6194
law 6290
subst 6197 6193 5959 6289 6291
spec 5696 4644 5697
subst 6192 6194 5960 6292 6293
refl 6188
law 6295
subst 6191 6187 5960 6294 6296
spec 5696 4645 5697
subst 6186 6188 5961 6297 6298
refl 6182
law 6300
subst 6185 6181 5961 6299 6301
spec 5696 4646 5697
subst 6180 6182 5962 6302 6303
refl 6176
law 6305
subst 6179 6175 5962 6304 6306
spec 5720 4647 5721
subst 6174 6176 5963 6307 6308
refl 6170
law 6310
subst 6173 6169 5963 6309 6311
spec 5720 4648 5721
subst 6168 6170 5964 6312 6313
refl 6164
law 6315
subst 6167 6163 5964 6314 6316
spec 5720 4649 5721
subst 6162 6164 5965 6317 6318
refl 6158
law 6320
subst 6161 6157 5965 6319 6321
spec 5720 4650 5721
subst 6156 6158 5966 6322 6323
refl 6152
law 6325
subst 6155 6151 5966 6324 6326
+ 4653 1
+ 726 3286
= 6328 6329
+ 2168 5
+ 6331 1
= 6332 5649
all 6333
spec 23 260 1760
spec 6334 260 6335
spec 6330 4651 6336
subst 5950 6152 5967 6327 6337
subst 5950 5967 5760 6150 6338
refl 5946
law 6340
subst 5949 5945 5760 6339 6341
+ 4654 1
+ 726 6328
= 6343 6344
spec 6334 4611 6335
spec 6345 4651 6346
subst 5744 5946 5761 6342 6347
subst 5744 5761 5537 5944 6348
refl 5740
law 6350
subst 5743 5739 5537 6349 6351
+ 4655 1
+ 726 6343
= 6353 6354
spec 6334 4612 6335
spec 6355 4651 6356
subst 5521 5740 5538 6352 6357
subst 5521 5538 5331 5738 6358
refl 5517
law 6360
subst 5520 5516 5331 6359 6361
+ 4656 1
+ 142 6353
= 6363 6364
+ 529 5
+ 6366 1
= 6367 4808
all 6368
spec 23 127 1760
spec 6369 4613 6370
spec 6365 4651 6371
subst 5315 5517 5332 6362 6372
subst 5315 5332 5125 5515 6373
refl 5311
law 6375
subst 5314 5310 5125 6374 6376
+ 4657 1
+ 142 6363
= 6378 6379
spec 6369 4614 6370
spec 6380 4651 6381
subst 5109 5311 5126 6377 6382
subst 5109 5126 4919 5309 6383
refl 5105
law 6385
subst 5108 5104 4919 6384 6386
+ 4658 1
+ 142 6378
= 6388 6389
spec 6369 4615 6370
spec 6390 4651 6391
subst 4903 5105 4920 6387 6392
subst 4903 4920 4696 5103 6393
refl 4899
law 6395
subst 4902 4898 4696 6394 6396
+ 4659 1
+ 142 6388
= 6398 6399
spec 6369 4616 6370
spec 6400 4651 6401
subst 4680 4899 4697 6397 6402
subst 4680 4697 4633 4897 6403
refl 4676
law 6405
subst 4679 4675 4633 6404 6406
+ 4660 1
+ 51 6398
= 6408 6409
spec 3537 4617 3538
spec 6410 4651 6411
subst 4674 4676 4634 6407 6412
+ 4639 4584
+ 4660 4589
= 6415 6408
= 4589 1
+ 250 3637
+ 5 6418
* 3523 6419
+ 249 3664
+ 17 6421
* 3523 6422
= 6423 1
+ 250 4641
+ 250 6425
+ 250 6426
+ 5 6427
+ 5 6428
+ 5 6429
+ 6419 6430
+ 249 4662
+ 249 6432
+ 249 6433
+ 17 6434
+ 17 6435
+ 17 6436
+ 6422 6437
= 6438 1
+ 6418 6430
+ 5 6440
+ 6421 6437
+ 17 6442
= 6443 25
= 6442 1
+ 5 4646
+ 5 6446
+ 5 6447
+ 250 6448
+ 17 4667
+ 17 6450
+ 17 6451
+ 249 6452
= 6453 1
+ 250 6447
+ 5 6455
+ 249 6451
+ 17 6457
= 6458 25
= 6457 1
+ 250 6446
+ 5 6461
+ 249 6450
+ 17 6463
= 6464 25
+ 249 25
+ 17 971
= 6466 6467
+ 260 8
+ 260 1
+ 5 6470
= 6469 6471
all 6472
spec 34 250 1760
spec 6473 5 6474
spec 6468 4646 6475
refl 6462
law 6477
subst 6465 6461 4648 6476 6478
spec 6468 6446 6475
subst 6460 6462 4649 6479 6480
refl 6456
law 6482
subst 6459 6455 4649 6481 6483
spec 6468 6447 6475
subst 6454 6456 4650 6484 6485
+ 3637 6430
+ 250 6487
+ 3664 6437
+ 249 6489
= 6490 971
= 6489 1
+ 250 4642
+ 250 6493
+ 250 6494
+ 5 6495
+ 5 6496
+ 5 6497
+ 3636 6498
+ 249 4663
+ 249 6500
+ 249 6501
+ 17 6502
+ 17 6503
+ 17 6504
+ 1329 6505
= 6506 1
+ 3636 6497
+ 5 6508
+ 1329 6504
+ 17 6510
= 6511 25
= 6510 1
+ 3636 6496
+ 5 6514
+ 1329 6503
+ 17 6516
= 6517 25
= 6516 1
+ 3636 6495
+ 5 6520
+ 1329 6502
+ 17 6522
= 6523 25
= 6522 1
+ 3636 6494
+ 250 6526
+ 1329 6501
+ 249 6528
= 6529 971
= 6528 1
+ 3636 6493
+ 250 6532
+ 1329 6500
+ 249 6534
= 6535 971
+ 1329 971
+ 249 3793
= 6537 6538
spec 4228 250 4229
spec 6539 4642 6540
refl 6533
law 6542
subst 6536 6532 4644 6541 6543
spec 6539 6493 6540
subst 6531 6533 4645 6544 6545
refl 6527
law 6547
subst 6530 6526 4645 6546 6548
spec 6539 6494 6540
subst 6525 6527 4646 6549 6550
refl 6521
law 6552
subst 6524 6520 4646 6551 6553
spec 4247 6495 4248
subst 6519 6521 6446 6554 6555
refl 6515
law 6557
subst 6518 6514 6446 6556 6558
spec 4247 6496 4248
subst 6513 6515 6447 6559 6560
refl 6509
law 6562
subst 6512 6508 6447 6561 6563
spec 4247 6497 4248
subst 6507 6509 6448 6564 6565
+ 3636 6430
+ 3636 6567
+ 1329 6437
+ 1329 6569
= 6570 3793
= 6569 1
+ 3636 6429
+ 5 6573
+ 1329 6436
+ 17 6575
= 6576 25
= 6575 1
+ 3636 6428
+ 5 6579
+ 1329 6435
+ 17 6581
= 6582 25
= 6581 1
+ 3636 6427
+ 5 6585
+ 1329 6434
+ 17 6587
= 6588 25
= 6587 1
+ 3636 6426
+ 250 6591
+ 1329 6433
+ 249 6593
= 6594 971
= 6593 1
+ 3636 6425
+ 250 6597
+ 1329 6432
+ 249 6599
= 6600 971
spec 6539 4641 6540
refl 6598
law 6603
subst 6601 6597 6493 6602 6604
spec 6539 6425 6540
subst 6596 6598 6494 6605 6606
refl 6592
law 6608
subst 6595 6591 6494 6607 6609
spec 6539 6426 6540
subst 6590 6592 6495 6610 6611
refl 6586
law 6613
subst 6589 6585 6495 6612 6614
spec 4247 6427 4248
subst 6584 6586 6496 6615 6616
refl 6580
law 6618
subst 6583 6579 6496 6617 6619
spec 4247 6428 4248
subst 6578 6580 6497 6620 6621
refl 6574
law 6623
subst 6577 6573 6497 6622 6624
spec 4247 6429 4248
subst 6572 6574 6498 6625 6626
refl 6568
law 6628
subst 6571 6567 6498 6627 6629
+ 3664 1
+ 1329 3793
= 6631 6632
+ 3825 5
+ 6634 1
= 6635 4224
all 6636
spec 23 3636 1760
spec 6637 3636 6638
spec 6633 6430 6639
subst 6492 6568 6499 6630 6640
subst 6492 6499 6448 6566 6641
refl 6488
law 6643
subst 6491 6487 6448 6642 6644
+ 6421 1
+ 249 6631
= 6646 6647
+ 260 5
+ 6649 1
= 6650 6469
all 6651
spec 23 250 1760
spec 6652 3637 6653
spec 6648 6430 6654
subst 6445 6488 6449 6645 6655
subst 6445 6449 4650 6486 6656
refl 6441
law 6658
subst 6444 6440 4650 6657 6659
+ 6422 1
+ 17 6646
= 6661 6662
spec 3689 6418 3690
spec 6663 6430 6664
subst 6439 6441 4651 6660 6665
* 51 6419
* 3522 6419
+ 6667 6668
* 51 6422
* 3522 6422
+ 6670 6671
= 6672 1
+ 6419 6668
+ 6422 6671
= 6675 6661
= 6671 1
+ 250 3639
+ 250 6678
+ 5 6679
+ 5 6680
+ 6419 6681
+ 249 3666
+ 249 6683
+ 17 6684
+ 17 6685
+ 6422 6686
= 6687 1
+ 6418 6681
+ 5 6689
+ 6421 6686
+ 17 6691
= 6692 25
= 6691 1
+ 5 6426
+ 5 6695
+ 250 6696
+ 17 6433
+ 17 6698
+ 249 6699
= 6700 1
+ 250 6695
+ 5 6702
+ 249 6698
+ 17 6704
= 6705 25
spec 6468 6426 6475
refl 6703
law 6708
subst 6706 6702 6428 6707 6709
spec 6468 6695 6475
subst 6701 6703 6429 6710 6711
+ 3637 6681
+ 250 6713
+ 3664 6686
+ 249 6715
= 6716 971
= 6715 1
+ 250 4640
+ 250 6719
+ 5 6720
+ 5 6721
+ 3636 6722
+ 249 4661
+ 249 6724
+ 17 6725
+ 17 6726
+ 1329 6727
= 6728 1
+ 3636 6721
+ 5 6730
+ 1329 6726
+ 17 6732
= 6733 25
= 6732 1
+ 3636 6720
+ 5 6736
+ 1329 6725
+ 17 6738
= 6739 25
= 6738 1
+ 3636 6719
+ 250 6742
+ 1329 6724
+ 249 6744
= 6745 971
spec 6539 4640 6540
refl 6743
law 6748
subst 6746 6742 6425 6747 6749
spec 6539 6719 6540
subst 6741 6743 6426 6750 6751
refl 6737
law 6753
subst 6740 6736 6426 6752 6754
spec 4247 6720 4248
subst 6735 6737 6695 6755 6756
refl 6731
law 6758
subst 6734 6730 6695 6757 6759
spec 4247 6721 4248
subst 6729 6731 6696 6760 6761
+ 3636 6681
+ 3636 6763
+ 1329 6686
+ 1329 6765
= 6766 3793
= 6765 1
+ 3636 6680
+ 5 6769
+ 1329 6685
+ 17 6771
= 6772 25
= 6771 1
+ 3636 6679
+ 5 6775
+ 1329 6684
+ 17 6777
= 6778 25
= 6777 1
+ 3636 6678
+ 250 6781
+ 1329 6683
+ 249 6783
= 6784 971
spec 6539 3639 6540
refl 6782
law 6787
subst 6785 6781 6719 6786 6788
spec 6539 6678 6540
subst 6780 6782 6720 6789 6790
refl 6776
law 6792
subst 6779 6775 6720 6791 6793
spec 4247 6679 4248
subst 6774 6776 6721 6794 6795
refl 6770
law 6797
subst 6773 6769 6721 6796 6798
spec 4247 6680 4248
subst 6768 6770 6722 6799 6800
refl 6764
law 6802
subst 6767 6763 6722 6801 6803
spec 6633 6681 6639
subst 6718 6764 6723 6804 6805
subst 6718 6723 6696 6762 6806
refl 6714
law 6808
subst 6717 6713 6696 6807 6809
spec 6648 6681 6654
subst 6694 6714 6697 6810 6811
subst 6694 6697 6429 6712 6812
refl 6690
law 6814
subst 6693 6689 6429 6813 6815
spec 6663 6681 6664
subst 6688 6690 6430 6816 6817
* 2464 6419
+ 6667 6819
* 2464 6422
+ 6670 6821
= 6822 1
+ 6419 6819
+ 6422 6821
= 6825 6661
= 6821 1
+ 6419 6419
+ 6422 6422
= 6829 1
+ 6418 6419
+ 5 6831
+ 6421 6422
+ 17 6833
= 6834 25
= 6833 1
+ 5 6678
+ 250 6837
spec 6468 6678 6475
+ 3637 6419
+ 250 6840
+ 3664 6422
+ 249 6842
= 6843 971
= 6842 1
+ 250 3638
+ 5 6846
+ 3636 6847
+ 249 3665
+ 17 6849
+ 1329 6850
= 6851 1
+ 3636 6846
+ 5 6853
+ 1329 6849
+ 17 6855
= 6856 25
spec 6539 3638 6540
refl 6854
law 6859
subst 6857 6853 6678 6858 6860
spec 4247 6846 4248
subst 6852 6854 6837 6861 6862
+ 3636 6419
+ 3636 6864
+ 1329 6422
+ 1329 6866
= 6867 3793
= 6866 1
+ 3636 6418
+ 5 6870
+ 1329 6421
+ 17 6872
= 6873 25
spec 6539 3637 6540
refl 6871
law 6876
subst 6874 6870 6846 6875 6877
spec 4247 6418 4248
subst 6869 6871 6847 6878 6879
refl 6865
law 6881
subst 6868 6864 6847 6880 6882
spec 6633 6419 6639
subst 6845 6865 6848 6883 6884
subst 6845 6848 6837 6863 6885
refl 6841
law 6887
subst 6844 6840 6837 6886 6888
spec 6648 6419 6654
subst 6836 6841 6838 6889 6890
subst 6836 6838 6680 6839 6891
refl 6832
law 6893
subst 6835 6831 6680 6892 6894
spec 6663 6419 6664
subst 6830 6832 6681 6895 6896
+ 6667 6667
+ 6670 6670
= 6899 1
+ 6419 6667
+ 6422 6670
= 6902 6661
= 6670 1
* 51 6418
+ 1446 6905
* 51 6421
+ 3187 6907
= 6908 1
+ 5 6905
+ 17 6907
= 6911 25
= 6907 1
* 51 250
* 51 3637
+ 6914 6915
* 51 249
* 51 3664
+ 6917 6918
= 6919 1
+ 250 6915
+ 249 6918
= 6922 971
= 6918 1
+ 4441 4441
+ 4444 4444
= 6926 1
+ 3636 4441
+ 1329 4444
= 6929 3793
refl 6928
law 6931
subst 6930 4441 3636 4450 6932
= 6926 4454
refl 6925
law 6935
subst 6934 4441 3636 4450 6936
subst 6927 6928 3637 6933 6937
* 51 3793
+ 4444 55
= 6939 6940
spec 4467 3636 4468
spec 6941 3636 6942
subst 6924 6925 3637 6938 6943
refl 6921
law 6945
subst 6923 6915 3637 6944 6946
+ 1 6918
= 6919 6948
spec 56 250 1760
refl 6916
law 6951
subst 6949 6914 250 6950 6952
subst 6920 6921 6418 6947 6953
* 51 971
+ 6917 55
= 6955 6956
spec 4467 250 4468
spec 6957 3637 6958
subst 6913 6916 6418 6954 6959
refl 6910
law 6961
subst 6912 6905 6418 6960 6962
+ 1 6907
= 6908 6964
refl 6906
law 6966
subst 6965 1446 5 3192 6967
subst 6909 6910 6419 6963 6968
spec 4483 6418 4484
subst 6904 6906 6419 6969 6970
refl 6901
law 6972
subst 6903 6667 6419 6971 6973
+ 1 6670
= 6899 6975
refl 6898
law 6977
subst 6976 6667 6419 6971 6978
subst 6900 6901 6828 6974 6979
spec 3125 6419 3132
subst 6827 6898 6828 6980 6981
subst 6827 6828 6681 6897 6982
refl 6824
law 6984
subst 6826 6819 6681 6983 6985
+ 1 6821
= 6822 6987
refl 6820
law 6989
subst 6988 6667 6419 6971 6990
subst 6823 6824 6682 6986 6991
spec 4510 6419 4511
subst 6677 6820 6682 6992 6993
subst 6677 6682 6430 6818 6994
refl 6674
law 6996
subst 6676 6668 6430 6995 6997
+ 1 6671
= 6672 6999
refl 6669
law 7001
subst 7000 6667 6419 6971 7002
subst 6673 6674 6431 6998 7003
spec 4526 6419 4527
subst 6424 6669 6431 7004 7005
subst 6424 6431 4651 6666 7006
* 3523 4583
* 3523 4588
= 7009 4524
= 4588 1
+ 127 127
+ 5 7012
+ 51 7013
* 7014 5
+ 142 142
+ 17 7016
+ 51 7017
* 7018 17
= 7019 1
* 7013 5
+ 1446 7021
* 7017 17
+ 3187 7023
= 7024 1
+ 5 7021
+ 17 7023
= 7027 25
= 7023 1
* 7012 5
+ 250 7030
* 7016 17
+ 249 7032
= 7033 971
= 7032 1
+ 163 163
+ 161 161
= 7037 1
+ 3636 163
+ 1329 161
= 7040 3793
refl 7039
law 7042
subst 7041 163 3636 4043 7043
= 7037 4047
refl 7036
law 7046
subst 7045 163 3636 4043 7047
subst 7038 7039 3637 7044 7048
* 7016 1
+ 558 558
= 7050 7051
* 6366 1
+ 533 59
= 7053 7054
all 7055
spec 80 127 1760
spec 7056 127 7057
spec 7052 5 7058
subst 7035 7036 3637 7049 7059
refl 7031
law 7061
subst 7034 7030 3637 7060 7062
* 7017 1
+ 70 7050
= 7064 7065
spec 4005 7012 4006
spec 7066 5 7067
subst 7029 7031 6418 7063 7068
refl 7026
law 7070
subst 7028 7021 6418 7069 7071
+ 1 7023
= 7024 7073
refl 7022
law 7075
subst 7074 1446 5 3192 7076
subst 7025 7026 6419 7072 7077
* 7018 1
+ 55 7064
= 7079 7080
spec 3130 7013 3131
spec 7081 5 7082
subst 7020 7022 6419 7078 7083
= 4588 265
= 4587 1
+ 7013 51
+ 7017 51
= 7088 1
+ 51 7012
+ 5 7090
+ 17 275
+ 51 25
= 7092 7093
+ 5 128
= 3687 7095
all 7096
spec 34 5 1760
spec 7097 51 7098
spec 7094 7012 7099
+ 7012 51
+ 5 7101
+ 7016 51
+ 17 7103
= 7104 25
= 7103 1
+ 127 4087
+ 142 275
+ 51 143
= 7108 7109
spec 4811 51 4812
spec 7110 127 7111
+ 127 4094
+ 142 4096
= 7114 143
refl 7113
law 7116
subst 7115 4094 4087 4099 7117
+ 7016 1
+ 142 143
= 7119 7120
spec 6369 127 6370
spec 7121 51 7122
subst 7106 7113 7107 7118 7123
subst 7106 7107 7090 7112 7124
refl 7102
law 7126
subst 7105 7101 7090 7125 7127
+ 7017 1
+ 17 7119
= 7129 7130
spec 3689 7012 3690
spec 7131 51 7132
subst 7089 7102 7091 7128 7133
subst 7089 7091 7014 7100 7134
= 4587 4106
= 4586 1
+ 127 622
spec 4879 127 4880
= 4586 143
spec 2778 5 2779
refl 4581
law 7142
subst 7140 150 622 7141 7143
subst 7137 7138 7013 7139 7144
refl 4582
law 7146
subst 7136 4581 7013 7145 7147
subst 7086 7087 7014 7135 7148
refl 4583
law 7150
subst 7085 4582 7014 7149 7151
subst 7011 7015 6419 7084 7152
refl 7008
law 7154
subst 7010 4583 6419 7153 7155
* 1 4588
= 4589 7157
refl 4584
law 7159
subst 7158 367 3523 3591 7160
subst 6417 7008 6420 7156 7161
subst 6417 6420 4651 7007 7162
refl 6414
law 7164
subst 6416 4584 4651 7163 7165
+ 1 4589
= 4636 7167
= 4635 1
* 7090 7090
+ 51 7016
* 7171 7171
= 7172 1
+ 7090 4615
+ 7171 4657
= 7175 1
+ 7012 4615
+ 51 7177
+ 7016 4657
+ 51 7179
= 7180 275
spec 7121 4615 7122
refl 7178
law 7183
subst 7181 7177 4617 7182 7184
+ 7171 1
+ 51 7119
= 7186 7187
spec 3537 7012 3538
spec 7188 4615 7189
subst 7176 7178 4639 7185 7190
* 51 7090
* 7012 7090
+ 7192 7193
* 51 7171
* 7016 7171
+ 7195 7196
= 7197 1
+ 7090 7193
+ 7171 7196
= 7200 7186
= 7196 1
+ 127 4611
+ 7203 7203
+ 142 4653
+ 7205 7205
= 7206 1
+ 4611 7203
+ 127 7208
+ 4653 7205
+ 142 7210
= 7211 143
= 7210 1
+ 127 4612
+ 260 7214
+ 726 143
+ 142 3286
= 7216 7217
spec 5652 127 5653
spec 7218 4612 7219
+ 260 7203
+ 260 7221
+ 726 7205
+ 726 7223
= 7224 3286
spec 7218 4611 7219
refl 7222
law 7227
subst 7225 7221 7214 7226 7228
spec 6330 7203 6336
subst 7213 7222 7215 7229 7230
subst 7213 7215 4614 7220 7231
refl 7209
law 7233
subst 7212 7208 4614 7232 7234
+ 7205 1
+ 142 6328
= 7236 7237
spec 6369 4611 6370
spec 7238 7203 7239
subst 7207 7209 4615 7235 7240
* 127 7090
+ 7242 7242
* 142 7171
+ 7244 7244
= 7245 1
+ 7203 7242
+ 7205 7244
= 7248 7236
= 7244 1
* 127 7012
+ 1870 7251
* 142 7016
+ 1836 7253
= 7254 1
+ 127 7251
+ 142 7253
= 7257 143
* 142 143
+ 726 558
= 7259 7260
* 529 8
+ 530 533
= 7262 7263
all 7264
spec 74 127 1760
spec 7265 127 7266
spec 7261 127 7267
refl 7256
law 7269
subst 7258 7251 4611 7268 7270
+ 1 7253
= 7254 7272
refl 7252
law 7274
subst 7273 1870 127 1872 7275
subst 7255 7256 7203 7271 7276
* 142 275
+ 1836 558
= 7278 7279
spec 7265 51 7266
spec 7280 7012 7281
subst 7250 7252 7203 7277 7282
refl 7247
law 7284
subst 7249 7242 7203 7283 7285
+ 1 7244
= 7245 7287
refl 7243
law 7289
subst 7288 7242 7203 7283 7290
subst 7246 7247 7204 7286 7291
spec 7052 7090 7058
subst 7202 7243 7204 7292 7293
subst 7202 7204 4615 7241 7294
refl 7199
law 7296
subst 7201 7193 4615 7295 7297
+ 1 7196
= 7197 7299
= 7195 1
* 51 7012
+ 861 7302
* 51 7016
+ 861 7304
= 7305 1
+ 51 7302
+ 51 7304
= 7308 275
= 7304 1
* 51 127
+ 7311 7311
* 51 142
+ 7313 7313
= 7314 1
+ 127 7311
+ 142 7313
= 7317 143
spec 56 127 1760
refl 7316
law 7320
subst 7318 7311 127 7319 7321
+ 1 7313
= 7314 7323
refl 7312
law 7325
subst 7324 7311 127 7319 7326
subst 7315 7316 7012 7322 7327
* 51 143
+ 7313 55
= 7329 7330
spec 4467 127 4468
spec 7331 127 7332
subst 7310 7312 7012 7328 7333
refl 7307
law 7335
subst 7309 7302 7012 7334 7336
+ 1 7304
= 7305 7338
spec 56 51 1760
refl 7303
law 7341
subst 7339 861 51 7340 7342
subst 7306 7307 7090 7337 7343
* 51 275
+ 861 55
= 7345 7346
spec 4467 51 4468
spec 7347 7012 7348
subst 7301 7303 7090 7344 7349
refl 7194
law 7351
subst 7300 7192 7090 7350 7352
subst 7198 7199 7174 7298 7353
* 7171 1
+ 55 7050
= 7355 7356
spec 3130 7012 3131
spec 7357 7090 7358
subst 7173 7194 7174 7354 7359
subst 7173 7174 4639 7191 7360
* 7090 4571
* 7171 4593
= 7363 7355
= 4593 1
= 4593 4106
= 3059 1
* 2464 127
* 2464 142
= 7369 1
spec 3125 127 3132
subst 7370 7312 7012 7328 7371
= 3059 4040
refl 3045
law 7374
subst 7373 338 2464 2479 7375
subst 7367 7368 7012 7372 7376
subst 7366 3045 7012 7377 4596
subst 7365 7101 7090 7125 7378
refl 7362
law 7380
subst 7364 4571 7090 7379 7381
* 1 4593
= 4635 7383
refl 4572
law 7385
subst 7384 4571 7090 7379 7386
subst 7169 7362 7170 7382 7387
subst 7169 7170 4639 7361 7388
refl 4585
law 7390
subst 7168 4572 4639 7389 7391
subst 4638 6414 4652 7166 7392
subst 4638 4652 4634 6413 7393
subst 4637 4585 4634 7394 7391
+ 5 7013
+ 51 7396
* 7397 7397
+ 17 7017
+ 51 7399
* 7400 7400
= 7401 1
+ 7397 4917
+ 7400 4934
= 7404 1
+ 7396 4917
+ 51 7406
+ 7399 4934
+ 51 7408
= 7409 275
= 7408 1
+ 7013 4917
+ 5 7412
+ 7017 4934
+ 17 7414
= 7415 25
= 7414 1
+ 7012 4917
+ 5 7418
+ 7016 4934
+ 17 7420
= 7421 25
= 7420 1
+ 127 4945
+ 142 4947
= 7425 143
refl 7424
law 7427
subst 7426 4945 4694 5093 7428
spec 7121 4917 7122
subst 7423 7424 4722 7429 7430
subst 7423 4722 4631 4887 7431
refl 7419
law 7433
subst 7422 7418 4631 7432 7434
spec 7131 4917 7132
subst 7417 7419 4632 7435 7436
refl 7413
law 7438
subst 7416 7412 4632 7437 7439
+ 7399 1
+ 17 7129
= 7441 7442
spec 3689 7013 3690
spec 7443 4917 7444
subst 7411 7413 4633 7440 7445
refl 7407
law 7447
subst 7410 7406 4633 7446 7448
+ 7400 1
+ 51 7441
= 7450 7451
spec 3537 7396 3538
spec 7452 4917 7453
subst 7405 7407 4634 7449 7454
* 51 7397
* 7396 7397
+ 7456 7457
* 51 7400
* 7399 7400
+ 7459 7460
= 7461 1
+ 7397 7457
+ 7400 7460
= 7464 7450
= 7460 1
+ 250 6418
+ 5 7467
+ 250 4909
+ 250 7469
+ 5 7470
+ 7468 7471
+ 249 6421
+ 17 7473
+ 249 4926
+ 249 7475
+ 17 7476
+ 7474 7477
= 7478 1
+ 7467 7471
+ 5 7480
+ 7473 7477
+ 17 7482
= 7483 25
= 7482 1
+ 5 4914
+ 250 7486
spec 6468 4914 6475
+ 6418 7471
+ 250 7489
+ 6421 7477
+ 249 7491
= 7492 971
= 7491 1
+ 5 4913
+ 250 7495
spec 6468 4913 6475
+ 3637 7471
+ 250 7498
+ 3664 7477
+ 249 7500
= 7501 971
= 7500 1
+ 250 4910
+ 250 7504
+ 5 7505
+ 3636 7506
+ 249 4927
+ 249 7508
+ 17 7509
+ 1329 7510
= 7511 1
+ 3636 7505
+ 5 7513
+ 1329 7509
+ 17 7515
= 7516 25
= 7515 1
+ 3636 7504
+ 250 7519
+ 1329 7508
+ 249 7521
= 7522 971
spec 6539 4910 6540
refl 7520
law 7525
subst 7523 7519 4912 7524 7526
spec 6539 7504 6540
subst 7518 7520 4913 7527 7528
refl 7514
law 7530
subst 7517 7513 4913 7529 7531
spec 4247 7505 4248
subst 7512 7514 7495 7532 7533
+ 3636 7471
+ 3636 7535
+ 1329 7477
+ 1329 7537
= 7538 3793
= 7537 1
+ 3636 7470
+ 5 7541
+ 1329 7476
+ 17 7543
= 7544 25
= 7543 1
+ 3636 7469
+ 250 7547
+ 1329 7475
+ 249 7549
= 7550 971
spec 6539 4909 6540
refl 7548
law 7553
subst 7551 7547 7504 7552 7554
spec 6539 7469 6540
subst 7546 7548 7505 7555 7556
refl 7542
law 7558
subst 7545 7541 7505 7557 7559
spec 4247 7470 4248
subst 7540 7542 7506 7560 7561
refl 7536
law 7563
subst 7539 7535 7506 7562 7564
spec 6633 7471 6639
subst 7503 7536 7507 7565 7566
subst 7503 7507 7495 7534 7567
refl 7499
law 7569
subst 7502 7498 7495 7568 7570
spec 6648 7471 6654
subst 7494 7499 7496 7571 7572
subst 7494 7496 7486 7497 7573
refl 7490
law 7575
subst 7493 7489 7486 7574 7576
+ 7473 1
+ 249 6646
= 7578 7579
spec 6652 6418 6653
spec 7580 7471 7581
subst 7485 7490 7487 7577 7582
subst 7485 7487 4916 7488 7583
refl 7481
law 7585
subst 7484 7480 4916 7584 7586
+ 7474 1
+ 17 7578
= 7588 7589
spec 3689 7467 3690
spec 7590 7471 7591
subst 7479 7481 4917 7587 7592
* 5 7397
* 7013 7397
+ 7594 7595
* 17 7400
* 7017 7400
+ 7597 7598
= 7599 1
+ 7468 7595
+ 7474 7598
= 7602 7588
= 7598 1
+ 7468 4907
+ 7474 4924
= 7606 1
+ 7467 4907
+ 5 7608
+ 7473 4924
+ 17 7610
= 7611 25
= 7610 1
+ 6418 4907
+ 250 7614
+ 6421 4924
+ 249 7616
= 7617 971
= 7616 1
+ 3637 4907
+ 250 7620
+ 3664 4924
+ 249 7622
= 7623 971
spec 6633 4907 6639
refl 7621
law 7626
subst 7624 7620 4909 7625 7627
spec 6648 4907 6654
subst 7619 7621 7469 7628 7629
refl 7615
law 7631
subst 7618 7614 7469 7630 7632
spec 7580 4907 7581
subst 7613 7615 7470 7633 7634
refl 7609
law 7636
subst 7612 7608 7470 7635 7637
spec 7590 4907 7591
subst 7607 7609 7471 7638 7639
* 7012 7397
+ 7594 7641
* 7016 7400
+ 7597 7643
= 7644 1
+ 7468 7641
+ 7474 7643
= 7647 7588
= 7643 1
+ 3636 7203
+ 3636 7650
+ 7651 7651
+ 1329 7205
+ 1329 7653
+ 7654 7654
= 7655 1
+ 7650 7651
+ 3636 7657
+ 7653 7654
+ 1329 7659
= 7660 3793
= 7659 1
+ 7203 7651
+ 3636 7663
+ 7205 7654
+ 1329 7665
= 7666 3793
= 7665 1
+ 4611 7651
+ 127 7669
+ 4653 7654
+ 142 7671
= 7672 143
= 7671 1
+ 3636 7214
+ 3636 7675
+ 260 7676
+ 142 4654
+ 1329 7678
+ 1329 7679
+ 726 7680
= 7681 1
+ 260 7675
+ 3636 7683
+ 726 7679
+ 1329 7685
= 7686 3793
= 7685 1
+ 3636 7215
+ 726 7678
+ 1329 7690
= 7691 3793
refl 7689
law 7693
subst 7692 7215 4614 7220 7694
spec 5648 7214 5654
subst 7688 7689 5110 7695 7696
refl 7684
law 7698
subst 7687 7683 5110 7697 7699
spec 5648 7675 5654
subst 7682 7684 5111 7700 7701
+ 260 7651
+ 260 7703
+ 726 7654
+ 726 7705
= 7706 3286
= 7705 1
+ 260 7650
+ 3636 7709
+ 726 7653
+ 1329 7711
= 7712 3793
= 7711 1
+ 3636 7221
+ 1329 7223
= 7716 3793
refl 7715
law 7718
subst 7717 7221 7214 7226 7719
spec 5648 7203 5654
subst 7714 7715 7675 7720 7721
refl 7710
law 7723
subst 7713 7709 7675 7722 7724
spec 5648 7650 5654
subst 7708 7710 7676 7725 7726
refl 7704
law 7728
subst 7707 7703 7676 7727 7729
spec 6330 7651 6336
subst 7674 7704 7677 7730 7731
subst 7674 7677 5111 7702 7732
refl 7670
law 7734
subst 7673 7669 5111 7733 7735
spec 7238 7651 7239
subst 7668 7670 5223 7736 7737
subst 7668 5223 4905 5239 7738
refl 7664
law 7740
subst 7667 7663 4905 7739 7741
+ 7653 1
+ 1329 7236
= 7743 7744
spec 6637 7203 6638
spec 7745 7651 7746
subst 7662 7664 4906 7742 7747
refl 7658
law 7749
subst 7661 7657 4906 7748 7750
+ 7654 1
+ 1329 7743
= 7752 7753
spec 6637 7650 6638
spec 7754 7651 7755
subst 7656 7658 4907 7751 7756
* 127 7397
+ 7758 7758
* 142 7400
+ 7760 7760
= 7761 1
+ 7651 7758
+ 7654 7760
= 7764 7752
= 7760 1
+ 127 5746
+ 142 5763
= 7768 1
+ 127 5745
+ 3636 7770
+ 142 5762
+ 1329 7772
= 7773 3793
spec 4807 4611 4813
refl 7771
law 7776
subst 7774 7770 7650 7775 7777
spec 4807 5745 4813
subst 7769 7771 7651 7778 7779
* 127 7396
+ 1870 7781
* 142 7399
+ 1836 7783
= 7784 1
+ 127 7781
+ 142 7783
= 7787 143
= 7783 1
* 127 7013
+ 163 7790
* 142 7017
+ 161 7792
= 7793 1
+ 3636 7790
+ 1329 7792
= 7796 3793
= 7792 1
+ 163 7251
+ 161 7253
= 7800 1
+ 3636 7251
+ 1329 7253
= 7803 3793
refl 7802
law 7805
subst 7804 7251 4611 7268 7806
= 7800 7272
refl 7799
law 7809
subst 7808 163 3636 4043 7810
subst 7801 7802 5745 7807 7811
* 142 25
+ 161 558
= 7813 7814
spec 7265 5 7266
spec 7815 7012 7816
subst 7798 7799 5745 7812 7817
refl 7795
law 7819
subst 7797 7790 5745 7818 7820
+ 1 7792
= 7793 7822
refl 7791
law 7824
subst 7823 163 3636 4043 7825
subst 7794 7795 5746 7821 7826
spec 7815 7013 7816
subst 7789 7791 5746 7827 7828
refl 7786
law 7830
subst 7788 7781 5746 7829 7831
+ 1 7783
= 7784 7833
refl 7782
law 7835
subst 7834 1870 127 1872 7836
subst 7785 7786 7767 7832 7837
spec 7280 7396 7281
subst 7766 7782 7767 7838 7839
subst 7766 7767 7651 7780 7840
refl 7763
law 7842
subst 7765 7758 7651 7841 7843
+ 1 7760
= 7761 7845
refl 7759
law 7847
subst 7846 7758 7651 7841 7848
subst 7762 7763 7652 7844 7849
spec 7052 7397 7058
subst 7649 7759 7652 7850 7851
subst 7649 7652 4907 7757 7852
refl 7646
law 7854
subst 7648 7641 4907 7853 7855
+ 1 7643
= 7644 7857
= 7597 1
* 5 7396
+ 3145 7860
* 17 7399
+ 3212 7862
= 7863 1
+ 5 7860
+ 17 7862
= 7866 25
= 7862 1
* 5 7013
+ 250 7869
* 17 7017
+ 249 7871
= 7872 971
= 7871 1
* 5 7012
+ 250 7875
* 17 7016
+ 249 7877
= 7878 971
* 17 143
+ 1329 70
= 7880 7881
spec 3233 127 3234
spec 7882 127 7883
refl 7876
law 7885
subst 7879 7875 3637 7884 7886
* 17 25
+ 249 70
= 7888 7889
spec 3233 5 3234
spec 7890 7012 7891
subst 7874 7876 6418 7887 7892
refl 7870
law 7894
subst 7873 7869 6418 7893 7895
spec 7890 7013 7891
subst 7868 7870 7467 7896 7897
refl 7865
law 7899
subst 7867 7860 7467 7898 7900
+ 1 7862
= 7863 7902
refl 7861
law 7904
subst 7903 3145 5 3217 7905
subst 7864 7865 7468 7901 7906
spec 3229 7396 3235
subst 7859 7861 7468 7907 7908
refl 7642
law 7910
subst 7858 7594 7468 7909 7911
subst 7645 7646 7605 7856 7912
spec 7066 7397 7067
subst 7604 7642 7605 7913 7914
subst 7604 7605 7471 7640 7915
refl 7601
law 7917
subst 7603 7595 7471 7916 7918
+ 1 7598
= 7599 7920
refl 7596
law 7922
subst 7921 7594 7468 7909 7923
subst 7600 7601 7472 7919 7924
* 7399 1
+ 70 7064
= 7926 7927
spec 4005 7013 4006
spec 7928 7397 7929
subst 7466 7596 7472 7925 7930
subst 7466 7472 4917 7593 7931
refl 7463
law 7933
subst 7465 7457 4917 7932 7934
+ 1 7460
= 7461 7936
= 7459 1
* 51 7396
+ 861 7939
* 51 7399
+ 861 7941
= 7942 1
+ 51 7939
+ 51 7941
= 7945 275
= 7941 1
* 51 7013
+ 1446 7948
* 51 7017
+ 3187 7950
= 7951 1
+ 5 7948
+ 17 7950
= 7954 25
= 7950 1
+ 1446 7302
+ 3187 7304
= 7958 1
+ 5 7302
+ 17 7304
= 7961 25
refl 7960
law 7963
subst 7962 7302 7012 7334 7964
= 7958 7338
refl 7957
law 7967
subst 7966 1446 5 3192 7968
subst 7959 7960 7013 7965 7969
spec 4483 7012 4484
subst 7956 7957 7013 7970 7971
refl 7953
law 7973
subst 7955 7948 7013 7972 7974
+ 1 7950
= 7951 7976
refl 7949
law 7978
subst 7977 1446 5 3192 7979
subst 7952 7953 7396 7975 7980
spec 4483 7013 4484
subst 7947 7949 7396 7981 7982
refl 7944
law 7984
subst 7946 7939 7396 7983 7985
+ 1 7941
= 7942 7987
refl 7940
law 7989
subst 7988 861 51 7340 7990
subst 7943 7944 7397 7986 7991
spec 7347 7396 7348
subst 7938 7940 7397 7992 7993
refl 7458
law 7995
subst 7937 7456 7397 7994 7996
subst 7462 7463 7403 7935 7997
* 7400 1
+ 55 7926
= 7999 8000
spec 3130 7396 3131
spec 8001 7397 8002
subst 7402 7458 7403 7998 8003
subst 7402 7403 4634 7455 8004
* 7397 4575
* 7400 4578
= 8007 7999
= 4578 1
+ 7396 51
+ 7399 51
= 8011 1
+ 5 7014
spec 7094 7013 7099
+ 5 7087
+ 17 7088
= 8016 25
refl 8015
law 8018
subst 8017 7087 7014 7135 8019
spec 7443 51 7444
subst 8012 8015 8013 8020 8021
subst 8012 8013 7397 8014 8022
= 4578 4106
= 4577 1
* 2464 622
* 2464 528
= 8027 1
+ 622 622
+ 528 528
= 8030 1
+ 5 7138
+ 142 528
+ 17 8033
= 8034 25
refl 8032
law 8036
subst 8035 7138 7013 7139 8037
+ 528 1
= 8039 4878
spec 3689 127 3690
spec 8040 622 8041
subst 8031 8032 7396 8038 8042
* 51 622
+ 8044 8044
* 51 528
+ 8046 8046
= 8047 1
+ 622 8044
+ 528 8046
= 8050 8039
= 8046 1
+ 1446 7311
+ 3187 7313
= 8054 1
+ 5 7311
+ 17 7313
= 8057 25
refl 8056
law 8059
subst 8058 7311 127 7319 8060
= 8054 7323
refl 8053
law 8063
subst 8062 1446 5 3192 8064
subst 8055 8056 622 8061 8065
spec 4483 127 4484
subst 8052 8053 622 8066 8067
refl 8049
law 8069
subst 8051 8044 622 8068 8070
+ 1 8046
= 8047 8072
refl 8045
law 8074
subst 8073 8044 622 8068 8075
subst 8048 8049 8029 8071 8076
spec 3125 622 3132
subst 8028 8045 8029 8077 8078
subst 8028 8029 7396 8043 8079
* 2464 150
* 2464 148
= 8082 3106
refl 8081
law 8084
subst 8083 150 622 7141 8085
* 1 148
= 4577 8087
refl 4574
law 8089
subst 8088 338 2464 2479 8090
subst 8025 8081 8026 8086 8091
subst 8025 8026 7396 8080 8092
refl 4575
law 8094
subst 8024 4574 7396 8093 8095
subst 8009 8010 7397 8023 8096
refl 8006
law 8098
subst 8008 4575 7397 8097 8099
* 1 4578
= 4579 8101
refl 4576
law 8103
subst 8102 4575 7397 8097 8104
subst 4580 8006 7398 8100 8105
subst 4580 7398 4634 8005 8106
subst 4580 4634 4585 7395 8107
subst 4580 4585 4546 4610 8108
* 388 388
= 8110 4579
refl 17
law 8112
subst 450 17 150 4606 8113
subst 8111 150 17 8114 8104
subst 4573 4576 4546 8109 8115
= 252 4572
= 1 688
= 1 4571
refl 3029
law 8120
subst 8119 3029 529 1760 8121
refl 529
law 8123
subst 8118 529 3029 8122 8124
refl 4570
law 8126
subst 8117 3029 529 8125 8127
subst 4569 4570 4546 8116 8128
subst 4568 2168 4546 8129 1760
= 1 4567
+ 2307 1
+ 1 2307
= 8132 8133
spec 15 2281 1760
spec 8134 2234 8135
refl 3359
law 8137
subst 8131 3359 4564 8136 8138
subst 4566 3359 4546 8130 8139
= 3375 4565
= 1 3630
= 1 2307
= 2307 1
+ 3059 0
* 8145 8145
* 338 529
+ 8147 0
* 8148 8148
= 8149 1
* 3523 726
* 3523 2168
= 8152 1
* 51 726
* 3522 726
+ 8154 8155
* 51 2168
* 3522 2168
+ 8157 8158
= 8159 1
+ 726 8155
+ 2168 8158
= 8162 3301
= 8158 1
* 2464 726
+ 8154 8165
* 2464 2168
+ 8157 8167
= 8168 1
+ 726 8165
+ 2168 8167
= 8171 3301
= 8167 1
+ 8154 8154
+ 8157 8157
= 8175 1
+ 726 8154
+ 2168 8157
= 8178 3301
spec 56 726 1760
refl 8177
law 8181
subst 8179 8154 726 8180 8182
+ 1 8157
= 8175 8184
refl 8174
law 8186
subst 8185 8154 726 8180 8187
subst 8176 8177 4653 8183 8188
spec 3125 726 3132
subst 8173 8174 4653 8189 8190
refl 8170
law 8192
subst 8172 8165 4653 8191 8193
+ 1 8167
= 8168 8195
refl 8166
law 8197
subst 8196 8154 726 8180 8198
subst 8169 8170 4654 8194 8199
spec 4510 726 4511
subst 8164 8166 4654 8200 8201
refl 8161
law 8203
subst 8163 8155 4654 8202 8204
+ 1 8158
= 8159 8206
refl 8156
law 8208
subst 8207 8154 726 8180 8209
subst 8160 8161 4655 8205 8210
spec 4526 726 4527
subst 8153 8156 4655 8211 8212
* 1 2168
= 3630 8214
refl 3628
law 8216
subst 8215 367 3523 3591 8217
subst 3631 8151 4655 8213 8218
subst 8142 3628 4655 8219 8217
* 7016 7016
+ 529 529
* 8222 8222
= 8223 1
+ 4653 4653
+ 2168 2168
+ 8226 1
+ 2168 3301
= 8227 8228
+ 2234 5
+ 8230 1
+ 2234 8
= 8231 8232
all 8233
spec 23 726 1760
spec 8234 726 8235
spec 8229 4653 8236
+ 7253 7253
* 529 8222
+ 8239 8239
= 8240 1
+ 4653 7253
+ 8226 8239
= 8243 8227
* 529 2854
+ 2168 533
= 8245 8246
* 688 8
+ 689 691
= 8248 8249
all 8250
spec 74 142 1760
spec 8251 142 8252
spec 8247 142 8253
refl 8242
law 8255
subst 8244 7253 4653 8254 8256
+ 1 8239
= 8240 8258
refl 8238
law 8260
subst 8259 7253 4653 8254 8261
subst 8241 8242 8225 8257 8262
* 8222 1
+ 533 533
= 8264 8265
+ 688 5
* 8267 1
+ 691 59
= 8268 8269
all 8270
spec 80 142 1760
spec 8271 142 8272
spec 8266 7016 8273
subst 8224 8238 8225 8263 8274
subst 8224 8225 4655 8237 8275
* 7016 8145
* 8222 8148
= 8278 8264
= 8148 1
+ 7016 0
add0 7016
law 8282
= 8148 2493
= 8147 1
* 2464 529
= 8286 1
* 51 529
+ 8288 8288
= 8289 1
+ 529 8288
= 8291 2854
spec 56 142 1760
refl 7317
law 8294
subst 8292 7313 142 8293 8295
+ 1 8288
= 8289 8297
refl 7314
law 8299
subst 8298 7313 142 8293 8300
subst 8290 7317 7016 8296 8301
spec 3125 142 3132
subst 8287 7314 7016 8302 8303
= 8147 2755
refl 3059
law 8306
subst 8305 338 2464 2479 8307
subst 8285 7369 7016 8304 8308
refl 8145
law 8310
subst 8284 3059 7016 8309 8311
subst 8280 8281 7016 8283 8312
refl 8277
law 8314
subst 8279 8145 7016 8313 8315
* 1 8148
= 8149 8317
refl 8146
law 8319
subst 8318 8145 7016 8313 8320
subst 8150 8277 8221 8316 8321
subst 8150 8221 4655 8276 8322
subst 8150 4655 3628 8220 8323
= 252 8149
= 1 2306
= 1 8148
subst 8327 8145 1884 1760 8311
refl 1884
law 8329
subst 8326 1884 8145 8328 8330
subst 8325 8145 1884 8331 8320
subst 8144 8146 3628 8324 8332
refl 2281
law 8334
subst 8143 2281 3628 8333 8335
subst 8142 3628 2281 8336 8217
refl 4564
law 8338
subst 8141 2281 3628 8337 8339
subst 4563 4564 4546 8140 8340
mp 4547 4561 8341
subst 3631 3632 3629 4544 8342
* 726 3523
* 2168 3523
= 8345 1
* 726 51
* 726 3522
+ 8347 8348
* 2168 51
* 2168 3522
+ 8350 8351
= 8352 1
+ 726 8348
+ 2168 8351
= 8355 3301
= 8351 1
* 726 2464
+ 8347 8358
* 2168 2464
+ 8350 8360
= 8361 1
+ 726 8358
+ 2168 8360
= 8364 3301
= 8360 1
+ 8347 8347
+ 8350 8350
= 8368 1
+ 726 8347
+ 2168 8350
= 8371 3301
spec 53 726 1760
refl 8370
law 8374
subst 8372 8347 726 8373 8375
+ 1 8350
= 8368 8377
refl 8367
law 8379
subst 8378 8347 726 8373 8380
subst 8369 8370 4653 8376 8381
* 2168 275
+ 8350 3623
= 8383 8384
* 2234 8
* 2234 5
* 2234 1
+ 8387 8388
= 8386 8389
all 8390
spec 74 726 1760
spec 8391 51 8392
spec 8385 51 8393
subst 8366 8367 4653 8382 8394
refl 8363
law 8396
subst 8365 8358 4653 8395 8397
+ 1 8360
= 8361 8399
refl 8359
law 8401
subst 8400 8347 726 8373 8402
subst 8362 8363 4654 8398 8403
spec 8385 2464 8393
subst 8357 8359 4654 8404 8405
refl 8354
law 8407
subst 8356 8348 4654 8406 8408
+ 1 8351
= 8352 8410
refl 8349
law 8412
subst 8411 8347 726 8373 8413
subst 8353 8354 4655 8409 8414
spec 8385 3522 8393
subst 8346 8349 4655 8415 8416
= 3626 3623
* 726 367
refl 8419
law 8420
subst 8418 367 3523 3591 8421
subst 3627 8344 4655 8417 8422
subst 3627 4655 3628 8220 8423
subst 3627 3628 3629 8343 8424
subst 3625 367 208 1760 8425
mp 3608 3622 8426
mp 3605 1760 8427
intro 8428
gen 8429
mp 3508 3604 8430
intro 8431
dne 8432
refl 260
law 8434
subst 3505 260 3455 8433 8435
mp 3456 3504 8436
v n9
= 8438 1633
+ 2306 252
= 8440 250
= 1884 304
imp 8442 1638
imp 8443 89
imp 8444 89
imp 8441 8445
imp 8446 89
imp 8447 89
imp 8439 8448
imp 8449 89
imp 8450 89
all 8451
imp 8452 89
imp 8453 89
all 8454
imp 8455 89
v n10
= 8457 1633
+ 8438 252
= 8459 250
= 2306 304
imp 8461 1638
imp 8462 89
imp 8463 89
imp 8460 8464
imp 8465 89
imp 8466 89
imp 8458 8467
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
all 8473
imp 8474 89
* 338 70
= 8438 8476
= 8440 249
+ 249 252
= 1884 8479
imp 1456 89
imp 8480 8481
imp 8482 89
imp 8483 89
imp 8478 8484
imp 8485 89
imp 8486 89
imp 8477 8487
imp 8488 89
imp 8489 89
all 8490
imp 8491 89
spec 8473 5 1760
spec 8490 1 1760
= 8438 1
* 338 688
+ 8496 0
= 8497 1
* 338 69
= 353 8499
= 1 69
= 3306 2234
imp 8502 89
all 8503
imp 8504 89
* 3008 3008
= 3335 8506
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 8505 8511
imp 8512 89
* 69 69
+ 8514 1
= 8515 2234
imp 8516 89
all 8517
imp 8518 89
s 69
* 8520 8520
= 3335 8521
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
imp 8519 8526
imp 8527 89
* 1137 1137
+ 8529 1
= 8530 2281
imp 8531 89
all 8532
imp 8533 89
s 2281
+ 8535 1
* 3255 3255
= 8536 8537
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
imp 8534 8542
imp 8543 89
= 881 2281
imp 8545 89
all 8546
imp 8547 89
= 8536 875
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
imp 8548 8553
imp 8554 89
= 69 1
imp 8555 8556
imp 8544 8557
= 971 2307
imp 8559 89
all 8560
imp 8561 89
s 2307
+ 8563 1
= 8564 1594
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
imp 8562 8569
imp 8570 89
= 881 2307
imp 8572 89
all 8573
imp 8574 89
= 8564 875
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
imp 8575 8580
imp 8581 89
imp 8582 119
imp 8571 8583
all 8584
spec 1605 2168 1760
spec 8585 59 8586
spec 8558 529 8587
= 8530 5
imp 8589 89
all 8590
imp 8591 89
= 7 8537
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
imp 8592 8597
imp 8598 89
* 59 59
= 8514 1
* 250 252
* 249 250
= 8603 1
* 3437 252
* 3458 250
= 8606 1
= 1 2234
* 3458 127
= 2234 8609
* 8609 208
= 3615 8611
* 2281 208
* 3480 142
* 8614 208
= 8613 8615
= 2281 8614
imp 8616 8617
* 2307 208
= 8619 236
= 2307 5
imp 8620 8621
all 8622
spec 244 2234 1760
spec 8623 8609 8624
spec 8618 1 8625
* 2281 1
* 8614 1
= 8627 8628
* 2281 367
= 8630 1
* 8609 367
* 367 2281
= 8633 1
* 367 8609
* 367 8614
= 8636 1
+ 3825 3825
+ 3825 8638
+ 3825 8639
+ 3746 8640
+ 3746 8641
+ 3746 8642
+ 3746 8643
+ 127 8644
+ 127 8645
+ 127 8646
+ 127 8647
* 8614 367
= 1 8649
= 8649 1
+ 3746 3825
+ 127 8652
* 8653 3523
* 142 529
* 142 688
+ 8655 8656
+ 142 8657
* 8658 3523
= 8659 1
+ 127 7012
+ 127 8661
+ 8662 8644
+ 142 7016
+ 142 8664
+ 8656 8656
+ 8656 8666
+ 8656 8667
+ 8655 8668
+ 8655 8669
+ 8655 8670
+ 8655 8671
+ 8665 8672
= 8673 1
+ 8661 8644
+ 127 8675
+ 8664 8672
+ 142 8677
= 8678 143
= 8677 1
+ 7012 8644
+ 127 8681
+ 7016 8672
+ 142 8683
= 8684 143
spec 7121 8644 7122
refl 8682
law 8687
subst 8685 8681 8646 8686 8688
+ 8664 1
+ 142 7119
= 8690 8691
spec 6369 7012 6370
spec 8692 8644 8693
subst 8680 8682 8647 8689 8694
refl 8676
law 8696
subst 8679 8675 8647 8695 8697
+ 8665 1
+ 142 8690
= 8699 8700
spec 6369 8661 6370
spec 8701 8644 8702
subst 8674 8676 8648 8698 8703
* 127 3523
* 8652 3523
+ 8705 8706
* 142 3523
* 8657 3523
+ 8708 8709
= 8710 1
+ 8662 8706
+ 8665 8709
= 8713 8699
= 8709 1
+ 3746 3746
+ 3746 8716
+ 3746 8717
+ 8718 8640
+ 8655 8655
+ 8655 8720
+ 8655 8721
+ 8722 8668
= 8723 1
+ 8717 8640
+ 3746 8725
+ 8721 8668
+ 8655 8727
+ 8655 1
= 8728 8729
= 8727 1
+ 8716 8640
+ 3746 8732
+ 8720 8668
+ 8655 8734
= 8735 8729
+ 8720 1
+ 8655 8729
= 8737 8738
* 529 688
+ 8740 5
+ 8741 1
+ 8740 8
= 8742 8743
all 8744
spec 23 3746 1760
spec 8745 3746 8746
spec 8739 8640 8747
refl 8733
law 8749
subst 8736 8732 8642 8748 8750
+ 8721 1
+ 8655 8737
= 8752 8753
spec 8745 8716 8746
spec 8754 8640 8755
subst 8731 8733 8643 8751 8756
refl 8726
law 8758
subst 8730 8725 8643 8757 8759
+ 8722 1
+ 8655 8752
= 8761 8762
spec 8745 8717 8746
spec 8763 8640 8764
subst 8724 8726 8644 8760 8765
* 3746 3523
* 3825 3523
+ 8767 8768
* 8655 3523
* 8656 3523
+ 8770 8771
= 8772 1
+ 8718 8768
+ 8722 8771
= 8775 8761
= 8771 1
* 3825 51
* 3825 3522
+ 8778 8779
* 8656 51
* 8656 3522
+ 8781 8782
= 8783 1
+ 3825 8779
+ 8656 8782
+ 8656 1
= 8786 8787
= 8782 1
* 3825 2464
+ 8778 8790
* 8656 2464
+ 8781 8792
= 8793 1
+ 3825 8790
+ 8656 8792
= 8796 8787
= 8792 1
+ 8778 8778
+ 8781 8781
= 8800 1
+ 3825 8778
+ 8656 8781
= 8803 8787
spec 53 3825 1760
refl 8802
law 8806
subst 8804 8778 3825 8805 8807
+ 1 8781
= 8800 8809
refl 8799
law 8811
subst 8810 8778 3825 8805 8812
subst 8801 8802 8638 8808 8813
* 8656 275
* 8656 1
+ 8781 8816
= 8815 8817
* 529 1884
* 8819 8
* 8819 5
* 8819 1
+ 8821 8822
= 8820 8823
all 8824
spec 74 3825 1760
spec 8825 51 8826
spec 8818 51 8827
subst 8798 8799 8638 8814 8828
refl 8795
law 8830
subst 8797 8790 8638 8829 8831
+ 1 8792
= 8793 8833
refl 8791
law 8835
subst 8834 8778 3825 8805 8836
subst 8794 8795 8639 8832 8837
spec 8818 2464 8827
subst 8789 8791 8639 8838 8839
refl 8785
law 8841
subst 8788 8779 8639 8840 8842
+ 1 8782
= 8783 8844
refl 8780
law 8846
subst 8845 8778 3825 8805 8847
subst 8784 8785 8640 8843 8848
spec 8818 3522 8827
subst 8777 8780 8640 8849 8850
refl 8774
law 8852
subst 8776 8768 8640 8851 8853
+ 1 8771
= 8772 8855
= 8770 1
* 3746 51
* 3746 3522
+ 8858 8859
* 8655 51
* 8655 3522
+ 8861 8862
= 8863 1
+ 3746 8859
+ 8655 8862
= 8866 8729
= 8862 1
* 3746 2464
+ 8858 8869
* 8655 2464
+ 8861 8871
= 8872 1
+ 3746 8869
+ 8655 8871
= 8875 8729
= 8871 1
+ 8858 8858
+ 8861 8861
= 8879 1
+ 3746 8858
+ 8655 8861
= 8882 8729
spec 53 3746 1760
refl 8881
law 8885
subst 8883 8858 3746 8884 8886
+ 1 8861
= 8879 8888
refl 8878
law 8890
subst 8889 8858 3746 8884 8891
subst 8880 8881 8716 8887 8892
* 8655 275
* 8655 1
+ 8861 8895
= 8894 8896
* 8740 8
* 8740 5
* 8740 1
+ 8899 8900
= 8898 8901
all 8902
spec 74 3746 1760
spec 8903 51 8904
spec 8897 51 8905
subst 8877 8878 8716 8893 8906
refl 8874
law 8908
subst 8876 8869 8716 8907 8909
+ 1 8871
= 8872 8911
refl 8870
law 8913
subst 8912 8858 3746 8884 8914
subst 8873 8874 8717 8910 8915
spec 8897 2464 8905
subst 8868 8870 8717 8916 8917
refl 8865
law 8919
subst 8867 8859 8717 8918 8920
+ 1 8862
= 8863 8922
refl 8860
law 8924
subst 8923 8858 3746 8884 8925
subst 8864 8865 8718 8921 8926
spec 8897 3522 8905
subst 8857 8860 8718 8927 8928
refl 8769
law 8930
subst 8856 8767 8718 8929 8931
subst 8773 8774 8719 8854 8932
* 8657 1
+ 8895 8816
= 8934 8935
* 8741 1
+ 8900 59
= 8937 8938
all 8939
spec 80 3746 1760
spec 8940 3825 8941
spec 8936 3523 8942
subst 8715 8769 8719 8933 8943
subst 8715 8719 8644 8766 8944
refl 8712
law 8946
subst 8714 8706 8644 8945 8947
+ 1 8709
= 8710 8949
= 8708 1
* 127 3522
+ 1870 8952
* 142 3522
+ 1836 8954
= 8955 1
+ 127 8952
+ 142 8954
= 8958 143
= 8954 1
* 127 2464
+ 1870 8961
* 142 2464
+ 1836 8963
= 8964 1
+ 127 8961
+ 142 8963
= 8967 143
= 8963 1
+ 1870 1870
+ 1836 1836
= 8971 1
+ 127 1870
+ 142 1836
= 8974 143
refl 8973
law 8976
subst 8975 1870 127 1872 8977
+ 1 1836
= 8971 8979
refl 8970
law 8981
subst 8980 1870 127 1872 8982
subst 8972 8973 7012 8978 8983
spec 7280 51 7281
subst 8969 8970 7012 8984 8985
refl 8966
law 8987
subst 8968 8961 7012 8986 8988
+ 1 8963
= 8964 8990
refl 8962
law 8992
subst 8991 1870 127 1872 8993
subst 8965 8966 8661 8989 8994
spec 7280 2464 7281
subst 8960 8962 8661 8995 8996
refl 8957
law 8998
subst 8959 8952 8661 8997 8999
+ 1 8954
= 8955 9001
refl 8953
law 9003
subst 9002 1870 127 1872 9004
subst 8956 8957 8662 9000 9005
spec 7280 3522 7281
subst 8951 8953 8662 9006 9007
refl 8707
law 9009
subst 8950 8705 8662 9008 9010
subst 8711 8712 8663 8948 9011
* 8658 1
+ 558 8934
= 9013 9014
spec 7056 8652 7057
spec 9015 3523 9016
subst 8660 8707 8663 9012 9017
subst 8660 8663 8648 8704 9018
* 8653 367
* 8658 367
= 9021 9013
refl 9020
law 9023
subst 9022 367 3523 3591 9024
= 8649 4017
= 8614 1
+ 142 529
+ 51 9028
* 9029 127
+ 529 688
+ 51 9031
* 9032 142
= 9033 1
* 9028 127
+ 7311 9035
* 9031 142
+ 7313 9037
= 9038 1
+ 127 9035
+ 142 9037
= 9041 143
= 9037 1
+ 1189 1419
* 529 142
* 688 142
+ 9045 9046
= 9047 1
+ 3746 1419
+ 8655 9046
= 9050 8729
spec 2783 127 2784
refl 9049
law 9053
subst 9051 1419 3825 9052 9054
+ 1 9046
= 9047 9056
= 533 2755
spec 66 142 1760
spec 9058 127 9059
refl 9044
law 9061
subst 9057 1189 3746 9060 9062
subst 9048 9049 8652 9055 9063
* 9031 1
+ 533 691
= 9065 9066
spec 8271 529 8272
spec 9067 127 9068
subst 9043 9044 8652 9064 9069
refl 9040
law 9071
subst 9042 9035 8652 9070 9072
+ 1 9037
= 9038 9074
refl 9036
law 9076
subst 9075 7311 127 7319 9077
subst 9039 9040 8653 9073 9078
* 9032 1
+ 55 9065
= 9080 9081
spec 3130 9028 3131
spec 9082 127 9083
subst 9034 9036 8653 9079 9084
= 8614 4040
= 3480 1
+ 9028 51
+ 9031 51
= 9089 1
+ 51 529
+ 142 9091
+ 529 275
+ 51 2854
= 9093 9094
+ 688 8
+ 5 2997
= 9096 9097
all 9098
spec 34 142 1760
spec 9099 51 9100
spec 9095 529 9101
+ 529 51
+ 142 9103
+ 688 51
+ 529 9105
= 9106 2854
+ 1 688
= 2997 9108
spec 15 529 1760
spec 9109 51 9110
refl 9104
law 9112
subst 9107 9103 9091 9111 9113
+ 9031 1
+ 529 2997
= 9115 9116
+ 8267 1
= 9118 9096
all 9119
spec 23 142 1760
spec 9120 529 9121
spec 9117 51 9122
subst 9090 9104 9092 9114 9123
subst 9090 9092 9029 9102 9124
= 3480 4106
spec 9109 142 9110
refl 3458
law 9128
subst 9126 3457 9028 9127 9129
subst 9087 9088 9029 9125 9130
refl 8609
law 9132
subst 9086 3458 9029 9131 9133
subst 9027 9030 8653 9085 9134
refl 8632
law 9136
subst 9026 8609 8653 9135 9137
subst 8651 9020 8654 9025 9138
subst 8651 8654 8648 9019 9139
subst 8650 8632 8648 9140 9137
* 3523 8653
* 3523 8658
= 9143 1
+ 3746 8639
+ 3746 9145
+ 3746 9146
+ 127 9147
+ 127 9148
+ 127 9149
+ 8653 9150
+ 8655 8667
+ 8655 9152
+ 8655 9153
+ 142 9154
+ 142 9155
+ 142 9156
+ 8658 9157
= 9158 1
+ 8652 9150
+ 127 9160
+ 8657 9157
+ 142 9162
= 9163 143
= 9162 1
+ 127 8643
+ 127 9166
+ 127 9167
+ 3746 9168
+ 142 8671
+ 142 9170
+ 142 9171
+ 8655 9172
= 9173 1
+ 3746 9167
+ 127 9175
+ 8655 9171
+ 142 9177
= 9178 143
= 9177 1
+ 3746 9166
+ 127 9181
+ 8655 9170
+ 142 9183
= 9184 143
+ 8655 143
+ 142 8729
= 9186 9187
+ 8740 1
+ 5 9189
= 8743 9190
all 9191
spec 34 3746 1760
spec 9192 127 9193
spec 9188 8643 9194
refl 9182
law 9196
subst 9185 9181 8645 9195 9197
spec 9188 9166 9194
subst 9180 9182 8646 9198 9199
refl 9176
law 9201
subst 9179 9175 8646 9200 9202
spec 9188 9167 9194
subst 9174 9176 8647 9203 9204
+ 3825 9150
+ 3746 9206
+ 8656 9157
+ 8655 9208
= 9209 8729
= 9208 1
+ 3825 9149
+ 127 9212
+ 8656 9156
+ 142 9214
= 9215 143
= 9214 1
+ 3825 9148
+ 127 9218
+ 8656 9155
+ 142 9220
= 9221 143
= 9220 1
+ 3825 9147
+ 127 9224
+ 8656 9154
+ 142 9226
= 9227 143
= 9226 1
+ 3825 9146
+ 3746 9230
+ 8656 9153
+ 8655 9232
= 9233 8729
= 9232 1
+ 3825 9145
+ 3746 9236
+ 8656 9152
+ 8655 9238
= 9239 8729
+ 8656 8729
+ 8655 8787
= 9241 9242
+ 8819 8
+ 8819 1
+ 5 9245
= 9244 9246
all 9247
spec 34 3825 1760
spec 9248 3746 9249
spec 9243 8639 9250
refl 9237
law 9252
subst 9240 9236 8641 9251 9253
spec 9243 9145 9250
subst 9235 9237 8642 9254 9255
refl 9231
law 9257
subst 9234 9230 8642 9256 9258
spec 9243 9146 9250
subst 9229 9231 8643 9259 9260
refl 9225
law 9262
subst 9228 9224 8643 9261 9263
+ 8656 143
+ 142 8787
= 9265 9266
spec 9248 127 9249
spec 9267 9147 9268
subst 9223 9225 9166 9264 9269
refl 9219
law 9271
subst 9222 9218 9166 9270 9272
spec 9267 9148 9268
subst 9217 9219 9167 9273 9274
refl 9213
law 9276
subst 9216 9212 9167 9275 9277
spec 9267 9149 9268
subst 9211 9213 9168 9278 9279
refl 9207
law 9281
subst 9210 9206 9168 9280 9282
+ 8657 1
= 9284 9242
spec 8745 3825 8746
spec 9285 9150 9286
subst 9165 9207 9169 9283 9287
subst 9165 9169 8647 9205 9288
refl 9161
law 9290
subst 9164 9160 8647 9289 9291
+ 8658 1
+ 142 9284
= 9293 9294
spec 6369 8652 6370
spec 9295 9150 9296
subst 9159 9161 8648 9292 9297
* 51 8653
* 3522 8653
+ 9299 9300
* 51 8658
* 3522 8658
+ 9302 9303
= 9304 1
+ 8653 9300
+ 8658 9303
= 9307 9293
= 9303 1
+ 3746 8638
+ 3746 9310
+ 127 9311
+ 127 9312
+ 8653 9313
+ 8655 8666
+ 8655 9315
+ 142 9316
+ 142 9317
+ 8658 9318
= 9319 1
+ 8652 9313
+ 127 9321
+ 8657 9318
+ 142 9323
= 9324 143
= 9323 1
+ 127 9146
+ 127 9327
+ 3746 9328
+ 142 9153
+ 142 9330
+ 8655 9331
= 9332 1
+ 3746 9327
+ 127 9334
+ 8655 9330
+ 142 9336
= 9337 143
spec 9188 9146 9194
refl 9335
law 9340
subst 9338 9334 9148 9339 9341
spec 9188 9327 9194
subst 9333 9335 9149 9342 9343
+ 3825 9313
+ 3746 9345
+ 8656 9318
+ 8655 9347
= 9348 8729
= 9347 1
+ 3825 9312
+ 127 9351
+ 8656 9317
+ 142 9353
= 9354 143
= 9353 1
+ 3825 9311
+ 127 9357
+ 8656 9316
+ 142 9359
= 9360 143
= 9359 1
+ 3825 9310
+ 3746 9363
+ 8656 9315
+ 8655 9365
= 9366 8729
spec 9243 8638 9250
refl 9364
law 9369
subst 9367 9363 9145 9368 9370
spec 9243 9310 9250
subst 9362 9364 9146 9371 9372
refl 9358
law 9374
subst 9361 9357 9146 9373 9375
spec 9267 9311 9268
subst 9356 9358 9327 9376 9377
refl 9352
law 9379
subst 9355 9351 9327 9378 9380
spec 9267 9312 9268
subst 9350 9352 9328 9381 9382
refl 9346
law 9384
subst 9349 9345 9328 9383 9385
spec 9285 9313 9286
subst 9326 9346 9329 9386 9387
subst 9326 9329 9149 9344 9388
refl 9322
law 9390
subst 9325 9321 9149 9389 9391
spec 9295 9313 9296
subst 9320 9322 9150 9392 9393
* 2464 8653
+ 9299 9395
* 2464 8658
+ 9302 9397
= 9398 1
+ 8653 9395
+ 8658 9397
= 9401 9293
= 9397 1
+ 8653 8653
+ 8658 8658
= 9405 1
+ 8652 8653
+ 127 9407
+ 8657 8658
+ 142 9409
= 9410 143
= 9409 1
+ 127 9310
+ 3746 9413
spec 9188 9310 9194
+ 3825 8653
+ 3746 9416
+ 8656 8658
+ 8655 9418
= 9419 8729
= 9418 1
+ 3825 8652
+ 127 9422
+ 8656 8657
+ 142 9424
= 9425 143
spec 9243 3825 9250
refl 9423
law 9428
subst 9426 9422 9310 9427 9429
spec 9267 8652 9268
subst 9421 9423 9413 9430 9431
refl 9417
law 9433
subst 9420 9416 9413 9432 9434
spec 9285 8653 9286
subst 9412 9417 9414 9435 9436
subst 9412 9414 9312 9415 9437
refl 9408
law 9439
subst 9411 9407 9312 9438 9440
spec 9295 8653 9296
subst 9406 9408 9313 9441 9442
+ 9299 9299
+ 9302 9302
= 9445 1
+ 8653 9299
+ 8658 9302
= 9448 9293
= 9302 1
* 51 8652
+ 7311 9451
* 51 8657
+ 7313 9453
= 9454 1
+ 127 9451
+ 142 9453
= 9457 143
= 9453 1
* 51 3746
* 51 3825
+ 9460 9461
* 51 8655
* 51 8656
+ 9463 9464
= 9465 1
+ 3746 9461
+ 8655 9464
= 9468 8729
spec 56 3825 1760
refl 9467
law 9471
subst 9469 9461 3825 9470 9472
+ 1 9464
= 9465 9474
spec 56 3746 1760
refl 9462
law 9477
subst 9475 9460 3746 9476 9478
subst 9466 9467 8652 9473 9479
* 51 8729
+ 9463 55
= 9481 9482
spec 4467 3746 4468
spec 9483 3825 9484
subst 9459 9462 8652 9480 9485
refl 9456
law 9487
subst 9458 9451 8652 9486 9488
+ 1 9453
= 9454 9490
refl 9452
law 9492
subst 9491 7311 127 7319 9493
subst 9455 9456 8653 9489 9494
spec 7331 8652 7332
subst 9450 9452 8653 9495 9496
refl 9447
law 9498
subst 9449 9299 8653 9497 9499
+ 1 9302
= 9445 9501
refl 9444
law 9503
subst 9502 9299 8653 9497 9504
subst 9446 9447 9404 9500 9505
spec 3125 8653 3132
subst 9403 9444 9404 9506 9507
subst 9403 9404 9313 9443 9508
refl 9400
law 9510
subst 9402 9395 9313 9509 9511
+ 1 9397
= 9398 9513
refl 9396
law 9515
subst 9514 9299 8653 9497 9516
subst 9399 9400 9314 9512 9517
spec 4510 8653 4511
subst 9309 9396 9314 9518 9519
subst 9309 9314 9150 9394 9520
refl 9306
law 9522
subst 9308 9300 9150 9521 9523
+ 1 9303
= 9304 9525
refl 9301
law 9527
subst 9526 9299 8653 9497 9528
subst 9305 9306 9151 9524 9529
spec 4526 8653 4527
subst 9144 9301 9151 9530 9531
subst 9144 9151 8648 9298 9532
* 3523 8609
* 3523 8614
= 9535 4524
refl 9534
law 9537
subst 9536 8609 8653 9135 9538
* 1 8614
= 8636 9540
refl 8635
law 9542
subst 9541 367 3523 3591 9543
subst 8637 9534 9142 9539 9544
subst 8637 9142 8648 9533 9545
subst 8637 8648 8632 9141 9546
+ 2307 4553
+ 2307 8635
= 9548 9549
+ 1 8633
+ 1 8636
= 9551 9552
= 8633 8636
imp 9553 9554
* 367 2307
+ 1 9556
= 9557 13
= 9556 5
imp 9558 9559
all 9560
spec 46 4553 1760
spec 9561 8635 9562
spec 9555 2307 9563
* 8438 8438
+ 9565 8633
= 9566 1
+ 2307 9565
* 8457 8457
+ 9565 9569
= 9570 1
+ 9565 2307
+ 9569 9565
= 9573 1
+ 8147 51
* 9575 9575
= 9576 1
* 338 709
+ 9578 51
* 9579 9579
+ 688 142
* 338 9581
+ 9582 51
* 9583 9583
= 9584 1
+ 529 709
+ 9586 51
* 9587 127
* 367 9588
+ 9576 9589
+ 688 9581
+ 9591 51
* 9592 142
* 367 9593
+ 252 9594
+ 9565 8636
= 9595 9596
+ 8496 51
= 1 9598
refl 9575
law 9600
subst 9599 9575 2306 1760 9601
+ 2997 51
* 9603 142
* 367 9604
+ 9565 9605
= 9606 9596
= 1 9581
refl 709
law 9609
subst 9608 709 142 1760 9610
refl 9549
law 9612
subst 9607 142 709 9611 9613
subst 9597 2306 9575 9602 9614
+ 2168 8226
+ 2168 9616
+ 529 9617
+ 529 9618
+ 529 9619
+ 529 9620
+ 3825 9621
+ 3825 9622
+ 3825 9623
+ 3825 9624
+ 3825 9625
+ 3825 9626
+ 3825 9627
+ 3825 9628
+ 260 9629
+ 260 9630
+ 260 9631
+ 260 9632
+ 127 9633
+ 127 9634
+ 127 9635
+ 127 9636
+ 51 9637
* 9598 9598
+ 9639 9594
= 1 9640
= 9640 1
+ 51 9621
+ 3825 8640
+ 3825 9644
+ 3825 9645
+ 3825 9646
+ 260 9647
+ 260 9648
+ 260 9649
+ 260 9650
+ 127 9651
+ 127 9652
+ 127 9653
+ 127 9654
+ 9643 9655
+ 2234 2234
+ 2234 9657
+ 2234 9658
+ 688 9659
+ 688 9660
+ 688 9661
+ 688 9662
+ 51 9663
+ 8656 8668
+ 8656 9665
+ 8656 9666
+ 8656 9667
+ 726 9668
+ 726 9669
+ 726 9670
+ 726 9671
+ 142 9672
+ 142 9673
+ 142 9674
+ 142 9675
+ 9664 9676
= 9677 1
+ 9621 9655
+ 51 9679
+ 9663 9676
+ 51 9681
= 9682 275
= 9681 1
+ 3825 9620
+ 3825 9685
+ 3825 9686
+ 3825 9687
+ 3825 9688
+ 3825 9689
+ 3825 9690
+ 3825 9691
+ 260 9692
+ 260 9693
+ 260 9694
+ 260 9695
+ 127 9696
+ 127 9697
+ 127 9698
+ 127 9699
+ 529 9700
+ 8656 9662
+ 8656 9702
+ 8656 9703
+ 8656 9704
+ 8656 9705
+ 8656 9706
+ 8656 9707
+ 8656 9708
+ 726 9709
+ 726 9710
+ 726 9711
+ 726 9712
+ 142 9713
+ 142 9714
+ 142 9715
+ 142 9716
+ 688 9717
= 9718 1
+ 529 9699
+ 127 9720
+ 688 9716
+ 142 9722
= 9723 143
= 9722 1
+ 529 9698
+ 127 9726
+ 688 9715
+ 142 9728
= 9729 143
= 9728 1
+ 529 9697
+ 127 9732
+ 688 9714
+ 142 9734
= 9735 143
= 9734 1
+ 529 9696
+ 127 9738
+ 688 9713
+ 142 9740
= 9741 143
= 9740 1
+ 529 9695
+ 260 9744
+ 688 9712
+ 726 9746
= 9747 3286
= 9746 1
+ 529 9694
+ 260 9750
+ 688 9711
+ 726 9752
= 9753 3286
= 9752 1
+ 529 9693
+ 260 9756
+ 688 9710
+ 726 9758
= 9759 3286
= 9758 1
+ 529 9692
+ 260 9762
+ 688 9709
+ 726 9764
= 9765 3286
= 9764 1
+ 529 9691
+ 3825 9768
+ 688 9708
+ 8656 9770
= 9771 8787
= 9770 1
+ 529 9690
+ 3825 9774
+ 688 9707
+ 8656 9776
= 9777 8787
= 9776 1
+ 529 9689
+ 3825 9780
+ 688 9706
+ 8656 9782
= 9783 8787
= 9782 1
+ 529 9688
+ 3825 9786
+ 688 9705
+ 8656 9788
= 9789 8787
= 9788 1
+ 529 9687
+ 3825 9792
+ 688 9704
+ 8656 9794
= 9795 8787
= 9794 1
+ 529 9686
+ 3825 9798
+ 688 9703
+ 8656 9800
= 9801 8787
= 9800 1
+ 529 9685
+ 3825 9804
+ 688 9702
+ 8656 9806
= 9807 8787
+ 688 8787
+ 8656 2997
= 9809 9810
+ 1884 8
+ 1884 1
+ 5 9813
= 9812 9814
all 9815
spec 34 529 1760
spec 9816 3825 9817
spec 9811 9620 9818
refl 9805
law 9820
subst 9808 9804 9622 9819 9821
spec 9811 9685 9818
subst 9803 9805 9623 9822 9823
refl 9799
law 9825
subst 9802 9798 9623 9824 9826
spec 9811 9686 9818
subst 9797 9799 9624 9827 9828
refl 9793
law 9830
subst 9796 9792 9624 9829 9831
spec 9811 9687 9818
subst 9791 9793 9625 9832 9833
refl 9787
law 9835
subst 9790 9786 9625 9834 9836
spec 9811 9688 9818
subst 9785 9787 9626 9837 9838
refl 9781
law 9840
subst 9784 9780 9626 9839 9841
spec 9811 9689 9818
subst 9779 9781 9627 9842 9843
refl 9775
law 9845
subst 9778 9774 9627 9844 9846
spec 9811 9690 9818
subst 9773 9775 9628 9847 9848
refl 9769
law 9850
subst 9772 9768 9628 9849 9851
spec 9811 9691 9818
subst 9767 9769 9629 9852 9853
refl 9763
law 9855
subst 9766 9762 9629 9854 9856
+ 688 3286
+ 726 2997
= 9858 9859
spec 9816 260 9817
spec 9860 9692 9861
subst 9761 9763 9630 9857 9862
refl 9757
law 9864
subst 9760 9756 9630 9863 9865
spec 9860 9693 9861
subst 9755 9757 9631 9866 9867
refl 9751
law 9869
subst 9754 9750 9631 9868 9870
spec 9860 9694 9861
subst 9749 9751 9632 9871 9872
refl 9745
law 9874
subst 9748 9744 9632 9873 9875
spec 9860 9695 9861
subst 9743 9745 9633 9876 9877
refl 9739
law 9879
subst 9742 9738 9633 9878 9880
+ 688 143
+ 142 2997
= 9882 9883
spec 9816 127 9817
spec 9884 9696 9885
subst 9737 9739 9634 9881 9886
refl 9733
law 9888
subst 9736 9732 9634 9887 9889
spec 9884 9697 9885
subst 9731 9733 9635 9890 9891
refl 9727
law 9893
subst 9730 9726 9635 9892 9894
spec 9884 9698 9885
subst 9725 9727 9636 9895 9896
refl 9721
law 9898
subst 9724 9720 9636 9897 9899
spec 9884 9699 9885
subst 9719 9721 9637 9900 9901
+ 9620 9655
+ 529 9903
+ 9662 9676
+ 688 9905
= 9906 2997
= 9905 1
+ 3825 9619
+ 3825 9909
+ 3825 9910
+ 3825 9911
+ 3825 9912
+ 3825 9913
+ 3825 9914
+ 3825 9915
+ 260 9916
+ 260 9917
+ 260 9918
+ 260 9919
+ 127 9920
+ 127 9921
+ 127 9922
+ 127 9923
+ 529 9924
+ 8656 9661
+ 8656 9926
+ 8656 9927
+ 8656 9928
+ 8656 9929
+ 8656 9930
+ 8656 9931
+ 8656 9932
+ 726 9933
+ 726 9934
+ 726 9935
+ 726 9936
+ 142 9937
+ 142 9938
+ 142 9939
+ 142 9940
+ 688 9941
= 9942 1
+ 529 9923
+ 127 9944
+ 688 9940
+ 142 9946
= 9947 143
= 9946 1
+ 529 9922
+ 127 9950
+ 688 9939
+ 142 9952
= 9953 143
= 9952 1
+ 529 9921
+ 127 9956
+ 688 9938
+ 142 9958
= 9959 143
= 9958 1
+ 529 9920
+ 127 9962
+ 688 9937
+ 142 9964
= 9965 143
= 9964 1
+ 529 9919
+ 260 9968
+ 688 9936
+ 726 9970
= 9971 3286
= 9970 1
+ 529 9918
+ 260 9974
+ 688 9935
+ 726 9976
= 9977 3286
= 9976 1
+ 529 9917
+ 260 9980
+ 688 9934
+ 726 9982
= 9983 3286
= 9982 1
+ 529 9916
+ 260 9986
+ 688 9933
+ 726 9988
= 9989 3286
= 9988 1
+ 529 9915
+ 3825 9992
+ 688 9932
+ 8656 9994
= 9995 8787
= 9994 1
+ 529 9914
+ 3825 9998
+ 688 9931
+ 8656 10000
= 10001 8787
= 10000 1
+ 529 9913
+ 3825 10004
+ 688 9930
+ 8656 10006
= 10007 8787
= 10006 1
+ 529 9912
+ 3825 10010
+ 688 9929
+ 8656 10012
= 10013 8787
= 10012 1
+ 529 9911
+ 3825 10016
+ 688 9928
+ 8656 10018
= 10019 8787
= 10018 1
+ 529 9910
+ 3825 10022
+ 688 9927
+ 8656 10024
= 10025 8787
= 10024 1
+ 529 9909
+ 3825 10028
+ 688 9926
+ 8656 10030
= 10031 8787
spec 9811 9619 9818
refl 10029
law 10034
subst 10032 10028 9685 10033 10035
spec 9811 9909 9818
subst 10027 10029 9686 10036 10037
refl 10023
law 10039
subst 10026 10022 9686 10038 10040
spec 9811 9910 9818
subst 10021 10023 9687 10041 10042
refl 10017
law 10044
subst 10020 10016 9687 10043 10045
spec 9811 9911 9818
subst 10015 10017 9688 10046 10047
refl 10011
law 10049
subst 10014 10010 9688 10048 10050
spec 9811 9912 9818
subst 10009 10011 9689 10051 10052
refl 10005
law 10054
subst 10008 10004 9689 10053 10055
spec 9811 9913 9818
subst 10003 10005 9690 10056 10057
refl 9999
law 10059
subst 10002 9998 9690 10058 10060
spec 9811 9914 9818
subst 9997 9999 9691 10061 10062
refl 9993
law 10064
subst 9996 9992 9691 10063 10065
spec 9811 9915 9818
subst 9991 9993 9692 10066 10067
refl 9987
law 10069
subst 9990 9986 9692 10068 10070
spec 9860 9916 9861
subst 9985 9987 9693 10071 10072
refl 9981
law 10074
subst 9984 9980 9693 10073 10075
spec 9860 9917 9861
subst 9979 9981 9694 10076 10077
refl 9975
law 10079
subst 9978 9974 9694 10078 10080
spec 9860 9918 9861
subst 9973 9975 9695 10081 10082
refl 9969
law 10084
subst 9972 9968 9695 10083 10085
spec 9860 9919 9861
subst 9967 9969 9696 10086 10087
refl 9963
law 10089
subst 9966 9962 9696 10088 10090
spec 9884 9920 9885
subst 9961 9963 9697 10091 10092
refl 9957
law 10094
subst 9960 9956 9697 10093 10095
spec 9884 9921 9885
subst 9955 9957 9698 10096 10097
refl 9951
law 10099
subst 9954 9950 9698 10098 10100
spec 9884 9922 9885
subst 9949 9951 9699 10101 10102
refl 9945
law 10104
subst 9948 9944 9699 10103 10105
spec 9884 9923 9885
subst 9943 9945 9700 10106 10107
+ 9619 9655
+ 529 10109
+ 9661 9676
+ 688 10111
= 10112 2997
= 10111 1
+ 3825 9618
+ 3825 10115
+ 3825 10116
+ 3825 10117
+ 3825 10118
+ 3825 10119
+ 3825 10120
+ 3825 10121
+ 260 10122
+ 260 10123
+ 260 10124
+ 260 10125
+ 127 10126
+ 127 10127
+ 127 10128
+ 127 10129
+ 529 10130
+ 8656 9660
+ 8656 10132
+ 8656 10133
+ 8656 10134
+ 8656 10135
+ 8656 10136
+ 8656 10137
+ 8656 10138
+ 726 10139
+ 726 10140
+ 726 10141
+ 726 10142
+ 142 10143
+ 142 10144
+ 142 10145
+ 142 10146
+ 688 10147
= 10148 1
+ 529 10129
+ 127 10150
+ 688 10146
+ 142 10152
= 10153 143
= 10152 1
+ 529 10128
+ 127 10156
+ 688 10145
+ 142 10158
= 10159 143
= 10158 1
+ 529 10127
+ 127 10162
+ 688 10144
+ 142 10164
= 10165 143
= 10164 1
+ 529 10126
+ 127 10168
+ 688 10143
+ 142 10170
= 10171 143
= 10170 1
+ 529 10125
+ 260 10174
+ 688 10142
+ 726 10176
= 10177 3286
= 10176 1
+ 529 10124
+ 260 10180
+ 688 10141
+ 726 10182
= 10183 3286
= 10182 1
+ 529 10123
+ 260 10186
+ 688 10140
+ 726 10188
= 10189 3286
= 10188 1
+ 529 10122
+ 260 10192
+ 688 10139
+ 726 10194
= 10195 3286
= 10194 1
+ 529 10121
+ 3825 10198
+ 688 10138
+ 8656 10200
= 10201 8787
= 10200 1
+ 529 10120
+ 3825 10204
+ 688 10137
+ 8656 10206
= 10207 8787
= 10206 1
+ 529 10119
+ 3825 10210
+ 688 10136
+ 8656 10212
= 10213 8787
= 10212 1
+ 529 10118
+ 3825 10216
+ 688 10135
+ 8656 10218
= 10219 8787
= 10218 1
+ 529 10117
+ 3825 10222
+ 688 10134
+ 8656 10224
= 10225 8787
= 10224 1
+ 529 10116
+ 3825 10228
+ 688 10133
+ 8656 10230
= 10231 8787
= 10230 1
+ 529 10115
+ 3825 10234
+ 688 10132
+ 8656 10236
= 10237 8787
spec 9811 9618 9818
refl 10235
law 10240
subst 10238 10234 9909 10239 10241
spec 9811 10115 9818
subst 10233 10235 9910 10242 10243
refl 10229
law 10245
subst 10232 10228 9910 10244 10246
spec 9811 10116 9818
subst 10227 10229 9911 10247 10248
refl 10223
law 10250
subst 10226 10222 9911 10249 10251
spec 9811 10117 9818
subst 10221 10223 9912 10252 10253
refl 10217
law 10255
subst 10220 10216 9912 10254 10256
spec 9811 10118 9818
subst 10215 10217 9913 10257 10258
refl 10211
law 10260
subst 10214 10210 9913 10259 10261
spec 9811 10119 9818
subst 10209 10211 9914 10262 10263
refl 10205
law 10265
subst 10208 10204 9914 10264 10266
spec 9811 10120 9818
subst 10203 10205 9915 10267 10268
refl 10199
law 10270
subst 10202 10198 9915 10269 10271
spec 9811 10121 9818
subst 10197 10199 9916 10272 10273
refl 10193
law 10275
subst 10196 10192 9916 10274 10276
spec 9860 10122 9861
subst 10191 10193 9917 10277 10278
refl 10187
law 10280
subst 10190 10186 9917 10279 10281
spec 9860 10123 9861
subst 10185 10187 9918 10282 10283
refl 10181
law 10285
subst 10184 10180 9918 10284 10286
spec 9860 10124 9861
subst 10179 10181 9919 10287 10288
refl 10175
law 10290
subst 10178 10174 9919 10289 10291
spec 9860 10125 9861
subst 10173 10175 9920 10292 10293
refl 10169
law 10295
subst 10172 10168 9920 10294 10296
spec 9884 10126 9885
subst 10167 10169 9921 10297 10298
refl 10163
law 10300
subst 10166 10162 9921 10299 10301
spec 9884 10127 9885
subst 10161 10163 9922 10302 10303
refl 10157
law 10305
subst 10160 10156 9922 10304 10306
spec 9884 10128 9885
subst 10155 10157 9923 10307 10308
refl 10151
law 10310
subst 10154 10150 9923 10309 10311
spec 9884 10129 9885
subst 10149 10151 9924 10312 10313
+ 9618 9655
+ 529 10315
+ 9660 9676
+ 688 10317
= 10318 2997
= 10317 1
+ 3825 9617
+ 3825 10321
+ 3825 10322
+ 3825 10323
+ 3825 10324
+ 3825 10325
+ 3825 10326
+ 3825 10327
+ 260 10328
+ 260 10329
+ 260 10330
+ 260 10331
+ 127 10332
+ 127 10333
+ 127 10334
+ 127 10335
+ 529 10336
+ 8656 9659
+ 8656 10338
+ 8656 10339
+ 8656 10340
+ 8656 10341
+ 8656 10342
+ 8656 10343
+ 8656 10344
+ 726 10345
+ 726 10346
+ 726 10347
+ 726 10348
+ 142 10349
+ 142 10350
+ 142 10351
+ 142 10352
+ 688 10353
= 10354 1
+ 529 10335
+ 127 10356
+ 688 10352
+ 142 10358
= 10359 143
= 10358 1
+ 529 10334
+ 127 10362
+ 688 10351
+ 142 10364
= 10365 143
= 10364 1
+ 529 10333
+ 127 10368
+ 688 10350
+ 142 10370
= 10371 143
= 10370 1
+ 529 10332
+ 127 10374
+ 688 10349
+ 142 10376
= 10377 143
= 10376 1
+ 529 10331
+ 260 10380
+ 688 10348
+ 726 10382
= 10383 3286
= 10382 1
+ 529 10330
+ 260 10386
+ 688 10347
+ 726 10388
= 10389 3286
= 10388 1
+ 529 10329
+ 260 10392
+ 688 10346
+ 726 10394
= 10395 3286
= 10394 1
+ 529 10328
+ 260 10398
+ 688 10345
+ 726 10400
= 10401 3286
= 10400 1
+ 529 10327
+ 3825 10404
+ 688 10344
+ 8656 10406
= 10407 8787
= 10406 1
+ 529 10326
+ 3825 10410
+ 688 10343
+ 8656 10412
= 10413 8787
= 10412 1
+ 529 10325
+ 3825 10416
+ 688 10342
+ 8656 10418
= 10419 8787
= 10418 1
+ 529 10324
+ 3825 10422
+ 688 10341
+ 8656 10424
= 10425 8787
= 10424 1
+ 529 10323
+ 3825 10428
+ 688 10340
+ 8656 10430
= 10431 8787
= 10430 1
+ 529 10322
+ 3825 10434
+ 688 10339
+ 8656 10436
= 10437 8787
= 10436 1
+ 529 10321
+ 3825 10440
+ 688 10338
+ 8656 10442
= 10443 8787
spec 9811 9617 9818
refl 10441
law 10446
subst 10444 10440 10115 10445 10447
spec 9811 10321 9818
subst 10439 10441 10116 10448 10449
refl 10435
law 10451
subst 10438 10434 10116 10450 10452
spec 9811 10322 9818
subst 10433 10435 10117 10453 10454
refl 10429
law 10456
subst 10432 10428 10117 10455 10457
spec 9811 10323 9818
subst 10427 10429 10118 10458 10459
refl 10423
law 10461
subst 10426 10422 10118 10460 10462
spec 9811 10324 9818
subst 10421 10423 10119 10463 10464
refl 10417
law 10466
subst 10420 10416 10119 10465 10467
spec 9811 10325 9818
subst 10415 10417 10120 10468 10469
refl 10411
law 10471
subst 10414 10410 10120 10470 10472
spec 9811 10326 9818
subst 10409 10411 10121 10473 10474
refl 10405
law 10476
subst 10408 10404 10121 10475 10477
spec 9811 10327 9818
subst 10403 10405 10122 10478 10479
refl 10399
law 10481
subst 10402 10398 10122 10480 10482
spec 9860 10328 9861
subst 10397 10399 10123 10483 10484
refl 10393
law 10486
subst 10396 10392 10123 10485 10487
spec 9860 10329 9861
subst 10391 10393 10124 10488 10489
refl 10387
law 10491
subst 10390 10386 10124 10490 10492
spec 9860 10330 9861
subst 10385 10387 10125 10493 10494
refl 10381
law 10496
subst 10384 10380 10125 10495 10497
spec 9860 10331 9861
subst 10379 10381 10126 10498 10499
refl 10375
law 10501
subst 10378 10374 10126 10500 10502
spec 9884 10332 9885
subst 10373 10375 10127 10503 10504
refl 10369
law 10506
subst 10372 10368 10127 10505 10507
spec 9884 10333 9885
subst 10367 10369 10128 10508 10509
refl 10363
law 10511
subst 10366 10362 10128 10510 10512
spec 9884 10334 9885
subst 10361 10363 10129 10513 10514
refl 10357
law 10516
subst 10360 10356 10129 10515 10517
spec 9884 10335 9885
subst 10355 10357 10130 10518 10519
+ 9617 9655
+ 529 10521
+ 9659 9676
+ 688 10523
= 10524 2997
= 10523 1
+ 3825 9616
+ 3825 10527
+ 3825 10528
+ 3825 10529
+ 3825 10530
+ 3825 10531
+ 3825 10532
+ 3825 10533
+ 260 10534
+ 260 10535
+ 260 10536
+ 260 10537
+ 127 10538
+ 127 10539
+ 127 10540
+ 127 10541
+ 2168 10542
+ 8656 9658
+ 8656 10544
+ 8656 10545
+ 8656 10546
+ 8656 10547
+ 8656 10548
+ 8656 10549
+ 8656 10550
+ 726 10551
+ 726 10552
+ 726 10553
+ 726 10554
+ 142 10555
+ 142 10556
+ 142 10557
+ 142 10558
+ 2234 10559
= 10560 1
+ 2168 10541
+ 127 10562
+ 2234 10558
+ 142 10564
= 10565 143
= 10564 1
+ 2168 10540
+ 127 10568
+ 2234 10557
+ 142 10570
= 10571 143
= 10570 1
+ 2168 10539
+ 127 10574
+ 2234 10556
+ 142 10576
= 10577 143
= 10576 1
+ 2168 10538
+ 127 10580
+ 2234 10555
+ 142 10582
= 10583 143
= 10582 1
+ 2168 10537
+ 260 10586
+ 2234 10554
+ 726 10588
= 10589 3286
= 10588 1
+ 2168 10536
+ 260 10592
+ 2234 10553
+ 726 10594
= 10595 3286
= 10594 1
+ 2168 10535
+ 260 10598
+ 2234 10552
+ 726 10600
= 10601 3286
= 10600 1
+ 2168 10534
+ 260 10604
+ 2234 10551
+ 726 10606
= 10607 3286
= 10606 1
+ 2168 10533
+ 3825 10610
+ 2234 10550
+ 8656 10612
= 10613 8787
= 10612 1
+ 2168 10532
+ 3825 10616
+ 2234 10549
+ 8656 10618
= 10619 8787
= 10618 1
+ 2168 10531
+ 3825 10622
+ 2234 10548
+ 8656 10624
= 10625 8787
= 10624 1
+ 2168 10530
+ 3825 10628
+ 2234 10547
+ 8656 10630
= 10631 8787
= 10630 1
+ 2168 10529
+ 3825 10634
+ 2234 10546
+ 8656 10636
= 10637 8787
= 10636 1
+ 2168 10528
+ 3825 10640
+ 2234 10545
+ 8656 10642
= 10643 8787
= 10642 1
+ 2168 10527
+ 3825 10646
+ 2234 10544
+ 8656 10648
= 10649 8787
+ 2234 8787
+ 8656 3306
= 10651 10652
+ 2281 8
+ 5 3375
= 10654 10655
all 10656
spec 34 2168 1760
spec 10657 3825 10658
spec 10653 9616 10659
refl 10647
law 10661
subst 10650 10646 10321 10660 10662
spec 10653 10527 10659
subst 10645 10647 10322 10663 10664
refl 10641
law 10666
subst 10644 10640 10322 10665 10667
spec 10653 10528 10659
subst 10639 10641 10323 10668 10669
refl 10635
law 10671
subst 10638 10634 10323 10670 10672
spec 10653 10529 10659
subst 10633 10635 10324 10673 10674
refl 10629
law 10676
subst 10632 10628 10324 10675 10677
spec 10653 10530 10659
subst 10627 10629 10325 10678 10679
refl 10623
law 10681
subst 10626 10622 10325 10680 10682
spec 10653 10531 10659
subst 10621 10623 10326 10683 10684
refl 10617
law 10686
subst 10620 10616 10326 10685 10687
spec 10653 10532 10659
subst 10615 10617 10327 10688 10689
refl 10611
law 10691
subst 10614 10610 10327 10690 10692
spec 10653 10533 10659
subst 10609 10611 10328 10693 10694
refl 10605
law 10696
subst 10608 10604 10328 10695 10697
+ 2234 3286
+ 726 3306
= 10699 10700
spec 10657 260 10658
spec 10701 10534 10702
subst 10603 10605 10329 10698 10703
refl 10599
law 10705
subst 10602 10598 10329 10704 10706
spec 10701 10535 10702
subst 10597 10599 10330 10707 10708
refl 10593
law 10710
subst 10596 10592 10330 10709 10711
spec 10701 10536 10702
subst 10591 10593 10331 10712 10713
refl 10587
law 10715
subst 10590 10586 10331 10714 10716
spec 10701 10537 10702
subst 10585 10587 10332 10717 10718
refl 10581
law 10720
subst 10584 10580 10332 10719 10721
+ 2234 143
+ 142 3306
= 10723 10724
spec 10657 127 10658
spec 10725 10538 10726
subst 10579 10581 10333 10722 10727
refl 10575
law 10729
subst 10578 10574 10333 10728 10730
spec 10725 10539 10726
subst 10573 10575 10334 10731 10732
refl 10569
law 10734
subst 10572 10568 10334 10733 10735
spec 10725 10540 10726
subst 10567 10569 10335 10736 10737
refl 10563
law 10739
subst 10566 10562 10335 10738 10740
spec 10725 10541 10726
subst 10561 10563 10336 10741 10742
+ 9616 9655
+ 2168 10744
+ 9658 9676
+ 2234 10746
= 10747 3306
= 10746 1
+ 3825 8226
+ 3825 10750
+ 3825 10751
+ 3825 10752
+ 3825 10753
+ 3825 10754
+ 3825 10755
+ 3825 10756
+ 260 10757
+ 260 10758
+ 260 10759
+ 260 10760
+ 127 10761
+ 127 10762
+ 127 10763
+ 127 10764
+ 2168 10765
+ 8656 9657
+ 8656 10767
+ 8656 10768
+ 8656 10769
+ 8656 10770
+ 8656 10771
+ 8656 10772
+ 8656 10773
+ 726 10774
+ 726 10775
+ 726 10776
+ 726 10777
+ 142 10778
+ 142 10779
+ 142 10780
+ 142 10781
+ 2234 10782
= 10783 1
+ 2168 10764
+ 127 10785
+ 2234 10781
+ 142 10787
= 10788 143
= 10787 1
+ 2168 10763
+ 127 10791
+ 2234 10780
+ 142 10793
= 10794 143
= 10793 1
+ 2168 10762
+ 127 10797
+ 2234 10779
+ 142 10799
= 10800 143
= 10799 1
+ 2168 10761
+ 127 10803
+ 2234 10778
+ 142 10805
= 10806 143
= 10805 1
+ 2168 10760
+ 260 10809
+ 2234 10777
+ 726 10811
= 10812 3286
= 10811 1
+ 2168 10759
+ 260 10815
+ 2234 10776
+ 726 10817
= 10818 3286
= 10817 1
+ 2168 10758
+ 260 10821
+ 2234 10775
+ 726 10823
= 10824 3286
= 10823 1
+ 2168 10757
+ 260 10827
+ 2234 10774
+ 726 10829
= 10830 3286
= 10829 1
+ 2168 10756
+ 3825 10833
+ 2234 10773
+ 8656 10835
= 10836 8787
= 10835 1
+ 2168 10755
+ 3825 10839
+ 2234 10772
+ 8656 10841
= 10842 8787
= 10841 1
+ 2168 10754
+ 3825 10845
+ 2234 10771
+ 8656 10847
= 10848 8787
= 10847 1
+ 2168 10753
+ 3825 10851
+ 2234 10770
+ 8656 10853
= 10854 8787
= 10853 1
+ 2168 10752
+ 3825 10857
+ 2234 10769
+ 8656 10859
= 10860 8787
= 10859 1
+ 2168 10751
+ 3825 10863
+ 2234 10768
+ 8656 10865
= 10866 8787
= 10865 1
+ 2168 10750
+ 3825 10869
+ 2234 10767
+ 8656 10871
= 10872 8787
spec 10653 8226 10659
refl 10870
law 10875
subst 10873 10869 10527 10874 10876
spec 10653 10750 10659
subst 10868 10870 10528 10877 10878
refl 10864
law 10880
subst 10867 10863 10528 10879 10881
spec 10653 10751 10659
subst 10862 10864 10529 10882 10883
refl 10858
law 10885
subst 10861 10857 10529 10884 10886
spec 10653 10752 10659
subst 10856 10858 10530 10887 10888
refl 10852
law 10890
subst 10855 10851 10530 10889 10891
spec 10653 10753 10659
subst 10850 10852 10531 10892 10893
refl 10846
law 10895
subst 10849 10845 10531 10894 10896
spec 10653 10754 10659
subst 10844 10846 10532 10897 10898
refl 10840
law 10900
subst 10843 10839 10532 10899 10901
spec 10653 10755 10659
subst 10838 10840 10533 10902 10903
refl 10834
law 10905
subst 10837 10833 10533 10904 10906
spec 10653 10756 10659
subst 10832 10834 10534 10907 10908
refl 10828
law 10910
subst 10831 10827 10534 10909 10911
spec 10701 10757 10702
subst 10826 10828 10535 10912 10913
refl 10822
law 10915
subst 10825 10821 10535 10914 10916
spec 10701 10758 10702
subst 10820 10822 10536 10917 10918
refl 10816
law 10920
subst 10819 10815 10536 10919 10921
spec 10701 10759 10702
subst 10814 10816 10537 10922 10923
refl 10810
law 10925
subst 10813 10809 10537 10924 10926
spec 10701 10760 10702
subst 10808 10810 10538 10927 10928
refl 10804
law 10930
subst 10807 10803 10538 10929 10931
spec 10725 10761 10726
subst 10802 10804 10539 10932 10933
refl 10798
law 10935
subst 10801 10797 10539 10934 10936
spec 10725 10762 10726
subst 10796 10798 10540 10937 10938
refl 10792
law 10940
subst 10795 10791 10540 10939 10941
spec 10725 10763 10726
subst 10790 10792 10541 10942 10943
refl 10786
law 10945
subst 10789 10785 10541 10944 10946
spec 10725 10764 10726
subst 10784 10786 10542 10947 10948
+ 8226 9655
+ 2168 10950
+ 9657 9676
+ 2234 10952
= 10953 3306
= 10952 1
+ 3825 2168
+ 3825 10956
+ 3825 10957
+ 3825 10958
+ 3825 10959
+ 3825 10960
+ 3825 10961
+ 3825 10962
+ 260 10963
+ 260 10964
+ 260 10965
+ 260 10966
+ 127 10967
+ 127 10968
+ 127 10969
+ 127 10970
+ 2168 10971
+ 8656 2234
+ 8656 10973
+ 8656 10974
+ 8656 10975
+ 8656 10976
+ 8656 10977
+ 8656 10978
+ 8656 10979
+ 726 10980
+ 726 10981
+ 726 10982
+ 726 10983
+ 142 10984
+ 142 10985
+ 142 10986
+ 142 10987
+ 2234 10988
= 10989 1
+ 2168 10970
+ 127 10991
+ 2234 10987
+ 142 10993
= 10994 143
= 10993 1
+ 2168 10969
+ 127 10997
+ 2234 10986
+ 142 10999
= 11000 143
= 10999 1
+ 2168 10968
+ 127 11003
+ 2234 10985
+ 142 11005
= 11006 143
= 11005 1
+ 2168 10967
+ 127 11009
+ 2234 10984
+ 142 11011
= 11012 143
= 11011 1
+ 2168 10966
+ 260 11015
+ 2234 10983
+ 726 11017
= 11018 3286
= 11017 1
+ 2168 10965
+ 260 11021
+ 2234 10982
+ 726 11023
= 11024 3286
= 11023 1
+ 2168 10964
+ 260 11027
+ 2234 10981
+ 726 11029
= 11030 3286
= 11029 1
+ 2168 10963
+ 260 11033
+ 2234 10980
+ 726 11035
= 11036 3286
= 11035 1
+ 2168 10962
+ 3825 11039
+ 2234 10979
+ 8656 11041
= 11042 8787
= 11041 1
+ 2168 10961
+ 3825 11045
+ 2234 10978
+ 8656 11047
= 11048 8787
= 11047 1
+ 2168 10960
+ 3825 11051
+ 2234 10977
+ 8656 11053
= 11054 8787
= 11053 1
+ 2168 10959
+ 3825 11057
+ 2234 10976
+ 8656 11059
= 11060 8787
= 11059 1
+ 2168 10958
+ 3825 11063
+ 2234 10975
+ 8656 11065
= 11066 8787
= 11065 1
+ 2168 10957
+ 3825 11069
+ 2234 10974
+ 8656 11071
= 11072 8787
= 11071 1
+ 2168 10956
+ 3825 11075
+ 2234 10973
+ 8656 11077
= 11078 8787
spec 10653 2168 10659
refl 11076
law 11081
subst 11079 11075 10750 11080 11082
spec 10653 10956 10659
subst 11074 11076 10751 11083 11084
refl 11070
law 11086
subst 11073 11069 10751 11085 11087
spec 10653 10957 10659
subst 11068 11070 10752 11088 11089
refl 11064
law 11091
subst 11067 11063 10752 11090 11092
spec 10653 10958 10659
subst 11062 11064 10753 11093 11094
refl 11058
law 11096
subst 11061 11057 10753 11095 11097
spec 10653 10959 10659
subst 11056 11058 10754 11098 11099
refl 11052
law 11101
subst 11055 11051 10754 11100 11102
spec 10653 10960 10659
subst 11050 11052 10755 11103 11104
refl 11046
law 11106
subst 11049 11045 10755 11105 11107
spec 10653 10961 10659
subst 11044 11046 10756 11108 11109
refl 11040
law 11111
subst 11043 11039 10756 11110 11112
spec 10653 10962 10659
subst 11038 11040 10757 11113 11114
refl 11034
law 11116
subst 11037 11033 10757 11115 11117
spec 10701 10963 10702
subst 11032 11034 10758 11118 11119
refl 11028
law 11121
subst 11031 11027 10758 11120 11122
spec 10701 10964 10702
subst 11026 11028 10759 11123 11124
refl 11022
law 11126
subst 11025 11021 10759 11125 11127
spec 10701 10965 10702
subst 11020 11022 10760 11128 11129
refl 11016
law 11131
subst 11019 11015 10760 11130 11132
spec 10701 10966 10702
subst 11014 11016 10761 11133 11134
refl 11010
law 11136
subst 11013 11009 10761 11135 11137
spec 10725 10967 10726
subst 11008 11010 10762 11138 11139
refl 11004
law 11141
subst 11007 11003 10762 11140 11142
spec 10725 10968 10726
subst 11002 11004 10763 11143 11144
refl 10998
law 11146
subst 11001 10997 10763 11145 11147
spec 10725 10969 10726
subst 10996 10998 10764 11148 11149
refl 10992
law 11151
subst 10995 10991 10764 11150 11152
spec 10725 10970 10726
subst 10990 10992 10765 11153 11154
+ 2168 9655
+ 2168 11156
+ 2234 9676
+ 2234 11158
= 11159 3306
= 11158 1
+ 2168 9654
+ 127 11162
+ 2234 9675
+ 142 11164
= 11165 143
= 11164 1
+ 2168 9653
+ 127 11168
+ 2234 9674
+ 142 11170
= 11171 143
= 11170 1
+ 2168 9652
+ 127 11174
+ 2234 9673
+ 142 11176
= 11177 143
= 11176 1
+ 2168 9651
+ 127 11180
+ 2234 9672
+ 142 11182
= 11183 143
= 11182 1
+ 2168 9650
+ 260 11186
+ 2234 9671
+ 726 11188
= 11189 3286
= 11188 1
+ 2168 9649
+ 260 11192
+ 2234 9670
+ 726 11194
= 11195 3286
= 11194 1
+ 2168 9648
+ 260 11198
+ 2234 9669
+ 726 11200
= 11201 3286
= 11200 1
+ 2168 9647
+ 260 11204
+ 2234 9668
+ 726 11206
= 11207 3286
= 11206 1
+ 2168 9646
+ 3825 11210
+ 2234 9667
+ 8656 11212
= 11213 8787
= 11212 1
+ 2168 9645
+ 3825 11216
+ 2234 9666
+ 8656 11218
= 11219 8787
= 11218 1
+ 2168 9644
+ 3825 11222
+ 2234 9665
+ 8656 11224
= 11225 8787
= 11224 1
+ 2168 8640
+ 3825 11228
+ 2234 8668
+ 8656 11230
= 11231 8787
= 11230 1
+ 2168 8639
+ 3825 11234
+ 2234 8667
+ 8656 11236
= 11237 8787
= 11236 1
+ 2168 8638
+ 3825 11240
+ 2234 8666
+ 8656 11242
= 11243 8787
= 11242 1
+ 2168 3825
+ 3825 11246
+ 2234 8656
+ 8656 11248
= 11249 8787
spec 3396 3825 3397
refl 11247
law 11252
subst 11250 11246 10956 11251 11253
spec 10653 3825 10659
subst 11245 11247 10957 11254 11255
refl 11241
law 11257
subst 11244 11240 10957 11256 11258
spec 10653 8638 10659
subst 11239 11241 10958 11259 11260
refl 11235
law 11262
subst 11238 11234 10958 11261 11263
spec 10653 8639 10659
subst 11233 11235 10959 11264 11265
refl 11229
law 11267
subst 11232 11228 10959 11266 11268
spec 10653 8640 10659
subst 11227 11229 10960 11269 11270
refl 11223
law 11272
subst 11226 11222 10960 11271 11273
spec 10653 9644 10659
subst 11221 11223 10961 11274 11275
refl 11217
law 11277
subst 11220 11216 10961 11276 11278
spec 10653 9645 10659
subst 11215 11217 10962 11279 11280
refl 11211
law 11282
subst 11214 11210 10962 11281 11283
spec 10653 9646 10659
subst 11209 11211 10963 11284 11285
refl 11205
law 11287
subst 11208 11204 10963 11286 11288
spec 10701 9647 10702
subst 11203 11205 10964 11289 11290
refl 11199
law 11292
subst 11202 11198 10964 11291 11293
spec 10701 9648 10702
subst 11197 11199 10965 11294 11295
refl 11193
law 11297
subst 11196 11192 10965 11296 11298
spec 10701 9649 10702
subst 11191 11193 10966 11299 11300
refl 11187
law 11302
subst 11190 11186 10966 11301 11303
spec 10701 9650 10702
subst 11185 11187 10967 11304 11305
refl 11181
law 11307
subst 11184 11180 10967 11306 11308
spec 10725 9651 10726
subst 11179 11181 10968 11309 11310
refl 11175
law 11312
subst 11178 11174 10968 11311 11313
spec 10725 9652 10726
subst 11173 11175 10969 11314 11315
refl 11169
law 11317
subst 11172 11168 10969 11316 11318
spec 10725 9653 10726
subst 11167 11169 10970 11319 11320
refl 11163
law 11322
subst 11166 11162 10970 11321 11323
spec 10725 9654 10726
subst 11161 11163 10971 11324 11325
refl 11157
law 11327
subst 11160 11156 10971 11326 11328
+ 9657 1
+ 2234 3306
= 11330 11331
+ 2281 5
+ 11333 1
= 11334 10654
all 11335
spec 23 2168 1760
spec 11336 2168 11337
spec 11332 9655 11338
subst 10955 11157 10972 11329 11339
subst 10955 10972 10765 11155 11340
refl 10951
law 11342
subst 10954 10950 10765 11341 11343
+ 9658 1
+ 2234 11330
= 11345 11346
spec 11336 8226 11337
spec 11347 9655 11348
subst 10749 10951 10766 11344 11349
subst 10749 10766 10542 10949 11350
refl 10745
law 11352
subst 10748 10744 10542 11351 11353
+ 9659 1
+ 2234 11345
= 11355 11356
spec 11336 9616 11337
spec 11357 9655 11358
subst 10526 10745 10543 11354 11359
subst 10526 10543 10336 10743 11360
refl 10522
law 11362
subst 10525 10521 10336 11361 11363
+ 9660 1
+ 688 11355
= 11365 11366
+ 1884 5
+ 11368 1
= 11369 9812
all 11370
spec 23 529 1760
spec 11371 9617 11372
spec 11367 9655 11373
subst 10320 10522 10337 11364 11374
subst 10320 10337 10130 10520 11375
refl 10316
law 11377
subst 10319 10315 10130 11376 11378
+ 9661 1
+ 688 11365
= 11380 11381
spec 11371 9618 11372
spec 11382 9655 11383
subst 10114 10316 10131 11379 11384
subst 10114 10131 9924 10314 11385
refl 10110
law 11387
subst 10113 10109 9924 11386 11388
+ 9662 1
+ 688 11380
= 11390 11391
spec 11371 9619 11372
spec 11392 9655 11393
subst 9908 10110 9925 11389 11394
subst 9908 9925 9700 10108 11395
refl 9904
law 11397
subst 9907 9903 9700 11396 11398
+ 9663 1
+ 688 11390
= 11400 11401
spec 11371 9620 11372
spec 11402 9655 11403
subst 9684 9904 9701 11399 11404
subst 9684 9701 9637 9902 11405
refl 9680
law 11407
subst 9683 9679 9637 11406 11408
+ 9664 1
+ 51 11400
= 11410 11411
spec 3537 9621 3538
spec 11412 9655 11413
subst 9678 9680 9638 11409 11414
+ 9643 9589
+ 9664 9594
= 11417 11410
= 9594 1
+ 260 8638
+ 127 11420
* 3523 11421
+ 726 8666
+ 142 11423
* 3523 11424
= 11425 1
+ 260 9645
+ 260 11427
+ 260 11428
+ 127 11429
+ 127 11430
+ 127 11431
+ 11421 11432
+ 726 9666
+ 726 11434
+ 726 11435
+ 142 11436
+ 142 11437
+ 142 11438
+ 11424 11439
= 11440 1
+ 11420 11432
+ 127 11442
+ 11423 11439
+ 142 11444
= 11445 143
= 11444 1
+ 127 9650
+ 127 11448
+ 127 11449
+ 260 11450
+ 142 9671
+ 142 11452
+ 142 11453
+ 726 11454
= 11455 1
+ 260 11449
+ 127 11457
+ 726 11453
+ 142 11459
= 11460 143
= 11459 1
+ 260 11448
+ 127 11463
+ 726 11452
+ 142 11465
= 11466 143
spec 7218 9650 7219
refl 11464
law 11469
subst 11467 11463 9652 11468 11470
spec 7218 11448 7219
subst 11462 11464 9653 11471 11472
refl 11458
law 11474
subst 11461 11457 9653 11473 11475
spec 7218 11449 7219
subst 11456 11458 9654 11476 11477
+ 8638 11432
+ 260 11479
+ 8666 11439
+ 726 11481
= 11482 3286
= 11481 1
+ 260 9646
+ 260 11485
+ 260 11486
+ 127 11487
+ 127 11488
+ 127 11489
+ 3825 11490
+ 726 9667
+ 726 11492
+ 726 11493
+ 142 11494
+ 142 11495
+ 142 11496
+ 8656 11497
= 11498 1
+ 3825 11489
+ 127 11500
+ 8656 11496
+ 142 11502
= 11503 143
= 11502 1
+ 3825 11488
+ 127 11506
+ 8656 11495
+ 142 11508
= 11509 143
= 11508 1
+ 3825 11487
+ 127 11512
+ 8656 11494
+ 142 11514
= 11515 143
= 11514 1
+ 3825 11486
+ 260 11518
+ 8656 11493
+ 726 11520
= 11521 3286
= 11520 1
+ 3825 11485
+ 260 11524
+ 8656 11492
+ 726 11526
= 11527 3286
+ 8656 3286
+ 726 8787
= 11529 11530
spec 9248 260 9249
spec 11531 9646 11532
refl 11525
law 11534
subst 11528 11524 9648 11533 11535
spec 11531 11485 11532
subst 11523 11525 9649 11536 11537
refl 11519
law 11539
subst 11522 11518 9649 11538 11540
spec 11531 11486 11532
subst 11517 11519 9650 11541 11542
refl 11513
law 11544
subst 11516 11512 9650 11543 11545
spec 9267 11487 9268
subst 11511 11513 11448 11546 11547
refl 11507
law 11549
subst 11510 11506 11448 11548 11550
spec 9267 11488 9268
subst 11505 11507 11449 11551 11552
refl 11501
law 11554
subst 11504 11500 11449 11553 11555
spec 9267 11489 9268
subst 11499 11501 11450 11556 11557
+ 3825 11432
+ 3825 11559
+ 8656 11439
+ 8656 11561
= 11562 8787
= 11561 1
+ 3825 11431
+ 127 11565
+ 8656 11438
+ 142 11567
= 11568 143
= 11567 1
+ 3825 11430
+ 127 11571
+ 8656 11437
+ 142 11573
= 11574 143
= 11573 1
+ 3825 11429
+ 127 11577
+ 8656 11436
+ 142 11579
= 11580 143
= 11579 1
+ 3825 11428
+ 260 11583
+ 8656 11435
+ 726 11585
= 11586 3286
= 11585 1
+ 3825 11427
+ 260 11589
+ 8656 11434
+ 726 11591
= 11592 3286
spec 11531 9645 11532
refl 11590
law 11595
subst 11593 11589 11485 11594 11596
spec 11531 11427 11532
subst 11588 11590 11486 11597 11598
refl 11584
law 11600
subst 11587 11583 11486 11599 11601
spec 11531 11428 11532
subst 11582 11584 11487 11602 11603
refl 11578
law 11605
subst 11581 11577 11487 11604 11606
spec 9267 11429 9268
subst 11576 11578 11488 11607 11608
refl 11572
law 11610
subst 11575 11571 11488 11609 11611
spec 9267 11430 9268
subst 11570 11572 11489 11612 11613
refl 11566
law 11615
subst 11569 11565 11489 11614 11616
spec 9267 11431 9268
subst 11564 11566 11490 11617 11618
refl 11560
law 11620
subst 11563 11559 11490 11619 11621
+ 8666 1
+ 8656 8787
= 11623 11624
+ 8819 5
+ 11626 1
= 11627 9244
all 11628
spec 23 3825 1760
spec 11629 3825 11630
spec 11625 11432 11631
subst 11484 11560 11491 11622 11632
subst 11484 11491 11450 11558 11633
refl 11480
law 11635
subst 11483 11479 11450 11634 11636
+ 11423 1
+ 726 11623
= 11638 11639
spec 6334 8638 6335
spec 11640 11432 11641
subst 11447 11480 11451 11637 11642
subst 11447 11451 9654 11478 11643
refl 11443
law 11645
subst 11446 11442 9654 11644 11646
+ 11424 1
+ 142 11638
= 11648 11649
spec 6369 11420 6370
spec 11650 11432 11651
subst 11441 11443 9655 11647 11652
* 51 11421
* 3522 11421
+ 11654 11655
* 51 11424
* 3522 11424
+ 11657 11658
= 11659 1
+ 11421 11655
+ 11424 11658
= 11662 11648
= 11658 1
+ 260 8640
+ 260 11665
+ 127 11666
+ 127 11667
+ 11421 11668
+ 726 8668
+ 726 11670
+ 142 11671
+ 142 11672
+ 11424 11673
= 11674 1
+ 11420 11668
+ 127 11676
+ 11423 11673
+ 142 11678
= 11679 143
= 11678 1
+ 127 11428
+ 127 11682
+ 260 11683
+ 142 11435
+ 142 11685
+ 726 11686
= 11687 1
+ 260 11682
+ 127 11689
+ 726 11685
+ 142 11691
= 11692 143
spec 7218 11428 7219
refl 11690
law 11695
subst 11693 11689 11430 11694 11696
spec 7218 11682 7219
subst 11688 11690 11431 11697 11698
+ 8638 11668
+ 260 11700
+ 8666 11673
+ 726 11702
= 11703 3286
= 11702 1
+ 260 9644
+ 260 11706
+ 127 11707
+ 127 11708
+ 3825 11709
+ 726 9665
+ 726 11711
+ 142 11712
+ 142 11713
+ 8656 11714
= 11715 1
+ 3825 11708
+ 127 11717
+ 8656 11713
+ 142 11719
= 11720 143
= 11719 1
+ 3825 11707
+ 127 11723
+ 8656 11712
+ 142 11725
= 11726 143
= 11725 1
+ 3825 11706
+ 260 11729
+ 8656 11711
+ 726 11731
= 11732 3286
spec 11531 9644 11532
refl 11730
law 11735
subst 11733 11729 11427 11734 11736
spec 11531 11706 11532
subst 11728 11730 11428 11737 11738
refl 11724
law 11740
subst 11727 11723 11428 11739 11741
spec 9267 11707 9268
subst 11722 11724 11682 11742 11743
refl 11718
law 11745
subst 11721 11717 11682 11744 11746
spec 9267 11708 9268
subst 11716 11718 11683 11747 11748
+ 3825 11668
+ 3825 11750
+ 8656 11673
+ 8656 11752
= 11753 8787
= 11752 1
+ 3825 11667
+ 127 11756
+ 8656 11672
+ 142 11758
= 11759 143
= 11758 1
+ 3825 11666
+ 127 11762
+ 8656 11671
+ 142 11764
= 11765 143
= 11764 1
+ 3825 11665
+ 260 11768
+ 8656 11670
+ 726 11770
= 11771 3286
spec 11531 8640 11532
refl 11769
law 11774
subst 11772 11768 11706 11773 11775
spec 11531 11665 11532
subst 11767 11769 11707 11776 11777
refl 11763
law 11779
subst 11766 11762 11707 11778 11780
spec 9267 11666 9268
subst 11761 11763 11708 11781 11782
refl 11757
law 11784
subst 11760 11756 11708 11783 11785
spec 9267 11667 9268
subst 11755 11757 11709 11786 11787
refl 11751
law 11789
subst 11754 11750 11709 11788 11790
spec 11625 11668 11631
subst 11705 11751 11710 11791 11792
subst 11705 11710 11683 11749 11793
refl 11701
law 11795
subst 11704 11700 11683 11794 11796
spec 11640 11668 11641
subst 11681 11701 11684 11797 11798
subst 11681 11684 11431 11699 11799
refl 11677
law 11801
subst 11680 11676 11431 11800 11802
spec 11650 11668 11651
subst 11675 11677 11432 11803 11804
* 2464 11421
+ 11654 11806
* 2464 11424
+ 11657 11808
= 11809 1
+ 11421 11806
+ 11424 11808
= 11812 11648
= 11808 1
+ 11421 11421
+ 11424 11424
= 11816 1
+ 11420 11421
+ 127 11818
+ 11423 11424
+ 142 11820
= 11821 143
= 11820 1
+ 127 11665
+ 260 11824
spec 7218 11665 7219
+ 8638 11421
+ 260 11827
+ 8666 11424
+ 726 11829
= 11830 3286
= 11829 1
+ 260 8639
+ 127 11833
+ 3825 11834
+ 726 8667
+ 142 11836
+ 8656 11837
= 11838 1
+ 3825 11833
+ 127 11840
+ 8656 11836
+ 142 11842
= 11843 143
spec 11531 8639 11532
refl 11841
law 11846
subst 11844 11840 11665 11845 11847
spec 9267 11833 9268
subst 11839 11841 11824 11848 11849
+ 3825 11421
+ 3825 11851
+ 8656 11424
+ 8656 11853
= 11854 8787
= 11853 1
+ 3825 11420
+ 127 11857
+ 8656 11423
+ 142 11859
= 11860 143
spec 11531 8638 11532
refl 11858
law 11863
subst 11861 11857 11833 11862 11864
spec 9267 11420 9268
subst 11856 11858 11834 11865 11866
refl 11852
law 11868
subst 11855 11851 11834 11867 11869
spec 11625 11421 11631
subst 11832 11852 11835 11870 11871
subst 11832 11835 11824 11850 11872
refl 11828
law 11874
subst 11831 11827 11824 11873 11875
spec 11640 11421 11641
subst 11823 11828 11825 11876 11877
subst 11823 11825 11667 11826 11878
refl 11819
law 11880
subst 11822 11818 11667 11879 11881
spec 11650 11421 11651
subst 11817 11819 11668 11882 11883
+ 11654 11654
+ 11657 11657
= 11886 1
+ 11421 11654
+ 11424 11657
= 11889 11648
= 11657 1
* 51 11420
+ 7311 11892
* 51 11423
+ 7313 11894
= 11895 1
+ 127 11892
+ 142 11894
= 11898 143
= 11894 1
* 51 260
* 51 8638
+ 11901 11902
* 51 8666
+ 8154 11904
= 11905 1
+ 260 11902
+ 726 11904
= 11908 3286
= 11904 1
+ 9461 9461
+ 9464 9464
= 11912 1
+ 3825 9461
+ 8656 9464
= 11915 8787
refl 11914
law 11917
subst 11916 9461 3825 9470 11918
= 11912 9474
refl 11911
law 11921
subst 11920 9461 3825 9470 11922
subst 11913 11914 8638 11919 11923
* 51 8787
+ 9464 55
= 11925 11926
spec 4467 3825 4468
spec 11927 3825 11928
subst 11910 11911 8638 11924 11929
refl 11907
law 11931
subst 11909 11902 8638 11930 11932
+ 1 11904
= 11905 11934
spec 56 260 1760
refl 11903
law 11937
subst 11935 11901 260 11936 11938
subst 11906 11907 11420 11933 11939
* 51 3286
+ 8154 55
= 11941 11942
spec 4467 260 4468
spec 11943 8638 11944
subst 11900 11903 11420 11940 11945
refl 11897
law 11947
subst 11899 11892 11420 11946 11948
+ 1 11894
= 11895 11950
refl 11893
law 11952
subst 11951 7311 127 7319 11953
subst 11896 11897 11421 11949 11954
spec 7331 11420 7332
subst 11891 11893 11421 11955 11956
refl 11888
law 11958
subst 11890 11654 11421 11957 11959
+ 1 11657
= 11886 11961
refl 11885
law 11963
subst 11962 11654 11421 11957 11964
subst 11887 11888 11815 11960 11965
spec 3125 11421 3132
subst 11814 11885 11815 11966 11967
subst 11814 11815 11668 11884 11968
refl 11811
law 11970
subst 11813 11806 11668 11969 11971
+ 1 11808
= 11809 11973
refl 11807
law 11975
subst 11974 11654 11421 11957 11976
subst 11810 11811 11669 11972 11977
spec 4510 11421 4511
subst 11664 11807 11669 11978 11979
subst 11664 11669 11432 11805 11980
refl 11661
law 11982
subst 11663 11655 11432 11981 11983
+ 1 11658
= 11659 11985
refl 11656
law 11987
subst 11986 11654 11421 11957 11988
subst 11660 11661 11433 11984 11989
spec 4526 11421 4527
subst 11426 11656 11433 11990 11991
subst 11426 11433 9655 11653 11992
* 3523 9588
* 3523 9593
= 11995 4524
= 9593 1
+ 127 8222
+ 51 11998
* 11999 127
+ 688 688
+ 142 12001
+ 51 12002
* 12003 142
= 12004 1
* 11998 127
+ 7311 12006
* 12002 142
+ 7313 12008
= 12009 1
+ 127 12006
+ 142 12008
= 12012 143
= 12008 1
* 8222 127
+ 260 12015
* 12001 142
+ 726 12017
= 12018 3286
= 12017 1
+ 1419 1419
+ 9046 9046
= 12022 1
+ 3825 1419
+ 8656 9046
= 12025 8787
refl 12024
law 12027
subst 12026 1419 3825 9052 12028
= 12022 9056
refl 12021
law 12031
subst 12030 1419 3825 9052 12032
subst 12023 12024 8638 12029 12033
* 12001 1
+ 691 691
= 12035 12036
* 11368 1
+ 2713 59
= 12038 12039
all 12040
spec 80 529 1760
spec 12041 529 12042
spec 12037 127 12043
subst 12020 12021 8638 12034 12044
refl 12016
law 12046
subst 12019 12015 8638 12045 12047
* 12002 1
+ 558 12035
= 12049 12050
spec 7056 8222 7057
spec 12051 127 12052
subst 12014 12016 11420 12048 12053
refl 12011
law 12055
subst 12013 12006 11420 12054 12056
+ 1 12008
= 12009 12058
refl 12007
law 12060
subst 12059 7311 127 7319 12061
subst 12010 12011 11421 12057 12062
* 12003 1
+ 55 12049
= 12064 12065
spec 3130 11998 3131
spec 12066 127 12067
subst 12005 12007 11421 12063 12068
= 9593 4040
= 9592 1
+ 11998 51
+ 12002 51
= 12073 1
+ 51 8222
+ 127 12075
spec 7110 8222 7111
+ 8222 51
+ 127 12078
+ 12001 51
+ 142 12080
= 12081 143
= 12080 1
+ 529 9091
+ 688 275
+ 51 2997
= 12085 12086
spec 9816 51 9817
spec 12087 529 12088
+ 529 9103
+ 688 9105
= 12091 2997
refl 12090
law 12093
subst 12092 9103 9091 9111 12094
+ 12001 1
+ 688 2997
= 12096 12097
spec 11371 529 11372
spec 12098 51 12099
subst 12083 12090 12084 12095 12100
subst 12083 12084 12075 12089 12101
refl 12079
law 12103
subst 12082 12078 12075 12102 12104
+ 12002 1
+ 142 12096
= 12106 12107
spec 6369 8222 6370
spec 12108 51 12109
subst 12074 12079 12076 12105 12110
subst 12074 12076 11999 12077 12111
= 9592 4106
= 9591 1
+ 529 2837
spec 9884 529 9885
= 9591 2997
spec 9109 127 9110
refl 9586
law 12119
subst 12117 709 2837 12118 12120
subst 12114 12115 11998 12116 12121
refl 9587
law 12123
subst 12113 9586 11998 12122 12124
subst 12071 12072 11999 12112 12125
refl 9588
law 12127
subst 12070 9587 11999 12126 12128
subst 11997 12000 11421 12069 12129
refl 11994
law 12131
subst 11996 9588 11421 12130 12132
* 1 9593
= 9594 12134
refl 9589
law 12136
subst 12135 367 3523 3591 12137
subst 11419 11994 11422 12133 12138
subst 11419 11422 9655 11993 12139
refl 11416
law 12141
subst 11418 9589 9655 12140 12142
+ 1 9594
= 9640 12144
= 9639 1
* 12075 12075
+ 51 12001
* 12148 12148
= 12149 1
+ 12075 9619
+ 12148 9661
= 12152 1
+ 8222 9619
+ 51 12154
+ 12001 9661
+ 51 12156
= 12157 275
spec 12098 9619 12099
refl 12155
law 12160
subst 12158 12154 9621 12159 12161
+ 12148 1
+ 51 12096
= 12163 12164
spec 3537 8222 3538
spec 12165 9619 12166
subst 12153 12155 9643 12162 12167
* 51 12075
* 8222 12075
+ 12169 12170
* 51 12148
* 12001 12148
+ 12172 12173
= 12174 1
+ 12075 12170
+ 12148 12173
= 12177 12163
= 12173 1
+ 529 8226
+ 12180 12180
+ 688 9657
+ 12182 12182
= 12183 1
+ 8226 12180
+ 529 12185
+ 9657 12182
+ 688 12187
= 12188 2997
= 12187 1
+ 529 9616
+ 2168 12191
+ 2234 2997
+ 688 3306
= 12193 12194
spec 10657 529 10658
spec 12195 9616 12196
+ 2168 12180
+ 2168 12198
+ 2234 12182
+ 2234 12200
= 12201 3306
spec 12195 8226 12196
refl 12199
law 12204
subst 12202 12198 12191 12203 12205
spec 11332 12180 11338
subst 12190 12199 12192 12206 12207
subst 12190 12192 9618 12197 12208
refl 12186
law 12210
subst 12189 12185 9618 12209 12211
+ 12182 1
+ 688 11330
= 12213 12214
spec 11371 8226 11372
spec 12215 12180 12216
subst 12184 12186 9619 12212 12217
* 529 12075
+ 12219 12219
* 688 12148
+ 12221 12221
= 12222 1
+ 12180 12219
+ 12182 12221
= 12225 12213
= 12221 1
* 529 51
+ 12228 8239
* 688 51
* 688 12001
+ 12230 12231
= 12232 1
+ 529 8239
+ 688 12231
= 12235 2997
* 688 2997
+ 2234 691
= 12237 12238
* 1884 8
+ 2711 2713
= 12240 12241
all 12242
spec 74 529 1760
spec 12243 529 12244
spec 12239 529 12245
refl 12234
law 12247
subst 12236 8239 8226 12246 12248
+ 1 12231
= 12232 12250
spec 53 529 1760
refl 12229
law 12253
subst 12251 12228 529 12252 12254
subst 12233 12234 12180 12249 12255
* 688 275
+ 12230 691
= 12257 12258
spec 12243 51 12244
spec 12259 8222 12260
subst 12227 12229 12180 12256 12261
refl 12224
law 12263
subst 12226 12219 12180 12262 12264
+ 1 12221
= 12222 12266
refl 12220
law 12268
subst 12267 12219 12180 12262 12269
subst 12223 12224 12181 12265 12270
spec 12037 12075 12043
subst 12179 12220 12181 12271 12272
subst 12179 12181 9619 12218 12273
refl 12176
law 12275
subst 12178 12170 9619 12274 12276
+ 1 12173
= 12174 12278
= 12172 1
* 51 8222
+ 861 12281
* 51 12001
+ 861 12283
= 12284 1
+ 51 12281
+ 51 12283
= 12287 275
= 12283 1
* 51 688
+ 12290 12290
= 12291 1
+ 688 12290
= 12293 2997
spec 56 529 1760
refl 8291
law 12296
subst 12294 8288 529 12295 12297
+ 1 12290
= 12291 12299
refl 8289
law 12301
subst 12300 8288 529 12295 12302
subst 12292 8291 8222 12298 12303
* 51 2997
+ 12290 55
= 12305 12306
spec 4467 529 4468
spec 12307 529 12308
subst 12289 8289 8222 12304 12309
refl 12286
law 12311
subst 12288 12281 8222 12310 12312
+ 1 12283
= 12284 12314
refl 12282
law 12316
subst 12315 861 51 7340 12317
subst 12285 12286 12075 12313 12318
spec 7347 8222 7348
subst 12280 12282 12075 12319 12320
refl 12171
law 12322
subst 12279 12169 12075 12321 12323
subst 12175 12176 12151 12277 12324
* 12148 1
+ 55 12035
= 12326 12327
spec 3130 8222 3131
spec 12328 12075 12329
subst 12150 12171 12151 12325 12330
subst 12150 12151 9643 12168 12331
* 12075 9575
* 12148 9598
= 12334 12326
= 9598 1
= 9598 4106
= 8496 1
* 2464 688
= 12339 1
spec 3125 529 3132
subst 12340 8289 8222 12304 12341
= 8496 2782
refl 8147
law 12344
subst 12343 338 2464 2479 12345
subst 12338 8286 8222 12342 12346
subst 12337 8147 8222 12347 9601
subst 12336 12078 12075 12102 12348
refl 12333
law 12350
subst 12335 9575 12075 12349 12351
* 1 9598
= 9639 12353
refl 9576
law 12355
subst 12354 9575 12075 12349 12356
subst 12146 12333 12147 12352 12357
subst 12146 12147 9643 12332 12358
refl 9590
law 12360
subst 12145 9576 9643 12359 12361
subst 9642 11416 9656 12143 12362
subst 9642 9656 9638 11415 12363
subst 9641 9590 9638 12364 12361
+ 127 11998
+ 51 12366
* 12367 12367
+ 142 12002
+ 51 12369
* 12370 12370
= 12371 1
+ 12367 9922
+ 12370 9939
= 12374 1
+ 12366 9922
+ 51 12376
+ 12369 9939
+ 51 12378
= 12379 275
= 12378 1
+ 11998 9922
+ 127 12382
+ 12002 9939
+ 142 12384
= 12385 143
= 12384 1
+ 8222 9922
+ 127 12388
+ 12001 9939
+ 142 12390
= 12391 143
= 12390 1
+ 529 9950
+ 688 9952
= 12395 2997
refl 12394
law 12397
subst 12396 9950 9698 10098 12398
spec 12098 9922 12099
subst 12393 12394 9726 12399 12400
subst 12393 9726 9635 9892 12401
refl 12389
law 12403
subst 12392 12388 9635 12402 12404
spec 12108 9922 12109
subst 12387 12389 9636 12405 12406
refl 12383
law 12408
subst 12386 12382 9636 12407 12409
+ 12369 1
+ 142 12106
= 12411 12412
spec 6369 11998 6370
spec 12413 9922 12414
subst 12381 12383 9637 12410 12415
refl 12377
law 12417
subst 12380 12376 9637 12416 12418
+ 12370 1
+ 51 12411
= 12420 12421
spec 3537 12366 3538
spec 12422 9922 12423
subst 12375 12377 9638 12419 12424
* 51 12367
* 12366 12367
+ 12426 12427
* 51 12370
* 12369 12370
+ 12429 12430
= 12431 1
+ 12367 12427
+ 12370 12430
= 12434 12420
= 12430 1
+ 260 11420
+ 127 12437
+ 260 9914
+ 260 12439
+ 127 12440
+ 12438 12441
+ 726 11423
+ 142 12443
+ 726 9931
+ 726 12445
+ 142 12446
+ 12444 12447
= 12448 1
+ 12437 12441
+ 127 12450
+ 12443 12447
+ 142 12452
= 12453 143
= 12452 1
+ 127 9919
+ 260 12456
spec 7218 9919 7219
+ 11420 12441
+ 260 12459
+ 11423 12447
+ 726 12461
= 12462 3286
= 12461 1
+ 127 9918
+ 260 12465
spec 7218 9918 7219
+ 8638 12441
+ 260 12468
+ 8666 12447
+ 726 12470
= 12471 3286
= 12470 1
+ 260 9915
+ 260 12474
+ 127 12475
+ 3825 12476
+ 726 9932
+ 726 12478
+ 142 12479
+ 8656 12480
= 12481 1
+ 3825 12475
+ 127 12483
+ 8656 12479
+ 142 12485
= 12486 143
= 12485 1
+ 3825 12474
+ 260 12489
+ 8656 12478
+ 726 12491
= 12492 3286
spec 11531 9915 11532
refl 12490
law 12495
subst 12493 12489 9917 12494 12496
spec 11531 12474 11532
subst 12488 12490 9918 12497 12498
refl 12484
law 12500
subst 12487 12483 9918 12499 12501
spec 9267 12475 9268
subst 12482 12484 12465 12502 12503
+ 3825 12441
+ 3825 12505
+ 8656 12447
+ 8656 12507
= 12508 8787
= 12507 1
+ 3825 12440
+ 127 12511
+ 8656 12446
+ 142 12513
= 12514 143
= 12513 1
+ 3825 12439
+ 260 12517
+ 8656 12445
+ 726 12519
= 12520 3286
spec 11531 9914 11532
refl 12518
law 12523
subst 12521 12517 12474 12522 12524
spec 11531 12439 11532
subst 12516 12518 12475 12525 12526
refl 12512
law 12528
subst 12515 12511 12475 12527 12529
spec 9267 12440 9268
subst 12510 12512 12476 12530 12531
refl 12506
law 12533
subst 12509 12505 12476 12532 12534
spec 11625 12441 11631
subst 12473 12506 12477 12535 12536
subst 12473 12477 12465 12504 12537
refl 12469
law 12539
subst 12472 12468 12465 12538 12540
spec 11640 12441 11641
subst 12464 12469 12466 12541 12542
subst 12464 12466 12456 12467 12543
refl 12460
law 12545
subst 12463 12459 12456 12544 12546
+ 12443 1
+ 726 11638
= 12548 12549
spec 6334 11420 6335
spec 12550 12441 12551
subst 12455 12460 12457 12547 12552
subst 12455 12457 9921 12458 12553
refl 12451
law 12555
subst 12454 12450 9921 12554 12556
+ 12444 1
+ 142 12548
= 12558 12559
spec 6369 12437 6370
spec 12560 12441 12561
subst 12449 12451 9922 12557 12562
* 127 12367
* 11998 12367
+ 12564 12565
* 142 12370
* 12002 12370
+ 12567 12568
= 12569 1
+ 12438 12565
+ 12444 12568
= 12572 12558
= 12568 1
+ 12438 9912
+ 12444 9929
= 12576 1
+ 12437 9912
+ 127 12578
+ 12443 9929
+ 142 12580
= 12581 143
= 12580 1
+ 11420 9912
+ 260 12584
+ 11423 9929
+ 726 12586
= 12587 3286
= 12586 1
+ 8638 9912
+ 260 12590
+ 8666 9929
+ 726 12592
= 12593 3286
spec 11625 9912 11631
refl 12591
law 12596
subst 12594 12590 9914 12595 12597
spec 11640 9912 11641
subst 12589 12591 12439 12598 12599
refl 12585
law 12601
subst 12588 12584 12439 12600 12602
spec 12550 9912 12551
subst 12583 12585 12440 12603 12604
refl 12579
law 12606
subst 12582 12578 12440 12605 12607
spec 12560 9912 12561
subst 12577 12579 12441 12608 12609
* 8222 12367
+ 12564 12611
* 12001 12370
+ 12567 12613
= 12614 1
+ 12438 12611
+ 12444 12613
= 12617 12558
= 12613 1
+ 3825 12180
+ 3825 12620
+ 12621 12621
+ 8656 12182
+ 8656 12623
+ 12624 12624
= 12625 1
+ 12620 12621
+ 3825 12627
+ 12623 12624
+ 8656 12629
= 12630 8787
= 12629 1
+ 12180 12621
+ 3825 12633
+ 12182 12624
+ 8656 12635
= 12636 8787
= 12635 1
+ 8226 12621
+ 529 12639
+ 9657 12624
+ 688 12641
= 12642 2997
= 12641 1
+ 3825 12191
+ 3825 12645
+ 2168 12646
+ 688 9658
+ 8656 12648
+ 8656 12649
+ 2234 12650
= 12651 1
+ 2168 12645
+ 3825 12653
+ 2234 12649
+ 8656 12655
= 12656 8787
= 12655 1
+ 3825 12192
+ 2234 12648
+ 8656 12660
= 12661 8787
refl 12659
law 12663
subst 12662 12192 9618 12197 12664
spec 10653 12191 10659
subst 12658 12659 10115 12665 12666
refl 12654
law 12668
subst 12657 12653 10115 12667 12669
spec 10653 12645 10659
subst 12652 12654 10116 12670 12671
+ 2168 12621
+ 2168 12673
+ 2234 12624
+ 2234 12675
= 12676 3306
= 12675 1
+ 2168 12620
+ 3825 12679
+ 2234 12623
+ 8656 12681
= 12682 8787
= 12681 1
+ 3825 12198
+ 8656 12200
= 12686 8787
refl 12685
law 12688
subst 12687 12198 12191 12203 12689
spec 10653 12180 10659
subst 12684 12685 12645 12690 12691
refl 12680
law 12693
subst 12683 12679 12645 12692 12694
spec 10653 12620 10659
subst 12678 12680 12646 12695 12696
refl 12674
law 12698
subst 12677 12673 12646 12697 12699
spec 11332 12621 11338
subst 12644 12674 12647 12700 12701
subst 12644 12647 10116 12672 12702
refl 12640
law 12704
subst 12643 12639 10116 12703 12705
spec 12215 12621 12216
subst 12638 12640 10228 12706 12707
subst 12638 10228 9910 10244 12708
refl 12634
law 12710
subst 12637 12633 9910 12709 12711
+ 12623 1
+ 8656 12213
= 12713 12714
spec 11629 12180 11630
spec 12715 12621 12716
subst 12632 12634 9911 12712 12717
refl 12628
law 12719
subst 12631 12627 9911 12718 12720
+ 12624 1
+ 8656 12713
= 12722 12723
spec 11629 12620 11630
spec 12724 12621 12725
subst 12626 12628 9912 12721 12726
* 529 12367
+ 12728 12728
* 688 12370
+ 12730 12730
= 12731 1
+ 12621 12728
+ 12624 12730
= 12734 12722
= 12730 1
+ 529 10751
+ 688 10768
= 12738 1
+ 529 10750
+ 3825 12740
+ 688 10767
+ 8656 12742
= 12743 8787
spec 9811 8226 9818
refl 12741
law 12746
subst 12744 12740 12620 12745 12747
spec 9811 10750 9818
subst 12739 12741 12621 12748 12749
* 529 12366
+ 12228 12751
* 688 12369
+ 12230 12753
= 12754 1
+ 529 12751
+ 688 12753
= 12757 2997
= 12753 1
* 529 11998
+ 1419 12760
* 688 12002
+ 9046 12762
= 12763 1
+ 3825 12760
+ 8656 12762
= 12766 8787
= 12762 1
+ 1419 8239
+ 9046 12231
= 12770 1
+ 3825 8239
+ 8656 12231
= 12773 8787
refl 12772
law 12775
subst 12774 8239 8226 12246 12776
= 12770 12250
refl 12769
law 12779
subst 12778 1419 3825 9052 12780
subst 12771 12772 10750 12777 12781
* 688 143
+ 9046 691
= 12783 12784
spec 12243 127 12244
spec 12785 8222 12786
subst 12768 12769 10750 12782 12787
refl 12765
law 12789
subst 12767 12760 10750 12788 12790
+ 1 12762
= 12763 12792
refl 12761
law 12794
subst 12793 1419 3825 9052 12795
subst 12764 12765 10751 12791 12796
spec 12785 11998 12786
subst 12759 12761 10751 12797 12798
refl 12756
law 12800
subst 12758 12751 10751 12799 12801
+ 1 12753
= 12754 12803
refl 12752
law 12805
subst 12804 12228 529 12252 12806
subst 12755 12756 12737 12802 12807
spec 12259 12366 12260
subst 12736 12752 12737 12808 12809
subst 12736 12737 12621 12750 12810
refl 12733
law 12812
subst 12735 12728 12621 12811 12813
+ 1 12730
= 12731 12815
refl 12729
law 12817
subst 12816 12728 12621 12811 12818
subst 12732 12733 12622 12814 12819
spec 12037 12367 12043
subst 12619 12729 12622 12820 12821
subst 12619 12622 9912 12727 12822
refl 12616
law 12824
subst 12618 12611 9912 12823 12825
+ 1 12613
= 12614 12827
= 12567 1
* 127 12366
+ 1870 12830
* 142 12369
+ 1836 12832
= 12833 1
+ 127 12830
+ 142 12832
= 12836 143
= 12832 1
* 127 11998
+ 260 12839
* 142 12002
+ 726 12841
= 12842 3286
= 12841 1
* 127 8222
+ 260 12845
* 142 12001
+ 726 12847
= 12848 3286
* 142 2997
+ 8656 558
= 12850 12851
spec 7265 529 7266
spec 12852 529 12853
refl 12846
law 12855
subst 12849 12845 8638 12854 12856
spec 7261 8222 7267
subst 12844 12846 11420 12857 12858
refl 12840
law 12860
subst 12843 12839 11420 12859 12861
spec 7261 11998 7267
subst 12838 12840 12437 12862 12863
refl 12835
law 12865
subst 12837 12830 12437 12864 12866
+ 1 12832
= 12833 12868
refl 12831
law 12870
subst 12869 1870 127 1872 12871
subst 12834 12835 12438 12867 12872
spec 7280 12366 7281
subst 12829 12831 12438 12873 12874
refl 12612
law 12876
subst 12828 12564 12438 12875 12877
subst 12615 12616 12575 12826 12878
spec 12051 12367 12052
subst 12574 12612 12575 12879 12880
subst 12574 12575 12441 12610 12881
refl 12571
law 12883
subst 12573 12565 12441 12882 12884
+ 1 12568
= 12569 12886
refl 12566
law 12888
subst 12887 12564 12438 12875 12889
subst 12570 12571 12442 12885 12890
* 12369 1
+ 558 12049
= 12892 12893
spec 7056 11998 7057
spec 12894 12367 12895
subst 12436 12566 12442 12891 12896
subst 12436 12442 9922 12563 12897
refl 12433
law 12899
subst 12435 12427 9922 12898 12900
+ 1 12430
= 12431 12902
= 12429 1
* 51 12366
+ 861 12905
* 51 12369
+ 861 12907
= 12908 1
+ 51 12905
+ 51 12907
= 12911 275
= 12907 1
* 51 11998
+ 7311 12914
* 51 12002
+ 7313 12916
= 12917 1
+ 127 12914
+ 142 12916
= 12920 143
= 12916 1
+ 7311 12281
+ 7313 12283
= 12924 1
+ 127 12281
+ 142 12283
= 12927 143
refl 12926
law 12929
subst 12928 12281 8222 12310 12930
= 12924 12314
refl 12923
law 12933
subst 12932 7311 127 7319 12934
subst 12925 12926 11998 12931 12935
spec 7331 8222 7332
subst 12922 12923 11998 12936 12937
refl 12919
law 12939
subst 12921 12914 11998 12938 12940
+ 1 12916
= 12917 12942
refl 12915
law 12944
subst 12943 7311 127 7319 12945
subst 12918 12919 12366 12941 12946
spec 7331 11998 7332
subst 12913 12915 12366 12947 12948
refl 12910
law 12950
subst 12912 12905 12366 12949 12951
+ 1 12907
= 12908 12953
refl 12906
law 12955
subst 12954 861 51 7340 12956
subst 12909 12910 12367 12952 12957
spec 7347 12366 7348
subst 12904 12906 12367 12958 12959
refl 12428
law 12961
subst 12903 12426 12367 12960 12962
subst 12432 12433 12373 12901 12963
* 12370 1
+ 55 12892
= 12965 12966
spec 3130 12366 3131
spec 12967 12367 12968
subst 12372 12428 12373 12964 12969
subst 12372 12373 9638 12425 12970
* 12367 9579
* 12370 9583
= 12973 12965
= 9583 1
+ 12366 51
+ 12369 51
= 12977 1
+ 127 11999
spec 7110 11998 7111
+ 127 12072
+ 142 12073
= 12982 143
refl 12981
law 12984
subst 12983 12072 11999 12112 12985
spec 12413 51 12414
subst 12978 12981 12979 12986 12987
subst 12978 12979 12367 12980 12988
= 9583 4106
= 9582 1
* 2464 2837
+ 142 688
* 2464 12993
= 12994 1
+ 2837 2837
+ 12993 12993
= 12997 1
+ 127 12115
+ 688 12993
+ 142 13000
= 13001 143
refl 12999
law 13003
subst 13002 12115 11998 12116 13004
+ 12993 1
= 13006 9883
spec 6369 529 6370
spec 13007 2837 13008
subst 12998 12999 12366 13005 13009
* 51 2837
+ 13011 13011
* 51 12993
+ 13013 13013
= 13014 1
+ 2837 13011
+ 12993 13013
= 13017 13006
= 13013 1
+ 7311 8288
+ 7313 12290
= 13021 1
+ 127 8288
+ 142 12290
= 13024 143
refl 13023
law 13026
subst 13025 8288 529 12295 13027
= 13021 12299
refl 13020
law 13030
subst 13029 7311 127 7319 13031
subst 13022 13023 2837 13028 13032
spec 7331 529 7332
subst 13019 13020 2837 13033 13034
refl 13016
law 13036
subst 13018 13011 2837 13035 13037
+ 1 13013
= 13014 13039
refl 13012
law 13041
subst 13040 13011 2837 13035 13042
subst 13015 13016 12996 13038 13043
spec 3125 2837 3132
subst 12995 13012 12996 13044 13045
subst 12995 12996 12366 13010 13046
* 2464 709
* 2464 9581
= 13049 3106
refl 13048
law 13051
subst 13050 709 2837 12118 13052
* 1 9581
= 9582 13054
refl 9578
law 13056
subst 13055 338 2464 2479 13057
subst 12991 13048 12992 13053 13058
subst 12991 12992 12366 13047 13059
refl 9579
law 13061
subst 12990 9578 12366 13060 13062
subst 12975 12976 12367 12989 13063
refl 12972
law 13065
subst 12974 9579 12367 13064 13066
* 1 9583
= 9584 13068
refl 9580
law 13070
subst 13069 9579 12367 13064 13071
subst 9585 12972 12368 13067 13072
subst 9585 12368 9638 12971 13073
subst 9585 9638 9590 12365 13074
subst 9585 9590 9549 9615 13075
= 8110 9584
refl 142
law 13078
subst 2342 142 709 9611 13079
subst 13077 709 142 13080 13071
subst 9577 9580 9549 13076 13081
= 252 9576
= 1 9575
refl 4593
law 13085
subst 13084 4593 1884 1760 13086
subst 8326 1884 4593 13087 8330
refl 4635
law 13089
subst 13083 4593 1884 13088 13090
subst 8144 4635 9549 13082 13091
subst 9574 2281 9549 13092 1760
= 1 9573
+ 9569 1
+ 1 9569
= 13095 13096
spec 15 9565 1760
spec 13097 2307 13098
refl 9572
law 13100
subst 13094 9572 9568 13099 13101
subst 9571 9572 9549 13093 13102
+ 9565 1
= 13104 9570
= 1 8633
= 1 9569
= 9569 1
* 8497 8497
* 338 1884
+ 13110 0
* 13111 13111
= 13112 1
* 3523 2234
* 3523 2281
= 13115 1
* 51 2234
* 3522 2234
+ 13117 13118
* 51 2281
* 3522 2281
+ 13120 13121
= 13122 1
+ 2234 13118
+ 2281 13121
= 13125 3375
= 13121 1
* 2464 2234
+ 13117 13128
* 2464 2281
+ 13120 13130
= 13131 1
+ 2234 13128
+ 2281 13130
= 13134 3375
= 13130 1
+ 13117 13117
+ 13120 13120
= 13138 1
+ 2234 13117
+ 2281 13120
= 13141 3375
spec 56 2234 1760
refl 13140
law 13144
subst 13142 13117 2234 13143 13145
+ 1 13120
= 13138 13147
refl 13137
law 13149
subst 13148 13117 2234 13143 13150
subst 13139 13140 9657 13146 13151
spec 3125 2234 3132
subst 13136 13137 9657 13152 13153
refl 13133
law 13155
subst 13135 13128 9657 13154 13156
+ 1 13130
= 13131 13158
refl 13129
law 13160
subst 13159 13117 2234 13143 13161
subst 13132 13133 9658 13157 13162
spec 4510 2234 4511
subst 13127 13129 9658 13163 13164
refl 13124
law 13166
subst 13126 13118 9658 13165 13167
+ 1 13121
= 13122 13169
refl 13119
law 13171
subst 13170 13117 2234 13143 13172
subst 13123 13124 9659 13168 13173
spec 4526 2234 4527
subst 13116 13119 9659 13174 13175
* 1 2281
= 8633 13177
refl 4553
law 13179
subst 13178 367 3523 3591 13180
subst 8634 13114 9659 13176 13181
subst 13106 4553 9659 13182 13180
* 12001 12001
+ 1884 1884
* 13185 13185
= 13186 1
+ 9657 9657
+ 2281 2281
+ 13189 1
+ 2281 3375
= 13190 13191
+ 2307 5
+ 13193 1
+ 2307 8
= 13194 13195
all 13196
spec 23 2234 1760
spec 13197 2234 13198
spec 13192 9657 13199
+ 12231 12231
* 1884 13185
+ 13202 13202
= 13203 1
+ 9657 12231
+ 13189 13202
= 13206 13190
* 1884 9813
+ 2281 2713
= 13208 13209
* 2306 8
* 2306 5
* 2306 1
+ 13212 13213
= 13211 13214
all 13215
spec 74 688 1760
spec 13216 688 13217
spec 13210 688 13218
refl 13205
law 13220
subst 13207 12231 9657 13219 13221
+ 1 13202
= 13203 13223
refl 13201
law 13225
subst 13224 12231 9657 13219 13226
subst 13204 13205 13188 13222 13227
* 13185 1
+ 2713 2713
= 13229 13230
+ 2306 5
* 13232 1
+ 13213 59
= 13233 13234
all 13235
spec 80 688 1760
spec 13236 688 13237
spec 13231 12001 13238
subst 13187 13201 13188 13228 13239
subst 13187 13188 9659 13200 13240
* 12001 8497
* 13185 13111
= 13243 13229
= 13111 1
+ 12001 0
add0 12001
law 13247
= 13111 2493
= 13110 1
* 2464 1884
= 13251 1
* 51 1884
+ 13253 13253
= 13254 1
+ 1884 13253
= 13256 9813
spec 56 688 1760
refl 12293
law 13259
subst 13257 12290 688 13258 13260
+ 1 13253
= 13254 13262
refl 12291
law 13264
subst 13263 12290 688 13258 13265
subst 13255 12293 12001 13261 13266
spec 3125 688 3132
subst 13252 12291 12001 13267 13268
* 1 1884
= 13110 13270
refl 8496
law 13272
subst 13271 338 2464 2479 13273
subst 13250 12339 12001 13269 13274
refl 8497
law 13276
subst 13249 8496 12001 13275 13277
subst 13245 13246 12001 13248 13278
refl 13242
law 13280
subst 13244 8497 12001 13279 13281
* 1 13111
= 13112 13283
refl 13109
law 13285
subst 13284 8497 12001 13279 13286
subst 13113 13242 13184 13282 13287
subst 13113 13184 9659 13241 13288
subst 13113 9659 4553 13183 13289
= 252 13112
= 1 8457
= 1 13111
subst 13293 8497 8438 1760 13277
refl 8438
law 13295
subst 13292 8438 8497 13294 13296
subst 13291 8497 8438 13297 13286
subst 13108 13109 4553 13290 13298
refl 9565
law 13300
subst 13107 9565 4553 13299 13301
subst 13106 4553 9565 13302 13180
refl 9568
law 13304
subst 13105 9565 4553 13303 13305
subst 9567 9568 9549 13103 13306
mp 9550 9564 13307
subst 8634 8635 8632 9547 13308
* 2234 3523
* 2281 3523
= 13311 1
* 2234 51
* 2234 3522
+ 13313 13314
* 2281 51
* 2281 3522
+ 13316 13317
= 13318 1
+ 2234 13314
+ 2281 13317
= 13321 3375
= 13317 1
* 2234 2464
+ 13313 13324
* 2281 2464
+ 13316 13326
= 13327 1
+ 2234 13324
+ 2281 13326
= 13330 3375
= 13326 1
+ 13313 13313
+ 13316 13316
= 13334 1
+ 2234 13313
+ 2281 13316
= 13337 3375
spec 53 2234 1760
refl 13336
law 13340
subst 13338 13313 2234 13339 13341
+ 1 13316
= 13334 13343
refl 13333
law 13345
subst 13344 13313 2234 13339 13346
subst 13335 13336 9657 13342 13347
* 2281 275
+ 13316 8627
= 13349 13350
* 2307 8
* 2307 5
* 2307 1
+ 13353 13354
= 13352 13355
all 13356
spec 74 2234 1760
spec 13357 51 13358
spec 13351 51 13359
subst 13332 13333 9657 13348 13360
refl 13329
law 13362
subst 13331 13324 9657 13361 13363
+ 1 13326
= 13327 13365
refl 13325
law 13367
subst 13366 13313 2234 13339 13368
subst 13328 13329 9658 13364 13369
spec 13351 2464 13359
subst 13323 13325 9658 13370 13371
refl 13320
law 13373
subst 13322 13314 9658 13372 13374
+ 1 13317
= 13318 13376
refl 13315
law 13378
subst 13377 13313 2234 13339 13379
subst 13319 13320 9659 13375 13380
spec 13351 3522 13359
subst 13312 13315 9659 13381 13382
= 8630 8627
* 2234 367
refl 13385
law 13386
subst 13384 367 3523 3591 13387
subst 8631 13310 9659 13383 13388
subst 8631 9659 4553 13183 13389
subst 8631 4553 8632 13309 13390
subst 8629 367 208 1760 13391
mp 8612 8626 13392
mp 8610 1760 13393
intro 13394
gen 13395
mp 3508 3604 13396
intro 13397
dne 13398
refl 2168
law 13400
subst 8608 2168 3610 13399 13401
* 3458 1
= 13403 8609
= 1 250
subst 450 17 252 1760 8113
refl 252
law 13407
subst 13405 252 17 13406 13408
refl 3610
law 13410
subst 13404 17 252 13409 13411
subst 8607 3610 2168 13402 13412
* 1 250
= 13414 8606
= 1 249
= 1 3458
refl 3437
law 13418
subst 13417 3437 250 1760 13419
refl 250
law 13421
subst 13416 250 3437 13420 13422
refl 8605
law 13424
subst 13415 3437 250 13423 13425
subst 8604 8605 2168 13413 13426
* 1 13414
= 1 8603
* 1 64
* 5 13430
* 5 3635
* 17 13432
= 13433 1
* 5 64
* 1 13435
* 17 3635
* 5 13437
= 13438 59
= 13437 1
* 64 5
* 3635 1
* 5 70
= 13442 13443
spec 86 1 1760
spec 85 5 13445
spec 13444 5 13446
* 59 5
* 69 17
= 13449 265
= 70 265
spec 66 5 1760
spec 13451 1 13452
refl 13448
law 13454
subst 13450 59 64 13453 13455
= 1 13449
* 163 1
* 127 59
= 13458 13459
all 13460
spec 86 5 1760
spec 13461 1 13462
spec 84 5 13463
subst 13457 13448 13435 13464 13455
subst 13440 13448 13441 13456 13465
subst 13440 13441 13414 13447 13466
refl 13436
law 13468
subst 13439 13435 13414 13467 13469
spec 13444 64 13446
* 59 64
* 69 3635
* 1 3635
= 13473 13474
refl 13472
law 13476
subst 13475 59 64 13453 13477
= 1 13473
spec 84 64 13463
subst 13479 13472 13431 13480 13477
subst 13434 13472 268 13478 13481
subst 13434 268 13436 13471 13482
subst 13434 13436 13428 13470 13483
* 5 252
* 5 13485
* 17 250
* 17 13487
= 13488 70
= 13487 1
* 1 59
* 5 69
= 13492 59
refl 13491
law 13494
subst 13493 59 64 13453 13495
* 64 1
spec 13444 1 13446
* 59 1
* 69 5
= 13500 64
refl 13499
law 13502
subst 13501 59 64 13453 13503
= 1 13500
spec 84 1 13463
subst 13505 13499 13485 13506 13503
subst 13490 13499 13497 13504 13507
subst 13490 13497 13491 13498 13508
subst 13490 13491 13430 13496 13509
refl 13486
law 13511
subst 13489 13485 13430 13510 13512
* 17 70
= 788 13514
spec 13461 5 13462
spec 13515 252 13516
subst 8604 13486 13431 13513 13517
subst 8604 13431 13428 13484 13518
refl 8602
law 13520
subst 13429 8602 13428 13519 13521
* 3635 3635
= 13523 1
subst 13524 13436 13428 13470 13471
* 64 59
* 3635 69
= 13527 13442
refl 13526
law 13529
subst 13528 59 64 13453 13530
* 1 69
= 8514 13532
refl 8600
law 13534
subst 13533 59 64 13453 13535
subst 8601 13526 268 13531 13536
subst 8601 268 13428 13525 13537
subst 8601 13428 8602 13522 13538
subst 8601 8602 2168 13427 13539
spec 888 59 1760
subst 8599 8600 2168 13540 13541
mp 8528 8588 13542
spec 888 529 1760
mp 8513 13543 13544
refl 59
law 13546
subst 8501 59 529 13545 13547
subst 8118 529 59 13548 8124
refl 1633
law 13550
subst 8500 59 529 13549 13551
= 1 8496
subst 13553 8147 8222 12347 12345
+ 8222 0
add0 8222
law 13556
= 8497 2493
refl 8148
law 13559
subst 13558 8147 8222 12347 13560
subst 8498 13555 8222 13557 13561
subst 8498 8222 8147 13554 13562
subst 8498 8147 1633 13552 13563
= 1 8497
subst 13565 8148 2306 1760 13560
subst 8495 8148 1633 13564 13566
mp 3419 1760 13567
+ 2306 250
= 13569 1
+ 1884 17
+ 2306 127
= 13572 1
+ 17 1884
+ 127 2306
= 13575 1
+ 17 4593
+ 127 9575
= 13578 1
+ 2854 51
= 13580 3458
= 1 709
refl 148
law 13583
subst 13582 148 127 1760 13584
subst 13581 127 148 13585 13419
= 1 9587
= 9587 1
= 12072 1
+ 17 7171
spec 4091 7016 4092
= 12079 128
= 12078 1
+ 51 142
+ 142 13594
spec 9095 142 9101
= 12090 2854
spec 2856 51 2857
refl 7114
law 13599
subst 13597 4096 13594 13598 13600
+ 8222 1
+ 529 2854
= 13602 13603
spec 9120 142 9121
spec 13604 51 13605
subst 13593 7114 13595 13601 13606
subst 13593 13595 7171 13596 13607
refl 7104
law 13609
subst 13592 7103 7171 13608 13610
+ 11998 1
+ 127 13602
= 13612 13613
spec 2812 7016 2813
spec 13614 51 13615
subst 13589 7104 13590 13611 13616
subst 13589 13590 7018 13591 13617
= 9587 4106
= 9586 1
+ 529 128
= 13621 2863
spec 9099 17 9100
spec 13622 142 13623
= 9586 2854
refl 4586
law 13626
subst 13625 148 528 2877 13627
subst 13620 8033 7017 13624 13628
refl 4587
law 13630
subst 13619 4586 7017 13629 13631
subst 13588 7088 7018 13618 13632
subst 13587 4587 7018 13633 13631
= 13578 128
= 9575 1
= 9575 4106
subst 13637 3059 7016 8309 13086
subst 13636 7103 7171 13608 13638
refl 13577
law 13640
subst 13635 4593 7171 13639 13641
subst 13579 13590 7018 13591 13642
subst 13579 7018 4587 13634 13643
subst 13579 4587 3437 13586 13644
= 128 13578
subst 13646 4593 1884 13088 13641
subst 13576 13577 3437 13645 13647
subst 13576 3437 250 1760 13648
+ 2306 1
+ 1 2306
= 13650 13651
spec 15 1884 1760
spec 13652 17 13653
subst 13573 13574 250 13649 13654
= 13650 13572
refl 13571
law 13657
subst 13656 17 252 13409 13658
subst 13570 13571 250 13655 13659
mp 3421 1760 13660
= 1884 1
+ 3437 17
+ 1 127
= 13664 251
= 971 251
refl 304
law 13667
subst 13666 252 17 13406 13668
subst 13665 250 3437 13420 13669
+ 3458 127
= 1 13671
= 13671 1
+ 4587 17
+ 9587 127
= 13675 1
= 9579 1
= 388 4593
subst 13678 127 148 13585 4596
subst 13677 4571 688 1760 13679
= 1 9579
= 12976 1
+ 17 7018
spec 4091 7017 4092
= 12981 128
refl 8016
law 13686
subst 13685 7088 7018 13618 13687
+ 12366 1
+ 127 13612
= 13689 13690
spec 2812 7017 2813
spec 13691 51 13692
subst 13682 8016 13683 13688 13693
subst 13682 13683 7400 13684 13694
= 9579 4106
= 9578 1
= 12992 1
= 12996 1
= 12999 128
refl 8034
law 13701
subst 13700 8033 7017 13624 13702
spec 2864 528 2865
subst 13699 8034 7399 13703 13704
= 13012 1
= 13016 2862
= 13011 1
= 13020 1
= 13023 128
refl 8057
law 13711
subst 13710 7313 142 8293 13712
= 13020 8297
spec 56 17 1760
refl 8054
law 13716
subst 13714 3187 17 13715 13717
subst 13709 8057 528 13713 13718
* 51 128
+ 7311 55
= 13720 13721
spec 4467 17 4468
spec 13722 142 13723
subst 13708 8054 528 13719 13724
refl 8050
law 13726
subst 13707 8046 528 13725 13727
+ 1 13011
= 13012 13729
refl 8047
law 13731
subst 13730 8046 528 13725 13732
subst 13706 8050 8030 13728 13733
spec 3125 528 3132
subst 13698 8047 8030 13734 13735
subst 13698 8030 7399 13705 13736
= 13048 3106
refl 8082
law 13739
subst 13738 148 528 2877 13740
* 1 709
= 9578 13742
refl 4577
law 13744
subst 13743 338 2464 2479 13745
subst 13697 8082 8027 13741 13746
subst 13697 8027 7399 13737 13747
refl 4578
law 13749
subst 13696 4577 7399 13748 13750
subst 13677 8011 7400 13695 13751
subst 13681 4578 7400 13752 13750
+ 7018 17
+ 11999 127
= 13755 1
+ 7017 17
+ 51 13757
+ 11998 127
+ 51 13759
= 13760 275
= 13759 1
+ 7016 17
+ 17 13763
+ 8222 127
+ 127 13765
= 13766 128
= 13765 1
spec 13604 17 13605
subst 13768 4586 8033 13628 13769
subst 13768 8033 7017 13624 13770
refl 13764
law 13772
subst 13767 13763 7017 13771 13773
spec 13614 17 13615
subst 13762 13764 7399 13774 13775
refl 13758
law 13777
subst 13761 13757 7399 13776 13778
+ 11999 1
+ 51 13612
= 13780 13781
spec 3537 7017 3538
spec 13782 17 13783
subst 13756 13758 7400 13779 13784
= 13675 13664
refl 13674
law 13787
subst 13786 4587 7018 13633 13788
subst 13676 13754 7400 13785 13789
subst 13676 7400 4578 13753 13790
subst 13676 4578 688 13680 13791
+ 13580 127
= 13793 13675
refl 127
law 13795
subst 2392 127 148 13585 13796
subst 13794 148 127 13797 13788
subst 13673 13674 688 13792 13798
refl 13663
law 13800
subst 13672 13663 688 13799 13801
subst 13662 13663 304 13670 13802
mp 3422 1760 13803
+ 1884 688
+ 13805 51
= 59 13806
imp 13807 89
all 13808
imp 13809 89
imp 13810 737
spec 13811 1 1760
= 1 3480
subst 13813 3458 249 1760 9129
= 70 142
imp 13815 89
all 13816
imp 13817 89
= 70 556
imp 13819 89
all 13820
imp 13821 89
imp 13818 13822
spec 1047 1 1760
spec 1046 17 13824
spec 13823 17 13825
mp 329 13826 1760
subst 484 249 3458 13814 13827
mp 3484 13812 13828
subst 2392 127 250 1760 13796
imp 1681 89
all 13831
imp 13832 89
= 70 163
imp 13834 89
all 13835
imp 13836 89
imp 13833 13837
spec 1046 5 13824
spec 13838 5 13839
mp 806 13840 1760
subst 484 250 127 13830 13841
mp 325 13829 13842
intro 13843
intro 13844
gen 13845
mp 1352 13804 13846
intro 13847
mp 3424 13661 13848
intro 13849
mp 3427 13568 13850
intro 13851
mp 3430 8494 13852
intro 13853
mp 8492 8493 13854
intro 13855
intro 13856
mp 3445 1760 1760
intro 13858
intro 13859
mp 3447 1760 13860
intro 13861
dne 13862
mp 3445 13857 13863
intro 13864
mp 3444 1760 1760
intro 13866
intro 13867
mp 3447 1760 13868
intro 13869
dne 13870
mp 3444 13865 13871
intro 13872
mp 3448 13873 1760
mp 8475 1760 13874
intro 13875
gen 13876
mp 3450 1760 13877
intro 13878
dne 13879
mp 8456 1760 13880
intro 13881
gen 13882
mp 3453 8437 13883
intro 13884
dne 13885
intro 13886
= 59 2306
imp 13888 89
all 13889
imp 13890 89
imp 1888 317
imp 13891 13892
spec 13893 1 1760
= 59 13574
imp 13895 89
all 13896
imp 13897 89
= 70 150
imp 13899 89
all 13900
imp 13901 89
imp 13902 484
imp 13833 13903
spec 509 1 1760
spec 508 5 13905
spec 13904 688 13906
mp 806 13907 1760
+ 5 688
= 1 13574
= 13574 1
+ 5 4571
= 13577 1
= 4598 3437
subst 13914 17 150 4606 4109
= 1 4587
subst 13916 4582 7014 7149 7147
= 13577 25
refl 13912
law 13919
subst 13918 4571 7090 7379 13920
subst 13913 7091 7014 7100 13921
subst 13913 7014 4582 13917 13922
subst 13913 4582 3465 13915 13923
= 25 13577
= 1 1884
refl 688
law 13927
subst 13926 688 4571 4597 13928
subst 13925 4571 688 13929 13920
subst 13911 13912 3465 13924 13930
refl 13909
law 13932
subst 13910 13909 3465 13931 13933
subst 484 3465 13909 13934 1760
mp 13898 13908 13935
mp 1888 13894 13936
+ 3465 5
= 13663 1
+ 4582 5
= 13674 1
= 388 4571
subst 13942 17 150 4606 8121
subst 8009 3029 529 1760 13943
= 1 4578
subst 13945 4575 7397 8097 8095
+ 7014 5
= 13754 1
+ 7013 5
+ 51 13949
= 13758 275
= 13757 1
+ 7012 5
+ 5 13953
= 13764 25
= 13763 1
spec 7121 5 7122
subst 13956 4581 7138 7144 13957
subst 13956 7138 7013 7139 13958
refl 13954
law 13960
subst 13955 13953 7013 13959 13961
spec 7131 5 7132
subst 13952 13954 7396 13962 13963
refl 13950
law 13965
subst 13951 13949 7396 13964 13966
+ 7018 1
+ 51 7129
= 13968 13969
spec 3537 7013 3538
spec 13970 5 13971
subst 13948 13950 7397 13967 13972
= 13674 42
refl 13940
law 13975
subst 13974 4582 7014 7149 13976
subst 13941 13947 7397 13973 13977
subst 13941 7397 4575 13946 13978
subst 13941 4575 529 13944 13979
+ 4598 17
= 13981 13674
subst 13982 150 17 8114 13976
subst 13939 13940 529 13980 13983
= 70 3458
imp 13985 89
all 13986
imp 13987 89
+ 3458 5
= 70 13989
imp 13990 89
all 13991
imp 13992 89
imp 484 13993
imp 13988 13994
spec 1406 1 1760
spec 1405 3465 13996
spec 13995 5 13997
mp 3441 13998 1760
mp 806 13999 1760
subst 484 13938 529 13984 14000
mp 732 13937 14001
intro 14002
intro 14003
gen 14004
mp 3443 13887 14005
mp 3436 1760 14006
intro 14007
gen 14008
mp 122 3418 14009
intro 14010
dne 14011
intro 14012
imp 732 317
imp 1888 14014
all 14015
= 3349 252
all 13893
imp 1888 1350
all 14019
imp 14018 14020
imp 14017 14021
+ 2281 250
= 14023 252
= 59 8438
imp 14025 89
all 14026
imp 14027 89
imp 14028 330
all 14029
imp 14030 1352
imp 14024 14031
all 14032
spec 1417 529 1760
spec 14033 142 14034
spec 14022 127 14035
mp 3405 14036 1760
mp 14016 14037 1760
mp 739 14013 14038
intro 14039
mp 387 1760 1760
mp 1563 14041 1760
intro 14042
mp 2960 14040 14043
mp 2978 1760 14044
intro 14045
gen 14046
mp 1565 1760 14047
intro 14048
dne 14049
intro 14050
mp 1566 1760 1760
intro 14052
intro 14053
mp 1568 1760 14054
intro 14055
dne 14056
mp 1566 14051 14057
intro 14058
intro 14041
intro 14060
mp 1568 1760 14061
intro 14062
dne 14063
mp 387 14059 14064
intro 14065
mp 1570 1760 1760
intro 14067
intro 14068
mp 1572 1760 14069
intro 14070
dne 14071
mp 352 14072 2484
mp 1569 14066 14073
intro 14074
mp 2960 14075 14043
mp 2958 1760 14076
intro 14077
gen 14078
mp 1565 1760 14079
intro 14080
dne 14081
intro 14082
mp 1566 14083 14057
intro 14084
mp 387 14085 14064
intro 14086
mp 1569 14087 14073
intro 14088
mp 352 1760 1760
mp 1609 14090 1760
intro 14091
mp 2940 14089 14092
mp 2938 1760 14093
intro 14094
gen 14095
mp 1611 1760 14096
intro 14097
dne 14098
intro 14099
mp 1612 1760 1760
intro 14101
intro 14102
mp 1614 1760 14103
intro 14104
dne 14105
mp 1612 14100 14106
intro 14107
intro 14090
intro 14109
mp 1614 1760 14110
intro 14111
dne 14112
mp 352 14108 14113
intro 14114
mp 1616 1760 1760
intro 14116
intro 14117
mp 1618 1760 14118
intro 14119
dne 14120
mp 352 14121 2484
mp 1615 14115 14122
intro 14123
imp 1534 89
all 14125
spec 1075 1 1760
spec 1074 338 14127
imp 346 1011
= 759 127
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
imp 342 14134
imp 14135 89
imp 352 14136
imp 14137 89
imp 14129 14138
imp 14139 89
imp 14140 317
imp 2391 14141
imp 2571 14142
imp 728 14143
= 3387 250
= 0 529
imp 346 14146
= 354 688
imp 14148 89
all 14149
imp 14150 89
imp 14151 89
imp 352 14152
imp 14153 89
imp 352 14154
imp 14155 89
imp 14147 14156
imp 14157 89
imp 2341 1574
imp 14158 14159
imp 14145 14160
all 14161
+ 2234 249
= 14163 250
= 0 688
imp 346 14165
= 354 1884
imp 14167 89
all 14168
imp 14169 89
imp 14170 89
imp 352 14171
imp 14172 89
imp 352 14173
imp 14174 89
imp 14166 14175
imp 14176 89
imp 14177 1575
imp 14164 14178
all 14179
all 14180
spec 1580 127 1760
spec 14181 17 14182
spec 14162 5 14183
spec 14144 1 14184
mp 262 14185 1760
mp 1560 14186 1760
mp 1573 14187 1760
mp 1534 14188 1760
subst 14140 1 51 14189 1760
mp 1632 1760 14190
intro 14191
gen 14192
mp 14126 14128 14193
intro 14194
dne 14195
mp 399 14124 14196
intro 14197
intro 14198
intro 14199
intro 14200
gen 14201
gen 14202
gen 14203
mp 1659 2920 14204
intro 14205
= 6470 142
imp 14207 89
all 14208
imp 14209 89
= 881 142
imp 14211 89
all 14212
imp 14213 89
= 940 875
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
imp 14214 14219
imp 14220 89
imp 14221 136
imp 14210 14222
= 971 529
imp 14224 89
all 14225
imp 14226 89
= 881 529
imp 14228 89
all 14229
imp 14230 89
= 2992 875
imp 14232 89
all 14233
imp 14234 89
imp 14235 89
imp 14231 14236
imp 14237 89
imp 14238 123
imp 14227 14239
all 14240
spec 991 17 1760
spec 14241 5 14242
spec 14223 1 14243
mp 975 1760 1760
intro 14245
intro 14246
mp 1600 1760 14247
intro 14248
dne 14249
mp 975 14244 14250
mp 987 14251 1760
mp 123 1964 14252
= 971 142
imp 14254 89
all 14255
imp 14256 89
imp 14221 123
imp 14257 14258
spec 14241 1 14242
spec 14259 5 14260
mp 979 1760 1760
intro 14262
intro 14263
mp 986 1760 14264
intro 14265
dne 14266
mp 979 14261 14267
mp 1601 14268 1760
mp 219 14253 14269
intro 14270
intro 14271
gen 14272
gen 14273
gen 14274
mp 1606 14206 14275
intro 14276
+ 939 17
+ 14278 1
= 14279 150
imp 14280 89
all 14281
imp 14282 89
= 1583 14278
imp 14284 89
all 14285
imp 14286 89
s 709
+ 14288 1
+ 1165 127
= 14289 14290
imp 14291 89
all 14292
imp 14293 89
+ 14290 1
= 14295 5
imp 14296 89
all 14297
imp 14298 89
= 14289 5
imp 14300 89
all 14301
imp 14302 89
imp 14299 14303
imp 14294 14304
s 9581
+ 14306 1
= 14307 17
imp 14308 89
all 14309
imp 14310 89
= 14307 5
imp 14312 89
all 14313
imp 14314 89
imp 123 14315
imp 14311 14316
all 14317
+ 412 5
s 150
spec 140 14320 1760
spec 14318 14319 14321
spec 14305 25 14322
= 14320 14319
= 1582 1
imp 14325 14303
spec 125 14320 1760
spec 14326 14319 14327
= 1 14278
s 143
= 940 14330
spec 11 127 1760
spec 14331 5 14332
refl 14319
law 14334
subst 14329 14319 14320 14333 14335
mp 14324 14328 14336
mp 14287 14323 14337
= 2992 142
imp 14339 89
all 14340
imp 14341 89
= 14295 2809
imp 14343 89
all 14344
imp 14345 89
imp 136 14346
imp 14342 14347
= 3009 529
imp 14349 89
all 14350
imp 14351 89
+ 3008 17
+ 14353 1
= 14354 6366
imp 14355 89
all 14356
imp 14357 89
imp 123 14358
imp 14352 14359
all 14360
s 1884
+ 14362 1
= 14363 127
imp 14364 89
all 14365
imp 14366 89
+ 14362 17
+ 14368 1
= 14369 150
imp 14370 89
all 14371
imp 14372 89
imp 123 14373
imp 14367 14374
all 14375
all 14376
spec 159 412 1760
spec 14377 17 14378
spec 14361 5 14379
spec 14348 1 14380
mp 944 14381 1760
mp 123 14382 1760
mp 14283 14338 14383
intro 14384
intro 14385
gen 14386
gen 14387
gen 14388
gen 14389
mp 1593 14277 14390
intro 14391
spec 2068 1 2069
spec 2067 51 14393
= 1536 2039
imp 14395 89
all 14396
imp 14397 89
imp 14398 89
all 14399
imp 14400 89
+ 260 353
= 2147 14402
imp 14403 89
all 14404
imp 14405 89
imp 14406 89
all 14407
imp 14408 89
+ 726 353
= 2057 14410
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
all 14415
imp 14416 89
+ 726 1535
= 14418 1537
imp 14419 89
all 14420
imp 14421 89
imp 14422 89
all 14423
imp 14424 89
imp 14425 2064
imp 14417 14426
spec 2134 1 2135
spec 2133 250 14428
spec 14427 51 14429
= 2147 14410
imp 14431 89
all 14432
imp 14433 89
imp 14434 89
all 14435
imp 14436 89
imp 14425 14437
spec 2164 250 2165
spec 14438 1 14439
imp 14140 14425
spec 1546 5 1760
spec 14441 1 14442
mp 1534 14443 1760
mp 1544 14440 14444
mp 14409 14430 14445
+ 3349 1535
= 14447 1537
imp 14448 89
all 14449
imp 14450 89
imp 14451 89
all 14452
imp 14453 89
+ 0 51
spec 3 51 1760
= 14418 2039
imp 14457 89
all 14458
imp 14459 89
imp 14460 89
all 14461
imp 14462 89
= 2361 1537
imp 14464 89
all 14465
imp 14466 89
imp 14467 89
all 14468
imp 14469 89
= 14447 2183
imp 14471 89
all 14472
imp 14473 89
imp 14474 89
all 14475
imp 14476 89
imp 14470 14477
imp 2547 14478
+ 2281 127
+ 14480 1535
= 14481 2183
imp 14482 89
all 14483
imp 14484 89
imp 14485 89
all 14486
imp 14487 89
imp 2064 14488
imp 2554 14489
all 14490
= 2308 2080
imp 14492 89
all 14493
imp 14494 89
imp 14495 89
all 14496
imp 14497 89
+ 2307 127
+ 14499 1535
+ 148 353
= 14500 14501
imp 14502 89
all 14503
imp 14504 89
imp 14505 89
all 14506
imp 14507 89
imp 2064 14508
imp 14498 14509
all 14510
all 14511
= 2096 2080
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
all 14517
imp 14518 89
+ 709 1535
= 14520 14501
imp 14521 89
all 14522
imp 14523 89
imp 14524 89
all 14525
imp 14526 89
imp 2064 14527
imp 14519 14528
all 14529
all 14530
all 14531
spec 724 338 1760
spec 14532 260 14533
spec 14512 0 14534
spec 14491 249 14535
spec 14479 51 14536
mp 1560 2584 1760
mp 2582 14537 14538
imp 770 14470
spec 1546 17 1760
spec 14540 51 14541
mp 1573 14542 1760
mp 14463 14539 14543
subst 14454 14455 51 14456 14544
subst 2430 261 250 1760 14545
mp 14401 14446 14546
mp 2430 14394 14547
mp 1531 1760 1760
intro 14549
intro 14550
mp 1533 1760 14551
intro 14552
dne 14553
mp 352 14554 2484
mp 1529 14555 2638
intro 14556
dne 14557
mp 342 14548 14558
mp 387 14559 2501
intro 14560
intro 14561
intro 14562
intro 14563
gen 14564
gen 14565
gen 14566
gen 14567
mp 1581 14392 14568
intro 14569
= 861 1
subst 807 1 51 1760 1993
subst 14571 51 1 14572 7340
+ 249 353
= 14418 14574
imp 14575 89
all 14576
imp 14577 89
imp 14578 89
all 14579
imp 14580 89
+ 1137 353
= 14418 14582
imp 14583 89
all 14584
imp 14585 89
imp 14586 89
all 14587
imp 14588 89
imp 2130 14589
imp 2123 14590
+ 1419 1535
+ 161 353
= 14592 14593
imp 14594 89
all 14595
imp 14596 89
imp 14597 89
all 14598
imp 14599 89
imp 2064 14600
imp 14519 14601
all 14602
= 2209 2080
imp 14604 89
all 14605
imp 14606 89
imp 14607 89
all 14608
imp 14609 89
* 688 127
+ 14611 1535
= 14612 14593
imp 14613 89
all 14614
imp 14615 89
imp 14616 89
all 14617
imp 14618 89
imp 2064 14619
imp 14610 14620
all 14621
all 14622
all 14603
all 14624
spec 1521 338 1760
spec 14625 5 14626
spec 14623 1 14627
spec 14603 5 14628
spec 14591 1 14629
spec 2164 1 2165
spec 2163 5 14631
= 2147 2080
imp 14633 89
all 14634
imp 14635 89
imp 14636 89
all 14637
imp 14638 89
imp 14140 14639
imp 306 450
= 1060 142
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
imp 618 14646
imp 14647 89
imp 279 14648
imp 14649 89
imp 14641 14650
imp 14651 89
+ 529 456
= 516 14653
imp 14654 89
all 14655
imp 14656 89
imp 14657 89
all 14658
imp 14659 89
imp 14652 14660
all 14661
spec 1240 5 1760
spec 14662 338 14663
spec 14640 1 14664
mp 1534 14665 1760
mp 2162 14632 14666
mp 2064 14630 14667
mp 2064 14668 14667
subst 14581 1 51 1760 14669
subst 14425 861 1 14573 14670
intro 14671
spec 344 1 1760
mp 342 14673 14558
mp 207 14674 1760
mp 317 14672 14675
mp 1544 1760 14676
intro 14677
= 246 1
mul0 0
law 14680
subst 14679 0 1 2002 14681
subst 14581 1 0 1760 14669
subst 14425 246 1 14682 14683
mp 1544 1760 14684
intro 14685
mp 207 14678 14686
intro 14687
dne 14688
intro 14689
gen 14690
gen 14691
mp 1547 14570 14692
intro 14693
+ 1189 689
= 14695 1508
imp 14696 89
all 14697
imp 14698 89
imp 14699 89
all 14700
imp 14701 89
+ 1189 691
= 1507 14703
imp 14704 89
all 14705
imp 14706 89
imp 14707 89
all 14708
imp 14709 89
+ 9046 2711
+ 9045 2713
= 14711 14712
imp 14713 89
all 14714
imp 14715 89
imp 14716 89
all 14717
imp 14718 89
+ 9045 2711
+ 17 2713
= 14720 14721
imp 14722 89
all 14723
imp 14724 89
imp 14725 89
all 14726
imp 14727 89
= 14711 14721
imp 14729 89
all 14730
imp 14731 89
imp 14732 89
all 14733
imp 14734 89
imp 14728 14735
imp 14719 14736
* 1884 529
+ 14738 13212
+ 127 13213
= 14739 14740
imp 14741 89
all 14742
imp 14743 89
imp 14744 89
all 14745
imp 14746 89
+ 127 13212
+ 17 13213
= 14748 14749
imp 14750 89
all 14751
imp 14752 89
imp 14753 89
all 14754
imp 14755 89
= 14739 14749
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
all 14761
imp 14762 89
imp 14756 14763
imp 14747 14764
all 14765
* 8438 5
+ 142 14767
* 8438 1
+ 127 14769
= 14768 14770
imp 14771 89
all 14772
imp 14773 89
imp 14774 89
all 14775
imp 14776 89
+ 127 14767
+ 17 14769
= 14778 14779
imp 14780 89
all 14781
imp 14782 89
imp 14783 89
all 14784
imp 14785 89
= 14768 14779
imp 14787 89
all 14788
imp 14789 89
imp 14790 89
all 14791
imp 14792 89
imp 14786 14793
imp 14777 14794
all 14795
all 14796
spec 662 142 1760
spec 14797 163 14798
spec 14766 69 14799
spec 14737 70 14800
+ 1853 2711
+ 1422 2713
= 14802 14803
imp 14804 89
all 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
imp 2721 14810
+ 1884 13212
= 14812 14740
imp 14813 89
all 14814
imp 14815 89
imp 14816 89
all 14817
imp 14818 89
* 1884 17
+ 14820 13212
+ 1137 13213
= 14821 14822
imp 14823 89
all 14824
imp 14825 89
imp 14826 89
all 14827
imp 14828 89
imp 14819 14829
all 14830
+ 161 14767
+ 1137 14769
= 14832 14833
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
all 14838
imp 14839 89
imp 14777 14840
all 14841
all 14842
spec 1491 142 1760
spec 14843 127 14844
spec 14831 17 14845
spec 14811 5 14846
mp 699 14847 1760
mp 14710 14801 14848
+ 142 2711
+ 127 2713
= 14850 14851
imp 14852 89
all 14853
imp 14854 89
imp 14855 89
all 14856
imp 14857 89
+ 1329 2711
+ 1334 2713
= 14859 14860
imp 14861 89
all 14862
imp 14863 89
imp 14864 89
all 14865
imp 14866 89
imp 14858 14867
+ 529 13212
= 14869 14740
imp 14870 89
all 14871
imp 14872 89
imp 14873 89
all 14874
imp 14875 89
+ 1324 13212
+ 1334 13213
= 14877 14878
imp 14879 89
all 14880
imp 14881 89
imp 14882 89
all 14883
imp 14884 89
imp 14876 14885
all 14886
+ 1329 14767
+ 1334 14769
= 14888 14889
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
all 14894
imp 14895 89
imp 14777 14896
all 14897
all 14898
spec 1505 142 1760
spec 14899 5 14900
spec 14887 1 14901
spec 14868 17 14902
mp 708 14903 1760
mp 14702 14849 14904
intro 14905
intro 14906
gen 14907
gen 14908
gen 14909
gen 14910
gen 14911
mp 1522 14694 14912
intro 14913
+ 3825 689
+ 3746 691
= 14915 14916
imp 14917 89
all 14918
imp 14919 89
imp 14920 89
all 14921
imp 14922 89
+ 8656 2711
+ 8655 2713
= 14924 14925
imp 14926 89
all 14927
imp 14928 89
imp 14929 89
all 14930
imp 14931 89
* 688 1137
+ 3825 14933
= 14934 14916
imp 14935 89
all 14936
imp 14937 89
spec 14930 69 1760
* 529 69
+ 1329 14940
* 529 70
+ 1334 14942
= 14941 14943
spec 14936 70 1760
= 14934 1
* 17 542
* 127 2722
= 14948 1
* 17 543
* 127 2733
= 14951 1
* 1 1324
+ 14953 1334
* 688 163
+ 3746 14955
= 1 14956
= 14956 1
+ 1334 14953
+ 1 3746
= 4169 14960
spec 15 1334 1760
spec 14961 14953 14962
= 14956 4169
= 14955 1
* 529 265
* 688 3636
= 14967 1
* 1 1422
* 5 14611
= 14970 59
spec 2783 17 2784
refl 14969
law 14973
subst 14971 1422 1324 14972 14974
* 2755 17
* 2762 1
* 5 691
= 14977 14978
spec 85 529 13445
spec 14979 17 14980
* 533 17
* 689 127
= 14983 263
refl 14982
law 14985
subst 14984 533 2755 2785 14986
= 1 14983
* 689 1
* 688 59
= 14989 14990
* 2711 1
* 1884 59
= 14992 14993
all 14994
spec 86 529 1760
spec 14995 1 14996
spec 14991 17 14997
subst 14988 14982 14966 14998 14986
subst 14968 14982 14976 14987 14999
subst 14968 14976 14969 14981 15000
subst 14968 14969 14953 14975 15001
= 14955 691
spec 4049 1 4050
refl 14942
law 15005
subst 15003 70 265 15004 15006
subst 14965 14966 14953 15002 15007
refl 14943
law 15009
subst 14964 14942 14953 15008 15010
subst 14958 14959 14954 14963 15011
subst 14957 14943 14954 15012 15010
* 17 2760
+ 2762 142
* 127 15015
= 15016 1
* 17 2755
+ 15018 1334
* 127 2762
+ 15020 3746
= 15021 14960
= 15020 1
* 265 529
* 3636 1
* 5 456
= 15025 15026
spec 85 17 13445
spec 15027 529 15028
* 70 529
* 163 688
= 15031 2782
refl 15030
law 15033
subst 15032 70 265 15004 15034
= 1 15031
* 142 59
= 1835 15037
all 15038
spec 86 17 1760
spec 15039 1 15040
spec 13460 529 15041
subst 15036 15030 15018 15042 15034
subst 15023 15030 15024 15035 15043
subst 15023 15024 14953 15029 15044
refl 15019
law 15046
subst 15022 15018 14953 15045 15047
* 127 2763
+ 15020 456
= 15049 15050
* 142 8
+ 556 558
= 15052 15053
all 15054
spec 74 17 1760
spec 15055 2755 15056
spec 15051 127 15057
subst 15017 15019 14954 15048 15058
= 14951 456
refl 14950
law 15061
subst 15060 543 2760 2789 15062
subst 14952 15014 14954 15059 15063
subst 14952 14954 14943 15013 15064
= 14948 456
refl 14947
law 15067
subst 15066 542 543 1760 15068
subst 14949 14950 14943 15065 15069
* 5 1324
+ 15071 1329
= 1 14948
* 17 2841
+ 2838 529
* 127 15075
= 15076 1
* 17 2833
+ 15078 1329
* 127 2838
+ 15080 3825
+ 1 3825
= 15081 15082
= 15080 1
* 3635 529
* 17 456
= 3901 15086
spec 13461 17 13462
spec 15087 529 15088
* 69 529
* 1137 688
= 15091 2782
refl 15090
law 15093
subst 15092 69 3635 4051 15094
= 1 15091
* 127 70
= 1292 15097
spec 15039 5 15040
spec 15098 529 15099
subst 15096 15090 15078 15100 15094
subst 15084 15090 15085 15095 15101
subst 15084 15085 15071 15089 15102
refl 15079
law 15104
subst 15083 15078 15071 15103 15105
* 127 2843
+ 15080 456
= 15107 15108
spec 15055 2833 15056
spec 15109 142 15110
subst 15077 15079 15072 15106 15111
subst 15066 542 2841 2890 15068
subst 14949 15074 15072 15112 15113
subst 15073 14947 15072 15114 15068
+ 1329 15071
= 4225 15082
spec 15 1329 1760
spec 15117 15071 15118
= 14934 4225
= 14933 1
* 529 3635
* 688 1334
= 15123 1
* 5 1422
* 17 14611
= 15126 70
refl 15125
law 15128
subst 15127 1422 1324 14972 15129
* 2833 17
* 2838 1
* 17 691
= 15132 15133
spec 13461 529 13462
spec 15134 17 15135
* 530 17
* 1853 127
= 15138 263
refl 15137
law 15140
subst 15139 530 2833 2871 15141
= 1 15138
* 688 70
= 1854 15144
spec 14995 5 14996
spec 15145 17 15146
subst 15143 15137 15122 15147 15141
subst 15124 15137 15131 15142 15148
subst 15124 15131 15125 15136 15149
subst 15124 15125 15071 15130 15150
= 14933 691
refl 14940
law 15153
subst 15152 69 3635 4051 15154
subst 15121 15122 15071 15151 15155
refl 14941
law 15157
subst 15120 14940 15071 15156 15158
subst 14946 15116 15072 15119 15159
subst 14946 15072 14947 15115 15160
subst 14946 14947 14943 15070 15161
mp 14944 14945 15162
intro 15163
mp 14938 14939 15164
intro 15165
mp 14932 1760 15166
intro 15167
gen 15168
mp 546 1760 15169
intro 15170
dne 15171
mp 14923 1760 15172
intro 15173
gen 15174
mp 549 1760 15175
intro 15176
dne 15177
intro 15178
gen 15179
gen 15180
gen 15181
gen 15182
mp 1506 14914 15183
intro 15184
+ 1419 14933
= 15186 14703
imp 15187 89
all 15188
imp 15189 89
spec 14717 69 1760
+ 161 14940
+ 1137 14942
= 15192 15193
spec 15188 70 1760
= 15186 1
* 542 17
* 2722 127
= 15198 1
* 543 17
* 2733 127
= 15201 1
+ 1189 14955
= 1 15203
= 15203 1
+ 1 14955
= 15203 15206
spec 4041 17 4042
refl 15193
law 15209
subst 15207 1137 1334 15208 15210
subst 15205 14943 14959 15011 15211
subst 15205 14959 14954 14963 15212
subst 15204 15193 14954 15213 15210
* 2760 17
* 15015 127
= 15216 1
+ 14976 1137
* 2762 127
+ 15219 1189
= 15220 1
+ 14953 1137
* 127 688
* 5 15223
+ 15224 1189
+ 15224 1
= 15225 15226
refl 15222
law 15228
subst 15227 1137 1334 15208 15229
+ 1 1189
= 15220 15231
= 15219 1
subst 15233 14969 14953 14975 14981
refl 15218
law 15235
subst 15232 14976 14953 15234 15236
subst 15221 15222 14954 15230 15237
* 15015 1
+ 14977 558
= 15239 15240
* 17 1884
+ 15242 5
* 15243 1
* 15242 1
+ 15245 59
= 15244 15246
all 15247
spec 80 2755 1760
spec 15248 127 15249
spec 15241 17 15250
subst 15217 15218 14954 15238 15251
= 15201 263
refl 15200
law 15254
subst 15253 543 2760 2789 15255
subst 15202 15215 14954 15252 15256
subst 15202 14954 15193 15214 15257
= 15198 263
refl 15197
law 15260
subst 15259 542 543 1760 15261
subst 15199 15200 15193 15258 15262
= 1 15198
* 2841 17
* 15075 127
= 15266 1
+ 15131 161
* 2838 127
+ 15269 1419
= 15270 1
+ 15071 161
* 17 15223
+ 15273 1419
+ 15273 1
= 15274 15275
spec 9058 17 9059
refl 15272
law 15278
subst 15276 161 1329 15277 15279
+ 1 1419
= 15270 15281
= 15269 1
subst 15283 15125 15071 15130 15136
refl 15268
law 15285
subst 15282 15131 15071 15284 15286
subst 15271 15272 15072 15280 15287
* 15075 1
+ 15132 533
= 15289 15290
* 127 1884
+ 15292 5
* 15293 1
* 15292 1
+ 15295 59
= 15294 15296
all 15297
spec 80 2833 1760
spec 15298 142 15299
spec 15291 17 15300
subst 15267 15268 15072 15288 15301
subst 15259 542 2841 2890 15261
subst 15199 15265 15072 15302 15303
subst 15264 15197 15072 15304 15261
+ 1 14933
= 15186 15306
refl 15192
law 15308
subst 15307 161 1329 15277 15309
subst 15196 14941 15116 15159 15310
subst 15196 15116 15072 15119 15311
subst 15196 15072 15197 15305 15312
subst 15196 15197 15193 15263 15313
mp 15194 15195 15314
intro 15315
mp 15190 15191 15316
intro 15317
mp 14719 1760 15318
intro 15319
gen 15320
mp 546 1760 15321
intro 15322
dne 15323
mp 14710 1760 15324
intro 15325
gen 15326
mp 549 1760 15327
intro 15328
dne 15329
intro 15330
gen 15331
gen 15332
gen 15333
gen 15334
mp 1492 15185 15335
intro 15336
imp 618 1477
all 15338
all 15339
= 7 6
imp 15341 89
all 15342
imp 15343 89
= 7 183
imp 15345 89
all 15346
imp 15347 89
imp 15348 1477
spec 15339 208 1760
spec 15349 1 15350
spec 107 208 1760
mp 15344 15351 15352
gen 15353
intro 15354
all 15349
imp 15339 15356
all 15357
= 7 0
imp 15359 89
all 15360
imp 15361 89
imp 15362 1477
all 15363
ind 15339
spec 196 1 1760
= 184 0
imp 15367 89
all 15368
imp 15369 89
imp 112 201
imp 15370 15371
= 980 17
imp 15373 89
all 15374
imp 15375 89
= 980 5
imp 15377 89
all 15378
imp 15379 89
imp 123 15380
imp 15376 15381
all 15382
spec 140 208 1760
spec 15383 0 15384
spec 15372 1 15385
mp 15362 15386 1760
spec 112 1 1760
mp 112 15387 15388
mp 195 15366 15389
intro 15390
dne 15391
intro 15392
gen 15393
mp 15364 15365 15394
imp 2654 89
imp 325 89
imp 813 15397
imp 15398 89
imp 15399 89
all 15400
spec 1039 17 1760
mp 15396 15402 1760
= 529 250
= 142 252
imp 15405 89
imp 15404 15406
imp 15407 89
imp 15408 89
all 15409
imp 15410 89
imp 15411 89
all 15412
imp 15413 89
= 688 250
= 529 252
imp 15416 89
imp 15415 15417
imp 15418 89
imp 15419 89
all 15420
imp 15421 89
imp 15422 89
all 15423
imp 15424 89
= 1884 250
= 688 252
imp 15427 89
imp 15426 15428
imp 15429 89
imp 15430 89
all 15431
imp 15432 89
imp 15433 89
all 15434
imp 15435 89
= 2306 250
= 1884 252
imp 15438 89
imp 15437 15439
imp 15440 89
imp 15441 89
all 15442
imp 15443 89
imp 15444 89
all 15445
imp 15446 89
= 17 250
imp 15448 15439
imp 15449 89
imp 15450 89
all 15451
imp 15452 89
imp 15453 89
all 15454
= 2755 250
imp 806 13892
all 15457
imp 13891 317
imp 329 15459
all 15460
= 2762 252
= 127 250
= 2306 252
imp 15464 89
imp 15463 15465
imp 15466 89
imp 15467 89
all 15468
imp 15469 89
imp 15470 89
all 15471
imp 15472 89
imp 15462 15473
imp 15461 15474
= 7 1884
imp 15476 89
all 15477
imp 15478 89
= 7 2306
imp 15480 89
all 15481
imp 15482 89
imp 15483 1477
spec 15484 1 1760
= 128 1884
imp 15486 89
all 15487
imp 15488 89
= 143 5
imp 15490 89
all 15491
imp 15492 89
imp 15493 201
imp 1252 15494
spec 15383 17 15384
spec 15495 688 15496
= 7 1422
imp 15498 89
all 15499
imp 15500 89
= 383 142
imp 15502 89
all 15503
imp 15504 89
= 383 529
imp 15506 89
all 15507
imp 15508 89
s 3187
+ 15510 1
= 15511 530
imp 15512 89
all 15513
imp 15514 89
imp 123 15515
imp 279 15516
imp 15509 15517
= 383 688
imp 15519 89
all 15520
imp 15521 89
= 15511 689
imp 15523 89
all 15524
imp 15525 89
imp 123 15526
imp 279 15527
imp 15522 15528
all 15529
= 383 127
imp 15531 89
all 15532
imp 15533 89
= 15511 163
imp 15535 89
all 15536
imp 15537 89
imp 123 15538
imp 279 15539
imp 15534 15540
all 15541
all 15542
spec 956 51 1760
spec 15543 127 15544
spec 15530 1 15545
spec 15518 1 15546
imp 771 2392
imp 736 15548
all 15549
imp 15550 89
imp 15505 15551
mp 15505 1760 1760
intro 15553
intro 15554
mp 15552 1760 15555
intro 15556
dne 15557
mp 15505 15547 15558
imp 2026 283
imp 112 15560
spec 225 0 1760
spec 15561 1 15562
mp 112 15563 15388
= 688 0
= 1189 1
* 127 456
* 142 556
= 15568 1
* 127 0
* 127 15570
* 142 0
* 142 15572
= 15573 1
mul0 127
law 15575
= 15573 558
refl 15571
law 15578
subst 15577 15570 0 15576 15579
subst 15574 15570 0 15576 15580
* 142 558
= 15582 15573
subst 15583 0 1 2002 15579
subst 15569 15571 0 15581 15584
= 558 15568
= 1 556
refl 456
law 15588
subst 15587 456 17 1760 15589
subst 450 17 456 15590 8113
refl 15567
law 15592
subst 15586 456 17 15591 15593
subst 15566 15567 0 15585 15594
= 1 1189
refl 1137
law 15597
subst 15596 1137 688 1760 15598
subst 13662 1137 0 15595 15599
mp 15565 1760 15600
intro 15601
refl 0
law 15603
subst 206 0 1 1760 15604
mp 206 15602 15605
intro 15606
mp 2026 15564 15607
mp 283 15559 15608
spec 107 1 1760
mp 107 15609 15610
subst 15501 55 1 3115 15611
subst 201 456 17 1760 15612
mp 434 15497 15613
+ 7311 1
= 15615 1189
imp 15616 89
all 15617
imp 15618 89
= 128 7311
imp 15620 89
all 15621
imp 15622 89
= 143 7313
imp 15624 89
all 15625
imp 15626 89
+ 7313 1
= 15628 5
imp 15629 89
all 15630
imp 15631 89
imp 15632 15493
imp 15627 15633
= 2854 17
imp 15635 89
all 15636
imp 15637 89
= 2854 5
imp 15639 89
all 15640
imp 15641 89
imp 123 15642
imp 15638 15643
all 15644
spec 140 17 1760
spec 15645 3187 15646
spec 15634 1137 15647
= 17 3187
= 127 1
imp 15650 15493
spec 125 17 1760
spec 15651 3187 15652
= 1 7311
refl 3187
law 15655
subst 15654 3187 17 13715 15656
mp 15649 15653 15657
mp 15623 15648 15658
+ 1189 1
= 15660 1189
imp 15661 89
all 15662
imp 15663 89
= 15628 9045
imp 15665 89
all 15666
imp 15667 89
+ 9045 1
= 15669 5
imp 15670 89
all 15671
imp 15672 89
imp 15673 15632
imp 15668 15674
+ 8288 1
= 15676 17
imp 15677 89
all 15678
imp 15679 89
= 15676 5
imp 15681 89
all 15682
imp 15683 89
imp 123 15684
imp 15680 15685
all 15686
spec 140 3187 1760
spec 15687 1137 15688
spec 15675 1137 15689
= 128 127
imp 15691 89
all 15692
imp 15693 89
= 275 529
imp 15695 89
all 15696
imp 15697 89
= 15628 530
imp 15699 89
all 15700
imp 15701 89
imp 15493 15702
imp 15698 15703
= 275 688
imp 15705 89
all 15706
imp 15707 89
+ 3187 1
= 15709 689
imp 15710 89
all 15711
imp 15712 89
imp 123 15713
imp 15708 15714
all 15715
= 15709 163
imp 15717 89
all 15718
imp 15719 89
imp 123 15720
imp 455 15721
all 15722
all 15723
spec 172 51 1760
spec 15724 127 15725
spec 15716 17 15726
spec 15704 17 15727
imp 802 283
imp 352 15729
imp 123 283
imp 279 15731
all 15732
spec 140 51 1760
spec 15733 338 15734
spec 15730 127 15735
spec 117 51 1760
mp 352 15736 15737
mp 15505 15738 15558
mp 1248 15728 15739
spec 107 17 1760
mp 15694 15740 15741
mp 15619 15690 15742
= 1137 1137
imp 15566 15673
spec 125 1137 1760
spec 15745 1137 15746
mp 15744 15747 15598
mp 15664 15743 15748
mp 15619 15659 15749
subst 15493 1137 688 1760 15750
mp 15489 15614 15751
mp 15479 15485 15752
spec 1476 529 15753
spec 15475 5 15754
= 70 2306
imp 15756 89
all 15757
imp 15758 89
imp 14028 1350
all 15760
imp 15761 1352
imp 15759 15762
spec 1460 1 1760
spec 1459 688 15764
spec 15763 529 15765
* 1 260
= 15767 688
spec 1886 260 1760
* 5 726
= 15770 1
= 558 1189
subst 15772 17 456 15590 15598
subst 15569 1137 688 1760 15773
= 1 15568
* 127 263
* 5 142
* 142 15777
= 15778 1
* 263 127
* 15777 1
* 5 558
= 15781 15782
spec 85 127 13445
spec 15783 127 15784
* 456 127
* 556 142
= 15787 4040
spec 4041 1 4042
refl 15786
law 15790
subst 15788 456 263 15789 15791
= 1 15787
* 530 1
* 529 59
= 15794 15795
all 15796
spec 86 127 1760
spec 15797 1 15798
spec 15038 127 15799
subst 15793 15786 15776 15800 15791
subst 15779 15786 15780 15792 15801
subst 15779 15780 15767 15785 15802
= 15568 558
subst 15804 456 263 15789 15593
subst 15569 15776 15767 15803 15805
subst 15775 15567 15767 15806 15593
subst 15771 15567 688 15774 15807
mp 15768 15769 15808
intro 15809
mp 1888 15766 15810
mp 14018 15811 1760
mp 15458 15755 15812
= 142 208
imp 15814 89
all 15815
spec 213 127 1760
spec 2027 127 2028
imp 283 283
imp 2025 15819
spec 15733 51 15734
spec 15820 127 15821
mp 2025 15822 2036
mp 1248 15823 15739
mp 1248 15818 15824
subst 2392 127 0 1760 13796
mp 1548 15825 15826
intro 15827
mp 1841 15817 15828
= 2762 249
* 2762 208
* 249 208
= 15831 15832
* 15242 208
* 260 208
= 15834 15835
= 15242 260
imp 15836 15837
* 127 2306
* 15839 208
= 15840 236
= 15839 5
imp 15841 15842
all 15843
spec 244 2762 1760
spec 15844 249 15845
spec 15838 1 15846
* 260 1
= 15245 15848
* 15242 529
= 15850 1
* 556 688
* 249 142
* 1422 1884
= 15854 1
* 142 1884
= 15856 1
* 142 249
* 529 260
= 15859 1
* 17 1329
* 260 529
= 1 15862
= 15848 15567
spec 15039 17 15040
spec 15864 142 15865
refl 15853
law 15867
subst 15863 15853 15861 15866 15868
* 17 161
* 127 1419
= 15871 456
refl 15870
law 15873
subst 15872 161 1329 15277 15874
* 1329 17
* 127 533
= 3828 15877
spec 15039 142 15040
spec 15878 17 15879
* 161 17
* 1419 127
= 15882 263
refl 15881
law 15884
subst 15883 161 1329 15277 15885
= 1 15882
* 1419 1
* 529 456
= 15888 15889
all 14991
spec 86 142 1760
spec 15891 17 15892
spec 15890 17 15893
subst 15887 15881 15858 15894 15885
subst 15860 15881 15876 15886 15895
subst 15860 15876 15870 15880 15896
subst 15860 15870 15861 15875 15897
subst 15860 15861 15853 15869 15898
= 529 208
imp 15900 89
all 15901
spec 213 142 1760
spec 2027 142 2028
spec 15820 142 15821
mp 2025 15905 2036
spec 15730 142 15735
mp 352 15907 15737
imp 771 2342
imp 732 15909
all 15910
imp 15911 89
imp 15509 15912
mp 15509 1760 1760
intro 15914
intro 15915
mp 15913 1760 15916
intro 15917
dne 15918
mp 15509 15908 15919
mp 15698 15906 15920
mp 15698 15904 15921
subst 2342 142 0 1760 13079
mp 2559 15922 15923
intro 15924
mp 1843 15903 15925
= 15856 15859
* 15856 208
* 15859 208
= 15928 15929
* 529 2306
* 15931 208
* 688 726
* 15933 208
= 15932 15934
= 15931 15933
imp 15935 15936
* 688 8438
* 15938 208
= 15939 236
= 15938 5
imp 15940 15941
all 15942
spec 244 15856 1760
spec 15943 15859 15944
spec 15937 1 15945
* 15931 1
* 15933 1
= 15947 15948
* 15931 688
= 15950 1
* 9045 1884
* 15859 529
* 688 529
* 15954 2306
= 15955 1
* 2306 1884
* 8438 2306
= 15958 1
= 2281 1
* 1419 1419
* 9046 9046
= 15962 1
* 127 2168
* 127 15964
* 15933 688
= 1 15966
= 15966 1
* 127 3825
* 15969 529
* 142 8656
* 15971 688
= 15972 1
* 3825 529
* 127 15974
* 8656 688
* 142 15976
= 15977 558
* 142 691
= 8816 15979
spec 15797 529 15798
spec 15980 529 15981
refl 15975
law 15983
subst 15978 15974 15964 15982 15984
* 15971 1
* 142 8816
= 15986 15987
spec 15797 3825 15798
spec 15988 529 15989
subst 15973 15975 15965 15985 15990
= 15966 2782
= 15933 1
* 142 9046
= 15994 558
refl 15871
law 15996
subst 15995 1419 3825 9052 15997
* 3825 127
spec 15980 127 15981
* 9046 142
= 16001 4040
refl 15882
law 16003
subst 16002 1419 3825 9052 16004
= 1 16001
* 9046 1
* 688 558
= 16007 16008
spec 14995 127 14996
spec 16009 127 16010
subst 16006 15882 15859 16011 16004
subst 15993 15882 15999 16005 16012
subst 15993 15999 15871 16000 16013
subst 15993 15871 15969 15998 16014
refl 15953
law 16016
subst 15992 15859 15969 16015 16017
subst 15968 15970 15965 15991 16018
subst 15967 15953 15965 16019 16017
* 3825 3825
* 8656 8656
= 16022 1
* 529 3825
* 127 16024
* 688 8656
* 142 16026
= 16027 558
= 16026 1
* 1419 529
* 9046 688
= 16031 2782
refl 16030
law 16033
subst 16032 1419 3825 9052 16034
= 1 16031
spec 16009 529 16010
subst 16036 16030 16024 16037 16034
subst 16029 16030 15974 16035 16038
subst 16029 15974 15964 15982 16039
refl 16025
law 16041
subst 16028 16024 15964 16040 16042
spec 15980 3825 15981
subst 16023 16025 15965 16043 16044
* 3825 1419
* 8656 9046
= 16047 8816
refl 16046
law 16049
subst 16048 1419 3825 9052 16050
* 1 9046
= 15962 16052
refl 15961
law 16054
subst 16053 1419 3825 9052 16055
subst 15963 16046 16021 16051 16056
subst 15963 16021 15965 16045 16057
subst 15963 15965 15953 16020 16058
= 252 15962
= 1 9046
refl 1419
law 16062
subst 16061 1419 688 1760 16063
subst 13926 688 1419 16064 13928
subst 16060 1419 688 16065 16055
subst 15960 15961 15953 16059 16066
subst 15959 2234 15953 16067 1760
* 1 2306
= 16069 15958
= 1 15954
refl 9045
law 16072
subst 16071 9045 2306 1760 16073
refl 15957
law 16075
subst 16070 2306 9045 16074 16076
subst 15956 15957 15953 16068 16077
* 142 8819
= 1 15955
* 8655 1884
* 529 691
= 8900 16082
spec 15891 529 15892
spec 16083 1884 16084
= 15955 16069
spec 2783 142 2784
refl 15952
law 16088
subst 16086 9045 8655 16087 16089
subst 15956 16081 16079 16085 16090
subst 16080 15952 16079 16091 16089
* 142 14738
* 2306 688
* 529 16094
= 16095 533
= 13213 16069
spec 66 1884 1760
spec 16097 529 16098
refl 16093
law 16100
subst 16096 14738 8819 16099 16101
* 529 13213
= 15947 16103
spec 15891 1884 15892
spec 16104 529 16105
subst 15951 16093 16079 16102 16106
subst 15951 16079 15952 16092 16107
subst 15951 15952 15953 16078 16108
subst 15949 529 208 1760 16109
mp 15930 15946 16110
mp 15927 1760 16111
intro 16112
gen 16113
mp 15902 15926 16114
intro 16115
dne 16116
subst 15857 15858 15853 15899 16117
= 13270 15856
= 1 1422
refl 556
law 16121
subst 16120 556 127 1760 16122
refl 15223
law 16124
subst 16119 127 556 16123 16125
subst 15855 15223 15853 16118 16126
* 5 8656
= 1 15854
* 15777 688
* 1324 1
* 17 533
= 16131 16132
spec 13461 142 13462
spec 16133 688 16134
= 15854 13270
spec 9058 5 9059
refl 15852
law 16138
subst 16136 556 15777 16137 16139
subst 15855 16130 16128 16135 16140
subst 16129 15852 16128 16141 16139
* 5 9046
* 17 14738
= 16144 70
= 2713 13270
spec 66 688 1760
spec 16146 142 16147
refl 16143
law 16149
subst 16145 9046 8656 16148 16150
* 17 2713
= 15245 16152
spec 13461 688 13462
spec 16153 142 16154
subst 15851 16143 16128 16151 16155
subst 15851 16128 15852 16142 16156
subst 15851 15852 15853 16127 16157
subst 15849 142 208 1760 16158
mp 15833 15847 16159
mp 15830 1760 16160
intro 16161
gen 16162
mp 15816 15829 16163
intro 16164
dne 16165
mp 15456 15813 16166
= 8438 250
imp 16168 15465
imp 16169 89
imp 16170 89
all 16171
imp 16172 89
imp 16173 89
all 16174
imp 16175 89
= 8457 250
= 8438 252
imp 16178 89
imp 16177 16179
imp 16180 89
imp 16181 89
all 16182
imp 16183 89
imp 16184 89
all 16185
imp 16186 89
* 1853 1853
= 8438 16188
imp 16189 15465
imp 16190 89
imp 16191 89
all 16192
imp 16193 89
spec 16185 530 1760
* 530 530
= 2306 16196
imp 16197 15439
imp 16198 89
spec 16192 1 1760
= 15954 1
* 529 1422
* 688 14611
= 16203 1
* 529 250
* 529 16205
* 688 249
* 688 16207
= 16208 1
* 5 2168
* 5 16210
= 1 16188
= 16188 1
* 2833 2833
* 2838 2838
= 16215 1
* 529 2833
* 5 16217
* 688 2838
* 17 16219
= 16220 70
= 16219 1
* 2833 529
spec 15134 529 15135
* 530 529
* 1853 688
= 16226 2782
refl 16225
law 16228
subst 16227 530 2833 2871 16229
= 1 16226
spec 15145 529 15146
subst 16231 16225 16217 16232 16229
subst 16222 16225 16223 16230 16233
subst 16222 16223 16210 16224 16234
refl 16218
law 16236
subst 16221 16217 16210 16235 16237
spec 15134 2833 15135
subst 16216 16218 16211 16238 16239
* 2833 530
* 2838 1853
= 16242 15132
refl 16241
law 16244
subst 16243 530 2833 2871 16245
* 1 1853
= 16188 16247
refl 16196
law 16249
subst 16248 530 2833 2871 16250
subst 16213 16241 16214 16246 16251
subst 16213 16214 16211 16240 16252
subst 16212 16196 16211 16253 16250
* 5 2833
* 529 16255
* 17 2838
* 688 16257
= 16258 1
* 530 2833
* 1853 2838
* 1 2838
= 16261 16262
refl 16260
law 16264
subst 16263 530 2833 2871 16265
= 1 16261
spec 15145 2833 15146
subst 16267 16260 16256 16268 16265
subst 16259 16260 16214 16266 16269
subst 16259 16214 16218 16239 16270
subst 16259 16218 16211 16238 16271
= 16208 691
= 16207 1
* 5 530
* 17 1853
= 16276 70
refl 16275
law 16278
subst 16277 530 2833 2871 16279
* 2833 5
spec 15134 5 15135
* 530 5
* 1853 17
= 16284 265
refl 16283
law 16286
subst 16285 530 2833 2871 16287
= 1 16284
spec 15145 5 15146
subst 16289 16283 16205 16290 16287
subst 16274 16283 16281 16288 16291
subst 16274 16281 16275 16282 16292
subst 16274 16275 16255 16280 16293
refl 16206
law 16295
subst 16273 16205 16255 16294 16296
subst 16209 16256 16211 16272 16297
subst 16209 16211 16196 16254 16298
* 688 691
= 16300 16208
subst 450 17 250 1760 8113
subst 16301 250 17 16302 16296
subst 16204 16206 16196 16299 16303
= 691 16203
= 1 14611
refl 1422
law 16307
subst 16306 1422 142 1760 16308
subst 2342 142 1422 16309 13079
refl 16202
law 16311
subst 16305 1422 142 16310 16312
subst 16201 16202 16196 16304 16313
subst 8495 9045 16196 16314 16074
mp 16197 1760 16315
mp 15438 16316 1760
intro 16317
mp 16199 16200 16318
intro 16319
mp 16194 16195 16320
intro 16321
intro 16322
mp 15438 1760 1760
intro 16324
intro 16325
mp 15449 1760 16326
intro 16327
dne 16328
mp 15438 16323 16329
intro 16330
mp 15448 1760 1760
intro 16332
intro 16333
mp 15449 1760 16334
intro 16335
dne 16336
mp 15448 16331 16337
intro 16338
mp 15450 16339 1760
mp 16187 1760 16340
intro 16341
gen 16342
mp 15452 1760 16343
intro 16344
dne 16345
mp 16176 1760 16346
intro 16347
gen 16348
mp 15455 16167 16349
intro 16350
dne 16351
mp 15447 1760 16352
intro 16353
gen 16354
mp 496 1760 16355
intro 16356
dne 16357
intro 16358
= 456 1324
imp 16360 89
all 16361
imp 16362 89
imp 497 89
imp 381 89
imp 802 16365
spec 204 51 1760
spec 16366 17 16367
imp 771 450
imp 325 16369
all 16370
imp 16371 89
imp 15534 16372
mp 15534 1760 1760
intro 16374
intro 16375
mp 16373 1760 16376
intro 16377
dne 16378
mp 15534 16368 16379
subst 450 17 51 1760 8113
mp 1561 16380 16381
intro 16382
= 456 688
imp 16384 89
all 16385
imp 16386 89
spec 14015 17 1760
mp 16387 16388 1760
mp 1310 16389 1760
mp 2654 16383 16390
intro 16391
imp 16363 1310
imp 1310 16363
imp 16394 89
imp 16393 16395
= 59 15223
imp 16397 89
all 16398
imp 16399 89
imp 16400 732
imp 732 16400
imp 16402 89
imp 16401 16403
imp 16404 89
imp 1390 16405
imp 806 737
all 16407
= 59 161
imp 16409 89
all 16410
imp 16411 89
imp 16412 806
imp 806 16412
imp 16414 89
imp 16413 16415
imp 16416 89
imp 16408 16417
all 16418
spec 1398 5 1760
spec 16419 142 16420
spec 16406 17 16421
mp 15550 1760 1760
intro 16423
intro 16424
mp 15552 1760 16425
intro 16426
dne 16427
spec 15549 1 16428
mp 325 16429 1760
mp 771 16430 1760
subst 325 1 127 16431 1760
mp 1102 1760 16432
intro 16433
dne 16434
intro 16435
intro 16436
gen 16437
mp 332 16422 16438
mp 16393 1760 1760
intro 16440
intro 16441
mp 16396 16439 16442
intro 16443
dne 16444
mp 16363 16445 1760
mp 1310 16392 16446
intro 16447
dne 16448
mp 497 1760 16449
intro 16450
mp 497 1760 1760
intro 16452
mp 16364 16451 16453
intro 16454
dne 16455
intro 16456
* 17 252
= 16458 15777
spec 16361 252 1760
= 1 1324
= 127 208
imp 16462 89
all 16463
spec 213 17 1760
spec 2027 17 2028
spec 15820 17 15821
mp 2025 16467 2036
spec 15730 17 15735
mp 352 16469 15737
mp 15534 16470 16379
mp 455 16468 16471
mp 455 16466 16472
subst 450 17 0 1760 8113
mp 1607 16473 16474
intro 16475
mp 1301 16465 16476
* 127 250
= 1324 16478
* 1324 208
* 16478 208
= 16480 16481
* 15223 208
* 15858 208
= 16483 16484
= 15223 15858
imp 16485 16486
= 15928 236
= 15856 5
imp 16488 16489
all 16490
spec 244 1324 1760
spec 16491 16478 16492
spec 16487 1 16493
* 15223 1
* 15858 1
= 16495 16496
* 15223 142
= 16498 1
* 1137 529
* 16478 127
* 1189 688
= 16502 1
* 1884 688
= 16504 1
= 2168 1
* 163 163
* 161 161
= 16508 1
* 5 260
* 5 16510
* 15858 142
= 1 16512
= 16512 1
* 5 3636
* 16515 127
* 15861 142
= 16517 1
* 3636 127
* 5 16519
* 1329 142
* 17 16521
= 16522 70
* 17 558
= 3822 16524
spec 13461 127 13462
spec 16525 127 16526
refl 16520
law 16528
subst 16523 16519 16510 16527 16529
* 15861 1
* 17 3822
= 16531 16532
spec 13461 3636 13462
spec 16533 127 16534
subst 16518 16520 16511 16530 16535
= 16512 4040
= 15858 1
* 5 163
= 15870 70
refl 16539
law 16541
subst 16540 163 3636 4043 16542
* 3636 5
spec 16525 5 16526
* 163 5
= 15881 265
refl 16546
law 16548
subst 16547 163 3636 4043 16549
= 1 15881
* 161 1
* 142 70
= 16552 16553
spec 15797 5 15798
spec 16554 5 16555
subst 16551 16546 16478 16556 16549
subst 16538 16546 16544 16550 16557
subst 16538 16544 16539 16545 16558
subst 16538 16539 16515 16543 16559
refl 16501
law 16561
subst 16537 16478 16515 16560 16562
subst 16514 16516 16511 16536 16563
subst 16513 16501 16511 16564 16562
* 3636 3636
* 1329 1329
= 16567 1
* 127 3636
* 5 16569
* 142 1329
* 17 16571
= 16572 70
= 16571 1
* 163 127
* 161 142
= 16576 4040
refl 16575
law 16578
subst 16577 163 3636 4043 16579
= 1 16576
spec 16554 127 16555
subst 16581 16575 16569 16582 16579
subst 16574 16575 16519 16580 16583
subst 16574 16519 16510 16527 16584
refl 16570
law 16586
subst 16573 16569 16510 16585 16587
spec 16525 3636 16526
subst 16568 16570 16511 16588 16589
* 3636 163
* 1329 161
= 16592 3822
refl 16591
law 16594
subst 16593 163 3636 4043 16595
* 1 161
= 16508 16597
refl 16507
law 16599
subst 16598 163 3636 4043 16600
subst 16509 16591 16566 16596 16601
subst 16509 16566 16511 16590 16602
subst 16509 16511 16501 16565 16603
= 252 16508
= 1 161
refl 163
law 16607
subst 16606 163 142 1760 16608
subst 2342 142 163 16609 13079
subst 16605 163 142 16610 16600
subst 16506 16507 16501 16604 16611
subst 16505 726 16501 16612 1760
= 2782 16504
refl 15954
law 16615
subst 16614 688 1137 15599 16616
subst 16503 15954 16501 16613 16617
* 17 3825
= 1 16502
* 1334 529
* 127 558
= 3906 16622
spec 15039 127 15040
spec 16623 529 16624
= 16502 2782
refl 16500
law 16627
subst 16626 1137 1334 15208 16628
subst 16503 16621 16619 16625 16629
subst 16620 16500 16619 16630 16628
* 17 1419
* 127 9046
= 16633 456
refl 16632
law 16635
subst 16634 1419 3825 9052 16636
* 127 691
= 16495 16638
spec 15039 529 15040
spec 16639 127 16640
subst 16499 16632 16619 16637 16641
subst 16499 16619 16500 16631 16642
subst 16499 16500 16501 16618 16643
subst 16497 127 208 1760 16644
mp 16482 16494 16645
mp 16479 1760 16646
intro 16647
gen 16648
mp 16464 16477 16649
intro 16650
dne 16651
refl 15777
law 16653
subst 16461 15777 16458 16652 16654
mp 16459 16460 16655
intro 16656
mp 16363 16457 16657
mp 497 16359 16658
mp 15436 1760 16659
intro 16660
gen 16661
mp 13832 1760 16662
intro 16663
dne 16664
intro 16665
= 70 260
imp 16667 89
all 16668
imp 16669 89
imp 13833 89
imp 16670 13833
imp 13833 16670
imp 16673 89
imp 16672 16674
imp 329 1388
all 16676
= 59 726
imp 16678 89
all 16679
imp 16680 89
imp 16681 325
imp 325 16681
imp 16683 89
imp 16682 16684
imp 16685 89
imp 16408 16686
imp 806 14014
all 16688
= 59 1422
imp 16690 89
all 16691
imp 16692 89
imp 16693 806
imp 806 16693
imp 16695 89
imp 16694 16696
imp 16697 89
imp 16689 16698
all 16699
spec 1398 17 1760
spec 16700 17 16701
spec 16687 5 16702
mp 16371 1760 1760
intro 16704
intro 16705
mp 16373 1760 16706
intro 16707
dne 16708
spec 16370 1 16709
mp 329 16710 1760
mp 771 16711 1760
subst 736 1 17 16712 1760
mp 1314 1760 16713
intro 16714
dne 16715
intro 16716
intro 16717
gen 16718
mp 16677 16703 16719
mp 16672 1760 1760
intro 16721
intro 16722
mp 16675 16720 16723
intro 16724
dne 16725
mp 16670 16726 1760
mp 13833 1760 16727
intro 16728
mp 13833 1760 1760
intro 16730
mp 16671 16729 16731
intro 16732
dne 16733
intro 16734
= 70 529
imp 16736 89
all 16737
imp 16738 89
= 456 689
imp 16740 89
all 16741
imp 16742 89
imp 16387 16743
= 558 17
imp 16745 89
all 16746
imp 16747 89
= 558 69
imp 16749 89
all 16750
imp 16751 89
imp 16748 16752
all 16753
spec 1047 5 1760
spec 16754 142 16755
spec 16744 127 16756
mp 16739 16757 1760
subst 505 1189 249 1760 16758
mp 16670 16735 16759
mp 13833 16666 16760
mp 15425 1760 16761
intro 16762
gen 16763
mp 324 1760 16764
intro 16765
dne 16766
intro 16767
mp 325 1760 1760
intro 16769
intro 16770
mp 15398 1760 16771
intro 16772
dne 16773
mp 325 16768 16774
intro 16775
mp 813 1760 1760
intro 16777
intro 16778
mp 15398 1760 16779
intro 16780
dne 16781
mp 813 16776 16782
intro 16783
mp 15399 16784 1760
mp 15414 1760 16785
intro 16786
gen 16787
mp 15401 15403 16788
intro 16789
dne 16790
mp 1473 1760 16791
intro 16792
= 127 861
imp 16794 3446
imp 16795 89
imp 16796 89
all 16797
imp 16798 89
spec 1471 51 1760
= 17 861
= 5 252
imp 16802 89
imp 16801 16803
imp 16804 89
spec 16797 1 1760
= 1 861
refl 861
law 16808
subst 16807 861 51 7340 16809
subst 15650 51 861 16810 1760
mp 16801 1760 16811
= 17 265
= 1 3187
refl 1446
law 16815
subst 16814 1446 5 3192 16816
subst 16813 51 17 16381 16817
subst 1205 69 252 1760 16818
mp 16802 16812 16819
intro 16820
mp 16805 16806 16821
intro 16822
mp 16799 16800 16823
intro 16824
mp 1473 1760 16825
intro 16826
mp 15396 16793 16827
intro 16828
dne 16829
mp 1473 1760 16830
intro 16831
= 127 246
imp 16833 3446
imp 16834 89
imp 16835 89
all 16836
imp 16837 89
spec 1471 0 1760
= 17 246
= 5 861
imp 16841 89
imp 16840 16842
imp 16843 89
spec 16836 51 1760
= 1 246
refl 246
law 16847
subst 16846 246 0 14681 16848
subst 15650 0 246 16849 1760
mp 16840 1760 16850
= 70 17
imp 16852 89
all 16853
imp 16854 89
spec 331 5 1760
spec 102 5 1760
subst 505 0 17 16474 16857
mp 13833 16856 16858
spec 92 5 1760
mp 16855 16859 16860
subst 1205 51 861 16810 16861
mp 16841 16851 16862
intro 16863
mp 16844 16845 16864
intro 16865
mp 16838 16839 16866
intro 16867
mp 1473 1760 16868
intro 16869
mp 1301 16832 16870
intro 16871
dne 16872
intro 16873
intro 16874
gen 16875
gen 16876
intro 16877
imp 1136 1477
spec 16879 1 1760
imp 136 201
imp 635 16881
spec 15383 5 15384
spec 16882 17 16883
mp 618 16884 1760
= 184 412
imp 16886 89
all 16887
imp 16888 89
= 980 6
imp 16890 89
all 16891
imp 16892 89
imp 16893 136
spec 797 5 1760
spec 16894 17 16895
mp 16889 16896 1760
mp 1282 16885 16897
mp 434 16880 16898
intro 16899
gen 16900
mp 15339 16878 16901
intro 16902
gen 16903
intro 16904
gen 16905
mp 15358 15395 16906
mp 15340 15355 16907
mp 1478 15337 16908
intro 16909
spec 331 1 1760
= 533 5
imp 16912 89
all 16913
imp 16914 89
imp 16915 484
imp 16739 16916
spec 854 1 1760
spec 853 127 16918
spec 16917 17 16919
mp 325 16920 1760
mp 1102 16921 1760
mp 329 16911 16922
mp 806 16923 1760
intro 16924
intro 16925
gen 16926
intro 16927
intro 16928
gen 16929
gen 16930
gen 16931
mp 1461 16910 16932
intro 16933
+ 3187 1449
+ 16935 5
= 16936 1
* 0 17
+ 16938 1446
+ 16939 17
= 1 16940
= 16940 42
= 16939 1
spec 3 1 1760
+ 0 55
+ 0 1446
= 16946 2
refl 16945
law 16948
subst 16947 55 1 3115 16949
= 16939 3119
spec 49 5 1760
refl 1450
law 16953
subst 16951 1449 0 16952 16954
subst 16943 16945 2 16950 16955
subst 16943 2 1 16944 16956
refl 1451
law 16958
subst 16942 1450 1 16957 16959
subst 16941 1451 13 16960 16959
= 25 42
spec 15 5 1760
spec 16962 1 16963
= 16936 13
= 16935 1
+ 5 0
add0 5
law 16968
+ 5 48
+ 17 1449
= 16971 25
spec 49 1 1760
refl 16970
law 16974
subst 16972 48 0 16973 16975
+ 1 1449
= 16935 16977
refl 1447
law 16979
subst 16978 1446 5 3192 16980
subst 16966 16970 16967 16976 16981
subst 16966 16967 5 16969 16982
refl 1448
law 16984
subst 16965 1447 5 16983 16985
subst 16937 8 13 16964 16986
subst 16937 13 1451 16961 16987
gen 16988
gen 16989
mp 1454 16934 16990
intro 16991
+ 9046 1419
* 16993 17
+ 9045 14611
* 16995 5
+ 16994 16996
+ 161 163
* 529 16998
+ 1137 556
* 688 17000
+ 16999 17001
+ 16997 17002
= 17003 1
* 1 1329
* 1 3746
* 1 3825
* 5 1329
* 5 3746
* 5 3825
+ 17009 17010
+ 15071 17011
+ 17008 17012
+ 17007 17013
+ 17006 17014
+ 14953 17015
+ 17005 17016
* 16995 17
* 16993 5
+ 17018 17019
* 688 16998
* 529 17000
+ 17021 17022
+ 17020 17023
= 1 17024
= 17024 1
+ 15071 17009
+ 17007 17027
+ 17005 17028
+ 17008 17010
+ 17006 17030
+ 14953 17031
+ 17029 17032
* 17 8655
+ 15273 17034
+ 16128 17035
+ 17010 17036
* 5 8655
* 17 8656
+ 16619 17039
+ 17038 17040
+ 15224 17041
+ 17037 17042
= 17043 1
+ 17028 17032
+ 17005 17045
+ 17036 17042
+ 17010 17047
+ 17010 1
= 17048 17049
= 17047 1
+ 17006 17013
+ 14953 17052
+ 17007 17053
+ 17034 17039
+ 15273 17055
+ 16619 17056
+ 17038 17057
+ 15224 17058
+ 16128 17059
= 17060 1
+ 17007 17052
+ 14953 17062
+ 16128 17058
+ 15224 17064
= 17065 15226
+ 17038 1
+ 16128 17067
+ 16128 1
+ 17038 17069
= 17068 17070
* 17 8819
+ 17072 8
+ 17072 1
+ 5 17074
= 17073 17075
all 17076
spec 34 17007 1760
spec 17077 17006 17078
spec 17071 17013 17079
refl 17063
law 17081
subst 17066 17062 17015 17080 17082
+ 16128 15226
+ 15224 17069
= 17084 17085
spec 17077 14953 17078
spec 17086 17052 17087
subst 17061 17063 17016 17083 17088
+ 17027 17032
+ 17007 17090
+ 17035 17042
+ 16128 17092
= 17093 17069
= 17092 1
+ 17008 17011
+ 17006 17096
+ 14953 17097
+ 15071 17098
+ 16619 17055
+ 17038 17100
+ 15224 17101
+ 15273 17102
= 17103 1
+ 15071 17097
+ 14953 17105
+ 15273 17101
+ 15224 17107
= 17108 15226
= 17107 1
+ 15071 17096
+ 17006 17111
+ 15273 17100
+ 17038 17113
= 17114 17067
+ 16619 1
+ 15273 17116
+ 16619 15275
= 17117 17118
* 127 15856
+ 17120 8
+ 17120 1
+ 5 17122
= 17121 17123
all 17124
spec 34 15071 1760
spec 17125 17008 17126
spec 17119 17011 17127
refl 17112
law 17129
subst 17115 17111 17013 17128 17130
+ 15273 17067
+ 17038 15275
= 17132 17133
spec 17125 17006 17126
spec 17134 17096 17135
subst 17110 17112 17052 17131 17136
refl 17106
law 17138
subst 17109 17105 17052 17137 17139
+ 15273 15226
+ 15224 15275
= 17141 17142
spec 17125 14953 17126
spec 17143 17097 17144
subst 17104 17106 17053 17140 17145
+ 17009 17032
+ 15071 17147
+ 17034 17042
+ 15273 17149
= 17150 15275
= 17149 1
+ 17009 17031
+ 14953 17153
+ 17034 17041
+ 15224 17155
= 17156 15226
= 17155 1
+ 17009 17030
+ 17006 17159
+ 17034 17040
+ 17038 17161
= 17162 17067
+ 17034 17116
+ 17034 1
+ 16619 17165
= 17164 17166
* 127 8740
+ 17168 8
+ 17168 1
+ 5 17170
= 17169 17171
all 17172
spec 34 17009 1760
spec 17173 17008 17174
spec 17167 17010 17175
refl 17160
law 17177
subst 17163 17159 17096 17176 17178
+ 17034 17067
+ 17038 17165
= 17180 17181
spec 17173 17006 17174
spec 17182 17030 17183
subst 17158 17160 17097 17179 17184
refl 17154
law 17186
subst 17157 17153 17097 17185 17187
+ 17034 15226
+ 15224 17165
= 17189 17190
spec 17173 14953 17174
spec 17191 17031 17192
subst 17152 17154 17098 17188 17193
refl 17148
law 17195
subst 17151 17147 17098 17194 17196
+ 17035 1
+ 15273 17165
= 17198 17199
+ 17120 5
+ 17201 1
= 17202 17121
all 17203
spec 23 15071 1760
spec 17204 17009 17205
spec 17200 17032 17206
subst 17095 17148 17099 17197 17207
subst 17095 17099 17053 17146 17208
refl 17091
law 17210
subst 17094 17090 17053 17209 17211
+ 17036 1
+ 16128 17198
= 17213 17214
+ 17072 5
+ 17216 1
= 17217 17073
all 17218
spec 23 17007 1760
spec 17219 17027 17220
spec 17215 17032 17221
subst 17051 17091 17054 17212 17222
subst 17051 17054 17016 17089 17223
refl 17046
law 17225
subst 17050 17045 17016 17224 17226
+ 17037 1
+ 17010 17213
= 17228 17229
+ 17039 5
+ 17231 1
+ 17039 8
= 17232 17233
all 17234
spec 23 17005 1760
spec 17235 17028 17236
spec 17230 17032 17237
subst 17044 17046 17017 17227 17238
+ 17029 1437
+ 17037 17023
= 17241 17228
= 17023 1
+ 14953 17010
+ 17006 17008
+ 17244 17245
+ 15224 17039
+ 17038 16619
+ 17247 17248
= 17249 1
+ 17010 17245
+ 14953 17251
+ 17039 17248
+ 15224 17253
= 17254 15226
= 17253 1
+ 17010 17008
+ 17006 17257
+ 17039 16619
+ 17038 17259
= 17260 17067
+ 17039 1
+ 1 17039
= 17262 17263
spec 15 17010 1760
spec 17264 17008 17265
refl 17258
law 17267
subst 17261 17257 17030 17266 17268
+ 17039 17067
+ 17038 17262
= 17270 17271
* 127 8819
+ 17273 8
+ 17273 1
+ 5 17275
= 17274 17276
all 17277
spec 34 17010 1760
spec 17278 17006 17279
spec 17272 17008 17280
subst 17256 17258 17031 17269 17281
refl 17252
law 17283
subst 17255 17251 17031 17282 17284
+ 17247 1
+ 15224 17262
= 17286 17287
* 17 15856
+ 17289 5
+ 17290 1
+ 17289 8
= 17291 17292
all 17293
spec 23 14953 1760
spec 17294 17010 17295
spec 17288 17245 17296
subst 17250 17252 17032 17285 17297
+ 17244 1436
+ 17247 17022
= 17300 17286
= 17022 1
+ 263 3635
* 142 17303
+ 15777 1334
* 529 17305
= 17306 1
* 142 263
* 142 3635
+ 17308 17309
* 529 15777
* 529 1334
+ 17311 17312
= 17313 1
+ 17006 17309
+ 17038 17312
= 17316 17067
= 17312 1
* 5 161
= 16632 70
refl 17319
law 17321
subst 17320 161 1329 15277 17322
* 15777 17
spec 16133 17 16134
* 556 17
* 1422 127
= 17327 263
refl 17326
law 17329
subst 17328 556 15777 16137 17330
= 1 17327
= 1844 14942
spec 15891 5 15892
spec 17333 17 17334
subst 17332 17326 17309 17335 17330
subst 17318 17326 17324 17331 17336
subst 17318 17324 17319 17325 17337
subst 17318 17319 17008 17323 17338
refl 17315
law 17340
subst 17317 17309 17008 17339 17341
+ 1 17312
= 17313 17343
= 17311 1
* 1 1189
* 5 9045
= 17347 59
refl 17346
law 17349
subst 17348 1189 3746 9060 17350
* 4040 127
* 2833 1
* 5 533
= 17353 17354
spec 85 142 13445
spec 17355 127 17356
* 558 127
* 530 142
= 17359 4040
spec 9058 1 9059
refl 17358
law 17362
subst 17360 558 4040 17361 17363
= 1 17359
spec 15891 1 15892
spec 15796 127 17366
subst 17365 17358 17308 17367 17363
subst 17345 17358 17352 17364 17368
subst 17345 17352 17346 17357 17369
subst 17345 17346 17006 17351 17370
refl 17310
law 17372
subst 17344 17308 17006 17371 17373
subst 17314 17315 17245 17342 17374
+ 15777 1
* 529 17376
+ 17311 533
= 17377 17378
spec 8251 263 8252
spec 17379 3635 17380
subst 17307 17310 17245 17375 17381
= 17022 533
= 17000 1
+ 3635 263
+ 1 1334
= 3735 17386
spec 15 3635 1760
spec 17387 263 17388
+ 3635 456
+ 1334 556
= 17391 3735
refl 17390
law 17393
subst 17392 456 263 15789 17394
+ 1 556
= 17000 17396
refl 1428
law 17398
subst 17397 69 3635 4051 17399
subst 17384 17390 17385 17395 17400
subst 17384 17385 17303 17389 17401
refl 1436
law 17403
subst 17383 1428 17303 17402 17404
subst 17302 17304 17245 17382 17405
refl 17299
law 17407
subst 17301 1436 17245 17406 17408
+ 1 17022
= 17023 17410
= 17021 1
+ 265 3636
* 529 17413
+ 3636 1329
* 688 17415
= 17416 1
* 529 3636
+ 14966 17418
* 688 1329
+ 14967 17420
= 17421 1
+ 14953 17418
+ 15224 17420
= 17424 15226
= 17420 1
* 5 1419
* 17 9046
= 17428 70
refl 17427
law 17430
subst 17429 1419 3825 9052 17431
* 2833 127
spec 15134 127 15135
* 530 127
* 1853 142
= 17436 4040
refl 17435
law 17438
subst 17437 530 2833 2871 17439
= 1 17436
spec 15145 127 15146
subst 17441 17435 17418 17442 17439
subst 17426 17435 17433 17440 17443
subst 17426 17433 17427 17434 17444
subst 17426 17427 17010 17432 17445
refl 17423
law 17447
subst 17425 17418 17010 17446 17448
+ 1 17420
= 17421 17450
refl 17419
law 17452
subst 17451 14966 14953 15002 17453
subst 17422 17423 17244 17449 17454
+ 3636 1
* 688 17456
+ 14967 691
= 17457 17458
spec 12243 265 12244
spec 17459 3636 17460
subst 17417 17419 17244 17455 17461
= 17021 691
= 16998 1
+ 3636 265
+ 1 1329
= 3793 17466
spec 15 3636 1760
spec 17467 265 17468
+ 3636 70
+ 1329 163
= 17471 3793
refl 17470
law 17473
subst 17472 70 265 15004 17474
+ 1 163
= 16998 17476
refl 1426
law 17478
subst 17477 163 3636 4043 17479
subst 17464 17470 17465 17475 17480
subst 17464 17465 17413 17469 17481
refl 1435
law 17483
subst 17463 1426 17413 17482 17484
subst 17412 17414 17244 17462 17485
refl 1437
law 17487
subst 17411 1435 17244 17486 17488
subst 17243 17299 17246 17409 17489
subst 17243 17246 17032 17298 17490
refl 17240
law 17492
subst 17242 1437 17032 17491 17493
+ 1 17023
= 17024 17495
= 17020 1
+ 17005 17007
+ 17027 17498
+ 17010 16128
+ 17035 17500
= 17501 1
+ 17007 17009
+ 17005 17503
+ 15071 17504
+ 16128 17034
+ 17010 17506
+ 15273 17507
= 17508 1
+ 15071 17503
+ 17005 17510
+ 15273 17506
+ 17010 17512
= 17513 17049
+ 15273 17069
+ 16128 15275
= 17515 17516
spec 17125 17007 17126
spec 17517 17009 17518
refl 17511
law 17520
subst 17514 17510 17028 17519 17521
+ 15273 17049
+ 17010 15275
= 17523 17524
spec 17125 17005 17126
spec 17525 17503 17526
subst 17509 17511 17029 17522 17527
+ 17009 17498
+ 15071 17529
+ 17034 17500
+ 15273 17531
= 17532 15275
= 17531 1
+ 17009 17007
+ 17005 17535
+ 17034 16128
+ 17010 17537
= 17538 17049
+ 1 17034
= 17165 17540
spec 15 17009 1760
spec 17541 17007 17542
refl 17536
law 17544
subst 17539 17535 17503 17543 17545
+ 17034 17049
+ 17010 17165
= 17547 17548
spec 17173 17005 17174
spec 17549 17007 17550
subst 17534 17536 17504 17546 17551
refl 17530
law 17553
subst 17533 17529 17504 17552 17554
spec 17200 17498 17206
subst 17502 17530 17505 17555 17556
subst 17502 17505 17029 17528 17557
+ 17027 1433
+ 17035 17019
= 17560 17198
= 17019 1
+ 1329 3825
* 17563 1
+ 3825 8656
* 17565 5
= 17566 1
+ 3822 3828
* 8656 5
+ 3827 17569
= 17570 1
+ 17005 3828
+ 17010 17569
= 17573 17049
= 17569 1
* 127 2755
* 142 2762
= 17577 1
* 263 529
spec 15783 529 15784
* 456 529
= 15852 2782
refl 17581
law 17583
subst 17582 456 263 15789 17584
= 1 15852
spec 15038 529 15799
subst 17586 17581 17576 17587 17584
subst 17578 17581 17579 17585 17588
subst 17578 17579 17007 17580 17589
* 142 689
= 17591 558
refl 15877
law 17593
subst 17592 533 2755 2785 17594
spec 15980 1 15981
subst 17575 15877 17576 17595 17596
subst 17575 17576 17007 17590 17597
refl 17572
law 17599
subst 17574 3828 17007 17598 17600
+ 1 17569
= 17570 17602
= 3827 1
* 17 4040
* 127 2833
= 17606 1
* 265 142
spec 15027 142 15028
* 70 142
* 163 529
= 17611 2755
refl 17610
law 17613
subst 17612 70 265 15004 17614
= 1 17611
spec 13460 142 15041
subst 17616 17610 17605 17617 17614
subst 17607 17610 17608 17615 17618
subst 17607 17608 17005 17609 17619
* 127 530
= 17621 456
refl 16524
law 17623
subst 17622 558 4040 17361 17624
spec 15878 1 15879
subst 17604 16524 17605 17625 17626
subst 17604 17605 17005 17620 17627
refl 17568
law 17629
subst 17603 3822 17005 17628 17630
subst 17571 17572 17498 17601 17631
* 17565 1
+ 3828 8816
= 17633 17634
+ 8656 5
* 17636 1
+ 8816 59
= 17637 17638
all 17639
spec 80 1329 1760
spec 17640 3825 17641
spec 17635 1 17642
subst 17567 17568 17498 17632 17643
= 17019 64
= 16993 1
+ 3825 1329
+ 1 8656
= 8787 17648
spec 15 3825 1760
spec 17649 1329 17650
+ 3825 161
+ 8656 1419
= 17653 8787
refl 17652
law 17655
subst 17654 161 1329 15277 17656
= 16993 15281
refl 1420
law 17659
subst 17658 1419 3825 9052 17660
subst 17646 17652 17647 17657 17661
subst 17646 17647 17563 17651 17662
refl 1433
law 17664
subst 17645 1420 17563 17663 17665
subst 17562 17564 17498 17644 17666
refl 17559
law 17668
subst 17561 1433 17498 17667 17669
+ 1 17019
= 17020 17671
= 17018 1
+ 1324 3746
* 17674 5
+ 15223 8655
* 17676 17
= 17677 1
* 1324 5
+ 17679 3905
* 15223 17
* 8655 17
+ 17681 17682
= 17683 1
+ 15071 3905
+ 15273 17682
= 17686 15275
= 17682 1
* 127 15777
* 142 1324
= 17690 1
* 3636 142
spec 16525 142 16526
* 163 142
* 161 529
= 17695 2755
refl 17694
law 17697
subst 17696 163 3636 4043 17698
= 1 17695
spec 16554 142 16555
subst 17700 17694 17689 17701 17698
subst 17691 17694 17692 17699 17702
subst 17691 17692 17009 17693 17703
* 127 556
* 142 1422
= 17706 558
refl 17705
law 17708
subst 17707 556 15777 16137 17709
* 142 533
= 8895 17711
spec 15797 142 15798
spec 17712 5 17713
subst 17688 17705 17689 17710 17714
subst 17688 17689 17009 17704 17715
refl 17685
law 17717
subst 17687 3905 17009 17716 17718
+ 1 17682
= 17683 17720
= 17681 1
* 17 530
* 127 1853
= 17724 456
refl 17723
law 17726
subst 17725 530 2833 2871 17727
spec 16639 5 16640
subst 17722 17723 15078 17728 17729
subst 17722 15078 15071 15103 17730
refl 17680
law 17732
subst 17721 17679 15071 17731 17733
subst 17684 17685 17027 17719 17734
* 17676 1
+ 16495 8895
= 17736 17737
+ 15856 5
* 17739 1
* 15856 1
+ 17741 59
= 17740 17742
all 17743
spec 80 1324 1760
spec 17744 3746 17745
spec 17738 5 17746
subst 17678 17680 17027 17735 17747
= 17018 265
= 16995 1
+ 3746 1324
+ 1 8655
= 8729 17752
spec 15 3746 1760
spec 17753 1324 17754
+ 3746 1422
+ 8655 14611
= 17757 8729
refl 17756
law 17759
subst 17758 1422 1324 14972 17760
+ 1 14611
= 16995 17762
refl 1423
law 17764
subst 17763 1189 3746 9060 17765
subst 17750 17756 17751 17761 17766
subst 17750 17751 17674 17755 17767
refl 1432
law 17769
subst 17749 1423 17674 17768 17770
subst 17673 17675 17027 17748 17771
refl 1434
law 17773
subst 17672 1432 17027 17772 17774
subst 17497 17559 17499 17670 17775
subst 17497 17499 17029 17558 17776
refl 1438
law 17778
subst 17496 1434 17029 17777 17779
subst 17026 17240 17033 17494 17780
subst 17026 17033 17017 17239 17781
subst 17025 1438 17017 17782 17779
+ 17032 17029
+ 17042 17037
= 17785 1
+ 17005 17015
+ 14953 17787
+ 15224 17049
+ 17010 15226
= 17789 17790
+ 17289 1
+ 5 17792
= 17292 17793
all 17794
spec 34 14953 1760
spec 17795 17005 17796
spec 17791 17015 17797
+ 17031 17029
+ 14953 17799
+ 17041 17037
+ 15224 17801
= 17802 15226
= 17801 1
+ 17005 17014
+ 17006 17805
+ 17038 17049
+ 17010 17067
= 17807 17808
* 17 8740
+ 17810 8
+ 17810 1
+ 5 17812
= 17811 17813
all 17814
spec 34 17006 1760
spec 17815 17005 17816
spec 17809 17014 17817
+ 17030 17029
+ 17006 17819
+ 17040 17037
+ 17038 17821
= 17822 17067
= 17821 1
+ 17007 17012
+ 17005 17825
+ 17008 17826
+ 16128 17056
+ 17010 17828
+ 16619 17829
= 17830 1
+ 17008 17825
+ 17005 17832
+ 16619 17828
+ 17010 17834
= 17835 17049
+ 16619 17069
+ 16128 17116
= 17837 17838
* 127 8656
+ 17840 8
+ 17840 1
+ 5 17842
= 17841 17843
all 17844
spec 34 17008 1760
spec 17845 17007 17846
spec 17839 17012 17847
refl 17833
law 17849
subst 17836 17832 17014 17848 17850
+ 16619 17049
+ 17010 17116
= 17852 17853
spec 17845 17005 17846
spec 17854 17825 17855
subst 17831 17833 17805 17851 17856
+ 17010 17029
+ 17008 17858
+ 17039 17037
+ 16619 17860
= 17861 17116
= 17860 1
+ 17010 17028
+ 17005 17864
+ 17039 17036
+ 17010 17866
= 17867 17049
= 17866 1
+ 17010 17027
+ 17007 17870
+ 17039 17035
+ 16128 17872
= 17873 17069
= 17872 1
+ 17010 17009
+ 15071 17876
+ 17039 17034
+ 15273 17878
= 17879 15275
spec 17264 17009 17265
refl 17877
law 17882
subst 17880 17876 17011 17881 17883
+ 17039 15275
+ 15273 17262
= 17885 17886
spec 17278 15071 17279
spec 17887 17009 17888
subst 17875 17877 17012 17884 17889
refl 17871
law 17891
subst 17874 17870 17012 17890 17892
+ 17039 17069
+ 16128 17262
= 17894 17895
spec 17278 17007 17279
spec 17896 17027 17897
subst 17869 17871 17825 17893 17898
refl 17865
law 17900
subst 17868 17864 17825 17899 17901
+ 17039 17049
+ 17010 17262
= 17903 17904
spec 17278 17005 17279
spec 17905 17028 17906
subst 17863 17865 17826 17902 17907
refl 17859
law 17909
subst 17862 17858 17826 17908 17910
+ 17040 1
+ 16619 17262
= 17912 17913
+ 17840 5
+ 17915 1
= 17916 17841
all 17917
spec 23 17008 1760
spec 17918 17010 17919
spec 17914 17029 17920
subst 17824 17859 17827 17911 17921
subst 17824 17827 17805 17857 17922
refl 17820
law 17924
subst 17823 17819 17805 17923 17925
+ 17041 1
+ 17038 17912
= 17927 17928
+ 17810 5
+ 17930 1
= 17931 17811
all 17932
spec 23 17006 1760
spec 17933 17030 17934
spec 17929 17029 17935
subst 17804 17820 17806 17926 17936
subst 17804 17806 17787 17818 17937
refl 17800
law 17939
subst 17803 17799 17787 17938 17940
+ 17042 1
+ 15224 17927
= 17942 17943
spec 17294 17031 17295
spec 17944 17029 17945
subst 17786 17800 17788 17941 17946
subst 17786 17788 17017 17798 17947
+ 17032 1430
+ 17042 17002
= 17950 17942
= 17002 1
+ 17005 17009
+ 17007 15071
+ 17953 17954
+ 17010 17034
+ 16128 15273
+ 17956 17957
= 17958 1
+ 17009 17954
+ 17005 17960
+ 17034 17957
+ 17010 17962
= 17963 17049
= 17962 1
+ 17009 15071
+ 17007 17966
+ 17034 15273
+ 16128 17968
= 17969 17069
spec 17541 15071 17542
refl 17967
law 17972
subst 17970 17966 17027 17971 17973
+ 17034 17069
+ 16128 17165
= 17975 17976
spec 17173 17007 17174
spec 17977 15071 17978
subst 17965 17967 17028 17974 17979
refl 17961
law 17981
subst 17964 17960 17028 17980 17982
+ 17956 1
= 17984 17548
spec 17235 17009 17236
spec 17985 17954 17986
subst 17959 17961 17029 17983 17987
+ 17953 1429
+ 17956 17001
= 17990 17984
= 17001 1
* 529 17303
* 688 17305
= 17994 1
* 529 263
+ 17996 15122
* 688 15777
+ 17998 15123
= 17999 1
+ 17007 15122
+ 16128 15123
= 18002 17069
refl 18001
law 18004
subst 18003 15122 15071 15151 18005
+ 1 15123
= 17999 18007
= 17998 1
* 1 1419
= 16143 59
refl 18010
law 18012
subst 18011 1419 3825 9052 18013
* 2755 127
spec 14979 127 14980
* 533 127
* 689 142
= 18018 4040
refl 18017
law 18020
subst 18019 533 2755 2785 18021
= 1 18018
spec 14991 127 14997
subst 18023 18017 17996 18024 18021
subst 18009 18017 18015 18022 18025
subst 18009 18015 18010 18016 18026
subst 18009 18010 17007 18014 18027
refl 17997
law 18029
subst 18008 17996 17007 18028 18030
subst 18000 18001 17954 18006 18031
* 688 17376
+ 17998 691
= 18033 18034
spec 12243 263 12244
spec 18035 3635 18036
subst 17995 17997 17954 18032 18037
= 17001 691
refl 1429
law 18040
subst 18039 1428 17303 17402 18041
subst 17992 17993 17954 18038 18042
refl 17989
law 18044
subst 17991 1429 17954 18043 18045
+ 1 17001
= 17002 18047
= 16999 1
* 142 17413
* 529 17415
= 18051 1
* 142 265
* 142 3636
+ 18053 18054
* 529 1329
+ 17418 18056
= 18057 1
+ 17005 18054
+ 17010 18056
= 18060 17049
= 18056 1
* 5 1189
* 17 9045
= 18064 70
refl 18063
law 18066
subst 18065 1189 3746 9060 18067
* 15777 127
spec 16133 127 16134
* 556 127
* 1422 142
= 18072 4040
refl 18071
law 18074
subst 18073 556 15777 16137 18075
= 1 18072
spec 17333 127 17334
subst 18077 18071 18054 18078 18075
subst 18062 18071 18069 18076 18079
subst 18062 18069 18063 18070 18080
subst 18062 18063 17009 18068 18081
refl 18059
law 18083
subst 18061 18054 17009 18082 18084
+ 1 18056
= 18057 18086
= 17418 1
= 17427 59
refl 16597
law 18090
subst 18089 161 1329 15277 18091
* 4040 17
spec 17355 17 17356
* 558 17
= 17435 263
refl 18095
law 18097
subst 18096 558 4040 17361 18098
= 1 17435
spec 15796 17 17366
subst 18100 18095 18053 18101 18098
subst 18088 18095 18093 18099 18102
subst 18088 18093 16597 18094 18103
subst 18088 16597 17005 18092 18104
refl 18055
law 18106
subst 18087 18053 17005 18105 18107
subst 18058 18059 17953 18085 18108
* 529 17456
+ 17418 533
= 18110 18111
spec 8251 265 8252
spec 18112 3636 18113
subst 18052 18055 17953 18109 18114
= 16999 533
refl 1427
law 18117
subst 18116 1426 17413 17482 18118
subst 18049 18050 17953 18115 18119
refl 1430
law 18121
subst 18048 1427 17953 18120 18122
subst 17952 17989 17955 18046 18123
subst 17952 17955 17029 17988 18124
refl 17949
law 18126
subst 17951 1430 17029 18125 18127
+ 1 17002
= 17003 18129
= 16997 1
+ 14953 17006
+ 17030 18132
+ 15224 17038
+ 17040 18134
= 18135 1
+ 17006 17010
+ 14953 18137
+ 17008 18138
+ 17038 17039
+ 15224 18140
+ 16619 18141
= 18142 1
+ 17008 18137
+ 14953 18144
+ 16619 18140
+ 15224 18146
= 18147 15226
+ 16619 17067
+ 17038 17116
= 18149 18150
spec 17845 17006 17846
spec 18151 17010 18152
refl 18145
law 18154
subst 18148 18144 17031 18153 18155
+ 16619 15226
+ 15224 17116
= 18157 18158
spec 17845 14953 17846
spec 18159 18137 18160
subst 18143 18145 17032 18156 18161
+ 17010 18132
+ 17008 18163
+ 17039 18134
+ 16619 18165
= 18166 17116
= 18165 1
+ 17010 17006
+ 14953 18169
+ 17039 17038
+ 15224 18171
= 18172 15226
spec 17264 17006 17265
refl 18170
law 18175
subst 18173 18169 18137 18174 18176
+ 17039 15226
= 18178 17287
spec 17278 14953 17279
spec 18179 17006 18180
subst 18168 18170 18138 18177 18181
refl 18164
law 18183
subst 18167 18163 18138 18182 18184
spec 17914 18132 17920
subst 18136 18164 18139 18185 18186
subst 18136 18139 17032 18162 18187
+ 17030 1424
+ 17040 16996
= 18190 17912
= 16996 1
* 17674 1
* 17676 5
= 18194 1
+ 16131 3906
* 15223 5
* 8655 5
+ 18197 18198
= 18199 1
+ 14953 3906
+ 15224 18198
= 18202 15226
= 18198 1
* 127 4040
* 142 2833
= 18206 1
* 263 142
spec 15783 142 15784
* 456 142
* 556 529
= 18211 2755
refl 18210
law 18213
subst 18212 456 263 15789 18214
= 1 18211
spec 15038 142 15799
subst 18216 18210 18205 18217 18214
subst 18207 18210 18208 18215 18218
subst 18207 18208 17006 18209 18219
* 142 530
= 18221 558
refl 16622
law 18223
subst 18222 558 4040 17361 18224
spec 17712 1 17713
subst 18204 16622 18205 18225 18226
subst 18204 18205 17006 18220 18227
refl 18201
law 18229
subst 18203 3906 17006 18228 18230
+ 1 18198
= 18199 18232
= 18197 1
* 127 689
= 18235 456
refl 16132
law 18237
subst 18236 533 2755 2785 18238
spec 16639 1 16640
subst 18234 16132 15018 18239 18240
subst 18234 15018 14953 15045 18241
refl 18196
law 18243
subst 18233 16131 14953 18242 18244
subst 18200 18201 18132 18231 18245
spec 17738 1 17746
subst 18195 18196 18132 18246 18247
= 16996 64
refl 1424
law 18250
subst 18249 1423 17674 17768 18251
subst 18192 18193 18132 18248 18252
refl 18189
law 18254
subst 18191 1424 18132 18253 18255
+ 1 16996
= 16997 18257
= 16994 1
* 17563 5
* 17565 17
= 18261 1
* 1329 5
+ 18263 3827
* 3825 17
* 8656 17
+ 18265 18266
= 18267 1
+ 17008 3827
+ 16619 18266
= 18270 17116
= 18266 1
* 142 2838
= 18273 1
* 3636 529
spec 16525 529 16526
* 161 688
= 18277 2782
refl 17611
law 18279
subst 18278 163 3636 4043 18280
= 1 18277
spec 16554 529 16555
subst 18282 17611 17606 18283 18280
subst 18274 17611 18275 18281 18284
subst 18274 18275 17010 18276 18285
* 142 1853
= 18287 558
refl 17621
law 18289
subst 18288 530 2833 2871 18290
spec 15980 5 15981
subst 18272 17621 17606 18291 18292
subst 18272 17606 17010 18286 18293
refl 18269
law 18295
subst 18271 3827 17010 18294 18296
+ 1 18266
= 18267 18298
= 18265 1
* 17 15777
* 127 1324
= 18302 1
* 3635 142
spec 15087 142 15088
* 69 142
= 16500 2755
refl 18306
law 18308
subst 18307 69 3635 4051 18309
= 1 16500
spec 15098 142 15099
subst 18311 18306 18301 18312 18309
subst 18303 18306 18304 18310 18313
subst 18303 18304 17008 18305 18314
* 17 556
* 127 1422
= 18317 456
refl 18316
law 18319
subst 18318 556 15777 16137 18320
spec 15878 5 15879
subst 18300 18316 18301 18321 18322
subst 18300 18301 17008 18315 18323
refl 18264
law 18325
subst 18299 18263 17008 18324 18326
subst 18268 18269 17030 18297 18327
spec 17635 5 17642
subst 18262 18264 17030 18328 18329
= 16994 265
refl 1421
law 18332
subst 18331 1420 17563 17663 18333
subst 18259 18260 17030 18330 18334
refl 1425
law 18336
subst 18258 1421 17030 18335 18337
subst 18131 18189 18133 18256 18338
subst 18131 18133 17032 18188 18339
refl 1431
law 18341
subst 18130 1425 17032 18340 18342
subst 17004 17949 17784 18128 18343
subst 17004 17784 17017 17948 18344
subst 17004 17017 1438 17783 18345
gen 18346
gen 18347
gen 18348
gen 18349
gen 18350
gen 18351
mp 1445 16992 18352
intro 18353
imp 736 1388
spec 18355 1 1760
* 250 1
= 18357 726
imp 18358 89
all 18359
imp 18360 89
spec 1401 1 1760
spec 1400 127 18362
= 18357 727
imp 18364 89
all 18365
imp 18366 89
= 18357 260
imp 18368 89
all 18369
imp 18370 89
= 788 5
imp 18372 89
all 18373
imp 18374 89
= 788 6331
imp 18376 89
all 18377
imp 18378 89
= 788 2168
imp 18380 89
all 18381
imp 18382 89
imp 18379 18383
imp 18375 18384
= 15848 5
imp 18386 89
all 18387
imp 18388 89
= 15848 18
imp 18390 89
all 18391
imp 18392 89
= 15848 17
imp 18394 89
all 18395
imp 18396 89
imp 18393 18397
imp 18389 18398
all 18399
spec 514 252 1760
spec 18400 260 18401
spec 18385 249 18402
spec 794 1 1760
spec 793 17 18404
mp 329 18405 1760
mp 18371 18403 18406
= 1 727
refl 261
law 18409
subst 18408 261 250 1760 18410
spec 793 5 18404
mp 806 18412 1760
subst 18375 250 261 18411 18413
mp 18367 18407 18414
mp 18361 18363 18415
mp 325 18356 18416
mp 329 18417 1760
intro 18418
intro 18419
gen 18420
intro 18421
intro 18422
gen 18423
gen 18424
gen 18425
mp 1418 18354 18426
intro 18427
= 18357 249
imp 18429 89
all 18430
imp 18431 89
spec 1400 5 18362
imp 18375 18379
imp 18383 18434
imp 18389 18393
imp 18397 18436
all 18437
spec 1406 252 1760
spec 18438 260 18439
spec 18435 249 18440
spec 793 127 18404
mp 1271 1760 16771
intro 18443
dne 18444
mp 325 18442 18445
mp 18361 18441 18446
mp 1269 1760 1760
intro 18448
intro 18449
mp 1271 1760 18450
intro 18451
dne 18452
mp 329 1760 1760
intro 18454
intro 18455
mp 1268 18453 18456
intro 18457
dne 18458
mp 329 18405 18459
mp 18371 18447 18460
subst 18375 261 250 1760 18461
mp 18432 18433 18462
intro 18463
intro 18464
gen 18465
gen 18466
gen 18467
gen 18468
mp 1413 18428 18469
intro 18470
= 558 588
imp 18472 89
all 18473
imp 18474 89
= 533 2752
imp 18476 89
all 18477
imp 18478 89
= 15052 588
spec 18477 8 1760
* 529 18
= 18482 1
+ 1422 530
= 18484 1
= 542 143
refl 568
law 18487
subst 18486 558 17 1760 18488
+ 1 530
= 18484 18490
refl 15053
law 18492
subst 18491 556 127 1760 18493
subst 18485 568 588 18489 18494
* 529 25
+ 1422 533
= 18496 18497
spec 8251 5 8252
spec 18498 1 18499
subst 18483 15053 588 18495 18500
mp 18480 18481 18501
intro 18502
mp 18479 1760 18503
intro 18504
gen 18505
mp 16747 1760 18506
intro 18507
dne 18508
mp 18475 1760 18509
intro 18510
gen 18511
mp 496 1760 18512
intro 18513
dne 18514
intro 18515
intro 18516
gen 18517
gen 18518
gen 18519
mp 1407 18471 18520
intro 18521
imp 618 1401
all 18523
all 18524
imp 15348 1401
spec 18524 208 1760
spec 18526 1 18527
mp 15344 18528 15352
gen 18529
intro 18530
all 18526
imp 18524 18532
all 18533
imp 15362 1401
all 18535
ind 18524
mp 18536 18537 15394
imp 813 1007
imp 18539 89
imp 18540 89
all 18541
spec 1039 5 1760
mp 924 18543 1760
= 533 142
imp 18545 89
all 18546
imp 18547 89
= 691 5
imp 18549 89
all 18550
imp 18551 89
* 1189 1
= 18553 556
imp 18554 89
all 18555
imp 18556 89
imp 505 18557
all 1918
spec 1299 17 1760
spec 18559 5 18560
spec 18558 1 18561
= 15848 250
imp 18563 89
all 18564
imp 18565 89
imp 18566 505
= 184 529
imp 18568 89
all 18569
imp 18570 89
imp 3027 1401
spec 18572 5 1760
= 7 1189
imp 18574 89
all 18575
imp 18576 89
= 25 17
imp 18578 89
all 18579
imp 18580 89
s 7311
+ 18582 1
= 18583 556
imp 18584 89
all 18585
imp 18586 89
imp 136 18587
imp 455 18588
imp 15505 18589
all 15518
spec 15543 17 15544
spec 18591 5 18592
spec 18590 5 18593
mp 15534 18594 16379
= 0 5
imp 18596 89
= 2 17
imp 18598 89
all 18599
imp 18600 89
spec 15561 5 15562
spec 112 5 1760
mp 18601 18602 18603
= 529 1
= 1137 1
* 17 0
mul0 17
law 18608
= 456 15570
refl 18607
law 18611
subst 18610 0 5 1981 18612
subst 18606 18607 0 18609 18613
= 1 1137
refl 69
law 18616
subst 18615 69 142 1760 18617
subst 18605 69 0 18614 18618
mp 1842 1760 18619
intro 18620
subst 206 0 5 1760 15604
mp 306 18621 18622
intro 18623
mp 18597 18604 18624
mp 279 18595 18625
spec 107 5 1760
mp 18581 18626 18627
subst 18577 1446 5 3192 18628
subst 15380 69 142 1760 18629
mp 18571 18573 18630
spec 18567 1 18631
* 260 249
* 18633 1
* 260 250
= 18634 18635
imp 18636 89
all 18637
imp 18638 89
= 249 0
imp 18640 89
= 260 0
imp 18642 89
* 726 260
* 18644 1
* 726 5
= 18645 18646
imp 18647 89
all 18648
imp 18649 89
imp 18650 18389
imp 18643 18651
= 726 0
imp 18653 89
* 2168 17
* 18655 1
* 2168 5
= 18656 18657
imp 18658 89
all 18659
imp 18660 89
imp 18661 484
imp 18654 18662
all 18663
spec 1305 249 1760
spec 18664 250 18665
spec 18652 252 18666
spec 294 17 1760
mp 1301 18668 16476
mp 18641 18667 18669
= 18645 5
imp 18671 89
all 18672
imp 18673 89
* 249 252
= 726 1
* 70 70
= 16507 1
* 1 249
* 1 18679
= 1 18635
= 18635 1
* 1 265
* 17 18683
* 127 16515
= 18685 1
* 17 265
* 1 18687
= 16570 59
= 16569 1
* 265 17
spec 15027 17 15028
* 70 17
= 16575 263
refl 18693
law 18695
subst 18694 70 265 15004 18696
= 1 16575
spec 13460 17 15041
subst 18698 18693 18687 18699 18696
subst 18690 18693 18691 18697 18700
subst 18690 18691 18679 18692 18701
refl 18688
law 18703
subst 18689 18687 18679 18702 18704
spec 15027 265 15028
* 70 265
* 163 3636
* 1 3636
= 18708 18709
refl 18707
law 18711
subst 18710 70 265 15004 18712
= 1 18708
spec 13460 265 15041
subst 18714 18707 18684 18715 18712
subst 18686 18707 266 18713 18716
subst 18686 266 18688 18706 18717
subst 18686 18688 18680 18705 18718
* 17 16458
* 127 16478
= 18721 456
= 16478 1
* 1 70
= 16539 59
refl 18724
law 18726
subst 18725 70 265 15004 18727
* 265 1
spec 15027 1 15028
* 70 1
= 16546 64
refl 18731
law 18733
subst 18732 70 265 15004 18734
= 1 16546
spec 13460 1 15041
subst 18736 18731 16458 18737 18734
subst 18723 18731 18729 18735 18738
subst 18723 18729 18724 18730 18739
subst 18723 18724 18683 18728 18740
refl 18720
law 18742
subst 18722 16458 18683 18741 18743
spec 15864 252 15865
subst 18682 18720 18684 18744 18745
subst 18682 18684 18680 18719 18746
refl 18675
law 18748
subst 18681 18675 18680 18747 18749
= 16566 1
subst 18751 18688 18680 18705 18706
* 265 70
= 16591 15025
refl 18753
law 18755
subst 18754 70 265 15004 18756
* 1 163
= 16507 18758
refl 18677
law 18760
subst 18759 70 265 15004 18761
subst 18678 18753 266 18757 18762
subst 18678 266 18680 18752 18763
subst 18678 18680 18675 18750 18764
= 252 16507
= 1 163
refl 70
law 18768
subst 18767 70 127 1760 18769
subst 2392 127 70 18770 13796
subst 18766 70 127 18771 18761
subst 18676 18677 18675 18765 18772
= 59 2168
imp 18774 89
all 18775
imp 18776 89
= 8529 1
* 5 249
* 5 18779
= 1 18633
= 18633 1
* 17 1334
* 127 18783
= 18784 1
* 127 1334
* 17 18786
= 18787 70
= 18786 1
* 3635 17
spec 15087 17 15088
* 1137 127
= 18792 263
refl 13449
law 18794
subst 18793 69 3635 4051 18795
= 1 18792
spec 15098 17 15099
subst 18797 13449 13437 18798 18795
subst 18789 13449 18790 18796 18799
subst 18789 18790 18779 18791 18800
refl 13438
law 18802
subst 18788 13437 18779 18801 18803
spec 15087 3635 15088
* 1137 1334
* 1 1334
= 18806 18807
refl 13473
law 18809
subst 18808 69 3635 4051 18810
= 1 18806
spec 15098 3635 15099
subst 18812 13473 13433 18813 18810
subst 18785 13473 13523 18811 18814
subst 18785 13523 13438 18805 18815
subst 18785 13438 18780 18804 18816
* 127 249
* 127 18818
= 18819 456
= 18818 1
* 17 1137
= 18822 70
refl 13492
law 18824
subst 18823 69 3635 4051 18825
* 3635 5
spec 15087 5 15088
* 1137 17
= 18829 265
refl 13500
law 18831
subst 18830 69 3635 4051 18832
= 1 18829
spec 15098 5 15099
subst 18834 13500 13487 18835 18832
subst 18821 13500 18827 18833 18836
subst 18821 18827 13492 18828 18837
subst 18821 13492 13432 18826 18838
refl 13488
law 18840
subst 18820 13487 13432 18839 18841
spec 15864 250 15865
subst 18782 13488 13433 18842 18843
subst 18782 13433 18780 18817 18844
refl 8603
law 18846
subst 18781 8603 18780 18845 18847
* 1334 1334
= 18849 1
subst 18850 13438 18780 18804 18805
* 1334 1137
= 18852 3901
refl 13527
law 18854
subst 18853 69 3635 4051 18855
* 1 1137
= 8529 18857
refl 8514
law 18859
subst 18858 69 3635 4051 18860
subst 18778 13527 13523 18856 18861
subst 18778 13523 18780 18851 18862
subst 18778 18780 8603 18848 18863
= 252 8529
subst 2342 142 69 18618 13079
subst 18865 69 142 18866 18860
subst 16506 8514 8603 18864 18867
subst 18777 726 8603 18868 1760
subst 18674 260 18675 18773 18869
mp 18639 18670 18870
mp 792 18632 18871
mp 484 18562 18872
subst 16412 69 142 1760 18873
subst 18552 70 127 1760 18874
mp 18548 1760 18875
intro 18876
gen 18877
mp 13832 1760 18878
intro 18879
dne 18880
intro 18881
* 726 1
= 18883 260
imp 18884 89
all 18885
imp 18886 89
= 70 726
imp 18888 89
all 18889
imp 18890 89
= 456 2168
imp 18892 89
all 18893
imp 18894 89
= 3623 5
imp 18896 89
all 18897
imp 18898 89
imp 18899 505
imp 18895 18900
= 558 5
imp 18902 89
all 18903
imp 18904 89
imp 484 18905
imp 16748 18906
all 18907
spec 854 5 1760
spec 18908 260 18909
spec 18901 249 18910
= 456 530
imp 18912 89
all 18913
imp 18914 89
imp 1310 18915
spec 16754 127 16755
spec 18916 127 18917
mp 13818 18918 1760
mp 18891 18911 18919
mp 18887 18920 1760
mp 16670 16735 18921
mp 13833 18882 18922
mp 1102 1760 18923
intro 18924
gen 18925
mp 328 1760 18926
intro 18927
dne 18928
intro 18929
mp 18539 1760 18456
intro 18931
dne 18932
mp 329 18930 18933
intro 18934
mp 18539 1760 16779
intro 18936
dne 18937
mp 813 18935 18938
intro 18939
mp 18540 18940 1760
mp 497 1760 18941
intro 18942
gen 18943
mp 18542 18544 18944
intro 18945
dne 18946
mp 484 1760 18947
intro 18948
subst 1011 5 51 1760 1980
subst 806 51 5 18950 1951
mp 484 1760 18951
intro 18952
mp 924 18949 18953
intro 18954
dne 18955
mp 484 1760 18956
intro 18957
= 48 250
imp 18959 89
all 18960
imp 18961 89
* 5 0
= 18963 1
spec 482 0 1760
= 18607 1
spec 302 1 1760
mp 292 18967 1760
subst 807 1 0 18968 1993
mul0 5
law 18970
subst 18966 0 1 18969 18971
mp 18964 18965 18972
intro 18973
intro 18974
spec 832 252 1760
mp 18962 18976 1760
mp 292 18975 18977
intro 18978
= 59 249
imp 18980 89
all 18981
imp 18982 89
= 249 1
= 252 246
subst 18985 0 5 1981 16848
subst 18984 246 0 14681 18986
subst 18983 250 0 18987 1760
mp 18962 18979 18988
mp 484 1760 18989
intro 18990
mp 834 18958 18991
intro 18992
dne 18993
intro 18994
gen 18995
intro 18996
imp 1136 1401
spec 18998 1 1760
mp 434 18999 16898
intro 19000
gen 19001
mp 18524 18997 19002
intro 19003
gen 19004
intro 19005
gen 19006
mp 18534 18538 19007
mp 18525 18531 19008
mp 1402 18522 19009
intro 19010
imp 1338 806
imp 806 1338
imp 19013 89
imp 19012 19014
= 59 3746
imp 19016 89
all 19017
imp 19018 89
imp 19019 329
imp 329 19019
imp 19021 89
imp 19020 19022
imp 19023 89
imp 16408 19024
imp 16412 325
imp 325 16412
imp 19027 89
imp 19026 19028
imp 19029 89
imp 1374 19030
all 19031
spec 1386 5 1760
spec 19032 17 19033
spec 19025 1 19034
mp 1390 19035 1760
mp 19012 1760 1760
intro 19037
intro 19038
mp 19015 19036 19039
intro 19040
dne 19041
subst 484 69 3635 4051 1760
mp 1338 19042 19043
intro 19044
mp 1391 1760 19045
subst 18615 69 3635 4051 18617
spec 13838 17 13839
mp 806 19048 1760
subst 484 3635 69 19047 19049
intro 19050
mp 1392 19046 19051
intro 19052
intro 19053
gen 19054
gen 19055
gen 19056
mp 1399 19011 19057
intro 19058
spec 53 17 1760
= 59 163
imp 19061 89
all 19062
imp 19063 89
imp 329 1360
imp 806 19065
all 19066
imp 19067 89
imp 1356 19068
imp 19069 89
imp 19070 89
imp 97 19071
imp 19072 89
= 55 127
imp 19074 89
all 19075
imp 19076 89
imp 325 1360
imp 329 19078
all 19079
imp 19080 89
imp 19077 19081
imp 19082 89
imp 19083 89
imp 1356 19084
imp 19085 89
= 59 1189
imp 19087 89
all 19088
imp 19089 89
= 59 1836
imp 19091 89
all 19092
imp 19093 89
imp 19090 19094
imp 16412 19095
imp 19086 19096
= 55 142
imp 19098 89
all 19099
imp 19100 89
imp 736 1360
imp 325 19102
all 19103
imp 19104 89
imp 19101 19105
imp 19106 89
imp 19107 89
imp 19077 19108
imp 19109 89
= 59 3212
imp 19111 89
all 19112
imp 19113 89
imp 1333 19114
imp 1338 19115
imp 19110 19116
all 19117
imp 732 325
imp 736 19119
all 19120
imp 19121 89
imp 1310 19122
imp 19123 89
imp 19124 89
imp 1314 19125
imp 19126 89
imp 1328 1338
imp 1333 19128
imp 19127 19129
all 19130
all 19131
spec 1345 1 1760
spec 1344 5 19133
spec 19132 51 19134
spec 19118 17 19135
spec 19097 1 19136
spec 1371 1 1760
spec 1370 5 19138
mp 1374 19139 1760
mp 19073 19137 19140
= 265 70
spec 19062 17 1760
subst 18767 70 265 15004 18769
mp 19142 19143 19144
intro 19145
mp 19064 19141 19146
mp 1378 19147 1760
subst 484 3212 17 19060 19148
intro 19149
mp 1379 1760 19150
spec 13823 5 13825
mp 329 19152 1760
intro 19153
mp 1380 19151 19154
intro 19155
intro 19156
gen 19157
gen 19158
gen 19159
mp 1387 19059 19160
intro 19161
spec 97 5 1760
mp 1356 1760 19163
mp 97 1760 1951
spec 1348 1 1760
spec 1347 51 19166
mp 329 16911 1760
mp 806 19168 1760
mp 317 19167 19169
intro 19170
intro 19171
gen 19172
mp 1363 19165 19173
intro 19174
mp 1366 19164 19175
intro 19176
intro 19177
gen 19178
gen 19179
mp 1372 19162 19180
intro 19181
subst 505 5 1 1760 16860
intro 19183
gen 19184
gen 19185
mp 1349 19182 19186
intro 19187
= 59 3825
imp 19189 89
all 19190
imp 19191 89
= 59 15856
imp 19193 89
all 19194
imp 19195 89
= 59 8656
imp 19197 89
all 19198
imp 19199 89
imp 19200 806
imp 19196 19201
all 19202
imp 19203 89
imp 19192 19204
imp 19205 89
imp 19206 89
imp 16400 19207
imp 19208 89
imp 19209 89
all 19210
= 59 15931
imp 19212 89
all 19213
imp 19214 89
imp 19215 1077
all 19216
imp 19217 89
imp 806 19218
imp 19219 89
imp 19220 89
imp 19196 19221
imp 19222 89
imp 19223 89
all 19224
imp 19225 89
spec 1290 15777 1760
spec 19226 3636 19227
= 70 3746
imp 19229 89
all 19230
imp 19231 89
= 456 3825
imp 19233 89
all 19234
imp 19235 89
= 456 15223
imp 19237 89
all 19238
imp 19239 89
mp 19206 1760 1760
intro 19241
intro 19242
mp 19208 1760 19243
intro 19244
dne 19245
mp 19203 1760 1760
intro 19247
intro 19248
mp 19205 19246 19249
intro 19250
dne 19251
spec 19202 17 19252
= 1324 1324
spec 19238 529 1760
refl 1324
law 19256
mp 19254 19255 19257
intro 19258
mp 19240 19253 19259
= 1329 1329
spec 19234 142 1760
refl 1329
law 19263
mp 19261 19262 19264
intro 19265
mp 19236 19260 19266
= 456 8655
imp 19268 89
all 19269
imp 19270 89
= 70 8655
imp 19272 89
all 19273
imp 19274 89
imp 505 18905
imp 1102 19276
= 533 17
imp 19278 89
all 19279
imp 19280 89
imp 484 16915
imp 19281 19282
all 19283
spec 854 17 1760
spec 19284 5 19285
spec 19277 3746 19286
= 456 8656
imp 19288 89
all 19289
imp 19290 89
= 456 15856
imp 19292 89
all 19293
imp 19294 89
= 59 8819
imp 19296 89
all 19297
imp 19298 89
imp 19299 329
imp 19215 19300
= 70 8656
imp 19302 89
all 19303
imp 19304 89
all 19301
imp 19306 89
imp 19305 19307
= 70 15856
imp 19309 89
all 19310
imp 19311 89
imp 19308 89
imp 19313 89
imp 19312 19314
mp 19313 1760 1760
intro 19316
intro 19317
mp 19315 1760 19318
intro 19319
dne 19320
mp 19306 1760 1760
intro 19322
intro 19323
mp 19308 19321 19324
intro 19325
dne 19326
spec 19301 17 19327
mp 19295 19328 1760
mp 19291 19329 1760
mp 497 19287 19330
= 59 8740
imp 19332 89
all 19333
imp 19334 89
spec 1918 142 1922
imp 1888 732
imp 13891 19337
= 533 688
imp 19339 89
all 19340
imp 19341 89
all 19338
imp 19343 89
imp 19342 19344
= 533 1884
imp 19346 89
all 19347
imp 19348 89
imp 19345 89
imp 19350 89
imp 19349 19351
mp 19350 1760 1760
intro 19353
intro 19354
mp 19352 1760 19355
intro 19356
dne 19357
mp 19343 1760 1760
intro 19359
intro 19360
mp 19345 19358 19361
intro 19362
dne 19363
spec 19338 1 19364
= 1835 15856
imp 19366 89
all 19367
imp 19368 89
spec 1850 688 1863
mp 1841 19370 1760
subst 15587 456 5 1760 15589
mp 19312 1760 1760
intro 19373
intro 19374
mp 19315 1760 19375
intro 19376
dne 19377
subst 19215 5 456 19372 19378
mp 19369 19371 19379
mp 1888 19365 19380
= 1835 8656
imp 19382 89
all 19383
imp 19384 89
spec 1850 529 1863
mp 1841 19386 1760
mp 19305 1760 1760
intro 19388
intro 19389
mp 19308 19321 19390
intro 19391
dne 19392
subst 19299 5 456 19372 19393
mp 19385 19387 19394
mp 732 19381 19395
mp 736 19336 19396
subst 19335 456 5 1760 19397
mp 19275 19331 19398
mp 19271 1760 19399
intro 19400
gen 19401
mp 504 19267 19402
intro 19403
dne 19404
mp 19232 1760 19405
intro 19406
gen 19407
mp 19211 19228 19408
intro 19409
dne 19410
mp 1338 1760 19411
intro 19412
= 1 1334
= 263 0
spec 49 17 1760
subst 19415 0 5 1981 19416
refl 3635
law 19418
subst 19414 3635 0 19417 19419
spec 102 1 1760
subst 484 0 3635 19420 19421
mp 1338 1760 19422
intro 19423
mp 834 19413 19424
intro 19425
dne 19426
intro 19427
intro 19428
intro 19429
gen 19430
gen 19431
gen 19432
gen 19433
gen 19434
mp 1346 19188 19435
intro 19436
spec 495 1 1760
mp 1841 15817 1760
= 163 17
* 163 208
= 19441 235
* 161 208
* 127 208
= 19443 19444
= 161 127
imp 19445 19446
* 1419 208
= 19448 236
= 1419 5
imp 19449 19450
all 19451
spec 244 163 1760
spec 19452 17 19453
spec 19447 1 19454
= 16552 456
= 17695 1
* 1189 5
* 9045 17
= 19459 1
subst 19460 161 1329 15277 1760
= 1 19459
= 19459 265
refl 19458
law 19464
subst 19463 1189 3746 9060 19465
subst 19460 3905 17009 17716 19466
subst 19462 19458 17009 19467 19465
subst 19457 17692 17009 17693 17699
subst 19457 17009 19458 19468 19469
subst 19457 19458 1329 19461 19470
subst 19456 142 208 1760 19471
mp 19442 19455 19472
mp 19440 1760 19473
intro 19474
gen 19475
mp 15816 19439 19476
intro 19477
dne 19478
mp 481 19438 19479
intro 19480
mp 497 1760 19481
intro 19482
gen 19483
mp 1295 1760 19484
intro 19485
dne 19486
intro 19487
intro 19488
gen 19489
gen 19490
gen 19491
mp 1306 19437 19492
intro 19493
= 18553 161
imp 19495 89
all 19496
imp 19497 89
spec 19496 1 1760
= 19458 1
* 142 163
= 19501 558
refl 15097
law 19503
subst 19502 70 5 1760 19504
= 1 19501
= 19501 1
* 127 265
= 18054 1
= 18063 59
refl 18857
law 19511
subst 19510 1137 1334 15208 19512
* 263 17
spec 15783 17 15784
* 456 17
= 18071 263
refl 19516
law 19518
subst 19517 456 263 15789 19519
= 1 18071
spec 15038 17 15799
subst 19521 19516 19508 19522 19519
subst 19509 19516 19514 19520 19523
subst 19509 19514 18857 19515 19524
subst 19509 18857 18807 19513 19525
subst 19502 70 265 15004 19504
subst 19507 19508 18807 19526 19527
subst 19506 15097 18807 19528 19504
= 3905 1
* 17 263
= 17689 1
* 265 127
spec 15027 127 15028
* 70 127
= 17694 4040
refl 19535
law 19537
subst 19536 70 265 15004 19538
= 1 17694
spec 13460 127 15041
subst 19540 19535 19531 19541 19538
subst 19532 19535 19533 19539 19542
subst 19532 19533 18807 19534 19543
= 17705 456
refl 15086
law 19546
subst 19545 456 263 15789 19547
spec 16623 1 16624
subst 19530 15086 19531 19548 19549
subst 19530 19531 18807 19544 19550
= 19458 64
refl 1292
law 19553
subst 19552 1137 1334 15208 19554
subst 19500 3901 18807 19551 19555
subst 19500 18807 15097 19529 19556
subst 19500 15097 163 19505 19557
mp 1293 19499 19558
intro 19559
mp 19498 1760 19560
intro 19561
gen 19562
mp 483 1760 19563
intro 19564
dne 19565
intro 19566
gen 19567
gen 19568
gen 19569
mp 1300 19494 19570
intro 19571
imp 736 1077
all 19573
imp 19574 89
imp 806 19575
imp 19576 89
imp 19577 89
imp 325 19578
imp 19579 89
imp 19580 89
all 19581
imp 19582 89
imp 15694 19583
= 25 142
imp 19585 89
all 19586
imp 19587 89
imp 19588 1285
all 19589
spec 1288 5 1760
spec 19590 5 19591
spec 19584 1 19592
mp 18581 19593 18627
gen 19594
gen 19595
mp 1291 19572 19596
intro 19597
= 25 412
imp 19599 89
all 19600
imp 19601 89
imp 19602 1285
all 19603
all 19604
imp 1288 19605
all 19606
= 25 0
imp 19608 89
all 19609
imp 19610 89
imp 19611 1285
all 19612
all 19613
ind 1288
imp 329 1049
all 19616
imp 19617 89
imp 92 19618
imp 19619 89
imp 19620 89
imp 806 19621
imp 19622 89
spec 1283 1 1760
imp 329 329
imp 806 19625
all 19626
imp 19627 89
imp 16855 19628
imp 19629 89
imp 19630 89
imp 484 19631
imp 19632 89
spec 492 5 1760
mp 19611 19634 1760
subst 1011 5 0 19635 1980
spec 1057 1 1760
subst 19633 0 5 19636 19637
mp 19623 19624 19638
intro 19639
intro 19640
gen 19641
gen 19642
mp 19614 19615 19643
imp 449 807
= 457 17
imp 19646 89
all 19647
imp 19648 89
imp 19649 89
imp 434 19650
imp 19651 89
imp 455 19652
imp 19653 89
imp 19645 19654
imp 19655 89
imp 19656 89
all 19657
spec 1074 5 14127
imp 1272 89
all 19660
imp 19661 89
imp 1125 89
all 19663
= 8 142
imp 19665 89
all 19666
imp 19667 89
= 25 529
imp 19669 89
all 19670
imp 19671 89
imp 19672 1285
= 25 688
imp 19674 89
all 19675
imp 19676 89
imp 19677 1285
all 19678
spec 19679 1 1760
spec 19673 17 19680
= 7 939
imp 19682 89
all 19683
imp 19684 89
spec 797 1 1760
spec 796 127 19686
= 128 939
imp 19688 89
all 19689
imp 19690 89
spec 15495 412 15496
mp 19653 1760 1760
intro 19693
intro 19694
mp 19655 1760 19695
intro 19696
dne 19697
imp 1607 89
= 2 127
imp 19700 89
all 19701
imp 19702 89
spec 15561 17 15562
spec 112 17 1760
mp 19703 19704 19705
subst 206 0 17 1760 15604
mp 449 1760 19707
intro 19708
mp 19699 19706 19709
mp 455 19698 19710
mp 434 1760 1760
intro 19712
intro 19713
mp 19651 19711 19714
intro 19715
dne 19716
mp 434 19692 19717
mp 19691 19718 1760
mp 19685 19687 19719
mp 19668 19681 19720
imp 732 1109
all 19722
imp 19723 89
imp 325 19724
imp 19725 89
imp 19726 89
imp 736 19727
imp 19728 89
imp 19729 89
all 19730
imp 19731 89
spec 19730 1 1760
= 17 127
imp 1842 19734
+ 533 127
= 19736 142
imp 19737 89
all 19738
imp 19739 89
imp 19740 89
imp 1188 19741
imp 19742 89
imp 15698 19743
imp 19744 89
imp 19735 19745
imp 19746 89
imp 732 806
imp 325 19748
all 19749
imp 19750 89
imp 736 19751
imp 19752 89
imp 19753 89
imp 329 19754
imp 19755 89
imp 19756 19729
imp 19747 19757
imp 1851 740
= 184 688
imp 19760 89
all 19761
imp 19762 89
+ 691 17
= 19764 529
imp 19765 89
all 19766
imp 19767 89
imp 19768 89
imp 19763 19769
imp 19770 89
imp 15708 19771
imp 19772 89
imp 19759 19773
imp 19774 89
imp 1888 806
imp 329 19776
all 19777
imp 19778 89
imp 732 19779
imp 19780 89
imp 19781 89
imp 806 19782
imp 19783 89
imp 1888 19748
all 19785
imp 19786 89
imp 736 19787
imp 19788 89
imp 19789 89
imp 732 19790
imp 19791 89
imp 19784 19792
imp 19775 19793
all 19794
imp 15565 1243
= 275 1884
imp 19797 89
all 19798
imp 19799 89
= 184 1884
imp 19801 89
all 19802
imp 19803 89
+ 2713 17
= 19805 127
imp 19806 89
all 19807
imp 19808 89
imp 19809 89
imp 19804 19810
imp 19811 89
imp 19800 19812
imp 19813 89
imp 19796 19814
imp 19815 89
imp 13891 806
imp 329 19817
all 19818
imp 19819 89
imp 1888 19820
imp 19821 89
imp 19822 89
imp 806 19823
imp 19824 89
imp 13891 1086
all 19826
imp 19827 89
imp 329 19828
imp 19829 89
imp 19830 89
imp 1888 19831
imp 19832 89
imp 19825 19833
imp 19816 19834
all 19835
all 19836
spec 1277 127 1760
spec 19837 17 19838
spec 19795 5 19839
spec 19758 1 19840
mp 1264 19841 1760
mp 1125 19842 1760
mp 1272 19733 19843
intro 19844
mp 19732 1760 19845
intro 19846
gen 19847
mp 19664 19721 19848
intro 19849
dne 19850
mp 19662 1760 19851
intro 19852
gen 19853
mp 19658 19659 19854
intro 19855
dne 19856
mp 1285 1760 19857
intro 19858
subst 19633 0 5 1981 19637
mp 19623 19624 19860
intro 19861
mp 1285 1760 19862
intro 19863
mp 834 19859 19864
intro 19865
dne 19866
intro 19867
gen 19868
gen 19869
intro 19870
gen 19871
mp 19607 19644 19872
mp 1289 19598 19873
intro 19874
imp 736 19748
all 19876
imp 19877 89
imp 736 19878
imp 19879 89
imp 19880 89
imp 325 19881
imp 19882 89
imp 19883 19729
imp 732 1077
all 19885
imp 19886 89
imp 806 19887
imp 19888 89
imp 19889 89
imp 736 19890
imp 19891 89
imp 329 19748
all 19893
imp 19894 89
imp 736 19895
imp 19896 89
imp 19897 89
imp 806 19898
imp 19899 89
imp 19892 19900
all 19901
spec 1097 17 1760
spec 19902 127 19903
spec 19884 1 19904
+ 142 533
= 642 19906
imp 19907 89
all 19908
imp 19909 89
imp 19910 89
all 19911
imp 19912 89
+ 529 691
= 2733 19914
imp 19915 89
all 19916
imp 19917 89
imp 19918 89
all 19919
imp 19920 89
imp 19756 19883
imp 19921 19922
+ 529 2711
= 19924 14851
imp 19925 89
all 19926
imp 19927 89
imp 19928 89
all 19929
imp 19930 89
imp 736 19776
all 19932
imp 19933 89
imp 732 19934
imp 19935 89
imp 19936 89
imp 325 19937
imp 19938 89
imp 19939 19784
imp 19931 19940
all 19941
+ 142 13212
= 19943 14740
imp 19944 89
all 19945
imp 19946 89
imp 19947 89
all 19948
imp 19949 89
imp 325 19817
all 19951
imp 19952 89
imp 1888 19953
imp 19954 89
imp 19955 89
imp 329 19956
imp 19957 89
imp 19958 19825
imp 19950 19959
all 19960
all 19961
spec 1130 127 1760
spec 19962 5 19963
spec 19942 17 19964
spec 19923 1 19965
imp 1842 450
+ 533 5
= 19968 142
imp 19969 89
all 19970
imp 19971 89
imp 19972 89
imp 1198 19973
imp 19974 89
imp 15698 19975
imp 19976 89
imp 19967 19977
imp 19978 89
+ 17 689
= 19980 19914
imp 19981 89
all 19982
imp 19983 89
imp 19984 89
all 19985
imp 19986 89
imp 19979 19987
spec 2456 127 2457
spec 19988 5 19989
mp 1264 19990 1760
mp 19913 19966 19991
mp 1125 19992 1760
mp 1117 19905 19993
intro 19994
intro 19995
gen 19996
gen 19997
gen 19998
gen 19999
mp 1278 19875 20000
intro 20001
imp 449 206
+ 163 1
= 20004 142
imp 20005 89
imp 1136 20006
imp 20007 89
imp 20008 89
all 20009
imp 20010 89
imp 455 20011
imp 20012 89
imp 20003 20013
imp 20014 89
imp 20015 89
all 20016
= 435 529
imp 20018 89
imp 434 20019
imp 20020 89
imp 20021 89
all 20022
imp 20023 89
imp 279 20024
imp 20025 89
imp 1155 20026
imp 20027 89
imp 20028 89
all 20029
imp 20030 89
spec 1163 17 1760
spec 20031 5 20032
+ 529 558
= 557 20034
imp 20035 89
all 20036
imp 20037 89
imp 20038 89
all 20039
imp 20040 89
spec 20039 1 1760
+ 5 70
+ 127 18607
= 20043 20044
spec 1232 0 1760
= 516 1
+ 163 17
= 20048 1
+ 142 15570
= 1 20050
= 20050 1
+ 127 0
add0 127
law 20054
= 20050 143
refl 20044
law 20057
subst 20056 18607 0 18609 20058
subst 20052 20053 127 20055 20059
subst 20051 20044 127 20060 20058
= 5 127
imp 449 20062
+ 456 17
= 20064 142
imp 20065 89
all 20066
imp 20067 89
imp 20068 89
imp 635 20069
imp 20070 89
imp 455 20071
imp 20072 89
imp 20063 20073
imp 20074 89
imp 1242 306
= 162 529
imp 20077 89
imp 1198 20078
imp 20079 89
imp 20080 89
all 20081
imp 20082 89
imp 1248 20083
imp 20084 89
imp 20076 20085
imp 20086 89
imp 1242 2392
+ 558 5
= 20089 529
imp 20090 89
all 20091
imp 20092 89
imp 20093 89
imp 1136 20094
imp 20095 89
imp 1248 20096
imp 20097 89
imp 20088 20098
imp 20099 89
imp 20100 20005
imp 20087 20101
imp 1842 306
+ 1422 1
= 20104 688
imp 20105 89
imp 3027 20106
imp 20107 89
imp 20108 89
all 20109
imp 20110 89
imp 15698 20111
imp 20112 89
imp 20103 20113
imp 20114 89
imp 1842 2342
= 19968 688
imp 20117 89
all 20118
imp 20119 89
imp 20120 89
imp 1198 20121
imp 20122 89
imp 15698 20123
imp 20124 89
imp 20116 20125
imp 20126 89
imp 20127 1200
imp 20115 20128
all 20129
= 1138 1884
imp 20131 89
imp 1136 20132
imp 20133 89
imp 20134 89
all 20135
imp 20136 89
imp 455 20137
imp 20138 89
imp 1132 20139
imp 20140 89
imp 449 8118
= 457 1884
imp 20143 89
all 20144
imp 20145 89
imp 20146 89
imp 434 20147
imp 20148 89
imp 455 20149
imp 20150 89
imp 20142 20151
imp 20152 89
= 435 688
imp 20153 20154
imp 20141 20155
all 20156
all 20157
spec 1228 127 1760
spec 20158 17 20159
spec 20130 1 20160
spec 20102 5 20161
mp 20015 20162 1760
mp 20075 20163 1760
subst 20049 127 20044 20061 20164
+ 265 5
= 1 20048
= 20048 42
refl 1060
law 20169
subst 20168 70 265 15004 20170
subst 20167 1060 20166 20171 20170
+ 5 265
spec 16962 265 16963
= 516 25
refl 20043
law 20176
subst 20175 70 265 15004 20177
subst 20047 20173 20166 20174 20178
subst 20047 20166 1060 20172 20179
subst 20047 1060 20044 20165 20180
mp 20045 20046 20181
intro 20182
mp 1234 20042 20183
intro 20184
mp 20041 1760 20185
intro 20186
gen 20187
mp 20017 20033 20188
intro 20189
dne 20190
intro 20191
gen 20192
gen 20193
gen 20194
mp 1241 20002 20195
intro 20196
imp 1242 449
= 15660 529
imp 20199 89
imp 1198 20200
imp 20201 89
imp 20202 89
all 20203
imp 20204 89
imp 1248 20205
imp 20206 89
imp 20198 20207
imp 20208 89
imp 20100 1142
imp 20209 20210
imp 1248 20211
imp 20127 1203
imp 20115 20213
imp 15698 20214
all 20215
imp 20154 89
imp 434 20217
imp 20218 89
imp 20153 20219
imp 20141 20220
imp 455 20221
all 20222
all 20223
spec 1222 127 1760
spec 20224 17 20225
spec 20216 5 20226
spec 20212 1 20227
mp 455 20228 19710
mp 1149 20229 1760
mp 468 20230 1760
mp 436 1760 1760
intro 20232
intro 20233
mp 438 20231 20234
intro 20235
dne 20236
mp 436 1760 20237
intro 20238
+ 1137 5
= 20240 1
mp 451 1760 1760
intro 20242
intro 20243
mp 467 1760 20244
intro 20245
dne 20246
mp 449 20247 1760
= 20240 13
= 1137 265
subst 20250 17 0 1760 18617
subst 18606 1449 0 16952 20251
refl 435
law 20253
subst 20249 69 0 20252 20254
subst 20241 2 1 16944 20255
subst 20241 1 127 20248 20256
mp 436 1760 20257
intro 20258
mp 1301 20239 20259
intro 20260
dne 20261
intro 20262
intro 20263
gen 20264
gen 20265
gen 20266
gen 20267
mp 1229 20197 20268
intro 20269
mp 1146 1760 1760
intro 20271
intro 20272
mp 1148 1760 20273
intro 20274
dne 20275
mp 455 20276 1760
= 20240 142
imp 20278 89
imp 1252 20279
imp 20280 89
= 1253 529
imp 20282 89
all 20283
imp 20284 89
imp 20285 89
imp 1252 20286
imp 20287 89
imp 1188 20283
imp 20289 89
= 15669 688
imp 20291 89
imp 3027 20292
imp 20293 89
imp 1243 89
imp 15650 20295
+ 1189 5
= 20297 529
imp 20298 89
imp 18571 20299
imp 20300 89
= 980 688
imp 20302 89
all 20303
imp 20304 89
+ 9045 17
= 20306 688
imp 20307 89
imp 20305 20308
imp 20309 89
+ 530 1
= 20311 688
imp 20312 89
imp 3027 20313
imp 20314 89
= 142 5
imp 20316 1206
imp 20317 89
imp 20315 20318
imp 20310 20319
= 940 1884
imp 20321 89
all 20322
imp 20323 89
+ 15954 127
= 20325 1884
imp 20326 89
imp 20324 20327
imp 20328 89
+ 689 1
= 20330 1884
imp 20331 89
imp 15479 20332
imp 20333 89
= 529 5
imp 15650 89
imp 20335 20336
imp 20337 89
imp 20334 20338
imp 20329 20339
all 20340
= 980 2306
imp 20342 89
all 20343
imp 20344 89
+ 16504 17
= 20346 2306
imp 20347 89
imp 20345 20348
imp 20349 89
+ 2711 1
= 20351 2306
imp 20352 89
imp 15483 20353
imp 20354 89
= 688 5
imp 20356 1206
imp 20357 89
imp 20355 20358
imp 20350 20359
all 20360
all 20361
= 980 8438
imp 20363 89
all 20364
imp 20365 89
* 2306 127
+ 20367 17
= 20368 8438
imp 20369 89
imp 20366 20370
imp 20371 89
= 7 8438
imp 20373 89
all 20374
imp 20375 89
+ 13212 1
= 20377 8438
imp 20378 89
imp 20376 20379
imp 20380 89
imp 20381 1208
imp 20372 20382
all 20383
all 20384
all 20385
= 1190 8457
imp 20387 89
imp 1188 20388
imp 20389 89
= 1199 8457
imp 20391 89
imp 1198 20392
imp 20393 89
imp 20394 1208
imp 20390 20395
all 20396
all 20397
all 20398
all 20399
spec 1215 529 1760
spec 20400 142 20401
spec 20386 127 20402
spec 20362 5 20403
spec 20341 1 20404
spec 20320 17 20405
mp 20301 20406 1760
mp 20290 20407 1760
mp 1243 1760 1760
intro 20409
intro 20410
mp 20296 20408 20411
intro 20412
dne 20413
subst 20294 5 17 20414 1760
intro 20415
mp 1188 1760 1760
mp 20282 20417 1760
intro 20418
mp 20290 20416 20419
mp 1194 1760 20420
intro 20421
gen 20422
mp 20284 1760 20423
intro 20424
dne 20425
intro 20426
mp 20285 1760 1760
intro 20428
intro 20429
mp 20287 1760 20430
intro 20431
dne 20432
mp 20285 20427 20433
intro 20434
mp 1252 1760 1760
intro 20436
intro 20437
mp 20287 1760 20438
intro 20439
dne 20440
mp 1252 20435 20441
intro 20442
imp 1242 740
imp 1248 20288
imp 20445 89
imp 20444 20446
mp 20445 1760 1760
intro 20448
intro 20449
mp 20447 1760 20450
intro 20451
dne 20452
mp 1248 20453 1760
mp 20288 20443 20454
intro 20455
mp 1139 1760 1760
intro 20457
intro 20458
mp 1141 1760 20459
intro 20460
dne 20461
mp 1139 20456 20462
intro 20463
mp 1136 1760 1760
intro 20465
intro 20466
mp 1141 1760 20467
intro 20468
dne 20469
mp 1136 20464 20470
intro 20471
mp 1142 20472 1760
mp 20281 1760 20473
intro 20474
gen 20475
mp 1144 20277 20476
intro 20477
dne 20478
intro 20479
intro 20480
intro 20481
gen 20482
gen 20483
gen 20484
gen 20485
mp 1223 20270 20486
intro 20487
spec 410 142 1760
= 275 412
imp 20490 89
all 20491
imp 20492 89
= 275 939
imp 20494 89
all 20495
imp 20496 89
= 940 5
imp 20498 89
all 20499
imp 20500 89
imp 20501 283
imp 20497 20502
spec 15733 183 15734
spec 20503 142 20504
imp 112 315
spec 190 0 1760
spec 20506 17 20507
mp 19703 20508 19705
mp 20493 20505 20509
intro 20417
intro 20511
mp 1193 1760 20512
intro 20513
dne 20514
mp 1188 20510 20515
mp 15698 20489 20516
= 142 17
imp 1204 89
imp 20518 20519
imp 20520 89
= 940 6
imp 20522 89
all 20523
imp 20524 89
* 208 142
+ 20526 127
= 20527 688
imp 20528 89
imp 20525 20529
imp 20530 89
* 208 17
+ 20532 5
= 20533 688
imp 20534 89
imp 188 20535
imp 20536 89
= 128 529
imp 20538 89
all 20539
imp 20540 89
= 2854 127
imp 20542 89
all 20543
imp 20544 89
= 8 688
imp 20546 89
all 20547
imp 20548 89
imp 20549 18605
imp 3001 20550
spec 229 142 1760
spec 20551 17 20552
= 980 183
imp 20554 89
all 20555
imp 20556 89
* 6 127
+ 20558 17
= 20559 1884
+ 58 142
= 20561 1884
imp 20562 19668
imp 20560 20563
imp 20557 20564
= 940 412
imp 20566 89
all 20567
imp 20568 89
* 183 5
+ 20570 127
= 20571 2306
* 183 1
+ 20573 529
= 20574 2306
imp 20575 219
imp 20572 20576
imp 20569 20577
all 20578
= 2992 939
imp 20580 89
all 20581
imp 20582 89
* 412 5
+ 20584 142
= 20585 8438
+ 417 17
= 20587 8438
imp 20588 219
imp 20586 20589
imp 20583 20590
all 20591
all 20592
= 1171 8457
= 1174 8457
imp 20595 219
imp 20594 20596
imp 1169 20597
all 20598
all 20599
all 20600
v n11
= 1171 20602
= 1174 20602
imp 20604 219
imp 20603 20605
imp 1169 20606
all 20607
all 20608
all 20609
all 20610
spec 1183 688 1760
spec 20611 1 20612
spec 20601 5 20613
spec 20593 127 20614
spec 20579 17 20615
spec 20565 142 20616
mp 188 20617 1760
mp 20534 20618 1760
mp 20528 20619 1760
mp 20545 20553 20620
= 2992 183
imp 20622 89
all 20623
imp 20624 89
* 6 529
+ 20626 142
= 20627 1884
+ 58 17
= 20629 1884
imp 20630 20549
imp 20628 20631
imp 20625 20632
= 3009 412
imp 20634 89
all 20635
imp 20636 89
+ 20570 529
= 20638 2306
+ 20573 127
= 20640 2306
imp 20641 219
imp 20639 20642
imp 20637 20643
all 20644
= 14363 939
imp 20646 89
all 20647
imp 20648 89
+ 20584 688
= 20650 8438
imp 20651 20589
imp 20649 20652
all 20653
all 20654
spec 20601 127 20613
spec 20655 5 20656
spec 20645 142 20657
spec 20633 17 20658
mp 20525 20659 1760
mp 20528 20660 1760
mp 20534 20661 1760
mp 20541 20621 20662
mp 20518 1760 20663
+ 20526 5
= 20527 20665
= 2777 42
imp 20667 20518
= 2855 13
imp 20669 20335
all 20670
spec 46 127 1760
spec 20671 5 20672
spec 20668 20526 20673
= 20627 1
= 20559 20629
subst 2342 142 17 20663 13079
refl 20533
law 20678
subst 20676 17 142 20677 20679
= 1 20559
subst 20681 20533 688 1760 20679
subst 13662 20533 20665 20680 20682
subst 20675 688 20665 20683 1760
mp 20666 20674 20684
mp 1204 20664 20685
intro 20686
intro 20687
mp 20534 1760 1760
intro 20689
intro 20690
mp 20536 1760 20691
intro 20692
dne 20693
mp 20534 20688 20694
intro 20695
mp 188 1760 1760
intro 20697
intro 20698
mp 20536 1760 20699
intro 20700
dne 20701
mp 188 20696 20702
intro 20703
+ 263 17
= 20705 1884
imp 20706 89
imp 15380 20707
imp 20708 89
subst 20709 529 208 1760 1760
mp 20537 20704 20710
intro 20711
mp 20528 1760 1760
intro 20713
intro 20714
mp 20530 1760 20715
intro 20716
dne 20717
mp 20528 20712 20718
intro 20719
mp 20525 1760 1760
intro 20721
intro 20722
mp 20530 1760 20723
intro 20724
dne 20725
mp 20525 20720 20726
intro 20727
+ 2755 142
= 20729 1884
imp 20730 89
imp 3005 20731
imp 20732 89
subst 20733 529 208 1760 1760
mp 20531 20728 20734
mp 20521 1760 20735
intro 20736
gen 20737
mp 15902 20517 20738
intro 20739
dne 20740
intro 20741
intro 20742
gen 20743
gen 20744
gen 20745
gen 20746
gen 20747
gen 20748
mp 1216 20488 20749
intro 20750
* 1165 17
+ 20752 142
s 20753
+ 20754 1
= 20755 20753
imp 20756 89
all 20757
imp 20758 89
spec 196 1171 1760
* 1165 5
+ 20761 127
+ 20762 1
= 20763 20753
imp 20764 89
all 20765
imp 20766 89
= 20755 20762
imp 20768 89
all 20769
imp 20770 89
* 3008 127
+ 20772 529
s 20773
+ 20774 1
* 3008 17
+ 20776 142
= 20775 20777
imp 20778 89
all 20779
imp 20780 89
+ 20777 1
= 20782 5
imp 20783 89
all 20784
imp 20785 89
= 20775 5
imp 20787 89
all 20788
imp 20789 89
imp 20786 20790
imp 20781 20791
* 14362 142
+ 20793 688
s 20794
+ 20795 1
= 20796 17
imp 20797 89
all 20798
imp 20799 89
= 20796 5
imp 20801 89
all 20802
imp 20803 89
imp 123 20804
imp 20800 20805
all 20806
s 1171
spec 140 20808 1760
spec 20807 1174 20809
spec 20792 1171 20810
+ 20752 1165
+ 20812 1
= 20813 20762
imp 20814 89
all 20815
imp 20816 89
= 20755 20812
imp 20818 89
all 20819
imp 20820 89
+ 20772 3008
= 20775 20822
imp 20823 89
all 20824
imp 20825 89
+ 20822 1
= 20827 5
imp 20828 89
all 20829
imp 20830 89
imp 20831 20790
imp 20826 20832
+ 1170 939
spec 20807 20834 20809
spec 20833 1174 20835
+ 20752 939
+ 20837 1
= 20838 20812
imp 20839 89
all 20840
imp 20841 89
= 20755 20837
imp 20843 89
all 20844
imp 20845 89
+ 20772 1165
= 20775 20847
imp 20848 89
all 20849
imp 20850 89
+ 20847 1
= 20852 5
imp 20853 89
all 20854
imp 20855 89
imp 20856 20790
imp 20851 20857
+ 1170 412
spec 20807 20859 20809
spec 20858 20834 20860
= 20808 20859
= 20754 1
imp 20863 20790
spec 125 20808 1760
spec 20864 20859 20865
= 1 20837
addS 1170 127
law 20868
refl 20859
law 20870
subst 20867 20859 20808 20869 20871
mp 20862 20866 20872
mp 20846 20861 20873
+ 20752 1
= 20875 20752
imp 20876 89
all 20877
imp 20878 89
+ 20772 1
= 20880 20772
imp 20881 89
all 20882
imp 20883 89
+ 20772 5
= 20852 20885
imp 20886 89
all 20887
imp 20888 89
imp 3005 20889
imp 20884 20890
+ 20793 1
= 20892 20793
imp 20893 89
all 20894
imp 20895 89
+ 20793 17
+ 20897 1
+ 20793 5
= 20898 20899
imp 20900 89
all 20901
imp 20902 89
imp 123 20903
imp 20896 20904
all 20905
s 2306
* 20907 529
+ 20908 1
= 20909 127
imp 20910 89
all 20911
imp 20912 89
+ 20908 17
+ 20914 1
= 20915 150
imp 20916 89
all 20917
imp 20918 89
imp 123 20919
imp 20913 20920
all 20921
all 20922
spec 159 1170 1760
spec 20923 1170 20924
spec 20906 412 20925
spec 20891 939 20926
spec 107 1170 1760
mp 20879 20927 20928
mp 1169 20929 1760
mp 20842 20874 20930
mp 20821 20836 20931
+ 20761 1
= 20933 20762
imp 20934 89
all 20935
imp 20936 89
= 20813 20761
imp 20938 89
all 20939
imp 20940 89
= 20827 20776
imp 20942 89
all 20943
imp 20944 89
+ 20776 1
= 20946 5
imp 20947 89
all 20948
imp 20949 89
imp 20950 20831
imp 20945 20951
+ 20793 14362
+ 20953 1
= 20954 17
imp 20955 89
all 20956
imp 20957 89
= 20954 5
imp 20959 89
all 20960
imp 20961 89
imp 123 20962
imp 20958 20963
all 20964
spec 140 20834 1760
spec 20965 1173 20966
spec 20952 1174 20967
* 1165 183
+ 20969 1
= 20970 20761
imp 20971 89
all 20972
imp 20973 89
= 20813 20969
imp 20975 89
all 20976
imp 20977 89
* 3008 412
= 20827 20979
imp 20980 89
all 20981
imp 20982 89
+ 20979 1
= 20984 5
imp 20985 89
all 20986
imp 20987 89
imp 20988 20831
imp 20983 20989
* 939 6
spec 20965 20991 20966
spec 20990 1173 20992
= 20834 20991
= 20812 1
imp 20995 20831
spec 125 20834 1760
spec 20996 20991 20997
= 1 20969
mulS 939 5
law 21000
refl 20991
law 21002
subst 20999 20991 20834 21001 21003
mp 20994 20998 21004
mp 20978 20993 21005
= 2992 1165
imp 21007 89
all 21008
imp 21009 89
= 3009 3008
imp 21011 89
all 21012
imp 21013 89
* 3008 5
= 20984 21015
imp 21016 89
all 21017
imp 21018 89
imp 15380 21019
imp 21014 21020
= 14363 14362
imp 21022 89
all 21023
imp 21024 89
* 14362 17
+ 21026 1
* 14362 5
= 21027 21028
imp 21029 89
all 21030
imp 21031 89
imp 123 21032
imp 21025 21033
all 21034
+ 20907 1
= 21036 127
imp 21037 89
all 21038
imp 21039 89
* 20907 17
+ 21041 1
= 21042 163
imp 21043 89
all 21044
imp 21045 89
imp 123 21046
imp 21040 21047
all 21048
all 21049
spec 172 939 1760
spec 21050 939 21051
spec 21035 6 21052
spec 21021 1 21053
spec 107 939 1760
mp 21010 21054 21055
mp 201 21056 1760
mp 20974 21006 21057
mp 20941 20968 21058
= 1174 1174
spec 20935 17 1760
refl 1174
law 21062
mp 21060 21061 21063
intro 21064
mp 20937 21059 21065
mp 20817 20932 21066
mp 20771 20811 21067
= 1174 1171
= 20762 1
imp 21070 20786
spec 125 1174 1760
spec 21071 1171 21072
= 1 20753
refl 1171
law 21075
subst 21074 1171 529 1760 21076
subst 21070 529 1171 21077 1760
mp 21069 21073 21078
mp 20767 21068 21079
mp 20759 20760 21080
intro 21081
imp 219 89
spec 620 1 1760
spec 619 5 21084
mp 21083 21085 1760
mp 201 21082 21086
intro 21087
dne 21088
intro 21089
intro 21090
intro 21091
gen 21092
gen 21093
gen 21094
gen 21095
gen 21096
gen 21097
mp 1184 20751 21098
intro 21099
= 435 142
imp 21101 89
imp 434 21102
imp 21103 89
imp 21104 89
all 21105
imp 21106 89
imp 21107 89
all 21108
imp 21109 89
imp 283 21110
spec 447 5 1760
spec 21111 1 21112
mp 206 1760 15605
intro 21114
mp 2026 15564 21115
mp 283 21113 21116
imp 20017 89
imp 1242 206
imp 1203 89
all 21120
imp 21121 89
imp 1248 21122
imp 21123 89
imp 21119 21124
imp 21125 89
imp 21126 89
all 21127
imp 21128 89
spec 21127 5 1760
imp 1142 20209
imp 1203 20115
all 21132
imp 20219 20141
all 21134
all 21135
spec 1153 127 1760
spec 21136 17 21137
spec 21133 5 21138
spec 21131 1 21139
mp 439 21140 1760
mp 1149 21130 21141
intro 21142
mp 21129 1760 21143
intro 21144
gen 21145
mp 441 1760 21146
intro 21147
dne 21148
mp 21118 1760 21149
intro 21150
gen 21151
mp 444 21117 21152
intro 21153
dne 21154
mp 1162 1760 21155
intro 21156
= 0 0
imp 206 21158
+ 18963 1
= 21160 17
imp 21161 89
imp 618 21162
imp 21163 89
imp 21164 89
all 21165
imp 21166 89
imp 283 21167
imp 21168 89
imp 21159 21169
imp 21170 89
spec 1160 0 1760
intro 15604
mp 21159 1760 21173
spec 2027 1 2028
mp 283 21175 1760
mp 347 21176 2002
intro 21177
dne 21178
intro 21179
mp 21168 21174 21180
intro 21181
mp 21171 21172 21182
intro 21183
mp 1162 1760 21184
intro 21185
mp 207 21157 21186
intro 21187
dne 21188
gen 21189
gen 21190
mp 1164 21100 21191
intro 21192
= 275 183
imp 21194 89
all 21195
imp 21196 89
imp 201 283
imp 21197 21198
spec 15733 208 15734
spec 21199 17 21200
spec 20506 1 20507
mp 112 21202 15388
mp 315 21201 21203
mp 438 1760 19714
intro 21205
dne 21206
mp 434 21204 21207
mp 455 16466 21208
mp 1607 21209 16474
intro 21210
dne 21211
intro 21212
mp 1132 1760 21213
spec 1143 1 1760
mp 439 21215 1760
intro 21216
intro 21217
mp 1146 21214 21218
intro 21219
intro 21220
gen 21221
gen 21222
gen 21223
gen 21224
mp 1154 21193 21225
intro 21226
+ 127 69
+ 0 70
= 21228 21229
imp 21230 89
all 21231
imp 21232 89
imp 21233 89
all 21234
imp 21235 89
spec 526 1 1760
spec 525 5 21237
+ 142 69
= 21239 21229
imp 21240 89
all 21241
imp 21242 89
imp 21243 89
all 21244
imp 21245 89
+ 142 70
= 21228 21247
imp 21248 89
all 21249
imp 21250 89
imp 21251 89
all 21252
imp 21253 89
+ 142 163
= 21255 14653
imp 21256 89
all 21257
imp 21258 89
imp 21259 89
all 21260
imp 21261 89
+ 529 163
+ 17 456
= 21263 21264
imp 21265 89
all 21266
imp 21267 89
imp 21268 89
all 21269
imp 21270 89
= 21255 21264
imp 21272 89
all 21273
imp 21274 89
imp 21275 89
all 21276
imp 21277 89
imp 21271 21278
imp 21262 21279
+ 529 556
= 21281 568
imp 21282 89
all 21283
imp 21284 89
imp 21285 89
all 21286
imp 21287 89
= 21281 559
imp 21289 89
all 21290
imp 21291 89
imp 21292 89
all 21293
imp 21294 89
imp 566 21295
imp 21288 21296
all 21297
spec 662 1 1760
spec 661 5 21299
spec 21298 17 21300
spec 21280 0 21301
+ 127 70
= 21239 21303
imp 21304 89
all 21305
imp 21306 89
imp 21307 89
all 21308
imp 21309 89
imp 21271 14660
spec 578 1 1760
spec 577 17 21312
spec 21311 5 21313
= 690 701
imp 21315 89
all 21316
imp 21317 89
imp 21318 89
all 21319
imp 21320 89
imp 21321 21271
imp 16739 21322
+ 127 2711
= 21324 14721
imp 21325 89
all 21326
imp 21327 89
imp 21328 89
all 21329
imp 21330 89
imp 21331 566
imp 16387 21332
all 21333
spec 1107 1 1760
spec 1106 127 21335
spec 21334 17 21336
spec 21323 5 21337
mp 1114 1760 1760
intro 21339
intro 21340
mp 1116 1760 21341
intro 21342
dne 21343
mp 1113 21344 16771
intro 21345
dne 21346
mp 325 21338 21347
mp 550 21348 1760
mp 21310 21314 21349
mp 21254 21302 21350
spec 586 1 1760
spec 585 17 21352
mp 1116 1760 18456
intro 21354
dne 21355
mp 329 21353 21356
mp 21246 21351 21357
mp 21236 21238 21358
mp 806 1760 21359
mp 325 1760 21347
imp 732 329
imp 736 21362
all 21363
imp 21364 89
imp 16739 21365
imp 21366 89
imp 21367 89
imp 13818 21368
mp 21367 1760 1760
intro 21370
intro 21371
mp 21369 1760 21372
intro 21373
dne 21374
mp 21364 1760 1760
intro 21376
intro 21377
mp 21366 21375 21378
intro 21379
dne 21380
spec 21363 1 21381
+ 529 69
= 21383 21229
imp 21384 89
all 21385
imp 21386 89
imp 21387 89
all 21388
imp 21389 89
spec 525 127 21237
= 21383 21247
imp 21392 89
all 21393
imp 21394 89
imp 21395 89
all 21396
imp 21397 89
+ 688 163
= 21399 14653
imp 21400 89
all 21401
imp 21402 89
imp 21403 89
all 21404
imp 21405 89
= 21399 21264
imp 21407 89
all 21408
imp 21409 89
imp 21410 89
all 21411
imp 21412 89
imp 21271 21413
imp 21406 21414
+ 1884 556
= 21416 568
imp 21417 89
all 21418
imp 21419 89
imp 21420 89
all 21421
imp 21422 89
= 21416 559
imp 21424 89
all 21425
imp 21426 89
imp 21427 89
all 21428
imp 21429 89
imp 566 21430
imp 21423 21431
all 21432
spec 661 127 21299
spec 21433 17 21434
spec 21415 0 21435
+ 529 70
= 21239 21437
imp 21438 89
all 21439
imp 21440 89
imp 21441 89
all 21442
imp 21443 89
spec 21311 127 21313
= 70 688
imp 21446 89
all 21447
imp 21448 89
= 19924 14721
imp 21450 89
all 21451
imp 21452 89
imp 21453 89
all 21454
imp 21455 89
imp 21456 21271
imp 21449 21457
= 456 1884
imp 21459 89
all 21460
imp 21461 89
imp 14756 566
imp 21462 21463
all 21464
spec 1106 142 21335
spec 21465 17 21466
spec 21458 127 21467
mp 736 21468 1760
= 2712 14721
imp 21470 89
all 21471
imp 21472 89
imp 21473 89
all 21474
imp 21475 89
+ 17 2711
+ 688 2713
= 21477 21478
imp 21479 89
all 21480
imp 21481 89
imp 21482 89
all 21483
imp 21484 89
imp 21476 21485
+ 17 13212
= 21487 14740
imp 21488 89
all 21489
imp 21490 89
imp 21491 89
all 21492
imp 21493 89
imp 14756 21494
all 21495
spec 578 142 1760
spec 21496 127 21497
spec 21486 17 21498
mp 699 21499 1760
mp 19921 21469 21500
mp 21444 21445 21501
mp 21398 21436 21502
mp 329 21353 1760
mp 21246 21503 21504
mp 21390 21391 21505
mp 325 21382 21506
mp 736 21507 1760
intro 21508
intro 21509
gen 21510
mp 1119 21361 21511
intro 21512
mp 1122 21360 21513
intro 21514
intro 21515
intro 21516
gen 21517
gen 21518
gen 21519
gen 21520
mp 1131 21227 21521
intro 21522
+ 127 691
= 2733 21524
imp 21525 89
all 21526
imp 21527 89
imp 21528 89
all 21529
imp 21530 89
+ 142 2713
= 19924 21532
imp 21533 89
all 21534
imp 21535 89
imp 21536 89
all 21537
imp 21538 89
+ 688 13212
+ 529 13213
= 21540 21541
imp 21542 89
all 21543
imp 21544 89
imp 21545 89
all 21546
imp 21547 89
* 1884 1137
+ 529 21549
= 21550 21532
imp 21551 89
all 21552
imp 21553 89
spec 21546 69 1760
* 688 69
+ 142 21556
+ 127 15144
= 21557 21558
spec 21552 70 1760
= 21550 1
* 1853 5
+ 142 21562
* 2738 17
+ 529 21564
= 21565 1
+ 127 1854
* 2738 5
+ 142 21568
= 21569 1
+ 16262 127
* 1884 163
+ 142 21572
= 1 21573
= 21573 1
+ 127 16262
spec 2778 16262 2779
= 21573 143
= 21572 1
* 688 265
* 1884 3636
= 21581 1
* 5 2738
= 21583 59
spec 16146 17 16147
refl 16247
law 21586
subst 21584 1853 2838 21585 21587
* 2782 17
* 5 1884
* 21590 1
* 5 2713
= 21591 21592
spec 85 688 13445
spec 21593 17 21594
* 691 17
* 2711 127
= 21597 263
spec 16146 1 16147
refl 21596
law 21600
subst 21598 691 2782 21599 21601
= 1 21597
* 13212 1
* 2306 59
= 21604 21605
all 21606
spec 86 688 1760
spec 21607 1 21608
spec 14994 17 21609
subst 21603 21596 21580 21610 21601
subst 21582 21596 21589 21602 21611
subst 21582 21589 16247 21595 21612
subst 21582 16247 16262 21588 21613
= 21572 2713
refl 15144
law 21616
subst 21615 70 265 15004 21617
subst 21579 21580 16262 21614 21618
refl 21558
law 21620
subst 21578 15144 16262 21619 21621
subst 21575 21576 21571 21577 21622
subst 21574 21558 21571 21623 21621
= 21569 143
= 21568 1
* 15292 5
= 21627 1
* 17 2782
* 127 21590
= 21630 1
* 265 688
spec 15027 688 15028
* 70 688
* 163 1884
= 21635 13270
refl 21634
law 21637
subst 21636 70 265 15004 21638
= 1 21635
spec 13460 688 15041
subst 21640 21634 21629 21641 21638
subst 21631 21634 21632 21639 21642
subst 21631 21632 16262 21633 21643
* 127 2711
= 21645 456
refl 15133
law 21647
subst 21646 691 2782 21599 21648
* 127 2713
= 15295 21650
spec 15039 688 15040
spec 21651 1 21652
subst 21628 15133 21629 21649 21653
subst 21628 21629 16262 21644 21654
= 21568 64
refl 1854
law 21657
subst 21656 1853 2838 21585 21658
subst 21626 15132 16262 21655 21659
refl 21567
law 21661
subst 21625 1854 16262 21660 21662
subst 21570 21576 21571 21577 21663
subst 21570 21571 21558 21624 21664
+ 142 64
= 2733 21666
= 1 2738
refl 1853
law 21669
subst 21668 1853 529 1760 21670
subst 21667 529 1853 21671 2787
subst 2775 21567 21558 21665 21672
subst 2885 543 21558 21673 1760
+ 529 265
= 21565 21675
refl 21563
law 21677
subst 21676 1853 529 1760 21678
subst 21566 542 21558 21674 21679
* 5 2838
+ 21681 142
= 1 21565
+ 142 21681
spec 2856 21681 2857
= 21565 2854
= 21564 1
* 2838 5
* 15292 17
= 21689 1
* 17 2762
* 127 15242
= 21692 1
* 3635 688
spec 15087 688 15088
* 69 688
* 1137 1884
= 21697 13270
refl 21696
law 21699
subst 21698 69 3635 4051 21700
= 1 21697
spec 15098 688 15099
subst 21702 21696 21691 21703 21700
subst 21693 21696 21694 21701 21704
subst 21693 21694 21681 21695 21705
* 17 689
* 127 14820
= 21708 456
spec 16146 5 16147
refl 21707
law 21711
subst 21709 689 2762 21710 21712
spec 21651 5 21652
subst 21690 21707 21691 21713 21714
subst 21690 21691 21681 21706 21715
= 21564 265
refl 21562
law 21718
subst 21717 1853 2838 21585 21719
subst 21687 21688 21681 21716 21720
subst 21686 21562 21681 21721 21678
subst 21566 21684 21682 21685 21722
subst 21683 21563 21682 21723 21678
= 21550 2854
= 21549 1
* 688 3635
* 1884 1334
= 21728 1
* 5 1853
* 17 2738
= 21731 70
refl 21730
law 21733
subst 21732 1853 2838 21585 21734
* 2762 17
spec 16153 17 16154
* 689 17
* 14820 127
= 21739 263
refl 21738
law 21741
subst 21740 689 2762 21710 21742
= 1 21739
* 14820 1
* 1884 70
= 21745 21746
spec 21607 5 21608
spec 21747 17 21748
subst 21744 21738 21727 21749 21742
subst 21729 21738 21736 21743 21750
subst 21729 21736 21730 21737 21751
subst 21729 21730 21681 21735 21752
= 21549 2713
refl 21556
law 21755
subst 21754 69 3635 4051 21756
subst 21726 21727 21681 21753 21757
refl 21557
law 21759
subst 21725 21556 21681 21758 21760
subst 21561 21684 21682 21685 21761
subst 21561 21682 21563 21724 21762
subst 21561 21563 21558 21680 21763
mp 21559 21560 21764
intro 21765
mp 21554 21555 21766
intro 21767
mp 21548 1760 21768
intro 21769
gen 21770
mp 546 1760 21771
intro 21772
dne 21773
mp 21539 1760 21774
intro 21775
gen 21776
mp 549 1760 21777
intro 21778
dne 21779
mp 21531 1760 21780
intro 21781
gen 21782
mp 1101 1760 21783
intro 21784
dne 21785
intro 21786
intro 21787
gen 21788
gen 21789
gen 21790
gen 21791
mp 1108 21523 21792
intro 21793
mp 1082 1760 1760
intro 21795
intro 21796
mp 1084 1760 21797
intro 21798
dne 21799
mp 806 1760 1760
intro 21801
intro 21802
mp 1081 21800 21803
intro 21804
dne 21805
mp 806 1760 21806
mp 1084 1760 18456
intro 21808
dne 21809
mp 329 1760 21810
imp 325 329
imp 736 21812
all 21813
imp 21814 89
imp 13833 21815
imp 21816 89
imp 21817 89
imp 13818 21818
mp 21817 1760 1760
intro 21820
intro 21821
mp 21819 1760 21822
intro 21823
dne 21824
mp 21814 1760 1760
intro 21826
intro 21827
mp 21816 21825 21828
intro 21829
dne 21830
spec 21813 1 21831
mp 325 21832 1760
mp 329 21833 1760
intro 21834
intro 21835
gen 21836
mp 1088 21811 21837
intro 21838
mp 1091 21807 21839
intro 21840
intro 21841
gen 21842
gen 21843
gen 21844
mp 1098 21794 21845
intro 21846
imp 468 89
all 21848
imp 21849 89
imp 20100 89
all 21851
imp 21852 89
spec 21851 1 1760
imp 1142 20100
imp 1203 20127
all 21856
imp 20219 20153
all 21858
all 21859
spec 472 127 1760
spec 21860 17 21861
spec 21857 5 21862
spec 21855 1 21863
mp 439 21864 1760
mp 468 21854 21865
intro 21866
mp 21853 1760 21867
intro 21868
gen 21869
mp 441 1760 21870
intro 21871
dne 21872
mp 21850 1760 21873
intro 21874
gen 21875
mp 444 21117 21876
intro 21877
dne 21878
mp 1074 1760 21879
intro 21880
= 5 5
imp 206 21882
+ 59 17
= 21884 17
imp 21885 89
all 21886
imp 21887 89
imp 21888 89
imp 201 21889
imp 21890 89
imp 283 21891
imp 21892 89
imp 21883 21893
imp 21894 89
spec 1072 5 1760
intro 1980
mp 21883 1760 21897
mp 21892 21898 21180
intro 21899
mp 21895 21896 21900
intro 21901
mp 1074 1760 21902
intro 21903
mp 207 21881 21904
intro 21905
dne 21906
gen 21907
gen 21908
mp 1076 21847 21909
intro 21910
mp 102 1760 19421
spec 92 1 1760
mp 92 1760 21913
intro 1760
intro 21915
gen 21916
mp 1051 21914 21917
intro 21918
mp 1054 21912 21919
intro 21920
gen 21921
mp 1058 21911 21922
intro 21923
= 558 1137
imp 21925 89
all 21926
imp 21927 89
* 127 64
= 21929 69
spec 21926 64 1760
= 17309 1
* 456 5
= 17326 265
refl 21933
law 21935
subst 21934 456 17 1760 21936
= 1 17326
spec 15038 5 15799
subst 21938 21933 21929 21939 21936
subst 21932 21933 69 21937 21940
mp 21930 21931 21941
intro 21942
mp 21928 1760 21943
intro 21944
gen 21945
mp 496 1760 21946
intro 21947
dne 21948
intro 21949
gen 21950
gen 21951
gen 21952
mp 1048 21924 21953
intro 21954
imp 618 1039
all 21956
all 21957
imp 15348 1039
spec 21957 208 1760
spec 21959 1 21960
mp 15344 21961 15352
gen 21962
intro 21963
all 21959
imp 21957 21965
all 21966
imp 15362 1039
all 21968
ind 21957
mp 21969 21970 15394
spec 849 1 1760
imp 16365 802
imp 283 21973
spec 225 51 1760
spec 21974 1 21975
mp 283 21976 21116
refl 51
law 21978
subst 317 51 1 1760 21979
mp 317 1760 21980
intro 21981
mp 16365 21977 21982
mp 802 21972 21983
mp 814 21984 1760
imp 18542 89
imp 434 1039
spec 21987 1 1760
mp 618 21988 1760
spec 16366 1 16367
mp 802 21990 1760
mp 381 21991 14572
intro 21992
mp 771 21989 21993
imp 15401 89
spec 15400 1 1760
imp 505 484
imp 13833 21997
spec 853 5 16918
spec 21998 17 21999
mp 806 22000 1760
mp 13833 22001 1760
mp 329 16777 22002
intro 22003
mp 18540 21996 22004
intro 22005
intro 22006
mp 1034 1760 21803
intro 22008
dne 22009
mp 806 22007 22010
intro 22011
mp 1034 1760 16779
intro 22013
dne 22014
mp 813 22012 22015
intro 22016
mp 1035 22017 1760
mp 21995 1760 22018
intro 22019
gen 22020
mp 1037 21994 22021
intro 22022
dne 22023
intro 22024
mp 618 1760 1760
intro 22026
intro 22027
mp 840 1760 22028
intro 22029
dne 22030
mp 618 22025 22031
intro 22032
mp 802 1760 1760
intro 22034
intro 22035
mp 840 1760 22036
intro 22037
dne 22038
mp 802 22033 22039
intro 22040
mp 841 1760 1760
intro 22042
intro 22043
mp 843 1760 22044
intro 22045
dne 22046
mp 841 22041 22047
intro 22048
mp 843 1760 21803
intro 22050
dne 22051
mp 806 22049 22052
intro 22053
mp 844 22054 1760
mp 21986 1760 22055
intro 22056
gen 22057
mp 846 21985 22058
intro 22059
dne 22060
mp 1038 1760 22061
intro 22062
imp 92 89
imp 813 22064
imp 22065 89
spec 1036 1 1760
mp 92 16777 21913
intro 22068
mp 22066 22067 22069
intro 22070
mp 1038 1760 22071
intro 22072
mp 814 22063 22073
intro 22074
dne 22075
mp 1038 1760 22076
intro 22077
= 353 5
imp 22079 89
all 22080
imp 22081 89
imp 22082 89
imp 1033 22083
imp 22084 89
spec 1036 338 1760
mp 1033 1760 1760
spec 102 338 1760
subst 22082 0 1 2002 22088
mp 22082 22087 22089
intro 22090
mp 22085 22086 22091
intro 22092
mp 1038 1760 22093
intro 22094
mp 207 22078 22095
intro 22096
dne 22097
intro 22098
intro 22099
imp 1136 1039
spec 22101 1 1760
mp 434 22102 16898
intro 22103
gen 22104
mp 21957 22100 22105
intro 22106
gen 22107
intro 22108
gen 22109
mp 21967 21971 22110
mp 21958 21964 22111
mp 1040 21955 22112
intro 22113
= 8 51
imp 22115 89
all 22116
imp 22117 89
imp 1026 89
imp 22118 22119
imp 802 22120
all 22121
+ 366 1
* 338 338
= 22123 22124
imp 22125 89
all 22126
imp 22127 89
= 22123 875
imp 22129 89
all 22130
imp 22131 89
imp 219 22119
imp 802 22133
all 22134
imp 22135 1033
imp 22132 22136
imp 387 22137
spec 1021 338 1760
spec 22138 51 22139
mp 387 22140 2501
+ 366 51
= 22142 22124
spec 22126 51 1760
= 22142 1
= 1 22124
= 22124 1
* 2464 2464
= 22148 1
+ 2464 2464
spec 3533 2464 3539
* 51 2464
+ 22152 22152
= 22153 1
+ 2464 22152
= 22155 3531
= 22152 1
+ 861 861
= 22158 1
+ 51 861
= 22160 275
refl 22160
law 22162
subst 22161 861 51 7340 22163
+ 1 861
= 22158 22165
refl 22158
law 22167
subst 22166 861 51 7340 22168
subst 22159 22160 2464 22164 22169
spec 7347 51 7348
subst 22157 22158 2464 22170 22171
refl 22155
law 22173
subst 22156 22152 2464 22172 22174
+ 1 22152
= 22153 22176
refl 22153
law 22178
subst 22177 22152 2464 22172 22179
subst 22154 22155 22150 22175 22180
spec 3125 2464 3132
subst 22149 22153 22150 22181 22182
subst 22149 22150 3523 22151 22183
* 2464 338
= 22185 3106
refl 22185
law 22187
subst 22186 338 2464 2479 22188
= 22124 3100
refl 22124
law 22191
subst 22190 338 2464 2479 22192
subst 22147 22185 22148 22189 22193
subst 22147 22148 3523 22184 22194
subst 22146 22124 3523 22195 22192
= 22142 4106
refl 22142
law 22198
subst 22197 366 3522 3586 22199
subst 22145 3526 3523 3549 22200
subst 22145 3523 22124 22196 22201
mp 22143 22144 22202
intro 22203
mp 22128 22141 22204
= 383 51
imp 22206 89
all 22207
imp 22208 89
spec 196 51 1760
imp 123 802
imp 933 22211
all 22212
spec 140 338 1760
spec 22213 1 22214
spec 22212 51 22215
mp 802 22216 1760
mp 22118 22217 1760
mp 22209 22210 22218
intro 22219
intro 22220
intro 22221
gen 22222
mp 22122 22205 22223
mp 1033 22114 22224
intro 22225
all 14258
imp 22227 1007
imp 802 22228
all 22229
imp 22230 89
imp 933 22231
imp 22232 89
imp 1017 22233
imp 22233 1017
imp 22235 89
imp 22234 22236
spec 1005 5 1760
mp 22235 1760 1760
intro 22239
intro 22240
mp 22237 22238 22241
intro 22242
dne 22243
mp 933 1760 1760
imp 1960 15397
imp 802 22246
spec 22247 1 1760
mp 802 22248 1760
imp 15380 89
imp 22250 1960
spec 871 5 1760
spec 22251 1 22252
imp 14221 89
all 22254
spec 922 17 1760
* 412 412
+ 22257 1
= 22258 142
imp 22259 89
all 22260
imp 22261 89
= 940 22257
imp 22263 89
all 22264
imp 22265 89
= 2992 3293
imp 22267 89
all 22268
imp 22269 89
+ 3293 1
= 22271 5
imp 22272 89
all 22273
imp 22274 89
imp 22275 3005
imp 22270 22276
spec 3020 1594 3021
spec 22277 127 22278
mp 22266 22279 1760
= 22258 250
imp 22281 89
all 22282
imp 22283 89
= 22271 249
imp 22285 89
all 22286
imp 22287 89
= 971 5
imp 22289 89
all 22290
imp 22291 89
imp 22292 22275
imp 22288 22293
* 1165 1165
+ 22295 1
= 22296 17
imp 22297 89
all 22298
imp 22299 89
= 22296 5
imp 22301 89
all 22302
imp 22303 89
imp 123 22304
imp 22300 22305
all 22306
spec 140 1594 1760
spec 22307 252 22308
spec 22294 127 22309
= 940 17
imp 22311 89
all 22312
imp 22313 89
= 22271 69
imp 22315 89
all 22316
imp 22317 89
imp 20501 22318
imp 22314 22319
= 2992 127
imp 22321 89
all 22322
imp 22323 89
= 20875 163
imp 22325 89
all 22326
imp 22327 89
imp 123 22328
imp 22324 22329
all 22330
= 3009 127
imp 22332 89
all 22333
imp 22334 89
= 20946 163
imp 22336 89
all 22337
imp 22338 89
imp 123 22339
imp 22335 22340
all 22341
all 22342
spec 172 183 1760
spec 22343 1 22344
spec 22331 183 22345
spec 22320 1 22346
imp 136 20501
imp 944 22348
= 2992 17
imp 22350 89
all 22351
imp 22352 89
imp 123 3005
imp 22353 22354
all 22355
spec 140 183 1760
spec 22356 5 22357
spec 22349 1 22358
mp 15376 22359 1760
imp 14238 136
spec 22361 1 1760
mp 14221 22362 1760
mp 123 22360 22363
mp 15380 22347 22364
mp 15380 22365 22364
mp 22284 22310 22366
mp 14214 1760 1760
intro 22368
intro 22369
mp 14220 1760 22370
intro 22371
dne 22372
mp 14214 22367 22373
mp 22262 22280 22374
mp 2982 2983 22375
mp 89 1760 22376
intro 22377
gen 22378
mp 22255 22256 22379
intro 22380
dne 22381
intro 22382
mp 869 22253 22383
mp 219 22249 22384
mp 329 22385 1760
intro 22386
intro 22387
intro 22388
gen 22389
mp 22230 22245 22390
intro 22391
mp 22233 22244 22392
intro 22393
intro 22394
intro 22395
gen 22396
gen 22397
mp 1022 22226 22398
intro 22399
mp 812 1760 22036
intro 22401
dne 22402
mp 802 1760 22403
imp 987 89
all 22405
spec 922 5 1760
imp 16373 89
imp 15380 814
imp 15534 22409
imp 505 22410
spec 937 5 1760
spec 22411 17 22412
mp 13833 22413 1760
mp 933 22414 1760
imp 201 15380
imp 20557 22416
imp 123 20501
imp 22314 22418
all 22419
spec 140 6 1760
spec 22420 208 22421
spec 22417 17 22422
imp 136 16893
spec 190 5 1760
spec 22424 1 22425
spec 14222 1 1760
mp 987 22427 1760
mp 123 22426 22428
mp 188 22423 22429
imp 14221 1136
spec 969 17 1760
mp 15534 22432 16379
spec 22431 1 22433
mp 987 22434 1760
mp 434 22430 22435
mp 635 22415 22436
mp 22408 22437 1760
mp 89 1760 22438
intro 22439
gen 22440
mp 22406 22407 22441
intro 22442
dne 22443
intro 22444
intro 22445
intro 22446
gen 22447
mp 997 22404 22448
intro 22449
intro 22450
mp 1001 1760 22451
mp 802 21972 1760
mp 814 22453 1760
all 14239
imp 22455 15397
imp 802 22456
spec 22457 1 1760
spec 837 1 1760
spec 836 17 22459
= 64 17
spec 327 5 1760
= 3635 1
subst 8501 59 64 13453 13547
subst 22463 59 17 1760 22464
mp 22461 22462 22465
intro 22466
mp 329 22460 22467
mp 15534 16470 1760
mp 455 16466 22469
mp 1607 22470 16474
intro 22471
mp 1301 22468 22472
mp 206 22473 15605
intro 22474
mp 2026 15564 22475
mp 283 21976 22476
imp 15380 1206
spec 204 5 1760
spec 22478 17 22479
mp 635 22480 1760
subst 16852 51 1 14572 3217
subst 8501 59 5 22482 13547
subst 1205 59 17 1760 22483
mp 1243 22481 22484
intro 22485
mp 317 22486 21980
intro 22487
mp 16365 22477 22488
mp 802 22458 22489
= 6470 529
imp 22491 89
all 22492
imp 22493 89
imp 22494 22361
= 971 688
imp 22496 89
all 22497
imp 22498 89
= 881 688
imp 22500 89
all 22501
imp 22502 89
= 3009 875
imp 22504 89
all 22505
imp 22506 89
imp 22507 89
imp 22503 22508
imp 22509 89
imp 22510 123
imp 22499 22511
all 22512
spec 991 127 1760
spec 22513 5 22514
spec 22495 1 22515
all 1140
imp 22517 89
= 971 1137
imp 22519 89
all 22520
imp 22521 89
= 6470 1189
imp 22523 89
all 22524
imp 22525 89
= 15660 5
imp 22527 89
all 22528
imp 22529 89
= 6470 5
imp 22531 89
all 22532
imp 22533 89
imp 22530 22534
imp 22526 22535
= 3286 17
imp 22537 89
all 22538
imp 22539 89
= 3286 5
imp 22541 89
all 22542
imp 22543 89
imp 123 22544
imp 22540 22545
all 22546
spec 140 250 1760
spec 22547 69 22548
spec 22536 127 22549
= 128 142
imp 22551 89
all 22552
imp 22553 89
= 6470 556
imp 22555 89
all 22556
imp 22557 89
imp 136 22558
imp 22554 22559
= 143 529
imp 22561 89
all 22562
imp 22563 89
= 162 530
imp 22565 89
all 22566
imp 22567 89
imp 123 22568
imp 22564 22569
all 22570
= 20104 163
imp 22572 89
all 22573
imp 22574 89
imp 123 22575
imp 20545 22576
all 22577
all 22578
spec 172 5 1760
spec 22579 17 22580
spec 22571 5 22581
spec 22560 5 22582
imp 132 89
imp 15493 89
imp 22585 19668
spec 221 17 1760
spec 22586 5 22587
mp 22584 22588 1760
mp 1282 22583 22589
mp 18581 22590 18627
mp 22522 22550 22591
= 69 127
imp 18606 22530
spec 125 69 1760
spec 22594 127 22595
mp 22593 22596 1760
mp 22518 22592 22597
mp 14257 22516 22598
mp 14221 22599 1760
intro 22600
gen 22601
mp 22227 22490 22602
mp 329 22603 22467
mp 89 1760 22604
intro 22605
all 14222
spec 22457 5 1760
mp 933 22608 1760
= 3286 529
imp 22610 89
all 22611
imp 22612 89
imp 14238 15493
imp 22613 22614
spec 22513 17 22514
spec 22615 1 22616
= 6470 1137
imp 22618 89
all 22619
imp 22620 89
= 3286 1189
imp 22622 89
all 22623
imp 22624 89
imp 22530 22544
imp 22625 22626
= 3301 17
imp 22628 89
all 22629
imp 22630 89
= 3301 5
imp 22632 89
all 22633
imp 22634 89
imp 123 22635
imp 22631 22636
all 22637
spec 140 249 1760
spec 22638 69 22639
spec 22627 127 22640
= 143 142
imp 22642 89
all 22643
imp 22644 89
= 3286 556
imp 22646 89
all 22647
imp 22648 89
imp 15493 22649
imp 22645 22650
= 2854 529
imp 22652 89
all 22653
imp 22654 89
= 20104 530
imp 22656 89
all 22657
imp 22658 89
imp 123 22659
imp 22655 22660
all 22661
= 2997 127
imp 22663 89
all 22664
imp 22665 89
+ 1853 1
= 22667 163
imp 22668 89
all 22669
imp 22670 89
imp 123 22671
imp 22666 22672
all 22673
all 22674
spec 172 17 1760
spec 22675 17 22676
spec 22662 17 22677
spec 22651 5 22678
mp 15694 22679 15741
mp 132 22680 1760
mp 22621 22641 22681
mp 22518 22682 22597
mp 14210 22617 22683
mp 14221 22684 1760
intro 22685
gen 22686
mp 22607 22609 22687
mp 13833 22688 1760
mp 89 1760 22689
intro 22690
mp 215 22606 22691
intro 22692
dne 22693
mp 89 1760 22694
intro 22695
gen 22696
mp 805 1760 22697
intro 22698
dne 22699
intro 22700
mp 618 22701 22031
intro 22702
mp 802 22703 22039
intro 22704
mp 841 22705 22047
intro 22706
mp 806 22707 22052
intro 22708
mp 844 22709 1760
mp 89 1760 22710
intro 22711
gen 22712
mp 846 22454 22713
intro 22714
dne 22715
intro 22716
dne 22717
intro 22718
mp 997 1760 1760
intro 22720
intro 22721
mp 999 1760 22722
intro 22723
dne 22724
mp 997 22719 22725
intro 22726
mp 999 1760 22036
intro 22728
dne 22729
mp 802 22727 22730
intro 22731
mp 1000 22732 1760
intro 22733
mp 1002 22452 22734
intro 22735
gen 22736
mp 1006 22400 22737
intro 22738
spec 871 1 1760
spec 870 5 22740
= 980 127
imp 22742 89
all 22743
imp 22744 89
spec 196 17 1760
+ 875 1
= 22747 127
imp 22748 89
all 22749
imp 22750 89
= 940 1594
imp 22752 89
all 22753
imp 22754 89
+ 1594 1
= 22756 5
imp 22757 89
all 22758
imp 22759 89
imp 22760 20501
imp 22755 22761
* 208 208
spec 22356 22763 22357
spec 22762 17 22764
mp 984 1760 1760
intro 22766
intro 22767
mp 986 1760 22768
intro 22769
dne 22770
mp 984 22765 22771
= 22747 249
imp 22773 89
all 22774
imp 22775 89
= 22756 260
imp 22777 89
all 22778
imp 22779 89
imp 22534 22760
imp 22780 22781
= 22258 17
imp 22783 89
all 22784
imp 22785 89
= 22258 5
imp 22787 89
all 22788
imp 22789 89
imp 123 22790
imp 22786 22791
all 22792
spec 140 22763 1760
spec 22793 250 22794
spec 22782 17 22795
= 22756 163
imp 22797 89
all 22798
imp 22799 89
imp 201 22800
imp 635 22801
* 412 17
+ 22803 1
= 22804 556
imp 22805 89
all 22806
imp 22807 89
imp 123 22808
imp 3254 22809
all 22810
* 939 17
+ 22812 1
= 22813 163
imp 22814 89
all 22815
imp 22816 89
imp 123 22817
imp 944 22818
all 22819
all 22820
spec 172 208 1760
spec 22821 5 22822
spec 22811 208 22823
spec 22802 5 22824
mp 618 22825 1760
mp 618 22826 1760
mp 22776 22796 22827
mp 975 22828 1760
mp 22751 22772 22829
mp 22745 22746 22830
intro 22831
mp 839 22741 22832
intro 22833
intro 22834
gen 22835
gen 22836
gen 22837
mp 992 22739 22838
intro 22839
imp 987 434
imp 15534 22841
spec 966 5 1760
spec 22842 1 22843
mp 933 22844 1760
mp 900 22845 1760
intro 22846
gen 22847
intro 22848
gen 22849
mp 970 22840 22850
intro 22851
= 184 17
imp 22853 89
all 22854
imp 22855 89
spec 196 5 1760
= 971 17
imp 22858 89
all 22859
imp 22860 89
= 184 249
imp 22862 89
all 22863
imp 22864 89
= 980 260
imp 22866 89
all 22867
imp 22868 89
imp 22534 15380
imp 22869 22870
spec 22420 250 22421
spec 22871 5 22872
spec 962 5 1760
mp 933 22874 1760
mp 22865 22873 22875
= 971 250
imp 22877 89
all 22878
imp 22879 89
= 6470 249
imp 22881 89
all 22882
imp 22883 89
imp 22292 22534
imp 22884 22885
spec 22547 252 22548
spec 22886 5 22887
= 6470 69
imp 22889 89
all 22890
imp 22891 89
imp 136 22892
imp 132 22893
spec 22579 1 22580
spec 170 5 22895
spec 22894 1 22896
mp 123 22897 1760
mp 123 22898 1760
mp 22880 22888 22899
mp 893 1760 1760
intro 22901
intro 22902
mp 899 1760 22903
intro 22904
dne 22905
mp 893 22900 22906
mp 22861 22876 22907
mp 22856 22857 22908
intro 22909
mp 215 3272 22910
intro 22911
intro 22912
gen 22913
gen 22914
mp 967 22852 22915
intro 22916
s 1446
+ 22918 1
= 22919 250
imp 22920 89
all 22921
imp 22922 89
= 7 22918
imp 22924 89
all 22925
imp 22926 89
= 184 15510
imp 22928 89
all 22929
imp 22930 89
= 15511 5
imp 22932 89
all 22933
imp 22934 89
imp 22935 201
imp 22931 22936
s 55
spec 15383 22938 15384
spec 22937 252 22939
= 208 22938
= 6 1
imp 22942 201
spec 125 208 1760
spec 22943 22938 22944
= 1 22918
= 22918 1
spec 15 1 1760
spec 14 51 22948
+ 5 51
= 1 22950
= 22950 1
s 2493
s 16967
= 22954 208
add0 1
law 22956
refl 22953
law 22958
subst 22955 2493 1 22957 22959
addS 1 0
law 22961
subst 22952 22953 208 22960 22962
refl 4106
law 22964
subst 22951 4106 208 22963 22965
= 22918 208
refl 22938
law 22968
subst 22967 55 1 3115 22969
subst 22947 208 4106 22966 22970
subst 22947 4106 275 22949 22971
subst 22946 22938 275 22972 22969
subst 22942 4106 275 22949 22966
subst 22942 275 22938 22973 22974
mp 22941 22945 22975
mp 22927 22940 22976
= 15511 249
imp 22978 89
all 22979
imp 22980 89
imp 22292 22935
imp 22981 22982
= 18583 17
imp 22984 89
all 22985
imp 22986 89
= 18583 5
imp 22988 89
all 22989
imp 22990 89
imp 123 22991
imp 22987 22992
all 22993
spec 140 22938 1760
spec 22994 252 22995
spec 22983 252 22996
= 15511 69
imp 22998 89
all 22999
imp 23000 89
imp 123 23001
imp 279 23002
imp 933 23003
spec 15543 1 15544
spec 15542 1 23005
spec 23004 1 23006
mp 802 23007 1760
spec 15730 1 15735
mp 352 23009 15737
mp 802 23010 1760
mp 283 23008 23011
mp 107 23012 15610
mp 22923 22997 23013
= 252 252
= 250 1
imp 23016 22292
spec 125 252 1760
spec 23017 252 23018
mp 23015 23019 13408
mp 885 23014 23020
mp 22923 22977 23021
intro 23022
gen 23023
mp 963 22917 23024
intro 23025
= 946 22812
imp 23027 89
all 23028
imp 23029 89
s 1419
+ 23031 1
* 1165 127
= 23032 23033
imp 23034 89
all 23035
imp 23036 89
+ 23033 1
= 23038 5
imp 23039 89
all 23040
imp 23041 89
= 23032 5
imp 23043 89
all 23044
imp 23045 89
imp 23042 23046
imp 23037 23047
s 9046
+ 23049 1
= 23050 17
imp 23051 89
all 23052
imp 23053 89
= 23050 5
imp 23055 89
all 23056
imp 23057 89
imp 123 23058
imp 23054 23059
all 23060
s 163
spec 140 23062 1760
spec 23061 20584 23063
spec 23048 70 23064
+ 161 51
+ 23066 1
= 23067 22812
imp 23068 89
all 23069
imp 23070 89
= 946 23066
imp 23072 89
all 23073
imp 23074 89
+ 1419 51
= 23032 23076
imp 23077 89
all 23078
imp 23079 89
+ 23076 1
= 23081 5
imp 23082 89
all 23083
imp 23084 89
imp 23085 23046
imp 23080 23086
+ 163 51
spec 23061 23088 23063
spec 23087 20584 23089
= 23062 23088
= 945 1
imp 23092 23046
spec 125 23062 1760
spec 23093 23088 23094
+ 51 3636
= 1 23066
= 23066 1
+ 3636 51
spec 17467 51 17468
= 23066 4106
refl 23088
law 23102
subst 23101 163 3636 4043 23103
subst 23098 23099 23096 23100 23104
subst 23097 23088 23096 23105 23103
s 3636
+ 1329 51
= 1 23108
= 23108 1
+ 3636 0
s 23111
+ 1329 0
s 23113
= 23114 208
add0 3636
law 23116
refl 23112
law 23118
subst 23115 23111 3636 23117 23119
addS 3636 0
law 23121
subst 23110 23112 23107 23120 23122
refl 23099
law 23124
subst 23109 23099 23107 23123 23125
= 945 208
refl 23062
law 23128
subst 23127 163 3636 4043 23129
subst 23092 23107 23099 23126 23130
subst 23092 23099 23096 23100 23131
subst 23092 23096 23088 23106 23132
mp 23091 23095 23133
mp 23075 23090 23134
+ 161 17
+ 23136 1
= 23137 22812
imp 23138 89
all 23139
imp 23140 89
= 23067 23136
imp 23142 89
all 23143
imp 23144 89
+ 1419 127
= 23081 23146
imp 23147 89
all 23148
imp 23149 89
+ 23146 1
= 23151 5
imp 23152 89
all 23153
imp 23154 89
imp 23155 23085
imp 23150 23156
+ 9046 51
+ 23158 1
= 23159 17
imp 23160 89
all 23161
imp 23162 89
= 23159 5
imp 23164 89
all 23165
imp 23166 89
imp 123 23167
imp 23163 23168
all 23169
+ 163 5
spec 140 23088 1760
spec 23170 23171 23172
spec 23157 20584 23173
= 162 161
imp 23175 89
all 23176
imp 23177 89
+ 1419 1
= 23179 1419
imp 23180 89
all 23181
imp 23182 89
+ 1419 5
= 23081 23184
imp 23185 89
all 23186
imp 23187 89
imp 283 23188
imp 23183 23189
+ 9046 1
= 23191 9046
imp 23192 89
all 23193
imp 23194 89
+ 9046 17
+ 23196 1
+ 9046 5
= 23197 23198
imp 23199 89
all 23200
imp 23201 89
imp 123 23202
imp 23195 23203
all 23204
+ 14738 1
= 23206 127
imp 23207 89
all 23208
imp 23209 89
+ 14738 17
+ 23211 1
= 23212 150
imp 23213 89
all 23214
imp 23215 89
imp 123 23216
imp 23210 23217
all 23218
all 23219
spec 159 163 1760
spec 23220 163 23221
spec 23205 51 23222
spec 23190 5 23223
spec 107 163 1760
mp 23178 23224 23225
mp 279 23226 1760
mp 23145 23174 23227
= 23171 20584
= 23136 1
imp 23230 23155
spec 125 23171 1760
spec 23231 20584 23232
+ 5 3636
= 1 22812
= 22812 1
* 4087 5
* 13594 17
= 23238 1
+ 1446 163
+ 3187 161
= 23241 1
+ 5 163
+ 17 161
= 23244 25
refl 23243
law 23246
subst 23245 163 3636 4043 23247
= 23241 4047
refl 23240
law 23250
subst 23249 1446 5 3192 23251
subst 23242 23243 23234 23248 23252
* 13594 1
+ 55 558
= 23254 23255
spec 3130 127 3131
spec 23256 5 23257
subst 23239 23240 23234 23253 23258
= 22812 265
= 939 1
= 1 4096
= 4096 1
s 20053
+ 142 0
s 23265
= 23266 208
refl 23264
law 23268
subst 23267 20053 127 20055 23269
addS 127 0
law 23271
subst 23263 23264 412 23270 23272
refl 4094
law 23274
subst 23262 4094 412 23273 23275
subst 23261 4094 4087 4099 23276
refl 20584
law 23278
subst 23260 412 4087 23277 23279
subst 23236 23237 23234 23259 23280
subst 23235 20584 23234 23281 23279
+ 3636 5
spec 17467 5 17468
= 23136 42
refl 23171
law 23286
subst 23285 163 3636 4043 23287
subst 23230 23283 23234 23284 23288
subst 23230 23234 20584 23282 23289
mp 23229 23233 23290
mp 23141 23228 23291
mp 23071 23135 23292
mp 23030 23065 23293
= 23038 556
imp 23295 89
all 23296
imp 23297 89
imp 136 23298
imp 14342 23299
= 20946 530
imp 23301 89
all 23302
imp 23303 89
imp 123 23304
imp 14352 23305
all 23306
= 21027 163
imp 23308 89
all 23309
imp 23310 89
imp 123 23311
imp 14367 23312
all 23313
all 23314
spec 172 412 1760
spec 23315 17 23316
spec 23307 5 23317
spec 23300 1 23318
mp 944 23319 1760
mp 123 23320 1760
mp 22817 23294 23321
intro 23322
intro 23323
intro 23324
gen 23325
gen 23326
gen 23327
gen 23328
mp 957 23026 23329
intro 23330
imp 1206 814
imp 15396 23332
imp 505 23333
spec 928 5 1760
spec 23334 1 23335
mp 484 23336 1760
spec 16366 5 16367
mp 933 23338 1760
mp 1620 23339 18950
intro 23340
mp 924 23337 23341
spec 22478 1 22479
mp 201 23343 1760
mp 202 23342 23344
intro 23345
intro 23346
intro 23347
gen 23348
gen 23349
mp 938 23331 23350
intro 23351
mp 810 1760 1760
intro 23353
intro 23354
mp 812 1760 23355
intro 23356
dne 23357
spec 809 5 23358
mp 484 23359 1760
mp 924 23360 1760
mp 119 1760 23361
intro 23362
intro 23363
intro 23364
intro 23365
gen 23366
gen 23367
mp 929 23352 23368
intro 23369
= 881 183
imp 23371 89
all 23372
imp 23373 89
s 183
+ 23375 1
= 23376 875
imp 23377 89
all 23378
imp 23379 89
imp 23380 89
imp 23374 23381
imp 23382 89
imp 23383 89
all 23384
imp 23385 89
imp 922 23386
all 23387
= 881 0
imp 23389 89
all 23390
imp 23391 89
= 275 875
imp 23393 89
all 23394
imp 23395 89
imp 23396 89
imp 23392 23397
imp 23398 89
imp 23399 89
all 23400
imp 23401 89
ind 922
spec 23400 0 1760
mp 868 23404 1760
intro 23405
mp 23402 23403 23406
= 881 939
imp 23408 89
all 23409
imp 23410 89
s 939
+ 23412 1
= 23413 875
imp 23414 89
all 23415
imp 23416 89
imp 23417 89
imp 23411 23418
imp 23419 89
imp 23420 89
all 23421
imp 23422 89
imp 987 23423
spec 918 5 1760
spec 23424 1 23425
mp 900 23426 1760
mp 916 1760 23427
intro 23428
gen 23429
mp 921 1760 23430
intro 23431
dne 23432
intro 23433
gen 23434
mp 23388 23407 23435
mp 923 23370 23436
intro 23437
= 22747 183
imp 23439 89
all 23440
imp 23441 89
s 6
* 23443 23443
= 23376 23444
imp 23445 89
all 23446
imp 23447 89
imp 23448 89
imp 23442 23449
imp 23450 89
spec 914 208 1760
* 23375 23375
= 7 23453
imp 23454 89
all 23455
imp 23456 89
imp 23457 89
imp 22760 23458
imp 23459 89
= 8 1594
imp 23461 89
all 23462
imp 23463 89
= 875 1
imp 23464 23465
imp 22760 23466
spec 229 22763 1760
spec 23467 6 23468
= 906 5
imp 23470 89
all 23471
imp 23472 89
imp 23473 89
= 8 412
imp 23475 89
all 23476
imp 23477 89
imp 23474 23478
spec 871 6 1760
spec 23479 22763 23480
mp 23381 23481 1760
mp 23442 23469 23482
mp 897 1760 1760
intro 23484
intro 23485
mp 899 1760 23486
intro 23487
dne 23488
mp 897 23483 23489
spec 888 208 1760
subst 23460 22763 6 23490 23491
mp 23451 23452 23492
intro 23493
mp 916 1760 23494
intro 23495
spec 914 1 1760
= 25 183
imp 23498 89
all 23499
imp 23500 89
imp 136 22292
imp 975 23502
= 6470 17
imp 23504 89
all 23505
imp 23506 89
imp 123 22534
imp 23507 23508
all 23509
spec 140 252 1760
spec 23510 5 23511
spec 23503 6 23512
mp 893 23513 22906
spec 117 5 1760
mp 23501 23514 23515
mp 23374 1760 23516
mp 23380 23517 1760
intro 23518
mp 23383 23497 23519
intro 23520
mp 916 1760 23521
intro 23522
mp 23381 23496 23523
intro 23524
dne 23525
intro 23526
gen 23527
gen 23528
mp 919 23438 23529
intro 23530
spec 107 252 1760
mp 885 1760 23532
spec 879 1 1760
mp 879 23533 23534
intro 23535
gen 23536
mp 889 23531 23537
intro 23538
s 252
+ 23540 3103
= 23541 22763
spec 877 3103 1760
+ 873 3182
= 23544 1
+ 1 252
+ 1 23546
+ 51 23547
= 1 875
* 275 275
* 3126 3126
= 23551 1
+ 275 23546
spec 3537 1 3538
spec 3536 23546 23554
* 1 275
+ 7345 23556
* 51 3126
* 5 3126
+ 23558 23559
= 23560 1
+ 275 23556
+ 3126 23559
= 23563 3534
= 23559 1
+ 52 252
+ 3145 250
+ 1 250
= 23567 23568
refl 23566
law 23570
subst 23569 52 1 3151 23571
spec 3163 1 3165
subst 23565 23566 23546 23572 23573
refl 23562
law 23575
subst 23564 23556 23546 23574 23576
+ 1 23559
= 23560 23578
= 23558 1
+ 861 1446
= 23581 1
+ 51 55
+ 51 1446
= 23584 275
refl 23583
law 23586
subst 23585 55 1 3115 23587
= 23581 3119
refl 7346
law 23590
subst 23589 861 51 7340 23591
subst 23582 23583 275 23588 23592
spec 7347 1 7348
subst 23580 7346 275 23593 23594
refl 23557
law 23596
subst 23579 7345 275 23595 23597
subst 23561 23562 23553 23577 23598
spec 3130 1 3131
spec 3129 275 23600
subst 23552 23557 23553 23599 23601
subst 23552 23553 23548 23555 23602
* 275 208
* 3126 6
= 23605 3127
refl 23604
law 23607
subst 23606 208 275 22974 23608
* 1 6
= 875 23610
refl 22763
law 23612
subst 23611 208 275 22974 23613
subst 23465 23604 23550 23609 23614
subst 23465 23550 23548 23603 23615
subst 23549 22763 23548 23616 23613
+ 51 252
+ 23618 3103
+ 51 250
+ 23620 3182
= 23621 1
+ 252 3103
+ 51 23623
+ 250 3182
+ 51 23625
= 23626 275
= 23625 1
+ 252 1
+ 1 23629
+ 250 5
+ 5 23631
= 23632 8
= 881 23568
spec 15 252 1760
spec 23634 1 23635
refl 23630
law 23637
subst 23633 23629 23546 23636 23638
+ 250 8
+ 5 881
= 23640 23641
+ 249 8
+ 5 971
= 23643 23644
all 23645
spec 34 252 1760
spec 23646 1 23647
spec 23642 1 23648
subst 23628 23630 23547 23639 23649
refl 23624
law 23651
subst 23627 23623 23547 23650 23652
+ 23620 1
+ 51 881
= 23654 23655
spec 3537 252 3538
spec 23656 3103 23657
subst 23622 23624 23548 23653 23658
+ 1 3182
= 23544 23660
= 873 1
+ 252 51
spec 23634 51 23635
+ 250 51
= 1 23665
= 23665 1
+ 252 0
s 23668
+ 250 0
s 23670
= 23671 208
add0 252
law 23673
refl 23669
law 23675
subst 23672 23668 252 23674 23676
addS 252 0
law 23678
subst 23667 23669 23540 23677 23679
refl 23663
law 23681
subst 23666 23663 23540 23680 23682
subst 23662 23663 23618 23664 23683
refl 23541
law 23685
subst 23661 23540 23618 23684 23686
subst 23545 23619 23548 23659 23687
subst 23545 23548 22763 23617 23688
mp 23542 23543 23689
intro 23690
gen 23691
mp 880 23539 23692
intro 23693
mp 201 1760 21086
intro 23695
dne 23696
intro 23697
gen 23698
gen 23699
mp 872 23694 23700
intro 23701
+ 246 0
= 23703 0
spec 858 0 1760
= 23703 1
+ 0 0
add0 0
law 23708
= 23703 2493
refl 23703
law 23711
subst 23710 246 0 14681 23712
subst 23706 23707 0 23709 23713
mp 23704 23705 23714
intro 23715
mp 860 1760 23716
= 2030 861
spec 863 0 1760
= 2030 1
subst 23720 51 861 16810 2034
mp 23718 23719 23721
intro 23722
mp 865 23717 23723
intro 23724
mp 868 23702 23725
intro 23726
= 533 127
imp 23728 89
all 23729
imp 23730 89
= 15037 17
spec 23729 59 1760
= 14940 1
* 1422 5
= 23735 1
= 23735 64
refl 1835
law 23738
subst 23737 556 127 1760 23739
subst 23736 456 17 1760 23740
= 1 23735
spec 17333 1 17334
subst 23742 1835 15037 23743 23739
subst 23734 1835 17 23741 23744
mp 23732 23733 23745
intro 23746
mp 23731 1760 23747
intro 23748
gen 23749
mp 496 1760 23750
intro 23751
dne 23752
mp 16748 1760 23753
intro 23754
gen 23755
mp 496 1760 23756
intro 23757
dne 23758
intro 23759
intro 23760
gen 23761
gen 23762
gen 23763
mp 855 23727 23764
intro 23765
spec 826 1 1760
mp 802 23767 1760
mp 814 23768 1760
imp 434 89
imp 802 23770
imp 23771 89
imp 23772 89
imp 329 23773
imp 23774 89
imp 23775 89
all 23776
imp 23777 89
spec 23776 1 1760
spec 836 5 22459
mp 806 23780 1760
spec 2027 5 2028
spec 15730 5 15735
mp 352 23783 15737
mp 933 23784 1760
mp 279 23782 23785
mp 18596 23786 1981
intro 23787
mp 834 23781 23788
mp 206 23789 15605
intro 23790
mp 2026 15564 23791
mp 283 21976 23792
mp 16365 23793 21982
mp 802 1760 23794
spec 225 1 1760
spec 224 5 23796
mp 834 1974 23788
mp 219 23797 23798
mp 815 23799 1760
mp 618 23795 23800
intro 23801
mp 841 21801 23802
intro 23803
mp 844 23779 23804
intro 23805
intro 23806
mp 815 1760 1760
intro 23808
intro 23809
mp 817 1760 23810
intro 23811
dne 23812
mp 815 23807 23813
intro 23814
mp 771 1760 1760
intro 23816
intro 23817
mp 817 1760 23818
intro 23819
dne 23820
mp 771 23815 23821
intro 23822
mp 818 1760 1760
intro 23824
intro 23825
mp 820 1760 23826
intro 23827
dne 23828
mp 818 23823 23829
intro 23830
mp 820 1760 21803
intro 23832
dne 23833
mp 806 23831 23834
intro 23835
mp 821 23836 1760
mp 23778 1760 23837
intro 23838
gen 23839
mp 823 23769 23840
intro 23841
dne 23842
intro 23843
intro 23844
gen 23845
mp 850 23766 23846
intro 23847
mp 206 1760 2007
intro 23849
intro 23850
intro 23851
gen 23852
gen 23853
mp 838 23848 23854
intro 23855
= 1 1449
refl 48
law 23858
subst 23857 48 5 1760 23859
subst 1205 48 0 16973 23860
mp 306 1760 23861
intro 23862
gen 23863
mp 830 1760 23864
intro 23865
dne 23866
intro 23867
gen 23868
mp 833 23856 23869
intro 23870
imp 1011 89
imp 23872 89
imp 771 23873
imp 23874 89
imp 23875 89
imp 329 23876
imp 23877 89
imp 23878 89
all 23879
imp 23880 89
spec 23879 1 1760
mp 815 23816 1760
intro 23883
mp 818 21801 23884
intro 23885
mp 821 23882 23886
intro 23887
mp 23881 1760 23888
intro 23889
dne 23890
intro 23891
intro 23892
gen 23893
mp 810 22034 23894
intro 23895
mp 813 1760 23896
intro 23897
dne 23898
intro 23899
intro 23900
gen 23901
mp 827 23871 23902
intro 23903
+ 17 51
+ 23905 1
= 23906 22950
imp 23907 89
all 23908
imp 23909 89
= 2810 18
imp 23911 89
all 23912
imp 23913 89
= 143 17
imp 23915 89
all 23916
imp 23917 89
imp 23914 23918
all 23919
spec 181 5 1760
spec 23920 1 23921
spec 179 51 23922
= 184 22950
imp 23924 89
all 23925
imp 23926 89
= 23906 183
imp 23928 89
all 23929
imp 23930 89
+ 4094 1
= 23932 412
imp 23933 89
all 23934
imp 23935 89
= 23932 5
imp 23937 89
all 23938
imp 23939 89
imp 15380 23940
imp 23936 23941
+ 4096 1
= 23943 17
imp 23944 89
all 23945
imp 23946 89
= 23943 5
imp 23948 89
all 23949
imp 23950 89
imp 123 23951
imp 23947 23952
all 23953
spec 140 22950 1760
spec 23954 6 23955
spec 23942 4106 23956
= 22950 6
= 23905 1
imp 23959 23940
spec 125 22950 1760
spec 23960 6 23961
= 1 183
= 183 1
spec 16962 51 16963
= 1 23905
+ 17 0
s 23967
= 23968 208
refl 22954
law 23970
subst 23969 16967 5 16969 23971
addS 5 0
law 23973
subst 23959 22954 6 23972 23974
refl 22950
law 23976
subst 23966 22950 6 23975 23977
subst 23964 22950 3126 23965 23978
refl 6
law 23980
subst 23963 6 3126 23979 23981
subst 23959 3126 6 23982 23965
mp 23958 23962 23983
mp 23931 23957 23984
= 7 22950
imp 23986 89
all 23987
imp 23988 89
spec 22417 4106 22422
mp 188 23990 1760
= 208 4106
spec 22943 4106 22944
subst 22951 4106 275 22949 22965
subst 22942 275 4106 23994 22974
mp 23992 23993 23995
mp 23989 23991 23996
mp 23927 23985 23997
mp 23910 23923 23998
intro 23999
gen 24000
gen 24001
mp 798 23904 24002
intro 24003
= 15848 249
imp 24005 89
all 24006
imp 24007 89
= 18675 250
spec 24006 252 1760
= 252 249
subst 18767 70 5 1760 18769
subst 24011 5 70 24012 13422
= 1 16507
subst 24014 18677 18680 18764 18761
subst 18682 18680 18677 24015 18747
subst 18682 18677 250 24013 24016
mp 24009 24010 24017
intro 24018
mp 24008 1760 24019
intro 24020
gen 24021
mp 483 1760 24022
intro 24023
dne 24024
intro 24025
gen 24026
gen 24027
mp 795 24004 24028
intro 24029
+ 726 368
= 24031 664
imp 24032 89
all 24033
imp 24034 89
imp 24035 89
all 24036
imp 24037 89
spec 672 17 1760
+ 17 368
= 24040 664
imp 24041 89
all 24042
imp 24043 89
imp 24044 89
all 24045
imp 24046 89
+ 3359 368
+ 17 370
= 24048 24049
imp 24050 89
all 24051
imp 24052 89
imp 24053 89
all 24054
imp 24055 89
+ 2168 368
= 24057 400
imp 24058 89
all 24059
imp 24060 89
imp 24061 89
all 24062
imp 24063 89
+ 2234 368
= 24065 400
imp 24066 89
all 24067
imp 24068 89
imp 24069 89
all 24070
imp 24071 89
+ 2281 368
= 24073 400
imp 24074 89
all 24075
imp 24076 89
imp 24077 89
all 24078
imp 24079 89
= 24065 24049
imp 24081 89
all 24082
imp 24083 89
imp 24084 89
all 24085
imp 24086 89
+ 51 17
+ 24088 370
= 24048 24089
imp 24090 89
all 24091
imp 24092 89
imp 24093 89
all 24094
imp 24095 89
imp 24087 24096
imp 24080 24097
+ 2307 368
= 24099 400
imp 24100 89
all 24101
imp 24102 89
imp 24103 89
all 24104
imp 24105 89
+ 127 368
= 24107 24049
imp 24108 89
all 24109
imp 24110 89
imp 24111 89
all 24112
imp 24113 89
+ 14499 368
= 24115 24089
imp 24116 89
all 24117
imp 24118 89
imp 24119 89
all 24120
imp 24121 89
imp 24114 24122
imp 24106 24123
all 24124
+ 9565 368
+ 142 370
= 24126 24127
imp 24128 89
all 24129
imp 24130 89
imp 24131 89
all 24132
imp 24133 89
+ 9565 127
+ 24135 368
+ 148 370
= 24136 24137
imp 24138 89
all 24139
imp 24140 89
imp 24141 89
all 24142
imp 24143 89
imp 24114 24144
imp 24134 24145
all 24146
all 24147
+ 529 368
= 24149 24127
imp 24150 89
all 24151
imp 24152 89
imp 24153 89
all 24154
imp 24155 89
+ 709 368
= 24157 24137
imp 24158 89
all 24159
imp 24160 89
imp 24161 89
all 24162
imp 24163 89
imp 24114 24164
imp 24156 24165
all 24166
all 24167
all 24168
spec 724 367 1760
spec 24169 726 24170
spec 24148 51 24171
spec 24125 260 24172
spec 24098 51 24173
spec 408 142 1760
mp 2341 24175 1760
mp 24072 24174 24176
spec 408 127 1760
mp 2391 24178 1760
mp 24064 24177 24179
subst 24056 2464 338 2482 24180
subst 24047 727 249 1760 24181
mp 24038 24039 24182
intro 24183
mp 2391 24184 2408
intro 24185
mp 2341 24186 2358
intro 24187
dne 24188
intro 24189
mp 317 24190 2507
mp 778 1760 24191
intro 24192
mp 207 24193 2516
intro 24194
dne 24195
intro 24196
mp 775 24197 2521
mp 778 1760 24198
intro 24199
= 51 338
spec 16366 338 16367
mp 387 24202 2501
= 353 142
imp 24204 89
all 24205
imp 24206 89
= 353 529
imp 24208 89
all 24209
imp 24210 89
spec 738 338 1760
= 353 688
imp 24213 89
all 24214
imp 24215 89
imp 352 2562
imp 24217 89
spec 24214 1 1760
+ 1535 0
= 1 24220
= 24220 1
+ 3103 0
add0 3103
law 24224
= 24220 2493
refl 354
law 24227
subst 24226 353 3103 3139 24228
subst 24222 24223 3103 24225 24229
subst 24221 354 3103 24230 24228
subst 3105 3103 354 24231 3139
subst 3105 354 529 1760 24232
mp 24208 24219 24233
intro 24234
intro 24235
mp 2561 14090 1760
intro 24237
mp 24218 24236 24238
mp 24216 1760 24239
intro 24240
gen 24241
mp 2563 1760 24242
intro 24243
dne 24244
intro 24245
mp 2564 1760 1760
intro 24247
intro 24248
mp 2566 1760 24249
intro 24250
dne 24251
mp 2564 24246 24252
intro 24253
mp 2566 1760 14110
intro 24255
dne 24256
mp 352 24254 24257
intro 24258
mp 2568 1760 1760
intro 24260
intro 24261
mp 2570 1760 24262
intro 24263
dne 24264
mp 352 24265 2484
mp 2567 24259 24266
mp 24211 24212 24267
imp 352 1551
imp 24269 89
spec 24209 1 1760
subst 3105 354 142 1760 24232
mp 24204 24271 24272
intro 24273
intro 24274
mp 1550 14090 1760
intro 24276
mp 24270 24275 24277
mp 24211 1760 24278
intro 24279
gen 24280
mp 1552 1760 24281
intro 24282
dne 24283
intro 24284
mp 1553 1760 1760
intro 24286
intro 24287
mp 1555 1760 24288
intro 24289
dne 24290
mp 1553 24285 24291
intro 24292
mp 1555 1760 14110
intro 24294
dne 24295
mp 352 24293 24296
intro 24297
mp 1557 1760 1760
intro 24299
intro 24300
mp 1559 1760 24301
intro 24302
dne 24303
mp 352 24304 2484
mp 1556 24298 24305
mp 24207 24268 24306
subst 1027 338 51 24307 2481
mp 24201 24203 24308
intro 24309
mp 1560 24310 2585
intro 24311
mp 2571 24312 2573
intro 24313
dne 24314
mp 778 1760 24315
intro 24316
mp 207 2533 24317
intro 24318
dne 24319
mp 778 1760 24320
intro 24321
mp 834 24200 24322
intro 24323
dne 24324
intro 24325
mp 343 24326 2651
intro 24327
mp 2020 24328 2698
intro 24329
intro 24330
intro 24331
intro 24332
gen 24333
gen 24334
gen 24335
gen 24336
gen 24337
mp 787 24030 24338
intro 24339
= 2753 711
imp 24341 89
all 24342
imp 24343 89
imp 24344 89
all 24345
imp 24346 89
+ 2752 691
= 710 24348
imp 24349 89
all 24350
imp 24351 89
imp 24352 89
all 24353
imp 24354 89
+ 9581 2711
+ 3457 2713
= 24356 24357
imp 24358 89
all 24359
imp 24360 89
imp 24361 89
all 24362
imp 24363 89
+ 3457 2711
= 24365 14721
imp 24366 89
all 24367
imp 24368 89
imp 24369 89
all 24370
imp 24371 89
= 24356 14721
imp 24373 89
all 24374
imp 24375 89
imp 24376 89
all 24377
imp 24378 89
imp 24372 24379
imp 24364 24380
+ 1884 529
+ 24382 13212
= 24383 14740
imp 24384 89
all 24385
imp 24386 89
imp 24387 89
all 24388
imp 24389 89
= 24383 14749
imp 24391 89
all 24392
imp 24393 89
imp 24394 89
all 24395
imp 24396 89
imp 14756 24397
imp 24390 24398
all 24399
spec 14797 150 14798
spec 24400 18 24401
spec 24381 25 24402
+ 2199 2711
+ 2180 2713
= 24404 24405
imp 24406 89
all 24407
imp 24408 89
imp 24409 89
all 24410
imp 24411 89
imp 2721 24412
+ 13571 13212
+ 588 13213
= 24414 24415
imp 24416 89
all 24417
imp 24418 89
imp 24419 89
all 24420
imp 24421 89
imp 14819 24422
all 24423
+ 148 14767
+ 588 14769
= 24425 24426
imp 24427 89
all 24428
imp 24429 89
imp 24430 89
all 24431
imp 24432 89
imp 14777 24433
all 24434
all 24435
spec 686 142 1760
spec 24436 127 24437
spec 24424 17 24438
spec 24413 5 24439
mp 699 24440 1760
mp 24355 24403 24441
+ 528 2711
+ 532 2713
= 24443 24444
imp 24445 89
all 24446
imp 24447 89
imp 24448 89
all 24449
imp 24450 89
imp 14858 24451
+ 17 529
+ 24453 13212
+ 532 13213
= 24454 24455
imp 24456 89
all 24457
imp 24458 89
imp 24459 89
all 24460
imp 24461 89
imp 14876 24462
all 24463
+ 528 14767
+ 532 14769
= 24465 24466
imp 24467 89
all 24468
imp 24469 89
imp 24470 89
all 24471
imp 24472 89
imp 14777 24473
all 24474
all 24475
spec 583 142 1760
spec 24476 5 24477
spec 24464 1 24478
spec 24452 17 24479
mp 708 24480 1760
mp 24347 24442 24481
intro 24482
intro 24483
gen 24484
gen 24485
gen 24486
gen 24487
gen 24488
mp 725 24340 24489
intro 24490
= 2750 24348
imp 24492 89
all 24493
imp 24494 89
spec 24362 5 1760
spec 24493 1 1760
+ 542 17
+ 2722 127
= 24499 1
+ 543 17
+ 2733 127
= 24502 1
= 1 2753
subst 24504 675 2756 2830 2827
+ 2760 17
+ 15015 127
= 24507 1
+ 2755 588
+ 2762 2752
= 24510 2763
refl 24509
law 24512
subst 24511 588 532 2825 24513
+ 15015 1
+ 2762 143
= 24515 24516
+ 15243 1
+ 15242 8
= 24518 24519
all 24520
spec 23 2755 1760
spec 24521 127 24522
spec 24517 17 24523
subst 24508 24509 2756 24514 24524
= 24502 13664
refl 24501
law 24527
subst 24526 543 2760 2789 24528
subst 24503 24506 2756 24525 24529
subst 24503 2756 675 24505 24530
= 24499 13664
refl 24498
law 24533
subst 24532 542 543 1760 24534
subst 24500 24501 675 24531 24535
= 1 24499
+ 2841 17
+ 15075 127
= 24539 1
+ 2833 148
+ 2838 709
= 24542 2843
refl 24541
law 24544
subst 24543 148 528 2877 24545
+ 15075 1
+ 2838 2854
= 24547 24548
+ 15293 1
+ 15292 8
= 24550 24551
all 24552
spec 23 2833 1760
spec 24553 142 24554
spec 24549 17 24555
subst 24540 24541 2834 24546 24556
subst 24532 542 2841 2890 24534
subst 24500 24538 2834 24557 24558
subst 24537 24498 2834 24559 24534
subst 2751 2834 24498 24560 2882
subst 2751 24498 675 24536 24561
mp 676 24497 24562
intro 24563
mp 24495 24496 24564
intro 24565
mp 24364 1760 24566
intro 24567
gen 24568
mp 546 1760 24569
intro 24570
dne 24571
mp 24355 1760 24572
intro 24573
gen 24574
mp 549 1760 24575
intro 24576
dne 24577
intro 24578
gen 24579
gen 24580
gen 24581
gen 24582
mp 687 24491 24583
intro 24584
+ 1535 1
= 24586 17
imp 24587 89
imp 342 24588
imp 24589 89
imp 24590 89
all 24591
imp 24592 89
imp 24593 89
all 24594
spec 447 1 1760
spec 446 338 24596
mp 352 24597 2484
= 22123 367
imp 24599 89
all 24600
imp 24601 89
= 383 367
imp 24603 89
all 24604
imp 24605 89
+ 51 368
= 24607 664
imp 24608 89
all 24609
imp 24610 89
imp 24611 89
all 24612
imp 24613 89
= 24607 24049
imp 24615 89
all 24616
imp 24617 89
imp 24618 89
all 24619
imp 24620 89
= 7 367
imp 24622 89
all 24623
imp 24624 89
imp 24625 381
imp 24606 24626
imp 24621 24627
= 184 367
imp 24629 89
all 24630
imp 24631 89
imp 24625 119
imp 24632 24633
imp 24114 24634
all 24635
spec 640 367 1760
spec 24636 51 24637
spec 24628 338 24638
+ 726 370
= 24607 24640
imp 24641 89
all 24642
imp 24643 89
imp 24644 89
all 24645
imp 24646 89
+ 2168 370
= 24607 24648
imp 24649 89
all 24650
imp 24651 89
imp 24652 89
all 24653
imp 24654 89
= 24057 24049
imp 24656 89
all 24657
imp 24658 89
imp 24659 89
all 24660
imp 24661 89
imp 24662 24621
imp 24655 24663
+ 127 370
= 24607 24665
imp 24666 89
all 24667
imp 24668 89
imp 24669 89
all 24670
imp 24671 89
imp 24114 24621
imp 24672 24673
all 24674
+ 142 368
= 24676 24665
imp 24677 89
all 24678
imp 24679 89
imp 24680 89
all 24681
imp 24682 89
= 24676 24049
imp 24684 89
all 24685
imp 24686 89
imp 24687 89
all 24688
imp 24689 89
imp 24114 24690
imp 24683 24691
all 24692
all 24693
spec 662 367 1760
spec 24694 51 24695
spec 24675 249 24696
spec 24664 338 24697
= 24031 400
imp 24699 89
all 24700
imp 24701 89
imp 24702 89
all 24703
imp 24704 89
= 24040 24648
imp 24706 89
all 24707
imp 24708 89
imp 24709 89
all 24710
imp 24711 89
imp 24662 24712
= 24040 24665
imp 24714 89
all 24715
imp 24716 89
imp 24717 89
all 24718
imp 24719 89
imp 24114 24720
all 24721
spec 578 367 1760
spec 24722 249 24723
spec 24713 51 24724
spec 408 17 1760
mp 1573 24726 1760
mp 24705 24725 24727
mp 24647 24698 24728
mp 24038 24729 1760
mp 24614 24639 24730
+ 338 338
= 24732 367
spec 24604 338 1760
= 24732 1
+ 2464 338
= 24736 3531
refl 24736
law 24738
subst 24737 338 2464 2479 24739
+ 1 338
= 24732 24741
refl 24732
law 24743
subst 24742 338 2464 2479 24744
subst 24735 24736 22150 24740 24745
subst 24735 22150 3523 22151 24746
subst 24735 3523 367 3592 24747
mp 24733 24734 24748
intro 24749
mp 24606 24731 24750
= 22142 367
spec 24600 51 1760
subst 22145 3523 367 3592 22201
mp 24752 24753 24754
intro 24755
mp 24602 24751 24756
mp 24201 24203 24757
intro 24758
+ 3028 1
= 24760 127
imp 24761 89
imp 342 24762
imp 24763 89
imp 24764 770
= 24586 142
imp 24766 89
imp 342 24767
imp 24768 89
imp 24769 2404
all 24770
imp 449 2342
= 457 688
imp 24773 89
all 24774
imp 24775 89
imp 24776 89
imp 434 24777
imp 24778 89
imp 455 24779
imp 24780 89
imp 24772 24781
imp 24782 89
imp 20021 24783
all 24784
all 24785
spec 472 17 1760
spec 24786 338 24787
spec 24771 5 24788
spec 24765 1 24789
mp 24590 24790 1760
subst 770 1 51 1760 24791
mp 1573 24759 24792
intro 24793
mp 342 14673 1760
mp 207 24795 1760
mp 317 24794 24796
mp 89 1760 24797
intro 24798
= 0 338
spec 2027 338 2028
mp 352 24801 2484
+ 0 368
= 24803 664
imp 24804 89
all 24805
imp 24806 89
imp 24807 89
all 24808
imp 24809 89
= 24803 24049
imp 24811 89
all 24812
imp 24813 89
imp 24814 89
all 24815
imp 24816 89
imp 24625 347
imp 3516 24818
imp 24817 24819
spec 24636 0 24637
spec 24820 338 24821
= 24803 24640
imp 24823 89
all 24824
imp 24825 89
imp 24826 89
all 24827
imp 24828 89
= 24803 24648
imp 24830 89
all 24831
imp 24832 89
imp 24833 89
all 24834
imp 24835 89
imp 24662 24817
imp 24836 24837
= 24803 24665
imp 24839 89
all 24840
imp 24841 89
imp 24842 89
all 24843
imp 24844 89
imp 24114 24817
imp 24845 24846
all 24847
spec 24694 0 24695
spec 24848 249 24849
spec 24838 338 24850
= 24031 371
imp 24852 89
all 24853
imp 24854 89
imp 24855 89
all 24856
imp 24857 89
spec 24713 0 24724
spec 379 17 1760
mp 1619 24860 1760
mp 24858 24859 24861
mp 24829 24851 24862
mp 24038 24863 1760
mp 24810 24822 24864
mp 3516 24865 3599
mp 24602 24866 24756
mp 24800 24802 24867
intro 24868
subst 770 1 0 1760 24791
mp 1619 24869 24870
mp 89 1760 24871
intro 24872
mp 207 24799 24873
intro 24874
dne 24875
intro 24876
mp 24587 1760 1760
intro 24878
intro 24879
mp 24589 1760 24880
intro 24881
dne 24882
mp 24587 24877 24883
intro 24884
mp 24589 1760 2638
intro 24886
dne 24887
mp 342 24885 24888
intro 24889
mp 24590 24890 1760
mp 89 1760 24891
intro 24892
gen 24893
mp 24592 1760 24894
intro 24895
dne 24896
mp 89 1760 24897
intro 24898
gen 24899
mp 24595 24598 24900
intro 24901
dne 24902
intro 24903
gen 24904
mp 673 24585 24905
intro 24906
= 690 21524
imp 24908 89
all 24909
imp 24910 89
imp 24911 89
all 24912
imp 24913 89
= 2712 21532
imp 24915 89
all 24916
imp 24917 89
imp 24918 89
all 24919
imp 24920 89
= 14812 21541
imp 24922 89
all 24923
imp 24924 89
imp 24925 89
all 24926
imp 24927 89
+ 2306 14767
+ 688 14769
= 24929 24930
imp 24931 89
all 24932
imp 24933 89
imp 24934 89
all 24935
imp 24936 89
* 2306 148
+ 1884 24938
= 24939 21541
imp 24940 89
all 24941
imp 24942 89
spec 24935 150 1760
* 1884 150
+ 688 24945
* 1884 25
+ 142 24947
= 24946 24948
spec 24941 25 1760
= 24939 1
+ 2739 2711
* 2306 142
+ 1884 24953
* 2306 17
+ 24954 24955
= 24956 1
+ 529 14820
+ 24958 2711
+ 688 20367
+ 24960 24955
= 24961 1
+ 19924 14820
+ 688 24955
+ 24964 20367
= 24965 1
+ 21532 14820
+ 14869 20367
= 24968 1
+ 15242 142
+ 13270 24970
* 2306 150
+ 529 24972
= 1 24973
= 24973 1
+ 13270 15242
+ 142 24976
* 5 2306
+ 24978 15839
+ 529 24979
= 24980 1
+ 142 15242
+ 13270 24982
+ 529 15839
+ 24978 24984
+ 24978 1
= 24985 24986
spec 2856 15242 2857
refl 24983
law 24989
subst 24987 24982 24970 24988 24990
+ 529 24986
+ 24978 2854
= 24992 24993
spec 9099 13270 9100
spec 24994 15242 24995
subst 24981 24983 24971 24991 24996
= 24973 2854
= 24972 1
* 1884 42
* 2306 622
= 25001 1
+ 2713 14820
+ 13212 20367
= 25004 1
+ 13270 14820
+ 24978 20367
= 25007 24986
spec 16097 17 16098
refl 25006
law 25010
subst 25008 14820 15242 25009 25011
+ 1 20367
= 25004 25013
spec 16097 1 16098
refl 25003
law 25016
subst 25014 2713 13270 25015 25017
subst 25005 25006 24976 25012 25018
* 8438 8
+ 14767 14769
= 25020 25021
all 25022
spec 74 1884 1760
spec 25023 1 25024
spec 13215 17 25025
subst 25002 25003 24976 25019 25026
= 24972 13213
= 128 13664
spec 15 17 1760
spec 25029 1 25030
refl 24947
law 25032
subst 25028 25 42 25031 25033
subst 24999 25000 24976 25027 25034
refl 24948
law 25036
subst 24998 24947 24976 25035 25037
subst 24975 24977 24971 24997 25038
subst 24974 24948 24971 25039 25037
+ 13270 142
+ 25041 15242
+ 24978 529
+ 25043 15839
= 25044 1
+ 25043 1
= 25046 24993
* 17 8438
+ 25048 5
+ 25049 1
+ 25048 8
= 25050 25051
all 25052
spec 23 13270 1760
spec 25053 142 25054
spec 25047 15242 25055
subst 25045 24983 24971 24991 25056
+ 25041 14820
+ 25043 20367
= 25059 25046
refl 25058
law 25061
subst 25060 14820 15242 25009 25062
= 24968 25013
= 14869 1
+ 142 13270
spec 2856 13270 2857
= 14869 2854
refl 21532
law 25069
subst 25068 2713 13270 25015 25070
subst 25065 25066 25041 25067 25071
refl 24967
law 25073
subst 25064 21532 25041 25072 25074
subst 24969 25058 25042 25063 25075
subst 24969 25042 24971 25057 25076
subst 24969 24971 24948 25040 25077
= 24965 25013
refl 24963
law 25080
subst 25079 19924 21532 1760 25081
subst 24966 24967 24948 25078 25082
+ 15242 529
+ 21590 25084
= 1 24965
+ 21590 529
+ 25087 15242
* 17 2306
+ 25089 688
+ 25090 15839
= 25091 1
+ 529 15242
+ 21590 25093
+ 688 15839
+ 25089 25095
+ 25089 1
= 25096 25097
spec 9109 15242 9110
refl 25094
law 25100
subst 25098 25093 25084 25099 25101
+ 25090 1
+ 25089 2997
= 25103 25104
* 127 8438
+ 25106 5
+ 25107 1
+ 25106 8
= 25108 25109
all 25110
spec 23 21590 1760
spec 25111 529 25112
spec 25105 15242 25113
subst 25092 25094 25085 25102 25114
+ 25087 14820
+ 25090 20367
= 25117 25103
refl 25116
law 25119
subst 25118 14820 15242 25009 25120
= 24964 1
+ 529 21590
spec 9109 21590 9110
= 24964 2997
spec 16097 5 16098
refl 19924
law 25127
subst 25125 2711 21590 25126 25128
subst 25122 25123 25087 25124 25129
subst 25079 19924 25087 25130 25081
subst 24966 25116 25088 25121 25131
subst 24966 25088 25085 25115 25132
subst 25086 24963 25085 25133 25081
+ 25084 21590
+ 15839 688
+ 25136 25089
= 25137 1
+ 15242 25087
+ 15839 25097
+ 15839 1
+ 25089 25141
= 25140 25142
* 142 8438
+ 25144 8
+ 25144 1
+ 5 25146
= 25145 25147
all 25148
spec 34 15242 1760
spec 25149 21590 25150
spec 25143 529 25151
+ 15242 25123
+ 688 25089
+ 15839 25154
= 25155 25141
refl 25153
law 25157
subst 25156 25123 25087 25124 25158
+ 25136 1
+ 15839 2997
= 25160 25161
+ 25144 5
+ 25163 1
= 25164 25145
all 25165
spec 23 15242 1760
spec 25166 529 25167
spec 25162 21590 25168
subst 25138 25153 25139 25159 25169
subst 25138 25139 25085 25152 25170
+ 25084 2711
+ 25136 24955
= 25173 25160
refl 25172
law 25175
subst 25174 2711 21590 25126 25176
+ 1 24955
= 24961 25178
= 24960 1
= 24960 2997
refl 24958
law 25182
subst 25181 14820 15242 25009 25183
subst 25180 25093 25084 25099 25184
refl 24959
law 25186
subst 25179 24958 25084 25185 25187
subst 24962 25172 25135 25177 25188
subst 24962 25135 25085 25171 25189
subst 24962 25085 24963 25134 25190
subst 24962 24963 24948 25083 25191
= 24956 25178
refl 24952
law 25194
subst 25193 2739 24958 1760 25195
subst 24957 24959 24948 25192 25196
+ 15292 688
+ 21590 25198
= 1 24956
+ 25198 21590
* 142 2306
+ 25202 1884
+ 25203 25089
= 25204 1
+ 21590 688
+ 15292 25206
+ 25202 25097
+ 25202 1
+ 25089 25209
= 25208 25210
* 529 8438
+ 25212 8
+ 25212 1
+ 5 25214
= 25213 25215
all 25216
spec 34 15292 1760
spec 25217 21590 25218
spec 25211 688 25219
+ 688 21590
+ 15292 25221
+ 1884 25089
+ 25202 25223
= 25224 25209
+ 1 1884
= 9813 25226
spec 15 688 1760
spec 25227 21590 25228
refl 25222
law 25230
subst 25225 25221 25206 25229 25231
+ 25203 1
+ 25202 9813
= 25233 25234
+ 25212 5
+ 25236 1
= 25237 25213
all 25238
spec 23 15292 1760
spec 25239 688 25240
spec 25235 21590 25241
subst 25205 25222 25207 25232 25242
subst 25205 25207 25199 25220 25243
+ 25198 2711
+ 25203 24955
= 25246 25233
refl 25245
law 25248
subst 25247 2711 21590 25126 25249
= 24954 1
+ 688 15292
spec 25227 15292 25228
= 24954 9813
spec 16097 127 16098
refl 2739
law 25256
subst 25254 2738 15292 25255 25257
subst 25251 25252 25198 25253 25258
subst 25193 2739 25198 25259 25195
subst 24957 25245 25201 25250 25260
subst 24957 25201 25199 25244 25261
subst 25200 24952 25199 25262 25195
+ 21590 15292
+ 688 25264
+ 25089 25202
+ 1884 25266
= 25267 1
+ 21590 25252
+ 1884 25202
+ 25089 25270
= 25271 25097
refl 25269
law 25273
subst 25272 25252 25198 25253 25274
+ 1884 25097
+ 25089 9813
= 25276 25277
+ 2306 8
+ 5 13650
= 25279 25280
all 25281
spec 34 688 1760
spec 25282 21590 25283
spec 25278 15292 25284
subst 25268 25269 25199 25275 25285
= 24939 9813
= 24938 1
* 1884 622
* 2306 528
= 25290 1
+ 2711 2738
+ 24955 24953
= 25293 1
+ 21590 2738
+ 25089 24953
= 25296 25097
refl 25295
law 25298
subst 25297 2738 15292 25255 25299
+ 1 24953
= 25293 25301
refl 25292
law 25303
subst 25302 2711 21590 25126 25304
subst 25294 25295 25264 25300 25305
* 2306 25
+ 24955 13213
= 25307 25308
spec 25023 5 25024
spec 25309 127 25310
subst 25291 25292 25264 25306 25311
= 24938 13213
refl 24945
law 25314
subst 25313 150 622 7141 25315
subst 25288 25289 25264 25312 25316
refl 24946
law 25318
subst 25287 24945 25264 25317 25319
subst 24951 25265 25199 25286 25320
subst 24951 25199 24952 25263 25321
subst 24951 24952 24948 25197 25322
mp 24949 24950 25323
intro 25324
mp 24943 24944 25325
intro 25326
mp 24937 1760 25327
intro 25328
gen 25329
mp 21535 1760 25330
intro 25331
dne 25332
mp 24928 1760 25333
intro 25334
gen 25335
mp 21538 1760 25336
intro 25337
dne 25338
mp 24921 1760 25339
intro 25340
gen 25341
mp 546 1760 25342
intro 25343
dne 25344
mp 24914 1760 25345
intro 25346
gen 25347
mp 549 1760 25348
intro 25349
dne 25350
intro 25351
intro 25352
gen 25353
gen 25354
gen 25355
gen 25356
mp 663 24907 25357
intro 25358
+ 5 142
= 980 25360
imp 25361 89
all 25362
imp 25363 89
imp 25364 136
imp 657 25365
+ 5 529
= 184 25367
imp 25368 89
all 25369
imp 25370 89
imp 25371 123
imp 708 25372
all 25373
spec 630 17 1760
spec 25374 5 25375
spec 25366 1 25376
mp 566 25377 1760
= 128 622
imp 25379 89
all 25380
imp 25381 89
imp 15493 15380
imp 3254 25383
spec 22420 17 22421
spec 25384 42 25385
mp 635 25386 1760
spec 25380 1 1760
mp 16962 25388 25031
intro 25389
mp 25382 25387 25390
mp 626 25378 25391
mp 123 1964 25392
= 7 532
imp 25394 89
all 25395
imp 25396 89
= 184 25360
imp 25398 89
all 25399
imp 25400 89
imp 25401 123
imp 650 25402
spec 25374 1 25375
spec 25403 5 25404
+ 17 530
= 25406 19906
imp 25407 89
all 25408
imp 25409 89
imp 25410 89
all 25411
imp 25412 89
imp 657 25413
= 19980 21524
imp 25415 89
all 25416
imp 25417 89
imp 25418 89
all 25419
imp 25420 89
imp 708 25421
all 25422
spec 578 17 1760
spec 25423 5 25424
spec 25414 1 25425
mp 566 25426 1760
mp 575 25405 25427
= 128 532
imp 25429 89
all 25430
imp 25431 89
+ 5 17
spec 15495 25433 15496
mp 434 25434 1760
= 18 25433
spec 25430 5 1760
spec 25029 5 25030
mp 25436 25437 25438
intro 25439
mp 25432 25435 25440
mp 25397 25428 25441
mp 219 25393 25442
intro 25443
intro 25444
intro 25445
gen 25446
gen 25447
gen 25448
mp 641 25359 25449
intro 25450
+ 622 1
= 25452 17
imp 25453 89
all 25454
imp 25455 89
= 980 528
imp 25457 89
all 25458
imp 25459 89
= 8039 5
imp 25461 89
all 25462
imp 25463 89
imp 25464 15380
imp 25460 25465
spec 22420 42 22421
spec 25466 5 25467
mp 626 25468 1760
imp 201 25464
imp 650 25470
+ 24453 1
= 25472 5
imp 25473 89
all 25474
imp 25475 89
imp 201 25476
imp 708 25477
all 25478
spec 613 17 1760
spec 25479 1 25480
spec 25471 5 25481
mp 575 25482 25427
mp 618 25483 3273
mp 25456 25469 25484
mp 22856 22857 25485
intro 25486
dne 25487
intro 25488
intro 25489
gen 25490
gen 25491
gen 25492
mp 631 25451 25493
intro 25494
imp 3269 1960
spec 221 5 1760
spec 25496 1 25497
mp 215 25498 1760
mp 219 23797 25499
imp 1205 136
spec 125 5 1760
spec 25501 1 25502
subst 807 1 5 1760 1993
mp 119 25503 25504
mp 123 1760 25505
intro 25506
mp 815 25500 25507
intro 25508
gen 25509
gen 25510
mp 621 25495 25511
intro 25512
= 128 412
imp 25514 89
all 25515
imp 25516 89
imp 15380 136
imp 25517 25518
imp 123 15493
imp 23918 25520
all 25521
spec 140 5 1760
spec 25522 6 25523
spec 25519 1 25524
mp 23501 25525 23515
mp 201 25526 1760
= 2806 17
imp 25528 89
all 25529
imp 25530 89
= 174 17
imp 25532 89
all 25533
imp 25534 89
= 2806 150
imp 25536 89
all 25537
imp 25538 89
+ 9028 1
= 25540 148
imp 25541 89
all 25542
imp 25543 89
= 149 5
imp 25545 89
all 25546
imp 25547 89
= 25540 5
imp 25549 89
all 25550
imp 25551 89
imp 25548 25552
imp 25544 25553
= 9115 17
imp 25555 89
all 25556
imp 25557 89
= 9115 5
imp 25559 89
all 25560
imp 25561 89
imp 123 25562
imp 25558 25563
all 25564
spec 140 532 1760
spec 25565 25 25566
spec 25554 5 25567
= 25540 2809
imp 25569 89
all 25570
imp 25571 89
imp 15642 25572
imp 22645 25573
+ 2180 1
= 25575 6366
imp 25576 89
all 25577
imp 25578 89
imp 123 25579
imp 22655 25580
all 25581
+ 2199 1
= 25583 150
imp 25584 89
all 25585
imp 25586 89
imp 123 25587
imp 22666 25588
all 25589
all 25590
spec 159 17 1760
spec 25591 17 25592
spec 25582 127 25593
spec 25574 1 25594
mp 15694 25595 15741
imp 207 15642
imp 16915 25597
spec 487 127 1760
spec 25598 1 25599
+ 148 533
= 542 25601
imp 25602 89
all 25603
imp 25604 89
imp 25605 89
all 25606
imp 25607 89
imp 25608 18905
imp 18905 25608
imp 25610 89
imp 25609 25611
+ 2180 691
= 690 25613
imp 25614 89
all 25615
imp 25616 89
imp 25617 89
all 25618
imp 25619 89
imp 25620 16915
imp 16915 25620
imp 25622 89
imp 25621 25623
imp 25624 89
+ 588 2713
= 21324 25626
imp 25627 89
all 25628
imp 25629 89
imp 25630 89
all 25631
imp 25632 89
imp 25633 18552
imp 18552 25633
imp 25635 89
imp 25634 25636
imp 25637 89
all 25638
spec 603 127 1760
spec 25639 17 25640
spec 25625 1 25641
mp 25609 1760 1760
intro 25643
intro 25644
mp 25612 25642 25645
intro 25646
dne 25647
= 1 150
refl 25
law 25650
subst 25649 25 5 1760 25651
subst 21321 5 25 25652 1760
mp 25608 25648 25653
mp 18905 25600 25654
mp 207 25655 1760
mp 15493 25596 25656
mp 25539 25568 25657
= 150 1
imp 25659 25548
spec 125 25 1760
spec 25660 5 25661
mp 120 25662 1760
mp 25535 25658 25663
intro 25664
imp 20501 20336
spec 204 17 1760
spec 25666 5 25667
mp 15376 25668 1760
= 20053 1
= 20053 128
refl 23967
law 25672
subst 25671 0 1 2002 25673
subst 25670 25 5 1760 25674
= 1 20053
add0 17
law 25677
subst 25676 23967 17 25678 25673
subst 15650 23967 5 25675 25679
mp 37 25669 25680
intro 25681
mp 207 25665 25682
mp 25531 1760 25683
intro 25684
gen 25685
mp 122 25527 25686
intro 25687
dne 25688
intro 25689
intro 25690
gen 25691
gen 25692
gen 25693
mp 614 25513 25694
intro 25695
+ 0 558
= 567 25697
imp 25698 89
all 25699
imp 25700 89
imp 25701 89
all 25702
imp 25703 89
+ 0 533
= 25406 25705
imp 25706 89
all 25707
imp 25708 89
imp 25709 89
all 25710
imp 25711 89
imp 25712 18905
spec 526 17 1760
spec 25713 1 25714
+ 588 556
+ 20053 558
= 25716 25717
imp 25718 89
all 25719
imp 25720 89
imp 25721 89
all 25722
imp 25723 89
+ 532 530
+ 23967 533
= 25725 25726
imp 25727 89
all 25728
imp 25729 89
imp 25730 89
all 25731
imp 25732 89
= 642 25705
imp 25734 89
all 25735
imp 25736 89
imp 25737 89
all 25738
imp 25739 89
imp 25733 25740
+ 528 689
+ 532 691
= 25742 25743
imp 25744 89
all 25745
imp 25746 89
imp 25747 89
all 25748
imp 25749 89
imp 25750 21531
all 25751
imp 24451 14858
all 25753
all 25754
spec 554 17 1760
spec 25755 1 25756
spec 25752 0 25757
spec 25741 5 25758
+ 2752 530
= 25760 643
imp 25761 89
all 25762
imp 25763 89
imp 25764 89
all 25765
imp 25766 89
= 1 23967
refl 16967
law 25769
subst 25768 16967 5 16969 25770
refl 8
law 25772
spec 25414 8 25425
mp 596 25774 1760
subst 25413 8 8 25773 25775
subst 25767 5 16967 25771 25776
mp 25724 25759 25777
mp 25704 25715 25778
intro 25779
mp 597 1760 25780
= 25716 568
imp 25782 89
all 25783
imp 25784 89
imp 25785 89
all 25786
imp 25787 89
+ 2752 533
= 25406 25789
imp 25790 89
all 25791
imp 25792 89
imp 25793 89
all 25794
imp 25795 89
imp 25767 25796
spec 25423 8 25424
spec 25797 5 25798
+ 23265 533
= 25406 25800
imp 25801 89
all 25802
imp 25803 89
imp 25804 89
all 25805
imp 25806 89
imp 25740 25733
imp 21531 25750
all 25809
all 24452
all 25811
spec 583 17 1760
spec 25812 1 25813
spec 25810 0 25814
spec 25808 5 25815
imp 18905 25712
spec 586 17 1760
spec 25817 1 25818
mp 505 25819 1760
mp 25704 25816 25820
subst 25807 8 8 25773 25821
subst 25767 16967 5 16969 25822
mp 25788 25799 25823
intro 25824
mp 598 25781 25825
intro 25826
gen 25827
gen 25828
gen 25829
mp 604 25696 25830
intro 25831
= 557 25697
imp 25833 89
all 25834
imp 25835 89
imp 25836 89
all 25837
imp 25838 89
+ 17 15570
= 25840 517
imp 25841 89
all 25842
imp 25843 89
spec 25837 0 1760
+ 5 18607
= 25846 21229
spec 25842 1 1760
= 25840 1
= 163 1
+ 0 163
= 1 25851
= 25851 1
+ 0 265
spec 3 265 1760
= 25851 2
refl 21229
law 25857
subst 25856 70 265 15004 25858
subst 25853 25854 265 25855 25859
subst 25852 21229 265 25860 25858
subst 25850 265 21229 25861 15004
subst 1205 70 21229 25862 24012
= 25840 25
refl 25846
law 25865
subst 25864 18607 0 18609 25866
subst 25849 16967 5 16969 25867
subst 25849 5 21229 25863 25868
mp 25847 25848 25869
intro 25870
mp 25844 25845 25871
intro 25872
mp 25839 1760 25873
intro 25874
gen 25875
mp 483 1760 25876
intro 25877
dne 25878
intro 25879
gen 25880
gen 25881
mp 587 25832 25882
intro 25883
+ 2837 689
+ 2796 691
= 25885 25886
imp 25887 89
all 25888
imp 25889 89
imp 25890 89
all 25891
imp 25892 89
+ 12993 2711
+ 9028 2713
= 25894 25895
imp 25896 89
all 25897
imp 25898 89
imp 25899 89
all 25900
imp 25901 89
= 2869 25886
imp 25903 89
all 25904
imp 25905 89
spec 25900 5 1760
spec 25904 1 1760
= 2869 1
= 1 2818
= 2818 1
subst 25911 2795 2756 2817 2822
subst 25910 534 2756 25912 2821
subst 2759 2756 534 25913 2793
subst 2884 542 543 1760 2892
subst 2749 2730 534 25914 25915
= 1 2748
subst 25917 2729 2834 2894 2892
subst 25909 2836 2834 2868 2874
subst 25909 2834 2729 25918 25919
subst 25909 2729 534 25916 25920
mp 535 25908 25921
intro 25922
mp 25906 25907 25923
intro 25924
mp 25902 1760 25925
intro 25926
gen 25927
mp 546 1760 25928
intro 25929
dne 25930
mp 25893 1760 25931
intro 25932
gen 25933
mp 549 1760 25934
intro 25935
dne 25936
intro 25937
gen 25938
gen 25939
gen 25940
gen 25941
mp 584 25884 25942
intro 25943
spec 19919 1 1760
= 559 557
spec 19908 5 1760
+ 142 1422
= 1 25948
refl 557
law 25950
subst 25949 557 559 1760 25951
mp 25946 25947 25952
intro 25953
mp 19910 25945 25954
intro 25955
mp 19921 1760 25956
intro 25957
gen 25958
mp 562 1760 25959
intro 25960
dne 25961
mp 19913 1760 25962
intro 25963
gen 25964
mp 565 1760 25965
intro 25966
dne 25967
intro 25968
gen 25969
gen 25970
gen 25971
mp 579 25944 25972
intro 25973
subst 25911 2756 2730 2794 25912
subst 25909 534 2730 25975 1760
= 1 2869
subst 25977 531 2834 25919 2873
subst 2749 2834 531 25978 2894
subst 2749 531 2730 25976 25979
mp 2731 2747 25980
mp 544 2728 25981
intro 25982
mp 2726 2727 25983
intro 25984
mp 2721 1760 25985
intro 25986
gen 25987
mp 537 1760 25988
intro 25989
dne 25990
mp 699 1760 25991
intro 25992
gen 25993
mp 540 1760 25994
intro 25995
dne 25996
intro 25997
gen 25998
gen 25999
gen 26000
gen 26001
mp 555 25974 26002
intro 26003
+ 127 161
= 558 26005
imp 26006 89
all 26007
imp 26008 89
= 558 161
imp 26010 89
all 26011
imp 26012 89
= 533 2809
imp 26014 89
all 26015
imp 26016 89
imp 26017 18548
imp 16915 26018
= 691 18
imp 26020 89
all 26021
imp 26022 89
= 691 17
imp 26024 89
all 26025
imp 26026 89
imp 26023 26027
imp 18552 26028
all 26029
spec 514 127 1760
spec 26030 17 26031
spec 26019 163 26032
= 163 163
spec 26011 5 1760
mp 26034 26035 16608
intro 26036
mp 26013 26033 26037
= 456 516
spec 26007 1 1760
= 556 1
= 1 26005
refl 516
law 26043
subst 26042 516 517 1760 26044
+ 0 556
= 1 26046
= 26046 1
+ 0 263
spec 3 263 1760
= 26046 2
refl 517
law 26052
subst 26051 456 263 15789 26053
subst 26048 26049 263 26050 26054
subst 26047 517 263 26055 26053
subst 26041 263 517 26056 15789
subst 26041 517 516 26045 26057
mp 26039 26040 26058
intro 26059
mp 26009 26038 26060
mp 1102 1760 26061
intro 26062
gen 26063
mp 520 1760 26064
intro 26065
dne 26066
mp 497 1760 26067
intro 26068
gen 26069
mp 523 1760 26070
intro 26071
dne 26072
intro 26073
gen 26074
gen 26075
mp 527 26004 26076
intro 26077
= 456 25433
imp 26079 89
all 26080
imp 26081 89
= 558 18
imp 26083 89
all 26084
imp 26085 89
imp 26086 18905
imp 16748 26087
= 533 18
imp 26089 89
all 26090
imp 26091 89
imp 26092 16915
imp 19281 26093
all 26094
spec 509 17 1760
spec 26095 1 26096
spec 26088 5 26097
mp 505 26098 1760
subst 18905 8 13 16964 1760
mp 26082 26099 26100
intro 26101
intro 26102
gen 26103
gen 26104
gen 26105
mp 515 26078 26106
intro 26107
+ 2752 1
= 26109 142
imp 26110 89
all 26111
imp 26112 89
spec 102 142 1760
subst 18552 0 17 16474 26114
intro 26115
= 128 0
imp 26117 89
all 26118
imp 26119 89
spec 492 17 1760
+ 0 142
= 2806 26122
imp 26123 89
all 26124
imp 26125 89
+ 0 5
= 2810 26127
imp 26128 89
all 26129
imp 26130 89
= 143 0
imp 26132 89
all 26133
imp 26134 89
imp 26131 26135
= 6367 18
imp 26137 89
all 26138
imp 26139 89
imp 26140 15638
all 26141
spec 181 17 1760
spec 26142 0 26143
spec 26136 127 26144
= 26109 26122
imp 26146 89
all 26147
imp 26148 89
= 2806 2752
imp 26150 89
all 26151
imp 26152 89
= 25540 3457
imp 26154 89
all 26155
imp 26156 89
+ 3457 1
= 26158 5
imp 26159 89
all 26160
imp 26161 89
imp 26162 25552
imp 26157 26163
+ 0 127
spec 25565 588 25566
spec 26164 26165 26166
= 532 588
= 2796 1
imp 26169 25552
spec 125 532 1760
spec 26170 588 26171
= 1 2752
refl 588
law 26174
subst 26173 588 532 2825 26175
mp 26168 26172 26176
mp 26153 26167 26177
= 143 26122
imp 26179 89
all 26180
imp 26181 89
= 26158 529
imp 26183 89
all 26184
imp 26185 89
imp 15642 26162
imp 26186 26187
+ 3479 1
= 26189 17
imp 26190 89
all 26191
imp 26192 89
= 26189 5
imp 26194 89
all 26195
imp 26196 89
imp 123 26197
imp 26193 26198
all 26199
spec 140 588 1760
spec 26200 127 26201
spec 26188 26165 26202
mp 26113 26203 1760
= 127 26165
= 142 1
imp 26206 15642
spec 125 127 1760
spec 26207 26165 26208
= 1 26122
spec 3 127 1760
refl 26165
law 26212
subst 26210 26165 127 26211 26213
mp 26205 26209 26214
mp 26182 26204 26215
mp 26149 26178 26216
mp 26126 26145 26217
mp 26120 26121 26218
mp 449 26116 26219
intro 26220
= 20311 142
imp 26222 89
all 26223
imp 26224 89
= 26109 530
imp 26226 89
all 26227
imp 26228 89
= 26158 1853
imp 26230 89
all 26231
imp 26232 89
= 22667 5
imp 26234 89
all 26235
imp 26236 89
imp 26237 26162
imp 26233 26238
spec 26200 558 26201
spec 26239 127 26240
= 588 558
= 2752 1
imp 26243 26162
spec 125 588 1760
spec 26244 558 26245
= 1 530
refl 558
law 26248
subst 26247 558 588 1760 26249
mp 26242 26246 26250
mp 26229 26241 26251
= 20104 142
imp 26253 89
all 26254
imp 26255 89
= 20311 1422
imp 26257 89
all 26258
imp 26259 89
= 22667 14611
imp 26261 89
all 26262
imp 26263 89
+ 14611 1
= 26265 5
imp 26266 89
all 26267
imp 26268 89
imp 26269 26237
imp 26264 26270
+ 2738 1
= 26272 17
imp 26273 89
all 26274
imp 26275 89
= 26272 5
imp 26277 89
all 26278
imp 26279 89
imp 123 26280
imp 26276 26281
all 26282
spec 140 558 1760
spec 26283 556 26284
spec 26271 127 26285
= 2997 688
imp 26287 89
all 26288
imp 26289 89
= 22667 689
imp 26291 89
all 26292
imp 26293 89
imp 123 26294
imp 26290 26295
= 9813 1884
imp 26297 89
all 26298
imp 26299 89
+ 14820 1
= 26301 2711
imp 26302 89
all 26303
imp 26304 89
imp 123 26305
imp 26300 26306
all 26307
= 13650 127
imp 26309 89
all 26310
imp 26311 89
+ 24955 1
= 26313 163
imp 26314 89
all 26315
imp 26316 89
imp 123 26317
imp 26312 26318
all 26319
all 26320
spec 172 142 1760
spec 26321 142 26322
spec 26308 1 26323
spec 26296 5 26324
spec 107 142 1760
mp 22655 26325 26326
mp 219 26327 25499
mp 26260 26286 26328
= 556 127
= 1422 1
imp 26331 26269
spec 125 556 1760
spec 26332 127 26333
mp 26330 26334 1760
mp 26256 26329 26335
mp 26225 26252 26336
mp 26113 26221 26337
mp 23731 1760 26338
intro 26339
= 691 142
imp 26341 89
all 26342
imp 26343 89
spec 26342 1 1760
= 19906 2752
= 2823 2777
= 689 142
imp 26347 26348
+ 1 14820
= 26350 13
= 14820 5
imp 26351 26352
all 26353
spec 46 533 1760
spec 26354 127 26355
spec 26349 142 26356
= 690 1
+ 14611 689
= 26359 1
* 688 150
= 26361 1
= 26361 691
refl 18496
law 26364
subst 26363 25 5 1760 26365
subst 26362 530 2752 1760 26366
= 1 26361
* 688 128
+ 14611 691
= 26369 26370
spec 12243 17 12244
spec 26371 1 26372
subst 26368 18496 18497 26373 26365
subst 26360 18496 2752 26367 26374
= 690 2823
refl 19906
law 26377
subst 26376 142 1422 16309 26378
subst 26358 18497 2752 26375 26379
mp 26346 26357 26380
mp 23728 26345 26381
intro 26382
mp 26344 1760 26383
intro 26384
gen 26385
mp 122 1760 26386
intro 26387
dne 26388
mp 23731 1760 26389
intro 26390
mp 215 26340 26391
intro 26392
dne 26393
mp 23731 1760 26394
intro 26395
gen 26396
mp 18474 1760 26397
intro 26398
dne 26399
mp 16748 1760 26400
intro 26401
gen 26402
mp 496 1760 26403
intro 26404
dne 26405
intro 26406
intro 26407
gen 26408
gen 26409
gen 26410
mp 510 26108 26411
intro 26412
spec 229 1 1760
spec 228 0 26414
mp 491 26415 1760
mp 112 26416 15388
intro 26417
gen 26418
mp 493 26413 26419
intro 26420
= 20004 17
imp 26422 89
all 26423
imp 26424 89
= 128 163
imp 26426 89
all 26427
imp 26428 89
= 143 161
imp 26430 89
all 26431
imp 26432 89
= 162 5
imp 26434 89
all 26435
imp 26436 89
imp 26437 15493
imp 26433 26438
spec 15645 70 15646
spec 26439 5 26440
= 143 556
imp 26442 89
all 26443
imp 26444 89
imp 283 26445
spec 479 17 1760
spec 26446 1 26447
mp 283 26448 21116
mp 26429 26441 26449
imp 25850 26437
spec 125 70 1760
spec 26451 5 26452
mp 481 26453 1760
mp 26425 26450 26454
intro 26455
= 163 456
subst 26457 1 0 1760 18769
subst 25850 18607 0 18609 26458
subst 1205 70 0 26459 24012
mp 306 1760 26460
intro 26461
mp 207 26456 26462
mp 132 1760 26463
intro 26464
gen 26465
mp 483 1760 26466
intro 26467
dne 26468
intro 26469
intro 26470
gen 26471
gen 26472
mp 488 26421 26473
intro 26474
+ 3212 1
= 26476 69
imp 26477 89
all 26478
imp 26479 89
= 25 3212
imp 26481 89
all 26482
imp 26483 89
= 128 1870
imp 26485 89
all 26486
imp 26487 89
+ 1870 1
= 26489 5
imp 26490 89
all 26491
imp 26492 89
imp 26493 136
imp 26488 26494
spec 25522 3145 25523
spec 26495 59 26496
= 5 3145
spec 25501 3145 25502
= 1 3212
refl 3145
law 26501
subst 26500 3145 5 3217 26502
mp 26498 26499 26503
mp 26484 26497 26504
= 26489 163
imp 26506 89
all 26507
imp 26508 89
imp 283 26509
imp 15694 26510
= 162 556
imp 26512 89
all 26513
imp 26514 89
imp 123 26515
imp 22645 26516
all 26517
spec 22579 5 22580
spec 26518 51 26519
spec 26511 1 26520
mp 18581 26521 18627
mp 283 26522 1760
mp 26480 26505 26523
intro 26524
gen 26525
gen 26526
mp 480 26475 26527
intro 26528
mp 451 1760 21213
mp 434 1760 21207
spec 459 5 1760
mp 438 1760 20234
intro 26533
dne 26534
mp 436 26532 26535
intro 26536
mp 461 26531 26537
intro 26538
intro 26539
mp 465 26530 26540
intro 26541
intro 26542
gen 26543
gen 26544
gen 26545
gen 26546
mp 473 26529 26547
intro 26548
spec 410 1 1760
mp 283 26550 1760
imp 20011 89
all 26552
imp 26553 89
imp 20024 89
all 26555
imp 26556 89
subst 1011 5 208 1760 1980
+ 20573 5
= 26559 142
imp 26560 89
all 26561
imp 26562 89
imp 26563 89
imp 15348 26564
imp 26565 89
imp 26566 89
all 26567
spec 429 1 1760
spec 428 17 26569
+ 20584 1
= 26571 529
imp 26572 89
imp 19685 26573
imp 26574 89
imp 26575 89
all 26576
imp 26577 89
imp 26578 89
all 26579
imp 26580 89
= 7 1165
imp 26582 89
all 26583
imp 26584 89
+ 1170 1
= 26586 688
imp 26587 89
imp 26585 26588
imp 26589 89
imp 26590 89
all 26591
imp 26592 89
imp 26593 89
all 26594
imp 26595 89
spec 26594 1 1760
imp 16889 26561
imp 26598 89
spec 26576 5 1760
mp 16889 1760 1760
mp 26560 26601 1760
intro 26602
mp 26599 26600 26603
intro 26604
mp 26578 26597 26605
intro 26606
mp 26596 1760 26607
intro 26608
gen 26609
mp 26562 1760 26610
intro 26611
dne 26612
intro 26613
mp 26563 1760 1760
intro 26615
intro 26616
mp 26565 1760 26617
intro 26618
dne 26619
mp 26563 26614 26620
intro 26621
mp 15348 1760 1760
intro 26623
intro 26624
mp 26565 1760 26625
intro 26626
dne 26627
mp 15348 26622 26628
intro 26629
mp 26566 26630 1760
mp 26581 1760 26631
intro 26632
gen 26633
mp 26568 26570 26634
intro 26635
dne 26636
subst 26557 208 5 26558 26637
mp 26554 1760 26638
intro 26639
gen 26640
mp 211 26551 26641
intro 26642
dne 26643
intro 26644
gen 26645
gen 26646
mp 448 26549 26647
intro 26648
= 418 183
imp 26650 89
all 26651
imp 26652 89
imp 26653 89
imp 416 26654
imp 26655 89
imp 26656 89
all 26657
imp 26658 89
imp 428 26659
all 26660
= 26559 0
imp 26662 89
all 26663
imp 26664 89
imp 26665 89
imp 15348 26666
imp 26667 89
imp 26668 89
all 26669
imp 26670 89
ind 428
+ 58 0
= 26673 0
imp 26674 89
all 26675
imp 26676 89
imp 26677 89
imp 315 26678
imp 26679 89
spec 26669 0 1760
spec 315 1 1760
mp 315 1760 26682
* 208 0
+ 26684 0
= 26685 0
spec 26675 0 1760
* 6 0
+ 26688 0
= 26689 1
mul0 208
law 26691
add0 26684
law 26693
subst 26690 26684 0 26692 26694
mp 26686 26687 26695
intro 26696
mp 26677 26683 26697
intro 26698
mp 26680 26681 26699
intro 26700
mp 26671 26672 26701
+ 1173 5
= 26703 412
imp 26704 89
all 26705
imp 26706 89
imp 26707 89
imp 19685 26708
imp 26709 89
imp 26710 89
all 26711
imp 26712 89
mp 422 1760 1760
intro 26714
intro 26715
mp 424 1760 26716
intro 26717
dne 26718
* 1165 1
+ 26720 5
= 26721 939
imp 26722 89
all 26723
imp 26724 89
imp 26725 89
imp 26585 26726
imp 26727 89
imp 26728 89
all 26729
imp 26730 89
= 6 412
imp 26732 89
= 23376 939
imp 26734 89
all 26735
imp 26736 89
+ 1173 183
= 26738 412
imp 26739 89
all 26740
imp 26741 89
imp 26742 89
imp 26737 26743
imp 26744 89
spec 26729 6 1760
= 184 939
imp 26747 89
all 26748
imp 26749 89
imp 23964 89
imp 26751 23473
imp 15380 26752
spec 225 6 1760
spec 26753 412 26754
mp 26750 26755 1760
mp 26733 26756 1760
mp 26737 1760 26757
+ 417 6
= 26759 183
spec 26740 1 1760
+ 1170 183
= 26762 1
s 418
+ 1170 17
s 26765
= 26766 208
refl 26764
law 26768
subst 26767 418 17 1760 26769
addS 417 5
law 26771
subst 26763 26764 183 26770 26772
mp 26760 26761 26773
intro 26774
mp 26742 26758 26775
intro 26776
mp 26745 26746 26777
intro 26778
mp 26731 1760 26779
intro 26780
+ 1173 0
= 26782 412
imp 26783 89
all 26784
imp 26785 89
imp 26786 89
imp 20497 26787
imp 26788 89
spec 26729 0 1760
spec 315 127 1760
mp 20497 1760 26791
* 412 208
+ 26793 0
= 26794 183
spec 26784 208 1760
+ 20991 0
= 26797 1
+ 417 412
= 20834 1
+ 64 1
+ 64 183
= 26801 26802
= 1 939
subst 23963 6 412 1760 23981
refl 412
law 26806
subst 26804 412 6 26805 26807
+ 58 6
refl 26809
law 26810
subst 26803 6 412 26808 26811
subst 26800 26759 183 26773 26812
mulS 412 1
law 26814
add0 26793
law 26816
subst 26798 26793 26799 26815 26817
subst 26798 26799 183 26813 26818
mp 26795 26796 26819
intro 26820
mp 26786 26792 26821
intro 26822
mp 26789 26790 26823
intro 26824
mp 26731 1760 26825
intro 26826
mp 26733 26781 26827
intro 26828
dne 26829
mp 26731 1760 26830
intro 26831
gen 26832
mp 421 26719 26833
intro 26834
dne 26835
intro 26836
mp 416 1760 1760
intro 26838
intro 26839
mp 424 1760 26840
intro 26841
dne 26842
mp 416 26837 26843
mp 26713 1760 26844
intro 26845
gen 26846
mp 427 1760 26847
intro 26848
dne 26849
intro 26850
gen 26851
mp 26661 26702 26852
gen 26853
mp 430 26649 26854
intro 26855
spec 213 1 1760
mp 207 26857 21178
intro 26858
gen 26859
mp 411 26856 26860
intro 26861
+ 260 368
= 26863 400
imp 26864 89
all 26865
imp 26866 89
imp 26867 89
all 26868
imp 26869 89
imp 387 390
imp 26871 89
* 367 0
+ 249 26873
= 26874 400
imp 26875 89
all 26876
imp 26877 89
spec 26868 0 1760
+ 250 26873
* 367 23629
+ 51 26881
= 26880 26882
spec 26876 23629 1760
= 26874 1
* 3036 3036
= 26886 1
+ 252 252
+ 252 26888
+ 252 26889
+ 1 26890
+ 1 26891
+ 1 26892
+ 1 26893
+ 51 26894
* 367 23631
+ 51 26896
= 1 26897
= 26897 275
= 26896 1
* 3523 23546
+ 5 250
* 3523 26902
= 26903 1
+ 1 26889
+ 1 26905
+ 1 26906
+ 23546 26907
+ 250 250
+ 250 26909
+ 5 26910
+ 5 26911
+ 5 26912
+ 26902 26913
= 26914 1
+ 252 26907
+ 1 26916
+ 250 26913
+ 5 26918
= 26919 8
= 26918 1
+ 252 26906
+ 1 26922
+ 250 26912
+ 5 26924
= 26925 8
= 26924 1
+ 252 26905
+ 1 26928
+ 250 26911
+ 5 26930
= 26931 8
spec 23642 26889 23648
refl 26929
law 26934
subst 26932 26928 26891 26933 26935
spec 23642 26905 23648
subst 26927 26929 26892 26936 26937
refl 26923
law 26939
subst 26926 26922 26892 26938 26940
spec 23642 26906 23648
subst 26921 26923 26893 26941 26942
refl 26917
law 26944
subst 26920 26916 26893 26943 26945
+ 26902 1
= 26947 23641
spec 23 1 1760
spec 22 252 26949
spec 26948 26907 26950
subst 26915 26917 26894 26946 26951
* 51 23546
* 3522 23546
+ 26953 26954
* 51 26902
* 3522 26902
+ 26956 26957
= 26958 1
+ 23546 26954
+ 26902 26957
= 26961 26947
= 26957 1
+ 1 26888
+ 1 26964
+ 23546 26965
+ 5 26909
+ 5 26967
+ 26902 26968
= 26969 1
+ 252 26965
+ 1 26971
+ 250 26968
+ 5 26973
= 26974 8
= 26973 1
+ 252 26964
+ 1 26977
+ 250 26967
+ 5 26979
= 26980 8
spec 23642 26888 23648
refl 26978
law 26983
subst 26981 26977 26905 26982 26984
spec 23642 26964 23648
subst 26976 26978 26906 26985 26986
refl 26972
law 26988
subst 26975 26971 26906 26987 26989
spec 26948 26965 26950
subst 26970 26972 26907 26990 26991
* 2464 23546
+ 26953 26993
* 2464 26902
+ 26956 26995
= 26996 1
+ 23546 26993
+ 26902 26995
= 26999 26947
= 26995 1
+ 23546 23546
+ 26902 26902
= 27003 1
+ 252 23546
+ 1 27005
+ 250 26902
+ 5 27007
= 27008 8
spec 23642 252 23648
refl 27006
law 27011
subst 27009 27005 26964 27010 27012
spec 26948 23546 26950
subst 27004 27006 26965 27013 27014
+ 26953 26953
+ 26956 26956
= 27017 1
+ 23546 26953
+ 26902 26956
= 27020 26947
= 26956 1
* 51 252
+ 55 27023
+ 1446 6914
= 27025 1
+ 1 27023
+ 5 6914
= 27028 8
spec 56 252 1760
refl 27027
law 27031
subst 27029 27023 252 27030 27032
+ 1 6914
= 27025 27034
refl 27024
law 27036
subst 27035 55 1 3115 27037
subst 27026 27027 23546 27033 27038
spec 4467 1 4468
spec 4466 252 27040
subst 27022 27024 23546 27039 27041
refl 27019
law 27043
subst 27021 26953 23546 27042 27044
+ 1 26956
= 27017 27046
refl 27016
law 27048
subst 27047 26953 23546 27042 27049
subst 27018 27019 27002 27045 27050
spec 3125 23546 3132
subst 27001 27016 27002 27051 27052
subst 27001 27002 26965 27015 27053
refl 26998
law 27055
subst 27000 26993 26965 27054 27056
+ 1 26995
= 26996 27058
refl 26994
law 27060
subst 27059 26953 23546 27042 27061
subst 26997 26998 26966 27057 27062
spec 4510 23546 4511
subst 26963 26994 26966 27063 27064
subst 26963 26966 26907 26992 27065
refl 26960
law 27067
subst 26962 26954 26907 27066 27068
+ 1 26957
= 26958 27070
refl 26955
law 27072
subst 27071 26953 23546 27042 27073
subst 26959 26960 26908 27069 27074
spec 4526 23546 4527
subst 26904 26955 26908 27075 27076
subst 26904 26908 26894 26952 27077
* 3523 23629
* 3523 23631
= 27080 4524
refl 27079
law 27082
subst 27081 23629 23546 23636 27083
* 1 23631
= 26896 27085
refl 26881
law 27087
subst 27086 367 3523 3591 27088
subst 26900 27079 26901 27084 27089
subst 26900 26901 26894 27078 27090
refl 26882
law 27092
subst 26899 26881 26894 27091 27093
subst 26898 26882 26895 27094 27093
+ 51 3103
* 27096 27096
+ 51 3182
* 27098 27098
= 27099 1
+ 27096 26892
+ 250 26910
+ 5 27102
+ 5 27103
+ 27098 27104
= 27105 1
+ 3103 26892
+ 51 27107
+ 3182 27104
+ 51 27109
= 27110 275
+ 3182 1
+ 5 8
= 27112 27113
spec 22 1 26949
spec 27114 26892 27115
refl 27108
law 27117
subst 27111 27107 26894 27116 27118
+ 27098 1
+ 51 27112
= 27120 27121
spec 3537 3103 3538
spec 27122 26892 27123
subst 27106 27108 26895 27119 27124
* 51 27096
* 3103 27096
+ 27126 27127
* 51 27098
* 3182 27098
+ 27129 27130
= 27131 1
+ 27096 27127
+ 27098 27130
= 27134 27120
= 27130 1
+ 26964 26964
+ 26967 26967
= 27138 1
+ 26888 26964
+ 1 27140
+ 26909 26967
+ 5 27142
= 27143 8
= 27142 1
+ 252 26977
+ 250 26979
= 27147 881
refl 27146
law 27149
subst 27148 26977 26905 26982 27150
+ 26909 1
+ 250 881
= 27152 27153
+ 249 5
+ 27155 1
= 27156 23643
all 27157
spec 23 252 1760
spec 27158 252 27159
spec 27154 26964 27160
subst 27145 27146 26928 27151 27161
subst 27145 26928 26891 26933 27162
refl 27141
law 27164
subst 27144 27140 26891 27163 27165
+ 26967 1
+ 5 27152
= 27167 27168
spec 22 26888 26949
spec 27169 26964 27170
subst 27139 27141 26892 27166 27171
* 1 27096
+ 27173 27173
* 5 27098
+ 27175 27175
= 27176 1
+ 26964 27173
+ 26967 27175
= 27179 27167
= 27175 1
* 1 3103
+ 52 27182
* 5 3182
+ 3145 27184
= 27185 1
+ 1 27182
+ 5 27184
= 27188 8
* 5 8
+ 250 59
= 27190 27191
spec 73 1 3164
spec 27192 1 27193
refl 27187
law 27195
subst 27189 27182 26888 27194 27196
+ 1 27184
= 27185 27198
refl 27183
law 27200
subst 27199 52 1 3151 27201
subst 27186 27187 26964 27197 27202
spec 3163 3103 3165
subst 27181 27183 26964 27203 27204
refl 27178
law 27206
subst 27180 27173 26964 27205 27207
+ 1 27175
= 27176 27209
refl 27174
law 27211
subst 27210 27173 26964 27205 27212
subst 27177 27178 27137 27208 27213
* 3182 1
+ 59 59
= 27215 27216
spec 80 1 1760
spec 79 1 27218
spec 27217 27096 27219
subst 27136 27174 27137 27214 27220
subst 27136 27137 26892 27172 27221
refl 27133
law 27223
subst 27135 27127 26892 27222 27224
+ 1 27130
= 27131 27226
= 27129 1
* 51 3103
+ 861 27229
* 51 3182
+ 861 27231
= 27232 1
+ 51 27229
+ 51 27231
= 27235 275
= 27231 1
spec 4466 1 27040
subst 27237 3109 3103 3124 27238
refl 27234
law 27240
subst 27236 27229 3103 27239 27241
+ 1 27231
= 27232 27243
refl 27230
law 27245
subst 27244 861 51 7340 27246
subst 27233 27234 27096 27242 27247
spec 7347 3103 7348
subst 27228 27230 27096 27248 27249
refl 27128
law 27251
subst 27227 27126 27096 27250 27252
subst 27132 27133 27101 27225 27253
* 27098 1
+ 55 27215
= 27255 27256
spec 3130 3103 3131
spec 27257 27096 27258
subst 27100 27128 27101 27254 27259
subst 27100 27101 26895 27125 27260
* 27096 388
* 27098 3036
= 27263 27255
= 3036 1
+ 3103 51
+ 3182 51
= 27267 1
+ 1 275
+ 5 275
= 27270 3535
spec 34 1 1760
spec 33 51 27272
spec 27271 1 27273
+ 1 4106
+ 5 22950
= 27276 8
refl 27275
law 27278
subst 27277 4106 275 22949 27279
spec 27114 51 27115
subst 27268 27275 27269 27280 27281
subst 27268 27269 27096 27274 27282
= 3036 4106
refl 388
law 27285
subst 27284 353 3103 3139 27286
subst 27265 27266 27096 27283 27287
refl 27262
law 27289
subst 27264 388 27096 27288 27290
* 1 3036
= 26886 27292
refl 8110
law 27294
subst 27293 388 27096 27288 27295
subst 26887 27262 27097 27291 27296
subst 26887 27097 26895 27261 27297
subst 26887 26895 26882 27095 27298
+ 252 26873
= 27300 26886
= 1 3036
subst 27302 388 5 1760 27286
subst 1011 5 388 27303 1980
+ 26886 26873
= 27305 1
= 1 26886
subst 27307 8110 26895 27298 27295
+ 26895 0
add0 26895
law 27310
+ 26895 26873
+ 5 27104
+ 5 27313
+ 51 27314
+ 27315 26873
+ 27315 1
= 27316 27317
= 26873 1
* 3523 0
mul0 3523
law 27321
* 1 0
= 26873 27323
refl 26873
law 27325
subst 27324 367 3523 3591 27326
subst 27319 27320 0 27322 27327
refl 27312
law 27329
subst 27318 26873 0 27328 27330
+ 1 26873
= 27305 27332
+ 8110 26873
refl 27334
law 27335
subst 27333 8110 26895 27298 27336
subst 27306 27312 27309 27331 27337
subst 27306 27309 26895 27311 27338
subst 27306 26895 8110 27308 27339
subst 27301 388 5 27304 27340
subst 26885 8110 26882 27299 27341
mp 26883 26884 27342
intro 27343
mp 26878 26879 27344
intro 27345
intro 27346
mp 389 14041 1760
intro 27348
mp 26872 27347 27349
mp 26870 1760 27350
intro 27351
gen 27352
mp 391 1760 27353
intro 27354
dne 27355
intro 27356
mp 392 1760 1760
intro 27358
intro 27359
mp 394 1760 27360
intro 27361
dne 27362
mp 392 27357 27363
intro 27364
mp 394 1760 14061
intro 27366
dne 27367
mp 387 27365 27368
intro 27369
mp 396 1760 1760
intro 27371
intro 27372
mp 398 1760 27373
intro 27374
dne 27375
mp 352 27376 2484
mp 395 27370 27377
intro 27378
gen 27379
mp 409 26862 27380
intro 27381
= 26863 371
imp 27383 89
all 27384
imp 27385 89
imp 27386 89
all 27387
imp 27388 89
imp 352 356
imp 27390 89
= 26874 371
imp 27392 89
all 27393
imp 27394 89
spec 27387 0 1760
* 367 252
+ 0 27397
= 26880 27398
spec 27393 252 1760
* 354 354
* 24220 24220
= 27402 1
* 367 250
+ 0 27404
= 1 27405
= 27405 1
+ 0 26890
spec 3 26890 1760
= 27405 2
= 27404 1
* 3523 252
* 3523 250
= 27413 1
* 3522 252
+ 27023 27415
* 3522 250
+ 6914 27417
= 27418 1
+ 252 27415
+ 250 27417
= 27421 881
= 27417 1
* 2464 252
+ 27023 27424
* 2464 250
+ 6914 27426
= 27427 1
+ 252 27424
+ 250 27426
= 27430 881
= 27426 1
+ 27023 27023
+ 6914 6914
= 27434 1
+ 252 27023
+ 250 6914
= 27437 881
refl 27436
law 27439
subst 27438 27023 252 27030 27440
= 27434 27034
refl 27433
law 27443
subst 27442 27023 252 27030 27444
subst 27435 27436 26888 27441 27445
spec 3125 252 3132
subst 27432 27433 26888 27446 27447
refl 27429
law 27449
subst 27431 27424 26888 27448 27450
+ 1 27426
= 27427 27452
refl 27425
law 27454
subst 27453 27023 252 27030 27455
subst 27428 27429 26889 27451 27456
spec 4510 252 4511
subst 27423 27425 26889 27457 27458
refl 27420
law 27460
subst 27422 27415 26889 27459 27461
+ 1 27417
= 27418 27463
refl 27416
law 27465
subst 27464 27023 252 27030 27466
subst 27419 27420 26890 27462 27467
spec 4526 252 4527
subst 27414 27416 26890 27468 27469
= 27404 13414
refl 27397
law 27472
subst 27471 367 3523 3591 27473
subst 27411 27412 26890 27470 27474
refl 27398
law 27476
subst 27410 27397 26890 27475 27477
subst 27407 27408 26890 27409 27478
subst 27406 27398 26890 27479 27477
* 3103 3103
* 3182 3182
= 27482 1
+ 26888 26888
spec 27154 26888 27160
+ 27182 27182
+ 27184 27184
= 27487 1
+ 26888 27182
+ 26909 27184
= 27490 27152
refl 27489
law 27492
subst 27491 27182 26888 27194 27493
= 27487 27198
refl 27486
law 27496
subst 27495 27182 26888 27194 27497
subst 27488 27489 27484 27494 27498
spec 27217 3103 27219
subst 27483 27486 27484 27499 27500
subst 27483 27484 26890 27485 27501
* 3103 354
* 3182 24220
= 27504 27215
refl 27503
law 27506
subst 27505 354 3103 24230 27507
* 1 24220
= 27402 27509
refl 27401
law 27511
subst 27510 354 3103 24230 27512
subst 27403 27503 27481 27508 27513
subst 27403 27481 26890 27502 27514
subst 27403 26890 27398 27480 27515
= 27300 27402
subst 24221 354 5 1760 24228
subst 1011 5 354 27518 1980
+ 27402 26873
= 27520 1
= 1 27402
subst 27522 27401 26890 27515 27512
+ 26890 0
add0 26890
law 27525
+ 26890 26873
+ 27102 26873
+ 27102 1
= 27528 27529
refl 27527
law 27531
subst 27530 26873 0 27328 27532
= 27520 27332
+ 27401 26873
refl 27535
law 27536
subst 27534 27401 26890 27515 27537
subst 27521 27527 27524 27533 27538
subst 27521 27524 26890 27526 27539
subst 27521 26890 27401 27523 27540
subst 27517 354 5 27519 27541
subst 26885 27401 27398 27516 27542
mp 27399 27400 27543
intro 27544
mp 27395 27396 27545
intro 27546
intro 27547
mp 355 14090 1760
intro 27549
mp 27391 27548 27550
mp 27389 1760 27551
intro 27552
gen 27553
mp 357 1760 27554
intro 27555
dne 27556
intro 27557
mp 358 1760 1760
intro 27559
intro 27560
mp 360 1760 27561
intro 27562
dne 27563
mp 358 27558 27564
intro 27565
mp 360 1760 14110
intro 27567
dne 27568
mp 352 27566 27569
intro 27570
mp 362 1760 1760
intro 27572
intro 27573
mp 364 1760 27574
intro 27575
dne 27576
mp 352 27577 2484
mp 361 27571 27578
intro 27579
gen 27580
mp 380 27382 27581
intro 27582
imp 802 201
imp 745 27584
spec 15383 338 15384
spec 27585 1 27586
mp 342 27587 1760
mp 802 27588 21983
mp 195 15366 27589
intro 27590
dne 27591
mp 317 1760 27592
intro 27593
mp 317 1760 1760
intro 27595
mp 771 27594 27596
intro 27597
dne 27598
intro 27599
intro 27600
gen 27601
mp 345 27583 27602
intro 27603
= 251 246
imp 449 834
imp 27606 89
imp 806 318
all 27608
mp 449 1760 1760
intro 27610
intro 27611
mp 27606 1760 27612
intro 27613
dne 27614
imp 736 1350
all 27616
intro 2525
intro 27618
mp 27606 1760 27619
intro 27620
dne 27621
subst 27617 5 0 27622 1760
subst 27609 17 0 27615 27623
mp 320 1760 27624
intro 27625
+ 260 252
= 27627 246
imp 1242 207
imp 27629 89
imp 27628 27630
spec 310 17 1760
spec 27631 5 27632
mp 27605 27633 1760
mp 27607 27626 27634
intro 27635
= 261 252
subst 27637 1 0 1760 1760
mp 27605 27636 27638
intro 27639
intro 27640
intro 27641
gen 27642
gen 27643
gen 27644
mp 337 27604 27645
intro 27646
spec 315 0 1760
mp 2025 2029 27648
imp 49 89
all 27650
imp 27651 89
spec 319 0 1760
spec 92 0 1760
mp 27652 27653 27654
mp 27652 27655 27654
mp 2021 27649 27656
intro 27657
mp 321 27647 27658
intro 27659
gen 21203
mp 316 27660 27661
intro 27662
= 250 0
spec 302 5 1760
= 2 249
imp 27666 89
all 27667
imp 27668 89
= 971 0
imp 27670 89
all 27671
imp 27672 89
= 8 260
imp 27674 89
all 27675
imp 27676 89
imp 27677 18984
imp 22534 27678
spec 229 250 1760
spec 27679 0 27680
+ 251 1
= 27682 0
imp 27683 89
all 27684
imp 27685 89
imp 13666 89
all 27687
imp 27688 89
= 6470 261
imp 27690 89
all 27691
imp 27692 89
+ 261 1
= 27694 5
imp 27695 89
all 27696
imp 27697 89
imp 27698 22534
imp 27693 27699
spec 22547 304 22548
spec 27700 0 27701
= 304 304
spec 27687 252 1760
mp 27703 27704 13668
intro 27705
mp 27689 27702 27706
= 304 0
= 251 1
imp 27709 27698
spec 125 304 1760
spec 27710 0 27711
subst 27709 246 0 14681 1760
mp 27708 27712 27713
mp 27686 27707 27714
mp 27673 27681 27715
spec 112 250 1760
mp 27669 27716 27717
mp 27664 27665 27718
mp 306 1760 27719
= 2 250
imp 27721 89
all 27722
imp 27723 89
= 8 249
imp 27725 89
all 27726
imp 27727 89
imp 27728 23016
imp 22292 27729
spec 229 252 1760
spec 27730 0 27731
= 881 251
imp 27733 89
all 27734
imp 27735 89
= 971 261
imp 27737 89
all 27738
imp 27739 89
imp 27698 22292
imp 27740 27741
spec 23510 304 23511
spec 27742 0 27743
+ 252 250
= 27745 304
spec 27734 250 1760
= 1 251
+ 1 249
= 971 27749
spec 15 250 1760
spec 27750 252 27751
subst 27748 304 27745 27752 13668
mp 27746 27747 27753
intro 27754
mp 27736 27744 27755
mp 27686 27756 27714
mp 23392 27732 27757
spec 112 252 1760
mp 27724 27758 27759
mp 292 18967 27760
mp 206 27720 27761
intro 27762
intro 27763
gen 27764
gen 27765
mp 311 27663 27766
intro 27767
spec 294 1 1760
mp 207 27769 1760
mp 292 27770 1760
intro 27771
dne 27772
mp 206 1760 27773
intro 27774
mp 206 1760 1760
intro 27776
mp 207 27775 27777
intro 27778
dne 27779
intro 27780
gen 27781
mp 303 27768 27782
intro 27783
= 250 208
imp 27785 89
all 27786
spec 213 252 1760
mp 293 27788 27770
* 727 208
= 27790 15832
* 3387 208
= 27792 15835
imp 27793 3405
* 3349 208
= 27795 236
= 3349 5
imp 27796 27797
all 27798
spec 244 727 1760
spec 27799 249 27800
spec 27794 1 27801
* 3387 1
= 27803 15848
* 3387 249
= 27805 1
* 15777 15777
+ 27807 16566
* 1324 1324
+ 27809 16567
= 27810 1
subst 18850 18780 8603 18848 18851
subst 27811 13523 8603 27812 1760
* 5 15770
+ 16511 27814
= 1 27810
+ 27814 16511
* 17 2168
* 17 27818
+ 27819 1
+ 1 27819
= 27820 27821
spec 15 27814 1760
spec 27822 16511 27823
+ 27814 16566
+ 27819 16567
= 27826 27820
refl 27825
law 27828
subst 27827 16566 16511 16590 27829
+ 1 16567
= 27810 27831
= 27809 1
* 5 15778
* 529 1324
* 17 27835
= 27836 70
= 27835 1
* 15777 142
spec 16133 142 16134
* 1422 529
= 27841 2755
refl 15787
law 27843
subst 27842 556 15777 16137 27844
= 1 27841
spec 17333 142 17334
subst 27846 15787 15778 27847 27844
subst 27838 15787 27839 27845 27848
subst 27838 27839 15770 27840 27849
refl 27834
law 27851
subst 27837 15778 15770 27850 27852
spec 16133 15777 16134
subst 27833 27834 27814 27853 27854
refl 27808
law 27856
subst 27832 27807 27814 27855 27857
subst 27811 27825 27817 27830 27858
subst 27811 27817 27815 27824 27859
subst 27816 27808 27815 27860 27857
+ 260 726
* 27862 250
* 3391 249
= 27864 1
* 726 250
+ 18635 27866
* 726 249
* 2168 249
+ 27868 27869
= 27870 1
+ 16511 27866
* 17 726
* 17 27873
+ 27874 27869
+ 27874 1
= 27875 27876
= 27869 1
* 5 15777
* 142 27879
* 17 1324
* 529 27881
= 27882 1
* 556 15777
* 1422 1324
= 27885 14953
refl 27884
law 27887
subst 27886 556 15777 16137 27888
= 1 27885
spec 17333 15777 17334
subst 27890 27884 27880 27891 27888
subst 27883 27884 27807 27889 27892
subst 27883 27807 27834 27854 27893
subst 27883 27834 27814 27853 27894
* 142 250
* 142 27896
* 529 249
* 529 27898
= 27899 533
= 27898 1
* 5 556
* 17 1422
= 27903 70
refl 27902
law 27905
subst 27904 556 15777 16137 27906
* 15777 5
spec 16133 5 16134
* 556 5
* 1422 17
= 27911 265
refl 27910
law 27913
subst 27912 556 15777 16137 27914
= 1 27911
spec 17333 5 17334
subst 27916 27910 27896 27917 27914
subst 27901 27910 27908 27915 27918
subst 27901 27908 27902 27909 27919
subst 27901 27902 27879 27907 27920
refl 27897
law 27922
subst 27900 27896 27879 27921 27923
* 529 533
= 3623 27925
spec 15891 142 15892
spec 27926 250 27927
subst 27878 27897 27880 27924 27928
subst 27878 27880 27814 27895 27929
refl 27872
law 27931
subst 27877 27866 27814 27930 27932
+ 1 27869
= 27870 27934
= 27868 1
* 142 15861
= 27937 1
* 161 1329
= 27939 17005
refl 18708
law 27941
subst 27940 163 3636 4043 27942
= 1 27939
spec 16554 3636 16555
subst 27944 18708 18685 27945 27942
subst 27938 18708 16566 27943 27946
subst 27938 16566 16570 16589 27947
subst 27938 16570 16511 16588 27948
* 142 15858
= 27950 558
refl 18721
law 27952
subst 27951 16478 16515 16560 27953
= 18883 15582
spec 15797 127 15798
spec 27955 250 27956
subst 27936 18721 18685 27954 27957
subst 27936 18685 16511 27949 27958
refl 27867
law 27960
subst 27935 18635 16511 27959 27961
subst 27871 27872 27815 27933 27962
* 3391 1
+ 18883 3623
= 27964 27965
* 6331 1
+ 3623 59
= 27967 27968
all 27969
spec 80 260 1760
spec 27970 726 27971
spec 27966 250 27972
subst 27865 27867 27815 27963 27973
= 27805 18679
+ 1 2168
= 3301 27976
spec 15 726 1760
spec 27977 260 27978
* 727 250
refl 27980
law 27981
subst 27975 727 27862 27979 27982
subst 27806 27863 27815 27974 27983
subst 27806 27815 27808 27861 27984
subst 27806 27808 8603 27813 27985
subst 27804 250 208 1760 27986
mp 27791 27802 27987
mp 728 1760 27988
intro 27989
gen 27990
mp 27787 27789 27991
intro 27992
dne 27993
intro 27994
intro 27995
gen 27996
gen 27997
gen 27998
gen 27999
mp 301 27784 28000
intro 28001
= 0 252
= 275 250
imp 28004 89
all 28005
imp 28006 89
spec 2027 252 2028
spec 290 1 1760
spec 289 1 28009
mp 283 28010 21116
mp 283 28011 21116
mp 28007 28008 28012
subst 13405 252 0 1760 13408
mp 28003 28013 28014
intro 28015
intro 28016
gen 28017
mp 295 28002 28018
intro 28019
+ 861 1
= 28021 69
imp 28022 89
all 28023
imp 28024 89
= 28021 5
imp 28026 89
all 28027
imp 28028 89
imp 28029 283
imp 865 28030
spec 15733 861 15734
spec 28031 59 28032
= 51 861
imp 381 283
spec 125 51 1760
spec 28035 861 28036
mp 28034 28037 16810
mp 865 28033 28038
= 28021 163
imp 28040 89
all 28041
imp 28042 89
imp 283 28043
imp 455 28044
= 15709 556
imp 28046 89
all 28047
imp 28048 89
imp 123 28049
imp 1248 28050
all 28051
spec 15724 5 15725
spec 28052 51 28053
spec 28045 1 28054
mp 279 28055 1760
mp 283 28056 1760
mp 28025 28039 28057
intro 28058
intro 28059
gen 28060
gen 28061
mp 291 28020 28062
intro 28063
= 27808 1
* 252 261
* 250 727
= 28067 1
* 252 250
* 250 249
= 28070 1
= 1 13523
refl 268
law 28073
subst 28072 268 13428 13525 28074
* 5 59
= 18357 28076
spec 85 1 13445
spec 28077 250 28078
subst 28071 13428 268 28075 28079
= 18357 28070
refl 28069
law 28082
subst 28081 250 261 18411 28083
subst 28068 28069 268 28080 28084
* 1 15767
+ 18680 28086
= 1 28067
+ 249 260
* 252 28089
* 250 27862
= 28091 1
* 252 249
* 252 260
+ 28093 28094
* 250 260
* 250 726
+ 28096 28097
= 28098 1
+ 18680 28094
+ 16511 28097
+ 16511 1
= 28101 28102
spec 28077 260 28078
refl 28100
law 28105
subst 28103 28094 28086 28104 28106
+ 1 28097
= 28098 28108
spec 28077 249 28078
refl 28095
law 28111
subst 28109 28093 18680 28110 28112
subst 28099 28100 28087 28107 28113
* 250 6470
+ 28096 18357
= 28115 28116
* 249 8
* 249 5
+ 28119 788
= 28118 28120
all 28121
spec 74 252 1760
spec 28122 249 28123
spec 28117 260 28124
subst 28092 28095 28087 28114 28125
= 28067 18357
spec 6247 249 6248
refl 28066
law 28129
subst 28127 261 28089 28128 28130
subst 28068 28090 28087 28126 28131
subst 28088 28066 28087 28132 28130
+ 28086 18680
+ 27814 1
+ 1 27814
= 28135 28136
spec 15 28086 1760
spec 28137 18680 28138
+ 28086 266
= 27825 28135
refl 28140
law 28142
subst 28141 266 18680 18752 28143
+ 1 16566
= 27808 28145
= 27807 1
* 1 15776
= 27834 59
refl 28148
law 28150
subst 28149 15776 15767 15803 28151
spec 15783 263 15784
subst 28147 28148 28086 28152 28153
refl 267
law 28155
subst 28146 264 28086 28154 28156
subst 28065 28140 28134 28144 28157
subst 28065 28134 28087 28139 28158
subst 28065 28087 28066 28133 28159
subst 28065 28066 268 28085 28160
intro 28161
gen 28162
gen 28163
gen 28164
gen 28165
mp 274 28064 28166
intro 28167
= 28089 1
= 1 261
+ 1 260
= 6470 28171
spec 15 249 1760
spec 28172 250 28173
refl 251
law 28175
subst 28170 251 254 28174 28176
subst 28169 251 252 1760 28177
intro 28178
gen 28179
gen 28180
gen 28181
mp 259 28168 28182
intro 28183
= 247 1
+ 0 246
= 28186 2
refl 28186
law 28188
subst 28187 246 0 14681 28189
+ 1 246
= 247 28191
refl 247
law 28193
subst 28192 246 0 14681 28194
subst 28185 28186 23707 28190 28195
subst 28185 23707 0 23709 28196
subst 28185 0 246 16849 28197
mp 248 28184 28198
intro 28199
= 236 235
= 235 19444
imp 28202 19734
imp 22554 28203
= 19444 236
imp 28205 1204
imp 23918 28206
all 28207
spec 241 5 1760
spec 28208 17 28209
spec 28204 1 28210
mp 1282 28211 22589
* 127 6
= 1 28213
refl 235
law 28215
subst 28214 235 236 1760 28216
mp 28201 28212 28217
subst 1011 5 17 28218 1980
mp 37 1760 28219
intro 28220
= 19444 235
= 127 17
imp 28222 28223
imp 147 28224
* 142 208
= 28226 236
imp 28227 20316
imp 15638 28228
all 28229
spec 241 17 1760
spec 28230 5 28231
spec 28225 1 28232
mp 132 28233 1760
mp 237 28234 1760
mp 37 1760 28235
intro 28236
mp 22584 28221 28237
intro 28238
dne 28239
intro 28240
gen 28241
gen 28242
gen 28243
mp 245 28200 28244
intro 28245
= 23610 0
= 142 143
= 1 23265
refl 20053
law 28250
subst 28249 20053 127 20055 28251
subst 28248 0 1 2002 28252
subst 26206 128 17 1760 28253
intro 28254
= 26801 0
+ 3635 1
= 28257 0
imp 28258 206
spec 233 64 1760
spec 28259 1 28260
+ 3635 5
= 28262 1
* 5 183
= 1 28264
mulS 1 5
law 28266
refl 23610
law 28268
subst 28265 23610 26801 28267 28269
subst 28263 23610 0 1760 28270
mp 28256 28261 28271
mp 206 28255 28272
intro 28273
+ 28213 23610
+ 28213 0
= 28275 28276
+ 1 28264
= 28278 2493
= 28264 0
imp 28279 28280
* 17 412
+ 1 28282
= 28283 13
= 28282 5
imp 28284 28285
all 28286
spec 46 23610 1760
spec 28287 0 28288
spec 28281 28213 28289
* 142 183
+ 28291 28264
= 28292 1
* 128 6
* 2809 183
= 28295 1
* 17 6
* 127 183
= 28298 1
+ 28291 0
= 1 28300
add0 28213
law 28302
refl 28276
law 28304
subst 28301 28276 28213 28303 28305
= 1 28291
refl 28213
law 28308
subst 28307 28213 28297 1760 28309
subst 28299 28213 28276 28306 28310
* 1 183
= 28295 28312
refl 28294
law 28314
subst 28313 128 17 1760 28315
subst 28296 28297 28276 28311 28316
+ 3636 127
+ 64 28318
+ 1 28319
= 1 28295
* 13664 3126
* 25360 24088
= 28323 1
+ 1 64
+ 28325 28318
+ 5 3635
+ 28327 1
+ 5 28257
= 28328 28329
spec 22 64 26949
spec 28330 28318 28331
* 1 3126
* 127 3126
+ 28333 28334
* 5 24088
* 142 24088
+ 28336 28337
= 28338 1
+ 28325 28334
+ 28327 28337
= 28341 28328
= 28337 1
+ 127 3636
spec 2778 3636 2779
+ 1870 163
+ 1836 161
= 28347 1
+ 127 163
+ 142 161
= 28350 143
refl 28349
law 28352
subst 28351 163 3636 4043 28353
= 28347 4047
refl 28346
law 28356
subst 28355 1870 127 1872 28357
subst 28348 28349 28344 28354 28358
spec 7280 5 7281
subst 28343 28346 28344 28359 28360
subst 28343 28344 28318 28345 28361
refl 28340
law 28363
subst 28342 28334 28318 28362 28364
+ 1 28337
= 28338 28366
= 28336 1
+ 52 64
+ 3145 3635
+ 1 3635
= 28370 28371
refl 28369
law 28373
subst 28372 52 1 3151 28374
spec 3163 5 3165
subst 28368 28369 28325 28375 28376
refl 28335
law 28378
subst 28367 28333 28325 28377 28379
subst 28339 28340 28326 28365 28380
* 25360 1
+ 59 558
= 28382 28383
spec 79 127 27218
spec 28384 3126 28385
subst 28324 28335 28326 28381 28386
subst 28324 28326 28320 28332 28387
* 13664 6
* 25360 183
= 28390 28382
refl 28389
law 28392
subst 28391 6 3126 23979 28393
spec 2778 1 2779
subst 28313 128 13664 28395 28315
subst 28296 28389 28322 28394 28396
subst 28296 28322 28320 28388 28397
subst 28321 28294 28320 28398 28315
+ 28318 28325
+ 1329 142
+ 28401 28327
= 28402 1
+ 64 127
+ 1 28404
+ 3636 28405
+ 3635 142
+ 5 28407
+ 1329 28408
= 28409 1
+ 3636 28404
+ 1 28411
+ 1329 28407
+ 5 28413
= 28414 8
+ 1329 28257
+ 3635 3793
= 28416 28417
spec 4228 64 4229
spec 28418 127 28419
refl 28412
law 28421
subst 28415 28411 28319 28420 28422
+ 1329 8
+ 5 3793
= 28424 28425
spec 4228 1 4229
spec 28426 28404 28427
subst 28410 28412 28320 28423 28428
+ 127 28325
+ 3636 28430
+ 142 28327
+ 1329 28432
= 28433 3793
= 28432 1
+ 127 64
+ 1 28436
+ 142 3635
+ 5 28438
= 28439 8
spec 2778 64 2779
refl 28437
law 28442
subst 28440 28436 28404 28441 28443
spec 4811 1 4812
spec 2769 64 28445
subst 28435 28437 28405 28444 28446
refl 28431
law 28448
subst 28434 28430 28405 28447 28449
+ 28401 1
= 28451 4806
spec 6637 127 6638
spec 28452 28325 28453
subst 28403 28431 28406 28450 28454
subst 28403 28406 28320 28429 28455
+ 28318 23610
+ 28401 28264
= 28458 28451
= 28264 1
= 28264 59
subst 28461 6 3126 23979 28269
subst 28460 28333 28325 28377 28462
refl 28457
law 28464
subst 28459 23610 28325 28463 28465
= 28292 28278
= 28291 1
= 28291 558
subst 28469 6 3126 23979 28309
subst 28468 28334 28318 28362 28470
refl 28275
law 28472
subst 28467 28213 28318 28471 28473
subst 28293 28457 28400 28466 28474
subst 28293 28400 28320 28456 28475
subst 28293 28320 28294 28399 28476
subst 28293 28294 28276 28317 28477
mp 28277 28290 28478
mp 28247 28274 28479
mp 28223 1760 28480
intro 28481
gen 28482
mp 131 1760 28483
intro 28484
dne 28485
intro 28486
intro 28487
gen 28488
gen 28489
gen 28490
mp 242 28246 28491
intro 28492
+ 5 208
= 28494 0
= 208 0
imp 28495 28496
imp 232 28497
all 28498
= 2493 0
imp 28500 21158
ind 232
mp 28501 28502 21173
= 9 0
nz 8
law 28505
s 18
= 28507 1
+ 17 6
= 1 28509
addS 5 1
law 28511
refl 28494
law 28513
subst 28510 28494 9 28512 28514
subst 28508 28494 0 1760 28515
mp 28504 28506 28516
intro 28517
dne 28518
intro 28519
intro 28520
gen 28521
mp 28499 28503 28522
gen 28523
mp 234 28493 28524
intro 28525
spec 22420 1 22421
spec 15382 5 28527
imp 1206 15380
imp 136 28529
spec 225 5 1760
spec 28530 1 28531
mp 123 28532 1760
mp 202 28533 1760
mp 201 28528 28534
mp 219 28535 1760
mp 22856 22857 28536
intro 28537
dne 28538
intro 28539
intro 28540
gen 28541
gen 28542
mp 230 28526 28543
intro 28544
mp 207 26857 1760
spec 942 1 1760
+ 939 5
= 28548 1
= 28548 143
+ 51 13664
+ 127 208
+ 142 6
= 1 28553
= 28553 1
+ 142 3126
= 28556 1
+ 51 2809
= 28558 275
refl 4090
law 28560
subst 28559 128 13664 28395 28561
spec 7110 1 7111
subst 28557 4090 28551 28562 28563
= 28553 143
refl 28552
law 28566
subst 28565 208 275 22974 28567
subst 28555 4089 28551 28564 28568
subst 28554 28552 28551 28569 28567
+ 4087 1
+ 13594 5
= 28572 1
+ 13594 1
= 28574 7109
spec 3537 127 3538
spec 28575 1 28576
subst 28573 4090 28551 28562 28577
= 28548 13
refl 980
law 28580
subst 28579 412 4087 23277 28581
subst 28549 28571 28551 28578 28582
subst 28549 28551 28552 28570 28583
subst 28550 208 5 26558 28584
subst 28549 150 17 8114 28585
mp 15373 28547 28586
intro 28587
mp 944 1760 28588
intro 28589
gen 28590
mp 211 28546 28591
intro 28592
dne 28593
mp 15376 1760 28594
intro 28595
= 127 128
subst 28597 0 1 2002 25679
subst 15650 25 5 1760 28598
mp 37 1760 28599
intro 28600
dne 28601
mp 15376 1760 28602
intro 28603
mp 207 28596 28604
intro 28605
dne 28606
mp 15376 1760 28607
intro 28608
gen 28609
mp 122 1760 28610
intro 28611
dne 28612
intro 28613
intro 28614
gen 28615
gen 28616
mp 226 28545 28617
intro 28618
= 8 183
imp 28620 89
all 28621
imp 28622 89
imp 869 28623
all 28624
imp 221 28625
all 28626
imp 112 89
imp 28628 491
all 28629
ind 221
mp 112 1760 15388
intro 28632
dne 28633
intro 28634
gen 28635
mp 28630 28631 28636
= 8 939
imp 28638 89
all 28639
imp 28640 89
spec 190 1 1760
spec 189 17 28642
spec 22586 1 1760
imp 15493 20525
spec 190 17 1760
spec 28645 1 28646
mp 136 28647 1760
subst 20501 208 5 26558 28648
mp 15376 1760 28649
intro 28650
mp 3269 28644 28651
mp 1960 28643 28652
subst 28641 208 5 26558 28653
mp 19602 1760 28654
intro 28655
gen 28656
mp 211 28546 28657
intro 28658
dne 28659
mp 28623 1760 28660
intro 28661
spec 112 6 1760
subst 23478 0 1 2002 28663
mp 28623 1760 28664
intro 28665
mp 207 28662 28666
intro 28667
dne 28668
intro 28669
gen 28670
intro 28671
gen 28672
mp 28627 28637 28673
mp 222 28619 28674
intro 28675
imp 28496 89
= 6 208
imp 28678 89
all 28679
imp 28680 89
imp 28677 28681
imp 213 28682
all 28683
imp 21158 89
= 0 208
imp 28686 89
all 28687
imp 28688 89
imp 28685 28689
ind 213
mp 21158 1760 15604
intro 28692
dne 28693
intro 28694
mp 28690 28691 28695
= 208 208
spec 28679 1 1760
refl 208
law 28699
mp 28697 28698 28700
intro 28701
intro 28702
intro 28703
gen 28704
mp 28684 28696 28705
mp 214 28676 28706
intro 28707
mp 201 28528 1760
spec 125 1 1760
spec 124 5 28710
subst 1011 5 1 1760 1980
mp 807 28711 28712
mp 219 28709 28713
mp 22856 22857 28714
intro 28715
intro 28716
gen 28717
gen 28718
mp 205 28708 28719
intro 28720
nz 1
law 28722
= 28494 16967
+ 1 6
= 28725 2493
= 6 0
imp 28726 28727
+ 1 183
= 28729 13
= 183 5
imp 28730 28731
all 28732
spec 46 208 1760
spec 28733 0 28734
spec 28728 5 28735
= 28509 1
+ 183 5
= 28738 1
subst 28739 5 16967 25771 1760
+ 51 13
= 1 28738
+ 24088 5
= 28743 1
+ 51 18
= 28745 275
refl 3535
law 28747
subst 28746 8 13 16964 28748
+ 24088 1
= 28750 7093
spec 3537 5 3538
spec 28751 1 28752
subst 28744 3535 28741 28749 28753
= 28738 13
refl 7
law 28756
subst 28755 6 3126 23979 28757
subst 28739 3534 28741 28754 28758
subst 28742 7 28741 28759 28757
+ 17 3126
= 28761 1
spec 7094 1 7099
subst 28762 3535 28741 28749 28763
= 28509 25
subst 28765 208 275 22974 28514
subst 28737 27270 28741 28764 28766
subst 28737 28741 7 28760 28767
subst 28737 7 16967 28740 28768
mp 28724 28736 28769
mp 28496 28723 28770
mp 89 1760 28771
intro 28772
gen 28773
mp 194 1760 28774
intro 28775
dne 28776
intro 28777
gen 28778
mp 197 28721 28779
intro 28780
spec 20555 1 1760
= 14319 208
subst 1011 5 25 25652 1980
= 14319 1
+ 51 42
s 25
= 1 14320
= 14320 1
+ 42 51
+ 622 51
= 28791 1
+ 1 24088
spec 27271 17 27273
+ 1 23905
+ 5 4094
= 28796 8
spec 25029 51 25030
refl 28795
law 28799
subst 28797 23905 24088 28798 28800
= 25452 7095
spec 22 17 26949
spec 28802 51 28803
subst 28792 28795 28793 28801 28804
subst 28792 28793 28786 28794 28805
s 42
= 1 28791
+ 42 0
s 28809
+ 622 0
s 28811
= 28812 208
add0 42
law 28814
refl 28810
law 28816
subst 28813 28809 42 28815 28817
addS 42 0
law 28819
subst 28792 28810 28807 28818 28820
refl 28790
law 28822
subst 28808 28790 28807 28821 28823
= 14320 208
refl 28787
law 28826
subst 28825 25 42 25031 28827
subst 28789 28807 28790 28824 28828
subst 28789 28790 28786 28806 28829
subst 28788 28787 28786 28830 28827
+ 4087 5
= 28832 1
+ 51 150
= 28834 275
refl 7093
law 28836
subst 28835 25 42 25031 28837
= 28571 4090
spec 3537 17 3538
spec 28839 1 28840
subst 28833 7093 28786 28838 28841
= 14319 13
= 412 1
= 1 4094
= 4094 1
= 23264 208
refl 23968
law 28848
subst 28847 23967 17 25678 28849
addS 17 0
law 28851
subst 28846 23968 183 28850 28852
refl 23905
law 28854
subst 28845 23905 183 28853 28855
subst 28844 23905 24088 28798 28856
refl 184
law 28858
subst 28843 183 24088 28857 28859
subst 28785 28750 28786 28842 28860
subst 28785 28786 28787 28831 28861
subst 28783 25 5 28784 28862
mp 185 28782 28863
intro 28864
mp 20557 1760 28865
intro 28866
gen 28867
mp 122 1760 28868
intro 28869
dne 28870
intro 28871
gen 28872
gen 28873
mp 191 28781 28874
intro 28875
spec 145 1 1760
+ 128 5
= 28878 18
= 2810 128
= 2809 127
imp 28880 28881
= 25575 8
= 2180 5
imp 28883 28884
all 28885
spec 40 128 1760
spec 28886 17 28887
spec 28882 5 28888
+ 2809 17
= 28890 1
+ 1 622
+ 148 5
= 1 28893
= 28893 1
+ 528 5
= 28896 1
+ 5 13664
spec 7097 1 7098
spec 32 127 28899
+ 17 2809
= 28901 25
refl 7095
law 28903
subst 28902 128 13664 28395 28904
spec 8040 1 8041
subst 28897 7095 28898 28905 28906
subst 28897 28898 28892 28900 28907
= 28893 13
refl 174
law 28910
subst 28909 150 622 7141 28911
subst 28895 25452 28892 28908 28912
subst 28894 174 28892 28913 28911
+ 13664 5
+ 25360 17
= 28916 1
+ 1 150
+ 5 148
= 28919 8
refl 28918
law 28921
subst 28920 150 622 7141 28922
+ 25360 1
= 28924 2768
spec 22 127 26949
spec 28925 5 28926
subst 28917 28918 28892 28923 28927
= 28890 42
refl 28878
law 28930
subst 28929 128 13664 28395 28931
subst 28891 28915 28892 28928 28932
subst 28891 28892 174 28914 28933
subst 28891 174 18 1760 28934
mp 28879 28889 28935
mp 129 28877 28936
intro 28937
mp 147 1760 28938
intro 28939
gen 28940
mp 177 1760 28941
intro 28942
dne 28943
intro 28944
gen 28945
gen 28946
gen 28947
mp 182 28876 28948
intro 28949
= 23179 161
imp 28951 89
all 28952
imp 28953 89
= 23191 1419
imp 28955 89
all 28956
imp 28957 89
+ 3636 558
+ 1419 28959
= 28960 161
spec 28956 28959 1760
+ 1329 64
+ 9046 28963
= 28964 263
= 1 2199
refl 6366
law 28967
subst 28966 6366 142 1760 28968
subst 2342 142 6366 28969 13079
* 2199 5
+ 1329 28971
+ 9046 28972
* 2199 1
= 28973 28974
= 1 2809
refl 128
law 28977
subst 28976 128 17 1760 28978
subst 450 17 128 28979 8113
= 28973 1
+ 3636 3825
+ 2755 28982
+ 64 28983
* 6366 128
* 2199 2809
= 1 28986
= 28986 1
* 25367 13664
+ 17 688
* 28990 25360
= 28991 1
+ 64 3636
+ 2755 3825
+ 28993 28994
+ 3635 1329
+ 2762 8656
+ 28996 28997
= 28998 1
+ 3636 28994
+ 64 29000
+ 1329 28997
+ 3635 29002
= 29003 28257
+ 1329 2763
+ 2762 3793
= 29005 29006
spec 4228 2755 4229
spec 29007 3825 29008
refl 29001
law 29010
subst 29004 29000 28983 29009 29011
+ 28996 1
= 29013 28417
+ 1334 5
+ 29015 1
+ 1334 8
= 29016 29017
all 29018
spec 23 64 1760
spec 29019 3636 29020
spec 29014 28994 29021
subst 28999 29001 28984 29012 29022
* 5 13664
* 529 13664
+ 29024 29025
* 17 25360
* 688 25360
+ 29027 29028
= 29029 1
+ 28993 29025
+ 28996 29028
= 29032 29013
= 29028 1
+ 533 1419
+ 689 9046
= 29036 1
+ 2755 1419
+ 2762 9046
= 29039 2763
refl 29038
law 29041
subst 29040 1419 3825 9052 29042
= 29036 9056
refl 29035
law 29045
subst 29044 533 2755 2785 29046
subst 29037 29038 28994 29043 29047
spec 12243 1 12244
spec 8250 127 29049
subst 29034 29035 28994 29048 29050
refl 29031
law 29052
subst 29033 29025 28994 29051 29053
+ 1 29028
= 29029 29055
= 29027 1
+ 59 3636
+ 69 1329
= 29059 17466
refl 29058
law 29061
subst 29060 59 64 13453 29062
spec 3233 1 3234
spec 72 127 29064
subst 29057 29058 28993 29063 29065
refl 29026
law 29067
subst 29056 29024 28993 29066 29068
subst 29030 29031 28995 29054 29069
* 28990 1
+ 70 691
= 29071 29072
spec 4005 529 4006
spec 29073 13664 29074
subst 28992 29026 28995 29070 29075
subst 28992 28995 28984 29023 29076
* 25367 128
* 28990 2809
= 29079 29071
refl 29078
law 29081
subst 29080 128 13664 28395 29082
* 1 2809
= 28986 29084
spec 9109 5 9110
refl 28985
law 29087
subst 29085 6366 25367 29086 29088
subst 28988 29078 28989 29083 29089
subst 28988 28989 28984 29077 29090
subst 28987 28985 28984 29091 29088
+ 2755 3636
+ 64 29093
+ 3825 29094
+ 2762 1329
+ 3635 29096
+ 8656 29097
= 29098 1
+ 3825 29093
+ 64 29100
+ 8656 29096
+ 3635 29102
= 29103 28257
= 29102 1
+ 3825 3636
+ 2755 29106
+ 8656 1329
+ 2762 29108
= 29109 2763
spec 17649 3636 17650
refl 29107
law 29112
subst 29110 29106 28982 29111 29113
+ 8656 2763
+ 2762 8787
= 29115 29116
spec 9248 2755 9249
spec 29117 3636 29118
subst 29105 29107 28983 29114 29119
refl 29101
law 29121
subst 29104 29100 28983 29120 29122
+ 8656 28257
+ 3635 8787
= 29124 29125
spec 9248 64 9249
spec 29126 29093 29127
subst 29099 29101 28984 29123 29128
+ 3636 7053
+ 3825 29130
+ 8656 28972
= 29132 8787
= 28972 1
+ 64 2755
+ 3636 29135
+ 3635 2762
+ 1329 29137
= 29138 1
+ 3636 2755
+ 64 29140
+ 1329 2762
+ 3635 29142
= 29143 28257
spec 17467 2755 17468
refl 29141
law 29146
subst 29144 29140 29093 29145 29147
spec 28418 2755 28419
subst 29139 29141 29094 29148 29149
= 28972 3793
= 28971 1
* 25367 1
* 28990 5
= 29154 1
+ 59 533
+ 69 689
= 29157 1
+ 64 533
+ 3635 689
= 29160 28257
refl 29159
law 29162
subst 29161 533 2755 2785 29163
= 29157 2823
refl 29156
law 29166
subst 29165 59 64 13453 29167
subst 29158 29159 29135 29164 29168
spec 29073 1 29074
subst 29155 29156 29135 29169 29170
= 28971 64
refl 7053
law 29173
subst 29172 6366 25367 29086 29174
subst 29152 29153 29135 29171 29175
refl 29130
law 29177
subst 29151 7053 29135 29176 29178
subst 29134 29136 29094 29150 29179
refl 29131
law 29181
subst 29133 29130 29094 29180 29182
+ 1 28972
= 28973 29184
+ 1419 29130
refl 29186
law 29187
subst 29185 1419 3825 9052 29188
subst 28981 29131 29095 29183 29189
subst 28981 29095 28984 29129 29190
subst 28981 28984 28985 29092 29191
subst 28975 128 17 28980 29192
subst 28965 6366 142 28970 29193
mp 28961 28962 29194
intro 29195
mp 28958 1760 29196
intro 29197
gen 29198
mp 131 1760 29199
intro 29200
dne 29201
mp 28954 1760 29202
intro 29203
gen 29204
mp 146 1760 29205
intro 29206
dne 29207
intro 29208
intro 29209
gen 29210
gen 29211
gen 29212
gen 29213
mp 173 28950 29214
intro 29215
+ 709 1
= 29217 148
imp 29218 89
all 29219
imp 29220 89
+ 9581 1
= 29222 709
imp 29223 89
all 29224
imp 29225 89
+ 709 8
= 29227 148
spec 29224 8 1760
+ 9581 18
= 29230 13664
= 29230 25583
= 29230 1
+ 5 2837
+ 1 29234
+ 6366 128
+ 2199 2809
= 1 29237
= 29237 1
+ 25367 13664
+ 28990 25360
= 29241 1
+ 1 2837
+ 5 29243
spec 32 2837 28899
+ 529 13664
+ 5 29246
+ 688 25360
+ 17 29248
= 29249 25
= 29248 1
+ 1 709
+ 5 9581
= 29253 8
refl 29252
law 29255
subst 29254 709 2837 12118 29256
spec 9816 1 9817
spec 9098 127 29258
subst 29251 29252 29243 29257 29259
refl 29247
law 29261
subst 29250 29246 29243 29260 29262
+ 28990 1
+ 17 2997
= 29264 29265
spec 3689 529 3690
spec 29266 13664 29267
subst 29242 29247 29244 29263 29268
subst 29242 29244 29235 29245 29269
+ 25367 128
+ 28990 2809
= 29272 29264
refl 29271
law 29274
subst 29273 128 13664 28395 29275
+ 1 2809
= 29237 29277
refl 29236
law 29279
subst 29278 6366 25367 29086 29280
subst 29239 29271 29240 29276 29281
subst 29239 29240 29235 29270 29282
subst 29238 29236 29235 29283 29280
+ 2837 13
+ 12993 25433
= 29286 1
+ 1 25367
+ 127 29288
+ 5 28990
+ 142 29290
= 29291 1
+ 127 25367
+ 1 29293
+ 142 28990
+ 5 29295
= 29296 8
spec 4879 529 4880
refl 29294
law 29299
subst 29297 29293 29234 29298 29300
spec 2769 25367 28445
subst 29292 29294 29235 29301 29302
+ 529 13
+ 127 29304
+ 688 25433
+ 142 29306
= 29307 143
= 29306 1
+ 1 6366
+ 5 2199
= 29311 8
refl 29310
law 29313
subst 29312 6366 25367 29086 29314
spec 9098 5 29258
subst 29309 29310 29288 29315 29316
refl 29305
law 29318
subst 29308 29304 29288 29317 29319
spec 13007 13 13008
subst 29287 29305 29289 29320 29321
subst 29287 29289 29235 29303 29322
+ 2837 8
+ 12993 18
= 29325 13006
refl 29324
law 29327
subst 29326 8 13 16964 29328
+ 1 18
= 29230 29330
refl 29227
law 29332
subst 29331 709 2837 12118 29333
subst 29233 29324 29285 29329 29334
subst 29233 29285 29235 29323 29335
subst 29233 29235 29236 29284 29336
subst 29232 128 17 28980 29337
subst 29231 6366 142 28970 29338
mp 29228 29229 29339
intro 29340
mp 29226 1760 29341
intro 29342
gen 29343
mp 131 1760 29344
intro 29345
dne 29346
mp 29221 1760 29347
intro 29348
gen 29349
mp 146 1760 29350
intro 29351
dne 29352
intro 29353
intro 29354
gen 29355
gen 29356
gen 29357
gen 29358
mp 160 29216 29359
intro 29360
= 2767 17
spec 20543 8 1760
+ 529 18
= 29364 1
= 29364 13
= 1 2180
refl 2809
law 29368
subst 29367 2809 127 1760 29369
subst 2392 127 2809 29370 13796
+ 1 25360
+ 2180 5
= 1 29373
= 29373 1
+ 24453 5
= 29376 1
+ 5 2777
spec 32 142 28899
+ 17 6366
= 29380 25
spec 2856 1 2857
refl 2768
law 29383
subst 29381 143 2777 29382 29384
+ 17 2854
= 25472 29386
spec 3689 142 3690
spec 29387 1 29388
subst 29377 2768 29378 29385 29389
subst 29377 29378 29372 29379 29390
= 29373 13
spec 2856 5 2857
refl 2810
law 29394
subst 29392 2809 25360 29393 29395
subst 29375 28924 29372 29391 29396
subst 29374 2810 29372 29397 29395
+ 142 13
+ 529 25433
= 29400 1
+ 5 2180
= 29402 8
refl 29277
law 29404
subst 29403 2809 25360 29393 29405
spec 9099 1 9100
spec 4810 5 29407
subst 29401 29277 29372 29406 29408
= 29364 2854
refl 2767
law 29411
subst 29410 8 13 16964 29412
subst 29365 29399 29372 29409 29413
subst 29365 29372 2810 29398 29414
subst 29366 2809 127 29371 29415
subst 29365 128 17 28980 29416
mp 29362 29363 29417
intro 29418
mp 20545 1760 29419
intro 29420
gen 29421
mp 131 1760 29422
intro 29423
dne 29424
mp 23918 1760 29425
intro 29426
gen 29427
mp 131 1760 29428
intro 29429
dne 29430
intro 29431
intro 29432
gen 29433
gen 29434
gen 29435
mp 141 29361 29436
intro 29437
= 16967 1
spec 121 0 1760
= 23967 1
subst 29441 5 1 1760 16969
mp 29439 29440 29442
intro 29443
intro 29444
gen 29445
gen 29446
mp 126 29438 29447
intro 29448
= 4106 208
spec 115 51 1760
= 1 6
subst 29452 208 275 22974 28700
subst 22952 275 208 29453 22949
mp 29450 29451 29454
intro 29455
gen 29456
mp 118 29449 29457
intro 29458
spec 110 1 1760
mp 3 29460 16944
intro 29461
gen 29462
mp 113 29459 29463
intro 29464
= 2493 1
spec 105 0 1760
mp 29466 29467 22957
intro 29468
gen 29469
mp 108 29465 29470
intro 29471
= 27323 0
spec 100 0 1760
mul0 1
law 29475
mp 29473 29474 29476
intro 29477
gen 29478
mp 103 29472 29479
intro 29480
spec 95 1 1760
mp 56 29482 3115
intro 29483
gen 29484
mp 98 29481 29485
intro 29486
spec 90 51 1760
mp 53 29488 3151
intro 29489
gen 29490
mp 93 29487 29491
intro 29492
* 69 208
* 17 236
= 29494 29495
imp 84 29496
all 29497
* 59 0
* 5 27323
= 29499 29500
ind 84
* 69 0
= 29503 1
= 18607 70
= 1 18963
refl 27323
law 29507
subst 29506 27323 0 29476 29508
refl 18963
law 29510
subst 29505 0 27323 29509 29511
= 1 18607
subst 29513 18963 0 18971 29511
subst 347 18963 29500 29512 29514
mul0 59
law 29516
subst 29504 0 29500 29515 29517
mp 29501 29502 29518
* 1137 6
= 29520 1
+ 82 69
* 1137 5
+ 29523 1137
= 29524 1
+ 83 69
* 127 69
+ 29527 1137
= 29528 1
+ 59 5
* 17 29530
+ 69 17
* 127 29532
= 29533 456
= 1 28297
mulS 5 1
law 29536
refl 236
law 29538
subst 29535 236 29530 29537 29539
refl 29531
law 29541
subst 29534 29530 236 29540 29542
= 1 29533
* 127 435
+ 29527 456
= 29545 29546
spec 15055 59 15056
spec 29547 5 29548
subst 29544 29531 29526 29549 29542
subst 29529 29531 29495 29543 29550
+ 1 1137
= 29524 29552
refl 29522
law 29554
subst 29553 82 83 1760 29555
subst 29525 29526 29495 29551 29556
mulS 69 1
law 29558
subst 29521 29522 29495 29557 29559
intro 29560
gen 29561
mp 29498 29519 29562
gen 29563
gen 29564
mp 87 29493 29565
intro 29566
* 588 5
= 29568 1
* 1 18
* 5 588
= 29571 1
+ 265 64
+ 3636 3635
= 29574 1
+ 70 64
+ 163 3635
= 29577 20004
spec 66 1 1760
spec 65 5 29579
refl 29576
law 29581
subst 29578 64 59 29580 29582
= 29574 28371
spec 65 17 29579
refl 29573
law 29586
subst 29584 265 70 29585 29587
subst 29575 29576 77 29583 29588
* 5 128
+ 3636 59
= 29590 29591
spec 73 17 3164
spec 29592 5 29593
subst 29572 29573 77 29589 29594
* 588 1
* 1 588
= 29596 29597
spec 66 18 1760
spec 29598 1 29599
subst 29569 29570 77 29595 29600
gen 29601
gen 29602
gen 29603
mp 81 29567 29604
intro 29605
* 17 28494
+ 69 235
= 29607 29608
imp 72 29609
all 29610
* 5 2493
+ 59 18963
= 29612 29613
ind 72
* 17 16967
= 29616 1
+ 59 0
+ 69 0
= 29619 435
refl 29618
law 29621
subst 29620 0 18963 29514 29622
= 1 29619
add0 59
law 29625
subst 29624 29618 59 29626 29622
subst 8556 29618 29613 29623 29627
= 29616 70
refl 29612
law 29630
subst 29629 2493 1 22957 29631
subst 29617 59 29613 29628 29632
mp 29614 29615 29633
* 127 28509
= 29635 1
* 17 9
* 127 28507
= 29638 1
+ 68 17
* 127 18
+ 29641 127
= 29642 1
+ 71 17
+ 1137 163
+ 29645 127
= 29646 1
+ 70 17
+ 69 29648
+ 163 127
+ 1137 29650
= 29651 1138
mulS 17 1
law 29653
subst 28214 235 29648 29654 28216
refl 29649
law 29656
subst 29652 29648 235 29655 29657
+ 29645 1
+ 1137 20004
= 29659 29660
+ 20297 1
+ 1189 8
= 29662 29663
all 29664
spec 23 69 1760
spec 29665 70 29666
spec 29661 17 29667
subst 29647 29649 29608 29658 29668
= 29642 13664
refl 29640
law 29671
subst 29670 68 71 1760 29672
subst 29643 29644 29608 29669 29673
mulS 17 8
law 29675
subst 29639 29640 29608 29674 29676
= 29635 456
refl 29607
law 29679
subst 29678 28494 9 28512 29680
subst 29636 29637 29608 29677 29681
intro 29682
gen 29683
mp 29611 29634 29684
gen 29685
gen 29686
mp 75 29606 29687
intro 29688
* 208 5
= 236 29690
imp 65 29691
all 29692
= 27323 48
ind 65
subst 23857 48 0 16973 23859
subst 18964 0 48 29696 29476
mp 29694 29695 29697
= 28297 1
= 29532 1
+ 64 5
* 6 17
= 1 29702
spec 62 1 1760
spec 61 5 29704
refl 29690
law 29706
subst 29703 29690 29701 29705 29707
= 29532 42
refl 29530
law 29710
subst 29709 59 64 1760 29711
subst 29700 29701 29690 29708 29712
subst 29699 29530 29690 29713 29537
intro 29714
gen 29715
mp 29693 29698 29716
gen 29717
mp 67 29689 29718
intro 29719
* 6 208
+ 236 208
= 29721 29722
imp 61 29723
all 29724
+ 27323 0
= 26684 29726
ind 61
= 26688 1
+ 18963 0
= 1 29730
add0 27323
law 29732
refl 29726
law 29734
subst 29731 29726 27323 29733 29735
subst 347 27323 29726 29736 29509
subst 29729 0 29726 29737 26692
mp 29727 29728 29738
* 183 6
= 29740 1
+ 20570 183
= 29742 1
+ 60 6
+ 69 5
+ 29745 183
= 29746 1
+ 60 5
s 29748
+ 29745 17
s 29750
= 29751 1
+ 29530 1
s 29753
+ 29532 5
s 29755
= 29756 1
+ 29530 208
+ 29532 6
= 29759 28725
refl 29758
law 29761
subst 29760 29530 236 29540 29762
= 1 29759
addS 29530 1
law 29765
subst 29764 29758 29754 29766 29762
subst 29757 29758 29722 29763 29767
= 29751 208
+ 29745 1
+ 435 5
= 29770 29771
+ 20240 1
+ 1138 5
= 29773 29774
all 29775
spec 29 59 1760
spec 29776 1 29777
spec 29772 5 29778
refl 29749
law 29780
subst 29769 29748 29753 29779 29781
subst 29752 29754 29722 29768 29782
addS 60 5
law 29784
subst 29747 29749 29722 29783 29785
= 29742 28729
subst 29787 58 60 1760 26811
subst 29743 29744 29722 29786 29788
mulS 6 1
law 29790
subst 29741 26809 29722 29789 29791
intro 29792
gen 29793
mp 29725 29739 29794
gen 29795
mp 63 29720 29796
intro 29797
* 51 208
= 29799 208
imp 56 29800
all 29801
* 51 0
= 29803 0
ind 56
mul0 51
law 29806
mp 29804 29805 29807
* 51 6
= 29809 1
+ 55 51
+ 1446 51
= 29812 1
+ 55 0
s 29814
+ 1446 0
s 29816
= 29817 1
subst 22967 55 1 1760 22969
= 29817 208
add0 55
law 29821
refl 29815
law 29823
subst 29820 29814 55 29822 29824
subst 29818 22938 208 29819 29825
addS 55 0
law 29827
subst 29813 29815 208 29826 29828
mulS 51 1
law 29830
subst 29810 29811 208 29829 29831
intro 29832
gen 29833
mp 29802 29808 29834
mp 57 29798 29835
intro 29836
= 3145 1
+ 27323 1
+ 18963 5
= 29840 1
= 29840 13
refl 29839
law 29843
subst 29842 27323 0 29476 29844
subst 29841 2 1 16944 29845
mulS 1 0
law 29847
subst 29838 29839 1 29846 29848
gen 29849
mp 54 29837 29850
intro 29851
* 0 208
= 29853 0
imp 49 29854
all 29855
= 246 0
ind 49
mp 29857 29858 14681
* 0 6
= 29860 1
+ 48 0
+ 1449 0
= 29863 1
add0 48
law 29865
subst 29864 48 0 1760 29866
mulS 0 1
law 29868
subst 29861 29862 0 29867 29869
intro 29870
gen 29871
mp 29856 29859 29872
mp 50 29852 29873
intro 29874
= 128 25
imp 29876 28223
= 143 8
imp 29878 20316
all 29879
spec 40 17 1760
spec 29880 5 29881
spec 29877 1 29882
= 622 1
spec 14 5 22948
subst 29884 13 8 29885 1760
subst 25659 42 8 29886 25031
mp 36 29883 29887
intro 29888
gen 29889
gen 29890
gen 29891
mp 47 29875 29892
intro 29893
+ 17 208
= 29895 28494
imp 29896 37
imp 38 29897
all 29898
= 16967 2493
imp 29900 119
ind 38
subst 29441 2493 1 22957 1760
subst 1205 16967 1 29903 25771
intro 29904
mp 29901 29902 29905
= 28787 9
inj 25 8
law 29908
+ 127 6
= 29910 1
subst 29911 28494 9 28512 1760
= 1 29910
addS 17 1
law 29914
refl 29895
law 29916
subst 29913 29895 28787 29915 29917
subst 28789 29895 9 29912 29918
mp 29907 29909 29919
mp 36 1760 29920
intro 29921
intro 29922
gen 29923
mp 29899 29906 29924
gen 29925
gen 29926
mp 41 29894 29927
intro 29928
+ 127 18
= 29930 1
+ 588 5
= 29932 1
+ 25433 1
+ 17 128
= 605 29935
spec 3689 17 3690
spec 29936 1 29937
= 29932 13
refl 19
law 29940
subst 29939 18 25433 25438 29941
subst 29933 29934 31 29938 29942
= 1 29932
+ 588 1
+ 127 25
= 29945 29946
spec 2812 5 2813
spec 29947 1 29948
subst 29944 19 20 29949 29941
subst 29931 19 31 29943 29950
gen 29951
gen 29952
gen 29953
mp 35 29929 29954
intro 29955
+ 17 13
+ 150 17
= 1 29958
spec 2812 1 2813
spec 3688 5 29960
refl 26
law 29962
subst 29959 26 29957 29961 29963
= 29930 128
refl 20
law 29966
subst 29965 8 13 16964 29967
subst 29931 29957 26 29964 29968
subst 29933 20 26 29969 29949
gen 29970
gen 29971
gen 29972
mp 30 29956 29973
intro 29974
+ 18 208
+ 17 28494
= 29976 29977
imp 21 29978
all 29979
+ 8 0
+ 5 2493
= 29981 29982
ind 21
+ 18 0
= 29985 1
= 18 25
= 1 16967
refl 2493
law 29989
subst 29988 2493 1 22957 29990
subst 29987 1 2493 29991 25773
add0 8
law 29993
subst 29986 8 29982 29992 29994
mp 29983 29984 29995
+ 588 6
= 29997 1
s 19
s 29932
= 30000 1
s 20
s 29930
= 30003 1
+ 17 9
+ 127 28507
= 30006 128
refl 30005
law 30008
subst 30007 9 28494 28515 30009
= 1 30006
addS 17 8
law 30012
subst 30011 30005 30002 30013 30009
subst 30004 30005 29977 30010 30014
= 30000 208
refl 29999
law 30017
subst 30016 19 20 1760 30018
subst 30001 30002 29977 30015 30019
addS 18 1
law 30021
subst 29998 29999 29977 30020 30022
intro 30023
gen 30024
mp 29980 29996 30025
gen 30026
gen 30027
mp 24 29975 30028
intro 30029
+ 208 5
= 28494 30031
imp 14 30032
all 30033
= 2493 2
ind 14
= 1 26127
refl 2
law 30038
subst 30037 2 1 16944 30039
subst 29439 1 2 30040 22957
mp 30035 30036 30041
s 13
+ 6 17
= 1 30044
spec 11 1 1760
spec 10 5 30046
refl 30031
law 30048
subst 30045 30031 30043 30047 30049
= 28507 208
refl 9
law 30052
subst 30051 8 13 1760 30053
subst 28508 30043 30031 30050 30054
subst 28737 9 30031 30055 28512
intro 30056
gen 30057
mp 30034 30042 30058
gen 30059
mp 16 30030 30060
intro 30061
+ 6 208
s 28494
= 30063 30064
imp 10 30065
all 30066
+ 208 0
= 30068 22953
ind 10
+ 6 0
= 30071 1
subst 28678 1 2493 29991 28700
add0 208
law 30074
subst 30072 208 22953 30073 30075
mp 30069 30070 30076
+ 183 6
= 30078 1
s 7
s 28738
= 30081 1
s 9
s 28507
= 30084 208
refl 30083
law 30086
subst 30085 9 28494 28515 30087
= 30081 208
refl 30080
law 30090
subst 30089 7 9 1760 30091
subst 30082 30083 30064 30088 30092
addS 6 1
law 30094
subst 30079 30080 30064 30093 30095
intro 30096
gen 30097
mp 30067 30077 30098
gen 30099
mp 12 30062 30100
intro 30101
+ 0 208
= 30103 208
imp 3 30104
all 30105
= 23707 0
ind 3
mp 30107 30108 23709
+ 0 6
= 30110 1
s 2
s 26127
= 30113 208
refl 30112
law 30115
subst 30114 2 1 1760 30116
addS 0 1
law 30118
subst 30111 30112 208 30117 30119
intro 30120
gen 30121
mp 30106 30109 30122
mp 4 30102 30123"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((((0 * 0) + (0 * 0)) = (0 * 0)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((n1 * n1) + (n0 * n0)) = (n2 * n2)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((((n3 * n0) * (n3 * n0)) + ((n3 * n1) * (n3 * n1))) = ((n3 * n2) * (n3 * n2)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n3 = 0) → False) → (((((n3 * n0) * (n3 * n0)) + ((n3 * n1) * (n3 * n1))) = ((n3 * n2) * (n3 * n2))) → (((n0 * n0) + (n1 * n1)) = (n2 * n2)))))))) → ((((∀ n0 : Nat, (((n0 * n0) = 0) → (n0 = 0))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 * n0) + (n1 * n1)) = (0 * 0)) → (((n0 = 0) → ((n1 = 0) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → ((n2 = 0) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) → ((((∀ n0 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + 0) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = (0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))) → False)) → False) → False)) → False) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (n5 = (Nat.succ 0))))) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → ((n4 = (Nat.succ 0)) → False)) → False) → False) → (((n3 = (Nat.succ 0)) → ((n4 = 0) → False)) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((n0 * n0) * n2) = (n1 * n1)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 * n0) * n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 * n2) + (n1 * n3)) * n4) + (((n1 * n2) + (n0 * n3)) * n5)) + ((n1 * ((n2 * n4) + (n3 * n5))) + (n0 * ((n3 * n4) + (n2 * n5))))) = (((((n1 * n2) + (n0 * n3)) * n4) + (((n0 * n2) + (n1 * n3)) * n5)) + ((n0 * ((n2 * n4) + (n3 * n5))) + (n1 * ((n3 * n4) + (n2 * n5)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ 0) * n0) + (0 * n1)) + n1) = (((0 * n0) + ((Nat.succ 0) * n1)) + n0)))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, (((n0 * n1) = 0) → False)) → False) → (((((∀ n1 : Nat, (((n0 * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = 0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False)))) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (((n0 * n1) = (n2 * n2)) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((n0 = (n3 * n3)) → ((n1 = (n4 * n4)) → False)) → False) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n2)) = (n1 + ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + 0) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n2)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + n3) = n2) → False)) → False) → False)) → False)) → False)) → False) → (n3 = (Nat.succ 0)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → ((((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + 0) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((n0 = ((Nat.succ (Nat.succ 0)) * (n3 * n4))) → (((((n1 + (n4 * n4)) = (n3 * n3)) → ((((n2 = ((n3 * n3) + (n4 * n4))) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (n5 = (Nat.succ 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n2 + (n1 * n1)) = (n0 * n0)) → ((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n2)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + (Nat.succ 0)) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → ((n4 = (Nat.succ 0)) → False)) → False) → False) → (((n3 = (Nat.succ 0)) → ((n4 = 0) → False)) → False))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, (((n2 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n2 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((n2 = 0) → False) → (((n2 * n3) = n0) → (((n2 * n4) = n1) → (∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (n5 = (Nat.succ 0)))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((((0 * 0) + (0 * 0)) = (0 * 0)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((n1 * n1) + (n0 * n0)) = (n2 * n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((((n3 * n0) * (n3 * n0)) + ((n3 * n1) * (n3 * n1))) = ((n3 * n2) * (n3 * n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n3 = 0) → False) → (((((n3 * n0) * (n3 * n0)) + ((n3 * n1) * (n3 * n1))) = ((n3 * n2) * (n3 * n2))) → (((n0 * n0) + (n1 * n1)) = (n2 * n2)))))))) ∧ ((∀ n0 : Nat, (((n0 * n0) = 0) → (n0 = 0))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 * n0) + (n1 * n1)) = (0 * 0)) → ((n0 = 0) ∧ (n1 = 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → ((n2 = 0) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0)))) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) ∧ ((∀ n0 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) → ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) + 0) = n0))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = (0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))))))) ∧ ((∀ n0 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) = n0))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, (((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))))) → False)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (n5 = (Nat.succ 0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1))))) → ((((n3 = 0) ∧ (n4 = (Nat.succ 0))) → False) → ((n3 = (Nat.succ 0)) ∧ (n4 = 0)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = n1)) → (∃ n2 : Nat, (((n0 * n0) * n2) = (n1 * n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((n0 * n0) * n2) = (n1 * n1))) → (∃ n2 : Nat, ((n0 * n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((∃ n4 : Nat, ((n3 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (∃ n5 : Nat, ((n4 * n5) = n3))))))) → (∃ n4 : Nat, ((n3 * n4) = n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 * n2) + (n1 * n3)) * n4) + (((n1 * n2) + (n0 * n3)) * n5)) + ((n1 * ((n2 * n4) + (n3 * n5))) + (n0 * ((n3 * n4) + (n2 * n5))))) = (((((n1 * n2) + (n0 * n3)) * n4) + (((n0 * n2) + (n1 * n3)) * n5)) + ((n0 * ((n2 * n4) + (n3 * n5))) + (n1 * ((n3 * n4) + (n2 * n5)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ 0) * n0) + (0 * n1)) + n1) = (((0 * n0) + ((Nat.succ 0) * n1)) + n0)))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = 0)) ∧ ((∃ n1 : Nat, ((n0 * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = 0)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (∃ n2 : Nat, ((n1 * n2) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (((n0 * n1) = (n2 * n2)) → (∃ n3 : Nat, (∃ n4 : Nat, ((n0 = (n3 * n3)) ∧ (n1 = (n4 * n4)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (∃ n2 : Nat, (∃ n3 : Nat, (((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n2)) = (n1 + ((Nat.succ (Nat.succ 0)) * n3)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + 0) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)) = n1))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + n3) = n2))))) → (n3 = (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + 0) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)) = n1))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n0 = ((Nat.succ (Nat.succ 0)) * (n3 * n4))) ∧ (((n1 + (n4 * n4)) = (n3 * n3)) ∧ ((n2 = ((n3 * n3) + (n4 * n4))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → ((∃ n6 : Nat, ((n5 * n6) = n4)) → (n5 = (Nat.succ 0))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n2 + (n1 * n1)) = (n0 * n0)) → (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n2)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + (Nat.succ 0)) = n2))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1))))) → ((((n3 = 0) ∧ (n4 = (Nat.succ 0))) → False) → ((n3 = (Nat.succ 0)) ∧ (n4 = 0)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, ((n2 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n2 * n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (∃ n6 : Nat, ((n5 * n6) = n2))))))) → (((n2 = 0) → False) → (((n2 * n3) = n0) → (((n2 * n4) = n1) → (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → ((∃ n6 : Nat, ((n5 * n6) = n4)) → (n5 = (Nat.succ 0)))))))))))))))))))))))))))))))))))))) :=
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
